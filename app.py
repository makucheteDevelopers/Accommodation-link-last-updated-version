"""
Accommodation Link — v3 (bug-fixed + hardened single-file app)
Run locally:   python app.py  ->  http://127.0.0.1:5000
Production:    gunicorn app:app

Environment variables
  SECRET_KEY      long random string. If unset, one is generated and saved to DATA_DIR/.secret_key
  ADMIN_PASSWORD  password for the seeded admin account (default Admin@123 — CHANGE IT after first login)
  DATA_DIR        folder for the SQLite DB + uploads. On Render, point this at a persistent disk,
                  otherwise data and uploads are wiped on every deploy.
  COOKIE_SECURE   set to 1 to mark the session cookie Secure (turned on automatically when RENDER is set)
  TRUST_PROXY     set to 1 when behind a reverse proxy so client IPs (rate limits) are correct
  BACKUP_KEEP     how many daily database backups to keep in DATA_DIR/backups (default 7)
  SMTP_HOST, SMTP_PORT, SMTP_USER, SMTP_PASSWORD, SMTP_FROM, SMTP_TLS
                  optional email sending (password reset, tenant alerts, "still available?" reminders)
Admin login: admin@accommodationlink.co.zw
"""
import os, sqlite3, secrets, string, re, time, json, hmac, urllib.parse, smtplib, threading
from functools import wraps
from datetime import datetime, timedelta, timezone
from email.message import EmailMessage
from flask import (Flask, request, session, redirect, url_for, render_template_string,
                   flash, g, send_from_directory, abort, jsonify, Response)
from werkzeug.security import generate_password_hash, check_password_hash
from werkzeug.middleware.proxy_fix import ProxyFix
from PIL import Image, ImageDraw, ImageFont, ImageOps

Image.MAX_IMAGE_PIXELS = 60_000_000   # reject decompression bombs

# ---------- FACE DETECTION (optional, graceful fallback) ----------
try:
    import numpy as np
    import cv2
    _CV_OK = True
except Exception:
    _CV_OK = False

BASE_DIR = os.path.abspath(os.path.dirname(__file__))
DATA_DIR = os.path.abspath(os.environ.get("DATA_DIR") or BASE_DIR)
UPLOAD_DIR = os.path.join(DATA_DIR, "uploads")
DB_PATH = os.path.join(DATA_DIR, "accommodation_link.db")
os.makedirs(UPLOAD_DIR, exist_ok=True)
ALLOWED_EXT = {"png", "jpg", "jpeg", "webp", "pdf"}
IS_PROD = bool(os.environ.get("RENDER") or os.environ.get("COOKIE_SECURE") == "1")
DEFAULT_ADMIN_PW = "Admin@123"
BACKUP_DIR = os.path.join(DATA_DIR, "backups")


def utcnow_str():
    return datetime.now(timezone.utc).strftime("%Y-%m-%d %H:%M:%S")


def _load_secret():
    env = os.environ.get("SECRET_KEY")
    if env:
        return env
    path = os.path.join(DATA_DIR, ".secret_key")
    try:
        with open(path) as fh:
            k = fh.read().strip()
            if k:
                return k
    except OSError:
        pass
    k = secrets.token_hex(32)
    try:
        with open(path, "w") as fh:
            fh.write(k)
        os.chmod(path, 0o600)
    except OSError:
        pass
    return k


app = Flask(__name__)
app.secret_key = _load_secret()
app.config.update(
    MAX_CONTENT_LENGTH=25 * 1024 * 1024,
    SESSION_COOKIE_HTTPONLY=True,
    SESSION_COOKIE_SAMESITE="Lax",
    SESSION_COOKIE_SECURE=IS_PROD,
    PERMANENT_SESSION_LIFETIME=timedelta(days=14),
)
if os.environ.get("RENDER") or os.environ.get("TRUST_PROXY") == "1":
    # behind Render/nginx: use the real client IP (otherwise every visitor shares one rate-limit bucket)
    app.wsgi_app = ProxyFix(app.wsgi_app, x_for=1, x_proto=1, x_host=1)
app.config["MAX_CONTENT_LENGTH"] = 25 * 1024 * 1024


# =============================================================
# DB LAYER
# =============================================================
def db():
    if "db" not in g:
        g.db = sqlite3.connect(DB_PATH, timeout=15)
        g.db.row_factory = sqlite3.Row
        g.db.execute("PRAGMA foreign_keys = ON")
    return g.db

@app.teardown_appcontext
def close_db(exc):
    d = g.pop("db", None)
    if d: d.close()

def q(sql, args=(), one=False):
    cur = db().execute(sql, args)
    rv = cur.fetchall()
    return (rv[0] if rv else None) if one else rv

def ex(sql, args=()):
    cur = db().execute(sql, args)
    db().commit()
    return cur.lastrowid

def _cols(d, table):
    return {r["name"] for r in d.execute(f"PRAGMA table_info({table})")}


def ensure_column(d, table, col, decl):
    if col not in _cols(d, table):
        d.execute(f"ALTER TABLE {table} ADD COLUMN {col} {decl}")


def init_db():
    """Idempotent: only ever CREATEs / ADDs. Never drops user data."""
    with app.app_context():
        d = db()
        try:
            d.execute("PRAGMA journal_mode=WAL")
        except Exception:
            pass
        d.executescript("""
        CREATE TABLE IF NOT EXISTS settings(key TEXT PRIMARY KEY, value TEXT);
        CREATE TABLE IF NOT EXISTS audit_log(id INTEGER PRIMARY KEY AUTOINCREMENT,
          admin_id INTEGER, action TEXT, target_table TEXT, target_id INTEGER,
          meta TEXT, created_at TEXT DEFAULT CURRENT_TIMESTAMP);
        CREATE TABLE IF NOT EXISTS reports(id INTEGER PRIMARY KEY AUTOINCREMENT,
          listing_id INTEGER, reason TEXT NOT NULL, note TEXT, reporter_ip TEXT,
          status TEXT DEFAULT 'open', actioned_by INTEGER,
          created_at TEXT DEFAULT CURRENT_TIMESTAMP);
        CREATE TABLE IF NOT EXISTS conversations(id INTEGER PRIMARY KEY AUTOINCREMENT,
          token TEXT UNIQUE NOT NULL, listing_id INTEGER, agent_id INTEGER,
          tenant_name TEXT, tenant_phone TEXT, tenant_email TEXT,
          status TEXT DEFAULT 'open',
          created_at TEXT DEFAULT CURRENT_TIMESTAMP,
          last_activity TEXT DEFAULT CURRENT_TIMESTAMP);
        CREATE TABLE IF NOT EXISTS messages(id INTEGER PRIMARY KEY AUTOINCREMENT,
          conversation_id INTEGER,
          sender TEXT NOT NULL CHECK(sender IN ('tenant','agent')),
          body TEXT NOT NULL,
          created_at TEXT DEFAULT CURRENT_TIMESTAMP, read_at TEXT);
        CREATE TABLE IF NOT EXISTS pricing_tiers(id INTEGER PRIMARY KEY AUTOINCREMENT,
          name TEXT NOT NULL, type TEXT NOT NULL CHECK(type IN ('per_listing','subscription')),
          duration_days INTEGER NOT NULL, listing_limit INTEGER,
          price_usd REAL NOT NULL, price_zwg REAL, active INTEGER DEFAULT 1);
        CREATE TABLE IF NOT EXISTS subscriptions(id INTEGER PRIMARY KEY AUTOINCREMENT,
          user_id INTEGER, tier_id INTEGER, payment_id INTEGER,
          starts_at TEXT DEFAULT CURRENT_TIMESTAMP, ends_at TEXT NOT NULL);
        """)
        defaults = {
            "ecocash_number": "0777037403",
            "ecocash_receiver_name": "Tinotenda Tarsh Makuchete",
            "whatsapp_support_number": "263771234567",
            "whatsapp_support_display_name": "Accommodation Link Support",
            "site_email": "info@accommodationlink.co.zw",
            "default_currency": "USD",
            "watermark_text": "Accommodation Link",
            "site_credit": "Powered by Tinotenda Tarsh Makuchete",
            "developer_name": "Tinotenda Tarsh Makuchete",
            "developer_whatsapp": "263771234567",
            "developer_email": "info@accommodationlink.co.zw",
            "auto_face_match_enabled": "1",
            "free_trial_days": "14",      # first listing free for this many days (0 = off)
            "confirm_days": "14",         # owners must re-confirm "still available" this often
        }
        for k, v in defaults.items():
            if not d.execute("SELECT 1 FROM settings WHERE key=?", (k,)).fetchone():
                d.execute("INSERT INTO settings(key,value) VALUES(?,?)", (k, v))
        if not d.execute("SELECT 1 FROM pricing_tiers").fetchone():
            d.execute("INSERT INTO pricing_tiers(name,type,duration_days,price_usd) VALUES('Per-listing','per_listing',30,5.0)")
            d.execute("INSERT INTO pricing_tiers(name,type,duration_days,listing_limit,price_usd) VALUES('Monthly Unlimited','subscription',30,50,20.0)")
        d.commit()
        create_core_tables(d)
        # additive column migrations (safe on existing databases)
        ensure_column(d, "listings", "admin_note", "TEXT")
        ensure_column(d, "listings", "subscription_id", "INTEGER")
        ensure_column(d, "transport_requests", "token", "TEXT")
        ensure_column(d, "listings", "last_confirmed", "TEXT")
        ensure_column(d, "listings", "reminded", "INTEGER DEFAULT 0")
        ensure_column(d, "listings", "free_days", "INTEGER")
        ensure_column(d, "listings", "featured_until", "TEXT")
        ensure_column(d, "payments", "purpose", "TEXT")
        ensure_column(d, "users", "reset_token", "TEXT")
        ensure_column(d, "users", "reset_expires", "TEXT")
        create_extra_tables(d)
        d.execute("UPDATE listings SET last_confirmed=COALESCE(last_confirmed, created_at) WHERE last_confirmed IS NULL")
        d.executescript("""
        CREATE INDEX IF NOT EXISTS ix_listings_browse ON listings(status, category, city);
        CREATE INDEX IF NOT EXISTS ix_listings_user ON listings(user_id);
        CREATE INDEX IF NOT EXISTS ix_photos_listing ON listing_photos(listing_id);
        CREATE INDEX IF NOT EXISTS ix_payments_user ON payments(user_id);
        CREATE INDEX IF NOT EXISTS ix_payments_listing ON payments(listing_id);
        CREATE INDEX IF NOT EXISTS ix_messages_conv ON messages(conversation_id);
        CREATE INDEX IF NOT EXISTS ix_conv_agent ON conversations(agent_id);
        CREATE INDEX IF NOT EXISTS ix_quotes_req ON transport_quotes(request_id);
        CREATE UNIQUE INDEX IF NOT EXISTS ux_tr_token ON transport_requests(token);
        """)
        d.execute("INSERT INTO settings(key,value) VALUES('schema_version','3') "
                  "ON CONFLICT(key) DO UPDATE SET value='3'")
        d.commit()


def create_extra_tables(d):
    d.executescript("""
    CREATE TABLE IF NOT EXISTS boost_plans(id INTEGER PRIMARY KEY AUTOINCREMENT,
      label TEXT NOT NULL, days INTEGER NOT NULL, price_usd REAL NOT NULL, active INTEGER DEFAULT 1);
    CREATE TABLE IF NOT EXISTS alerts(id INTEGER PRIMARY KEY AUTOINCREMENT,
      token TEXT UNIQUE NOT NULL, name TEXT, phone TEXT, email TEXT,
      city TEXT, category TEXT, max_price REAL, currency TEXT, min_rooms INTEGER,
      active INTEGER DEFAULT 1, created_at TEXT DEFAULT CURRENT_TIMESTAMP);
    CREATE TABLE IF NOT EXISTS alert_matches(id INTEGER PRIMARY KEY AUTOINCREMENT,
      alert_id INTEGER REFERENCES alerts(id) ON DELETE CASCADE, listing_id INTEGER,
      notified INTEGER DEFAULT 0, created_at TEXT DEFAULT CURRENT_TIMESTAMP,
      UNIQUE(alert_id, listing_id));
    CREATE TABLE IF NOT EXISTS reviews(id INTEGER PRIMARY KEY AUTOINCREMENT,
      conversation_id INTEGER UNIQUE, listing_id INTEGER, owner_id INTEGER,
      reviewer_name TEXT, rating INTEGER NOT NULL CHECK(rating BETWEEN 1 AND 5),
      viewed INTEGER DEFAULT 0, comment TEXT, created_at TEXT DEFAULT CURRENT_TIMESTAMP);
    CREATE TABLE IF NOT EXISTS search_log(id INTEGER PRIMARY KEY AUTOINCREMENT,
      city TEXT, category TEXT, max_price REAL, results INTEGER,
      created_at TEXT DEFAULT CURRENT_TIMESTAMP);
    CREATE INDEX IF NOT EXISTS ix_reviews_listing ON reviews(listing_id);
    CREATE INDEX IF NOT EXISTS ix_reviews_owner ON reviews(owner_id);
    CREATE INDEX IF NOT EXISTS ix_alerts_active ON alerts(active, city);
    CREATE INDEX IF NOT EXISTS ix_search_created ON search_log(created_at);
    """)
    if not d.execute("SELECT 1 FROM boost_plans").fetchone():
        for label, days, price in [("7 days", 7, 2.0), ("30 days", 30, 6.0)]:
            d.execute("INSERT INTO boost_plans(label,days,price_usd) VALUES(?,?,?)", (label, days, price))
    d.commit()


def create_core_tables(d):
    d.execute("""
    CREATE TABLE IF NOT EXISTS users(
      id INTEGER PRIMARY KEY AUTOINCREMENT,
      role TEXT NOT NULL CHECK(role IN ('admin','landlord','agent','lodge','transport')),
      full_name TEXT NOT NULL, email TEXT UNIQUE NOT NULL, phone TEXT UNIQUE NOT NULL,
      national_id_number TEXT, password_hash TEXT NOT NULL,
      verification_status TEXT DEFAULT 'unverified',
      verified_badge INTEGER DEFAULT 0, face_verified INTEGER DEFAULT 0,
      blacklisted INTEGER DEFAULT 0, bio TEXT,
      created_at TEXT DEFAULT CURRENT_TIMESTAMP);
    """)
    d.execute("""
    CREATE TABLE IF NOT EXISTS verifications(
      id INTEGER PRIMARY KEY AUTOINCREMENT,
      user_id INTEGER REFERENCES users(id) ON DELETE CASCADE,
      role_snapshot TEXT, id_doc_url TEXT, selfie_url TEXT,
      face_match_score REAL, face_match_status TEXT,
      title_deed_url TEXT, agent_license_url TEXT, lodge_license_url TEXT,
      vehicle_reg_url TEXT, vehicle_licence_url TEXT,
      vehicle_make TEXT, vehicle_model TEXT, vehicle_plate TEXT, vehicle_capacity TEXT,
      status TEXT DEFAULT 'pending', admin_note TEXT, reviewed_by INTEGER,
      created_at TEXT DEFAULT CURRENT_TIMESTAMP);
    """)
    d.execute("""
    CREATE TABLE IF NOT EXISTS listings(
      id INTEGER PRIMARY KEY AUTOINCREMENT,
      user_id INTEGER REFERENCES users(id) ON DELETE CASCADE,
      category TEXT NOT NULL CHECK(category IN (
        'house_rent','house_sale','shop_rent','shop_sale','stand_sale','lodge')),
      title TEXT NOT NULL, description TEXT,
      price REAL NOT NULL, currency TEXT DEFAULT 'USD',
      rooms INTEGER, amenities TEXT,
      city TEXT NOT NULL, suburb TEXT, lat REAL, lng REAL,
      contact_name TEXT, contact_phone TEXT,
      status TEXT DEFAULT 'draft', views INTEGER DEFAULT 0, clicks INTEGER DEFAULT 0,
      created_at TEXT DEFAULT CURRENT_TIMESTAMP, expires_at TEXT,
      is_featured INTEGER DEFAULT 0,
      lodging_kind TEXT, star_rating INTEGER,
      checkin_time TEXT, checkout_time TEXT,
      rate_per_night REAL, rate_per_week REAL, rate_per_month REAL,
      max_guests INTEGER, bedrooms INTEGER, bathrooms INTEGER, beds INTEGER,
      has_wifi INTEGER DEFAULT 0, has_pool INTEGER DEFAULT 0,
      has_restaurant INTEGER DEFAULT 0, has_parking INTEGER DEFAULT 0,
      has_ac INTEGER DEFAULT 0, has_dstv INTEGER DEFAULT 0,
      has_breakfast INTEGER DEFAULT 0, has_gym INTEGER DEFAULT 0,
      has_laundry INTEGER DEFAULT 0, policies TEXT, nearby_attractions TEXT,
      area_sqm REAL, title_deed_status TEXT, zoning TEXT, road_access TEXT,
      services_available TEXT, price_per_sqm REAL);
    """)
    d.execute("""
    CREATE TABLE IF NOT EXISTS listing_photos(
      id INTEGER PRIMARY KEY AUTOINCREMENT,
      listing_id INTEGER REFERENCES listings(id) ON DELETE CASCADE,
      url TEXT NOT NULL, watermarked INTEGER DEFAULT 0, sort_order INTEGER DEFAULT 0);
    """)
    d.execute("""
    CREATE TABLE IF NOT EXISTS payments(
      id INTEGER PRIMARY KEY AUTOINCREMENT,
      user_id INTEGER REFERENCES users(id),
      listing_id INTEGER REFERENCES listings(id),
      tier_id INTEGER REFERENCES pricing_tiers(id),
      duration_id INTEGER,
      type TEXT NOT NULL CHECK(type IN ('listing_fee','subscription')),
      amount REAL NOT NULL, currency TEXT DEFAULT 'USD',
      ref_code TEXT UNIQUE NOT NULL, proof_url TEXT, txn_id TEXT,
      status TEXT DEFAULT 'pending_proof', admin_note TEXT,
      verified_by INTEGER, verified_at TEXT,
      created_at TEXT DEFAULT CURRENT_TIMESTAMP);
    """)
    d.execute("""
    CREATE TABLE IF NOT EXISTS listing_durations(
      id INTEGER PRIMARY KEY AUTOINCREMENT,
      label TEXT NOT NULL, days INTEGER NOT NULL, price_usd REAL NOT NULL,
      active INTEGER DEFAULT 1);
    """)
    if not d.execute("SELECT 1 FROM listing_durations").fetchone():
        for label, days, price in [("7 days", 7, 3.0), ("30 days", 30, 8.0), ("90 days", 90, 15.0)]:
            d.execute("INSERT INTO listing_durations(label,days,price_usd) VALUES(?,?,?)", (label, days, price))
    d.execute("""
    CREATE TABLE IF NOT EXISTS transport_providers(
      id INTEGER PRIMARY KEY AUTOINCREMENT,
      user_id INTEGER REFERENCES users(id) ON DELETE CASCADE,
      business_name TEXT NOT NULL,
      provider_type TEXT NOT NULL CHECK(provider_type IN ('taxi','shuttle','truck','mover','bus','mixed')),
      city TEXT NOT NULL, service_areas TEXT, description TEXT,
      phone TEXT, whatsapp TEXT, email TEXT, logo_url TEXT, vehicle_summary TEXT,
      verified INTEGER DEFAULT 0, blacklisted INTEGER DEFAULT 0,
      created_at TEXT DEFAULT CURRENT_TIMESTAMP);
    """)
    d.execute("""
    CREATE TABLE IF NOT EXISTS transport_requests(
      id INTEGER PRIMARY KEY AUTOINCREMENT,
      requester_user_id INTEGER REFERENCES users(id),
      requester_name TEXT, requester_phone TEXT,
      request_type TEXT NOT NULL CHECK(request_type IN ('moving','taxi','shuttle','truck','bus','other')),
      from_location TEXT, to_location TEXT,
      when_date TEXT, when_time TEXT,
      description TEXT, budget TEXT, city TEXT,
      linked_listing_id INTEGER REFERENCES listings(id),
      status TEXT DEFAULT 'open' CHECK(status IN ('open','matched','closed')),
      created_at TEXT DEFAULT CURRENT_TIMESTAMP);
    """)
    d.execute("""
    CREATE TABLE IF NOT EXISTS transport_quotes(
      id INTEGER PRIMARY KEY AUTOINCREMENT,
      request_id INTEGER REFERENCES transport_requests(id) ON DELETE CASCADE,
      provider_id INTEGER REFERENCES transport_providers(id) ON DELETE CASCADE,
      price REAL, message TEXT,
      status TEXT DEFAULT 'sent' CHECK(status IN ('sent','accepted','declined')),
      created_at TEXT DEFAULT CURRENT_TIMESTAMP);
    """)
    if not d.execute("SELECT 1 FROM users WHERE role='admin'").fetchone():
        pw = os.environ.get("ADMIN_PASSWORD") or DEFAULT_ADMIN_PW
        d.execute("INSERT INTO users(role,full_name,email,phone,password_hash,verification_status,verified_badge,face_verified) "
                  "VALUES('admin','Administrator','admin@accommodationlink.co.zw','+263770000000',?,'verified',1,1)",
                  (generate_password_hash(pw),))
    d.commit()


# =============================================================
# HELPERS
# =============================================================
def _settings_cache():
    c = g.get("_settings")
    if c is None:
        c = {r["key"]: r["value"] for r in db().execute("SELECT key,value FROM settings")}
        g._settings = c
    return c

def get_setting(key, default=""):
    v = _settings_cache().get(key)
    return default if v is None else v

def set_setting(key, value):
    ex("INSERT INTO settings(key,value) VALUES(?,?) ON CONFLICT(key) DO UPDATE SET value=excluded.value", (key, value))
    g.pop("_settings", None)

def current_user():
    if "_user" in g:
        return g._user
    uid = session.get("uid")
    u = q("SELECT * FROM users WHERE id=?", (uid,), one=True) if uid else None
    if uid and (not u or (u["blacklisted"] and u["role"] != "admin")):
        session.clear()          # deleted or suspended while logged in -> kick out
        u = None
    g._user = u
    return u

def safe_next(url):
    """Only allow same-site relative redirects."""
    if url and url.startswith("/") and not url.startswith("//") and "\\" not in url:
        return url
    return ""

def login_required(role=None):
    def deco(fn):
        @wraps(fn)
        def wrapper(*a, **k):
            u = current_user()
            if not u:
                nxt = request.full_path.rstrip("?") if request.method == "GET" else ""
                return redirect(url_for("login", next=nxt) if nxt else url_for("login"))
            if role and u["role"] != role: abort(403)
            return fn(*a, **k)
        return wrapper
    return deco

def admin_required(fn): return login_required("admin")(fn)

# ---- CSRF: every POST must carry the per-session token (auto-injected into <form method="post">) ----
def csrf_token():
    t = session.get("_csrf")
    if not t:
        t = secrets.token_hex(16)
        session["_csrf"] = t
    return t

@app.before_request
def _csrf_protect():
    if request.method in ("POST", "PUT", "PATCH", "DELETE"):
        expected = session.get("_csrf")
        sent = request.form.get("csrf_token") or request.headers.get("X-CSRF-Token") or ""
        if not expected or not hmac.compare_digest(sent, expected):
            abort(400, description="Your session expired or the form was invalid. "
                                   "Please go back, refresh the page and try again.")

def audit(action, table=None, target_id=None, meta=None):
    u = current_user()
    ex("INSERT INTO audit_log(admin_id,action,target_table,target_id,meta) VALUES(?,?,?,?,?)",
       (u["id"] if u else None, action, table, target_id, json.dumps(meta) if meta else None))

def gen_ref():
    while True:
        code = "AL-" + "".join(secrets.choice(string.ascii_uppercase + string.digits) for _ in range(6))
        if not q("SELECT 1 FROM payments WHERE ref_code=?", (code,), one=True): return code

def gen_token():
    while True:
        t = "CONV-" + "".join(secrets.choice(string.ascii_uppercase + string.digits) for _ in range(8))
        if not q("SELECT 1 FROM conversations WHERE token=?", (t,), one=True): return t

def allowed_file(fn): return "." in fn and fn.rsplit(".", 1)[1].lower() in ALLOWED_EXT

def _font(size):
    for p in ("arial.ttf", "DejaVuSans-Bold.ttf", "DejaVuSans.ttf",
              "/usr/share/fonts/truetype/dejavu/DejaVuSans-Bold.ttf"):
        try: return ImageFont.truetype(p, size)
        except Exception: continue
    try: return ImageFont.load_default(size=size)
    except Exception: return ImageFont.load_default()

def watermark_image(filepath, text):
    """Stamp the site name on a LISTING photo. Returns True on success."""
    try:
        if filepath.lower().endswith(".pdf"): return False
        img = Image.open(filepath).convert("RGBA")
        txt = Image.new("RGBA", img.size, (0,0,0,0))
        draw = ImageDraw.Draw(txt)
        font = _font(max(20, img.size[0] // 30))
        try:
            bbox = draw.textbbox((0,0), text, font=font)
            w, h = bbox[2]-bbox[0], bbox[3]-bbox[1]
        except Exception: w, h = len(text)*12, 20
        pos = (img.size[0] - w - 20, img.size[1] - h - 20)
        for dx in (-1,0,1):
            for dy in (-1,0,1): draw.text((pos[0]+dx, pos[1]+dy), text, fill=(0,0,0,120), font=font)
        draw.text(pos, text, fill=(255,255,255,180), font=font)
        out = Image.alpha_composite(img, txt)
        ext = filepath.rsplit(".", 1)[1].lower()
        if ext in ("jpg", "jpeg"): out.convert("RGB").save(filepath, "JPEG", quality=88)
        elif ext == "webp": out.save(filepath, "WEBP", quality=88)
        else: out.save(filepath, "PNG")
        return True
    except Exception as e:
        print("Watermark failed:", e); return False

def save_upload(file, prefix, images_only=False, watermark=False):
    """Validate the CONTENT (not just the extension), fix orientation, cap size, optionally watermark.
    Returns the stored filename or None if the file is missing/invalid."""
    if not file or not file.filename or not allowed_file(file.filename): return None
    ext = file.filename.rsplit(".", 1)[1].lower()
    if ext == "pdf" and images_only: return None
    name = f"{prefix}_{secrets.token_hex(8)}.{ext}"
    path = os.path.join(UPLOAD_DIR, name)
    if ext == "pdf":
        head = file.stream.read(5); file.stream.seek(0)
        if head != b"%PDF-": return None
        file.save(path); return name
    try:
        probe = Image.open(file.stream); probe.verify()
        file.stream.seek(0)
        img = ImageOps.exif_transpose(Image.open(file.stream))
        img.thumbnail((2000, 2000))
        if ext in ("jpg", "jpeg"): img.convert("RGB").save(path, "JPEG", quality=88)
        elif ext == "webp": img.convert("RGBA" if "A" in img.getbands() else "RGB").save(path, "WEBP", quality=88)
        else: img.convert("RGBA" if "A" in img.getbands() else "RGB").save(path, "PNG")
    except Exception as e:
        print("Upload rejected (not a valid image):", e)
        if os.path.exists(path): os.remove(path)
        return None
    if watermark:
        watermark_image(path, get_setting("watermark_text", "Accommodation Link"))
        make_thumb(name)
    return name

def thumb_name(url):
    return "th_" + os.path.splitext(url)[0] + ".jpg"

def make_thumb(url):
    """Small JPEG for listing cards (the full 2000px photo made mobile browsing slow)."""
    try:
        src = os.path.join(UPLOAD_DIR, url)
        img = ImageOps.exif_transpose(Image.open(src)).convert("RGB")
        img.thumbnail((520, 520))
        img.save(os.path.join(UPLOAD_DIR, thumb_name(url)), "JPEG", quality=78, optimize=True)
        return True
    except Exception as e:
        print("Thumbnail failed:", e); return False

def best_photo(url):
    """Thumbnail filename if it exists (created on the fly for old photos), else the original."""
    t = thumb_name(url)
    if os.path.exists(os.path.join(UPLOAD_DIR, t)): return t
    if os.path.exists(os.path.join(UPLOAD_DIR, url)) and not url.endswith(".pdf") and make_thumb(url): return t
    return url

def discard_files(names):
    for n in names or []:
        if n:
            try: os.remove(os.path.join(UPLOAD_DIR, os.path.basename(n)))
            except OSError: pass

PRIVATE_DOC_COLS = ("id_doc_url","selfie_url","title_deed_url","agent_license_url",
                    "lodge_license_url","vehicle_reg_url","vehicle_licence_url")

def _can_view_upload(name):
    """-> (allowed, is_private). Listing photos of live listings are public; everything else
    (IDs, selfies, deeds, licences, payment proofs) is visible only to admins and the owner."""
    u = current_user()
    ph = q("SELECT l.user_id, l.status FROM listing_photos p JOIN listings l ON l.id=p.listing_id WHERE p.url=?", (name,), one=True)
    if not ph and name.startswith("th_") and name.endswith(".jpg"):     # thumbnail of a listing photo
        stem = name[3:-4]
        for r in q("SELECT l.user_id, l.status, p.url FROM listing_photos p JOIN listings l ON l.id=p.listing_id WHERE p.url LIKE ?", (stem + ".%",)):
            if os.path.splitext(r["url"])[0] == stem: ph = r; break
    if ph:
        if ph["status"] in ("active", "expired", "closed"): return True, False
        return bool(u and (u["id"] == ph["user_id"] or u["role"] == "admin")), True
    if not u: return False, True
    if u["role"] == "admin": return True, True
    cols = " OR ".join(f"{c}=?" for c in PRIVATE_DOC_COLS)
    if q(f"SELECT 1 FROM verifications WHERE user_id=? AND ({cols})", (u["id"],) + (name,)*len(PRIVATE_DOC_COLS), one=True):
        return True, True
    if q("SELECT 1 FROM payments WHERE user_id=? AND proof_url=?", (u["id"], name), one=True):
        return True, True
    return False, True

@app.route("/uploads/<path:name>")
def uploaded(name):
    name = os.path.basename(name)
    ok, private = _can_view_upload(name)
    if not ok: abort(404)
    resp = send_from_directory(UPLOAD_DIR, name)
    resp.headers["X-Content-Type-Options"] = "nosniff"
    resp.headers["Cache-Control"] = "private, no-store" if private else "public, max-age=3600"
    return resp

def active_subscription(uid):
    return q("SELECT * FROM subscriptions WHERE user_id=? AND ends_at > datetime('now') ORDER BY ends_at DESC LIMIT 1", (uid,), one=True)

_rl = {}
def rate_limit(key, max_hits, window_sec):
    """True = allowed. In-memory, per process (fine for one worker; use Redis for many)."""
    now = time.time()
    if len(_rl) > 5000:
        for k in [k for k, v in _rl.items() if not v or now - v[-1] > 86400]: _rl.pop(k, None)
    hits = [t for t in _rl.get(key, []) if now - t < window_sec]
    if len(hits) >= max_hits:
        _rl[key] = hits; return False
    hits.append(now); _rl[key] = hits
    return True

class FormError(Exception): pass

def clip(s, n=200): return (s or "").strip()[:n]

def pfloat(v, lo=None, hi=None):
    try: x = float(str(v).strip())
    except (TypeError, ValueError): return None
    if x != x or x in (float("inf"), float("-inf")): return None
    if lo is not None and x < lo: return None
    if hi is not None and x > hi: return None
    return x

def pint(v, lo=None, hi=None):
    try: x = int(str(v).strip())
    except (TypeError, ValueError): return None
    if lo is not None and x < lo: return None
    if hi is not None and x > hi: return None
    return x

def ffloat(f, key, label, lo=None, hi=None, required=False):
    raw = (f.get(key) or "").strip()
    if not raw:
        if required: raise FormError(f"{label} is required.")
        return None
    v = pfloat(raw, lo, hi)
    if v is None: raise FormError(f"{label} is not a valid number.")
    return v

def fint(f, key, label, lo=None, hi=None, required=False):
    raw = (f.get(key) or "").strip()
    if not raw:
        if required: raise FormError(f"{label} is required.")
        return None
    v = pint(raw, lo, hi)
    if v is None: raise FormError(f"{label} is not a valid whole number.")
    return v

def normalize_phone(p):
    """'0771234567' / '+263 77 123 4567' / '263771234567' -> '+263771234567'; '' if invalid."""
    d = re.sub(r"\D", "", p or "")
    if d.startswith("00"): d = d[2:]
    if d.startswith("0"): d = "263" + d[1:]
    elif len(d) == 9 and d[0] == "7": d = "263" + d
    return ("+" + d) if 9 <= len(d) <= 15 else ""

def valid_email(e): return bool(re.match(r"^[^@\s]+@[^@\s]+\.[^@\s]+$", e or "")) and len(e) <= 120

def sanitize_text(s, max_len=2000):
    if not s: return ""
    s = re.sub(r"<[^>]+>", "", s)
    s = re.sub(r"https?://\S+", "[link removed]", s)
    return s.strip()[:max_len]

def wa_number(phone):
    if not phone: return ""
    p = re.sub(r"\D", "", phone)
    if p.startswith("0"): p = "263" + p[1:]
    return p

def tel_number(phone):
    if not phone: return ""
    p = re.sub(r"\D", "", phone)
    if p.startswith("0"): p = "+263" + p[1:]
    elif not p.startswith("+"): p = "+" + p
    return p

def make_backup():
    """Consistent copy of the SQLite DB using SQLite's online-backup API; prunes old copies."""
    os.makedirs(BACKUP_DIR, exist_ok=True)
    name = "al_" + datetime.now(timezone.utc).strftime("%Y%m%d_%H%M%S") + ".db"
    path = os.path.join(BACKUP_DIR, name)
    src, dst = sqlite3.connect(DB_PATH), sqlite3.connect(path)
    try: src.backup(dst)
    finally: dst.close(); src.close()
    keep = pint(os.environ.get("BACKUP_KEEP"), 1, 365) or 7
    files = sorted(f for f in os.listdir(BACKUP_DIR) if f.startswith("al_") and f.endswith(".db"))
    for old in files[:-keep]:
        try: os.remove(os.path.join(BACKUP_DIR, old))
        except OSError: pass
    return name

def list_backups():
    if not os.path.isdir(BACKUP_DIR): return []
    out = []
    for f in sorted(os.listdir(BACKUP_DIR), reverse=True):
        if f.startswith("al_") and f.endswith(".db"):
            out.append({"name": f, "size_kb": os.path.getsize(os.path.join(BACKUP_DIR, f)) // 1024})
    return out

_last_backup_check = 0
def maybe_backup():
    global _last_backup_check
    now = time.time()
    if now - _last_backup_check < 3600: return
    _last_backup_check = now
    files = [os.path.join(BACKUP_DIR, f) for f in (os.listdir(BACKUP_DIR) if os.path.isdir(BACKUP_DIR) else [])
             if f.startswith("al_") and f.endswith(".db")]
    newest = max((os.path.getmtime(f) for f in files), default=0)
    if now - newest > 86400:
        def _run():
            try: make_backup()
            except Exception as e: print("Backup failed:", e)
        threading.Thread(target=_run, daemon=True).start()

def smtp_configured():
    return bool(os.environ.get("SMTP_HOST") and os.environ.get("SMTP_FROM"))

def send_email(to, subject, body):
    """Queues an email in a background thread. Returns False if SMTP isn't configured."""
    if not smtp_configured() or not to: return False
    def _send():
        try:
            msg = EmailMessage()
            msg["From"], msg["To"], msg["Subject"] = os.environ["SMTP_FROM"], to, subject
            msg.set_content(body)
            with smtplib.SMTP(os.environ["SMTP_HOST"], int(os.environ.get("SMTP_PORT", "587")), timeout=15) as s:
                if os.environ.get("SMTP_TLS", "1") == "1": s.starttls()
                if os.environ.get("SMTP_USER"): s.login(os.environ["SMTP_USER"], os.environ.get("SMTP_PASSWORD", ""))
                s.send_message(msg)
        except Exception as e:
            print("Email failed:", e)
    threading.Thread(target=_send, daemon=True).start()
    return True

_last_expiry = 0
def expire_old_listings(force=False):
    global _last_expiry
    now = time.time()
    if not force and now - _last_expiry < 60: return
    _last_expiry = now
    try:
        # both sides are SQLite UTC strings (original compared UTC against local time)
        ex("UPDATE listings SET status='expired' WHERE status IN ('active','closed','stale') "
           "AND expires_at IS NOT NULL AND expires_at != '' AND expires_at < datetime('now')")
        # boosts that ran out
        ex("UPDATE listings SET is_featured=0, featured_until=NULL WHERE is_featured=1 "
           "AND featured_until IS NOT NULL AND featured_until < datetime('now')")
        # "still available?" check: hide listings whose owner hasn't confirmed recently
        cd = pint(get_setting("confirm_days", "14"), 1, 365) or 14
        ex("UPDATE listings SET status='stale' WHERE status='active' AND last_confirmed IS NOT NULL "
           "AND last_confirmed < datetime('now', ?)", (f"-{cd} days",))
        if smtp_configured():
            due = q("SELECT l.id, l.title, u.email FROM listings l JOIN users u ON u.id=l.user_id WHERE l.status='active' "
                    "AND l.reminded=0 AND l.last_confirmed < datetime('now', ?)", (f"-{max(1, cd - 4)} days",))
            for r in due:
                send_email(r["email"], "Is your listing still available?",
                           f"Your listing \"{r['title']}\" on Accommodation Link will be hidden in a few days unless you confirm "
                           f"it is still available. Log in and press Confirm on your dashboard.")
                ex("UPDATE listings SET reminded=1 WHERE id=?", (r["id"],))
    except Exception as e:
        print("Expire error:", e)

@app.before_request
def _housekeeping():
    if request.method == "GET" and not request.path.startswith(("/uploads/", "/photo_of/")):
        expire_old_listings()
        maybe_backup()

# ---------- price & WhatsApp helpers ----------
PERIOD_MAP = {
    "house_rent": "/ month",
    "house_sale": "total",
    "shop_rent": "/ month",
    "shop_sale": "total",
    "stand_sale": "total",
    "lodge": "/ night (from)",
}

def price_label(listing, short=False):
    if not listing: return ""
    cur = listing["currency"] or "USD"
    cat = listing["category"]
    try: amt = float(listing["price"])
    except Exception: amt = 0.0
    if short:
        prefix = "$" if cur == "USD" else f"{cur} "
        return f"{prefix}{amt:,.0f}"
    suffix = PERIOD_MAP.get(cat, "")
    if cat == "lodge" and listing["rate_per_night"]:
        try:
            return f"{cur} {float(listing['rate_per_night']):,.2f} / night (from)"
        except Exception: pass
    return f"{cur} {amt:,.2f} {suffix}".strip()

def wa_direct(listing):
    phone = wa_number(listing["contact_phone"] or "")
    title = listing["title"] or ""
    suburb = listing["suburb"] or ""
    city = listing["city"] or ""
    price = price_label(listing)
    where = f"{suburb}, {city}" if suburb else city
    msg = (f"Hi, I saw your listing '{title}' in {where} on Accommodation Link. "
           f"Price: {price}. Is it still available? Can I view?")
    return f"https://wa.me/{phone}?text={urllib.parse.quote(msg)}"

def wa_listing_link(listing):
    """Routes through /click so WhatsApp taps are counted (clicks used to stay 0 forever)."""
    if not listing: return "#"
    return f"/click/{listing['id']}/wa"

@app.route("/click/<int:lid>/wa")
def click_wa(lid):
    l = q("SELECT l.*, u.blacklisted FROM listings l JOIN users u ON u.id=l.user_id "
          "WHERE l.id=? AND l.status IN ('active','expired','closed')", (lid,), one=True)
    if not l or l["blacklisted"]: abort(404)
    u = current_user()
    mine = u and (u["id"] == l["user_id"] or u["role"] == "admin")
    if not mine and rate_limit(f"clk:{request.remote_addr}:{lid}", 3, 3600):
        ex("UPDATE listings SET clicks=clicks+1 WHERE id=?", (lid,))
    return redirect(wa_direct(l))

# ---------- KYC helpers ----------
def validate_zw_id(s):
    if not s: return False
    s = s.strip().upper().replace(" ", "")
    return bool(re.match(r"^\d{2}-?\d{6,7}-?[A-Z]-?\d{2}$", s))

def face_verify(selfie_path, id_doc_path):
    """Face DETECTION only: is there exactly one face in the selfie and at least one on the ID?
    The old code compared bounding-box aspect ratios and labelled it a 'match score', which
    passes almost any two frontal faces. Identity is NOT compared here - the admin must do that.
    Returns (None, status) with status in: faces_detected | check_manually | manual_only."""
    if not _CV_OK or get_setting("auto_face_match_enabled", "1") != "1":
        return (None, "manual_only")
    try:
        casc = cv2.CascadeClassifier(cv2.data.haarcascades + "haarcascade_frontalface_default.xml")
        if casc.empty(): return (None, "manual_only")
        def count_faces(path):
            img = cv2.imread(path)
            if img is None: return 0
            gray = cv2.cvtColor(img, cv2.COLOR_BGR2GRAY)
            return len(casc.detectMultiScale(gray, 1.1, 4))
        n_selfie, n_id = count_faces(selfie_path), count_faces(id_doc_path)
        return (None, "faces_detected" if (n_selfie == 1 and n_id >= 1) else "check_manually")
    except Exception as e:
        print("face_verify error:", e)
        return (None, "manual_only")


# =============================================================
# BASE TEMPLATE (with back button)
# =============================================================
BASE_HTML = """
{% macro map_picker(lat, lng) %}
<link rel="stylesheet" href="https://cdnjs.cloudflare.com/ajax/libs/leaflet/1.9.4/leaflet.css">
<label>📍 Property location on the map (recommended)</label>
<div id="pickmap" style="height:300px;border-radius:10px;border:1px solid var(--line);margin-bottom:8px"></div>
<div class="row" style="align-items:center">
  <button type="button" class="btn sec sm" id="locme">📍 Use my current location</button>
  <input id="mapq" placeholder="Search a place, e.g. Avondale Shops, Harare" style="flex:2">
  <button type="button" class="btn sec sm" id="mapgo">Search</button>
  <button type="button" class="btn sec sm" id="mapclear">Clear pin</button>
</div>
<input type="hidden" name="lat" id="latf" value="{{ lat if lat is not none else '' }}">
<input type="hidden" name="lng" id="lngf" value="{{ lng if lng is not none else '' }}">
<p class="muted" id="mapnote">Tap the map to drop the pin, or drag it. The pin is public — place it near the property if you prefer not to show the exact spot.</p>
<script src="https://cdnjs.cloudflare.com/ajax/libs/leaflet/1.9.4/leaflet.js"></script>
<script>
(function(){
  var latF=document.getElementById('latf'), lngF=document.getElementById('lngf'), note=document.getElementById('mapnote');
  if(!window.L){ note.textContent='The map could not load — check your connection and refresh.'; return; }
  var has = latF.value!=='' && lngF.value!=='';
  var map=L.map('pickmap').setView(has?[+latF.value,+lngF.value]:[-19.0154,29.1549], has?16:6);
  L.tileLayer('https://tile.openstreetmap.org/{z}/{x}/{y}.png',{maxZoom:19,attribution:'&copy; OpenStreetMap contributors'}).addTo(map);
  var marker=null;
  function setPin(la,ln,zoom){
    latF.value=la.toFixed(6); lngF.value=ln.toFixed(6);
    if(marker){ marker.setLatLng([la,ln]); }
    else { marker=L.marker([la,ln],{draggable:true}).addTo(map);
           marker.on('dragend',function(){ var p=marker.getLatLng(); setPin(p.lat,p.lng); }); }
    note.textContent='📍 Pin set ('+la.toFixed(5)+', '+ln.toFixed(5)+'). Drag it to adjust.';
    if(zoom) map.setView([la,ln],zoom);
  }
  if(has) setPin(+latF.value,+lngF.value);
  map.on('click',function(e){ setPin(e.latlng.lat,e.latlng.lng); });
  document.getElementById('locme').onclick=function(){
    if(!navigator.geolocation){ note.textContent='Your browser does not support location.'; return; }
    note.textContent='Finding your location…';
    navigator.geolocation.getCurrentPosition(
      function(p){ setPin(p.coords.latitude,p.coords.longitude,17); },
      function(){ note.textContent='Could not get your location. Allow location access for this site, or tap the map instead.'; },
      {enableHighAccuracy:true,timeout:15000});
  };
  async function go(){
    var q=document.getElementById('mapq').value.trim(); if(!q) return;
    note.textContent='Searching…';
    try{
      var r=await fetch('https://nominatim.openstreetmap.org/search?format=json&limit=1&countrycodes=zw&q='+encodeURIComponent(q));
      var j=await r.json();
      if(j.length){ setPin(parseFloat(j[0].lat),parseFloat(j[0].lon),16); }
      else { note.textContent='Place not found — try a nearby landmark, or tap the map.'; }
    }catch(e){ note.textContent='Search failed — tap the map instead.'; }
  }
  document.getElementById('mapgo').onclick=go;
  document.getElementById('mapq').addEventListener('keydown',function(e){ if(e.key==='Enter'){ e.preventDefault(); go(); } });
  document.getElementById('mapclear').onclick=function(){
    latF.value=''; lngF.value=''; if(marker){ map.removeLayer(marker); marker=null; } note.textContent='Pin cleared.';
  };
  setTimeout(function(){ map.invalidateSize(); },300);
})();
</script>
{% endmacro %}
{% macro map_view(lat, lng) %}
<link rel="stylesheet" href="https://cdnjs.cloudflare.com/ajax/libs/leaflet/1.9.4/leaflet.css">
<div style="margin-top:14px;border-top:1px solid var(--line);padding-top:14px">
  <h3>📍 Location</h3>
  <div id="viewmap" style="height:260px;border-radius:10px;border:1px solid var(--line)"></div>
  <div class="row" style="margin-top:8px">
    <a class="btn sec sm" target="_blank" rel="noopener" href="https://www.google.com/maps/dir/?api=1&destination={{ lat }},{{ lng }}">🧭 Get directions</a>
    <a class="btn sec sm" target="_blank" rel="noopener" href="https://www.google.com/maps/search/?api=1&query={{ lat }},{{ lng }}">Open in Google Maps</a>
  </div>
</div>
<script src="https://cdnjs.cloudflare.com/ajax/libs/leaflet/1.9.4/leaflet.js"></script>
<script>
(function(){
  if(!window.L) return;
  var la={{ lat|tojson }}, ln={{ lng|tojson }};
  var m=L.map('viewmap',{scrollWheelZoom:false}).setView([la,ln],15);
  L.tileLayer('https://tile.openstreetmap.org/{z}/{x}/{y}.png',{maxZoom:19,attribution:'&copy; OpenStreetMap contributors'}).addTo(m);
  L.marker([la,ln]).addTo(m);
})();
</script>
{% endmacro %}
<!doctype html><html><head><meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<title>{{ page_title or 'Accommodation Link — verified homes, shops, stands & lodges in Zimbabwe' }}</title>
<meta name="description" content="{{ page_desc or 'Find houses, shops, stands and lodges to rent or buy in Zimbabwe. Verified owners, direct WhatsApp contact, no rent collected by us.' }}">
<meta property="og:site_name" content="Accommodation Link">
<meta property="og:type" content="website">
<meta property="og:title" content="{{ page_title or 'Accommodation Link' }}">
<meta property="og:description" content="{{ page_desc or 'Find verified houses, shops, stands and lodges in Zimbabwe.' }}">
{% if og_image %}<meta property="og:image" content="{{ og_image }}">{% endif %}
{% if canonical %}<link rel="canonical" href="{{ canonical }}"><meta property="og:url" content="{{ canonical }}">{% endif %}
<meta name="twitter:card" content="{{ 'summary_large_image' if og_image else 'summary' }}">
<style>
:root{--navy:#0a1f44;--navy2:#122a5c;--gold:#d4af37;--gold2:#e8c860;--bg:#f7f6f2;--line:#e3dfd2;--muted:#6b7280;}
*{box-sizing:border-box}
body{margin:0;font-family:system-ui,Segoe UI,Roboto,sans-serif;background:var(--bg);color:#111;display:flex;flex-direction:column;min-height:100vh}
a{color:var(--navy);text-decoration:none}a:hover{color:var(--gold)}
header{background:linear-gradient(135deg,var(--navy) 0%,var(--navy2) 100%);color:#fff;padding:14px 22px;display:flex;align-items:center;gap:18px;flex-wrap:wrap;border-bottom:3px solid var(--gold)}
header .logo{font-family:Georgia,serif;font-weight:700;font-size:22px;color:var(--gold)}
header nav{margin-left:auto;display:flex;gap:10px;flex-wrap:wrap;align-items:center}
header nav a{color:#eae6da;padding:7px 12px;border-radius:6px;font-size:14px}
header nav a:hover{background:rgba(212,175,55,.18);color:var(--gold)}
main{max-width:1150px;margin:20px auto;padding:0 14px;flex:1;width:100%}
.card{background:#fff;border:1px solid var(--line);border-radius:10px;padding:16px;margin-bottom:16px}
.grid{display:grid;grid-template-columns:repeat(auto-fill,minmax(260px,1fr));gap:14px}
.listing{border:1px solid var(--line);border-radius:10px;overflow:hidden;background:#fff;transition:.15s}
.listing:hover{box-shadow:0 6px 20px rgba(10,31,68,.12);transform:translateY(-2px)}
.listing img{width:100%;height:170px;object-fit:cover;background:#ddd}
.listing .body{padding:10px}
.price{color:var(--navy);font-weight:800;font-size:17px}
.btn{display:inline-block;background:var(--gold);color:var(--navy);padding:9px 14px;border-radius:8px;border:0;cursor:pointer;font-weight:700}
.btn:hover{background:var(--gold2)}
.btn.sec{background:#eee7d3}.btn.danger{background:#c0392b;color:#fff}
.btn.wa{background:#25D366;color:#fff}.btn.call{background:var(--navy);color:#fff}
.btn.sm{padding:6px 10px;font-size:13px}
input,select,textarea{padding:9px;border:1px solid var(--line);border-radius:8px;width:100%;font:inherit}
label{display:block;margin:8px 0 4px;font-weight:600;font-size:13px;color:var(--navy)}
.row{display:flex;gap:10px;flex-wrap:wrap}.row>*{flex:1;min-width:160px}
.flash{background:#f4ecd0;border:1px solid var(--gold);color:var(--navy);padding:10px;border-radius:8px;margin-bottom:12px}
.flash.err{background:#fde8e8;border-color:#f5b5b5;color:#7a1f1f}
.badge{display:inline-block;background:var(--navy);color:var(--gold);font-size:11px;padding:3px 9px;border-radius:99px;font-weight:700}
.badge.pending{background:#fff4d6;color:#8a6200}.badge.rej{background:#fde8e8;color:#c0392b}
.badge.ok{background:#d1f0d9;color:#166534}
.badge.gray{background:#eceff3;color:#4b5563}
.pager{display:flex;gap:10px;align-items:center;justify-content:center;margin:18px 0}
.inline{display:inline}
table{width:100%;border-collapse:collapse;font-size:14px}
th,td{padding:8px;border-bottom:1px solid var(--line);text-align:left;vertical-align:top}
th{background:#faf7ee;color:var(--navy);font-weight:700}
.muted{color:var(--muted);font-size:13px}
h1,h2{margin:0 0 12px;color:var(--navy)}
.hero{background:linear-gradient(135deg,var(--navy) 0%,var(--navy2) 55%,#3a2a00 100%);color:#fff;padding:36px 22px;border-radius:12px;margin-bottom:16px;border-bottom:3px solid var(--gold)}
.hero h1{font-size:26px;margin-bottom:6px;color:#fff}
.hero h1 em{color:var(--gold);font-style:normal}
.searchbar{background:#fff;padding:14px;border-radius:10px;margin-top:14px;display:flex;gap:10px;flex-wrap:wrap}
.searchbar>*{flex:1;min-width:140px}
.chat-box{background:#fafbfc;border:1px solid var(--line);border-radius:10px;padding:14px;max-height:60vh;overflow:auto}
.msg{padding:8px 12px;border-radius:8px;margin-bottom:8px;max-width:80%}
.msg.tenant{background:#e7f0ff;margin-right:auto}.msg.agent{background:#f4ecd0;margin-left:auto}
.msg .t{font-size:11px;color:var(--muted);display:block;margin-top:4px}
.tabs{display:flex;gap:6px;border-bottom:2px solid var(--gold);margin-bottom:16px;flex-wrap:wrap}
.tabs a{padding:8px 14px;background:#eee7d3;color:var(--navy);border-radius:8px 8px 0 0;font-weight:700;font-size:13px}
.tabs a.active{background:var(--gold);color:var(--navy)}
footer{text-align:center;padding:20px 14px;margin-top:28px;background:var(--navy);color:#d6d1c2;font-size:12px;border-top:3px solid var(--gold)}
footer em{color:var(--gold)}
</style></head><body>
<header>
  <a href="/" class="logo">Accommodation&nbsp;Link</a>
  <nav>
    <a href="/">Browse</a>
    <a href="/transport">Transport</a>
    <a href="/saved">Saved</a>
    <a href="/alerts/new">🔔 Alerts</a>
    {% if current_user %}
      {% if current_user.role == 'admin' %}<a href="/admin">Admin</a>
      {% else %}<a href="/dashboard">Dashboard</a>{% endif %}
      {% if current_user.role != 'admin' %}<a href="/dashboard/messages">💬 Messages{% if unread_count %} <span class="badge rej">{{ unread_count }}</span>{% endif %}</a>{% endif %}
      <a href="/account">Account</a>
      <a href="/logout">Logout ({{ current_user.full_name }})</a>
    {% else %}
      <a href="/login">Login</a><a href="/register">Register</a>
    {% endif %}
    <a href="https://wa.me/{{ get_setting('whatsapp_support_number') }}" target="_blank" class="btn wa sm">💬 Support</a>
  </nav>
</header>
<main>
{% if back_url %}<div style="margin-bottom:10px">
  <button type="button" class="btn sec sm" onclick="goBack({{ back_url|tojson }})">← Back</button>
</div>{% endif %}
{% with msgs = get_flashed_messages(with_categories=true) %}
  {% for cat, m in msgs %}<div class="flash {{ 'err' if cat=='error' }}">{{ m }}</div>{% endfor %}
{% endwith %}
{% block content %}{% endblock %}
</main>
<footer><em>{{ get_setting('site_credit') }}</em> &nbsp;·&nbsp; <a href="/about-developer" style="color:#d6d1c2">About the developer</a><br>
<small><a href="/alerts/new" style="color:#d6d1c2">Get listing alerts</a> · DISCLAIMER: Advertising only. We do NOT collect rent. VIEW Before You Pay. · <a href="/terms" style="color:#d6d1c2">Terms</a> · <a href="/privacy" style="color:#d6d1c2">Privacy</a></small>
</footer>
<script>
/* Back = real browser history when it came from a normal page on this site; otherwise a sensible parent page.
   Form/result pages (login, register, checkout, new/edit) are skipped so Back never lands on a stale form. */
function goBack(fallback){
  try{
    var ref = document.referrer;
    if(ref && ref.indexOf(location.origin) === 0 && history.length > 1){
      var p = new URL(ref).pathname;
      var bad = ['/login','/register','/checkout','/listing/new'];
      var isForm = bad.some(function(b){ return p.indexOf(b) === 0; }) || p.endsWith('/edit') || p.endsWith('/renew');
      if(p !== location.pathname && !isForm){ history.back(); return; }
    }
  }catch(e){}
  location.href = fallback;
}
</script>
</body></html>
"""


_FORM_POST_RE = re.compile(r'(<form\b[^>]*\bmethod\s*=\s*["\']post["\'][^>]*>)', re.I)

def render_page(html, **kwargs):
    # auto-add the CSRF hidden field to every POST form
    html = _FORM_POST_RE.sub(r'\1<input type="hidden" name="csrf_token" value="{{ csrf_token() }}">', html)
    return render_template_string(BASE_HTML.replace("{% block content %}{% endblock %}", html), **kwargs)


def _back_fallback():
    """Parent page for the Back button's fallback; None hides the button (home page)."""
    p = request.path
    if p == "/": return None
    if p == "/admin": return "/"
    if p.startswith("/admin/"): return "/admin"
    if re.match(r"^/listing/\d+/(edit|renew)$", p): return "/dashboard/listings"
    if p.startswith("/dashboard/messages/"): return "/dashboard/messages"
    if p.startswith("/checkout/"): return "/payments"
    if p == "/transport": return "/"
    if p.startswith("/transport/"): return "/transport"
    if p.startswith("/chat/"): return "/saved"
    return "/"


@app.after_request
def _no_cache_html(resp):
    # pressing the browser Back button then re-loads pages (fresh CSRF token, fresh flash messages)
    if resp.mimetype == "text/html" and "Cache-Control" not in resp.headers:
        resp.headers["Cache-Control"] = "no-store"
    return resp


def slugify(s):
    return re.sub(r"[^a-z0-9]+", "-", (s or "").lower()).strip("-")


def unread_total(u):
    if not u or u["role"] == "admin": return 0
    if "_unread" not in g:
        g._unread = q("SELECT COUNT(*) c FROM messages m JOIN conversations c ON c.id=m.conversation_id "
                      "WHERE c.agent_id=? AND m.sender='tenant' AND m.read_at IS NULL", (u["id"],), one=True)["c"]
    return g._unread


@app.context_processor
def inject():
    u = current_user()
    uc = unread_total(u)
    return dict(current_user=u, get_setting=get_setting, unread_count=uc,
                wa_number=wa_number, tel_number=tel_number,
                price_label=price_label, wa_listing_link=wa_listing_link,
                PERIOD_MAP=PERIOD_MAP, csrf_token=csrf_token, back_url=_back_fallback(),
                slugify=slugify, smtp_ok=smtp_configured())


def tab_bar(role, active):
    tabs = {
        "admin": [("/admin","Dashboard"),("/admin/verifications","Verifications"),
                  ("/admin/payments","Payments"),("/admin/listings","Listings"),
                  ("/admin/users","Users"),("/admin/transport","Transport"),
                  ("/admin/durations","Durations"),("/admin/tiers","Plans"),("/admin/boosts","Boosts"),
                  ("/admin/alerts","Alerts"),("/admin/reviews","Reviews"),("/admin/insights","Insights"),
                  ("/admin/backup","Backups"),("/admin/audit","Audit log"),("/admin/settings","Settings")],
        "landlord": [("/dashboard/listings","My Listings"),
                     ("/listing/new","New Listing"),("/dashboard/messages","Messages"),
                     ("/subscription","Subscription"),("/payments","Payments"),
                     ("/verify","Verification"),("/account","Account")],
        "agent": [("/dashboard/listings","My Listings"),
                  ("/listing/new","New Listing"),("/dashboard/messages","Messages"),
                  ("/subscription","Subscription"),("/payments","Payments"),
                  ("/verify","Verification"),("/account","Account")],
        "lodge": [("/dashboard/listings","My Lodges"),
                  ("/listing/new","New Lodge"),("/dashboard/messages","Messages"),
                  ("/payments","Payments"),("/verify","Verification"),("/account","Account")],
        "transport": [("/transport/my","My Vehicle"),
                      ("/transport/requests","Requests"),("/dashboard/messages","Messages"),
                      ("/verify","Verification"),("/account","Account")],
    }.get(role, [])
    out = '<div class="tabs">'
    n = unread_total(current_user())
    for url, label in tabs:
        cls = "active" if url == active else ""
        if url == "/dashboard/messages" and n: label += f" ({n})"
        out += f'<a class="{cls}" href="{url}">{label}</a>'
    out += "</div>"
    return out


# ---------- friendly error pages ----------
def _error_page(code, title, msg):
    try:
        return render_page('<div class="card" style="max-width:560px;margin:30px auto;text-align:center">'
                           '<h1>{{ title }}</h1><p>{{ msg }}</p><p><a class="btn" href="/">Back to home</a></p></div>',
                           title=title, msg=msg), code
    except Exception:
        return f"{code} {title}", code

@app.errorhandler(400)
def _e400(e): return _error_page(400, "Request not accepted", getattr(e, "description", "") or "Bad request.")
@app.errorhandler(403)
def _e403(e): return _error_page(403, "Not allowed", "You don't have permission to view this page.")
@app.errorhandler(404)
def _e404(e): return _error_page(404, "Page not found", "That page doesn't exist or is no longer available.")
@app.errorhandler(405)
def _e405(e): return _error_page(405, "Method not allowed", "That action isn't supported here.")
@app.errorhandler(413)
def _e413(e): return _error_page(413, "Upload too large", "Total upload size is limited to 25 MB. Try fewer or smaller photos.")
@app.errorhandler(500)
def _e500(e): return _error_page(500, "Something went wrong", "Sorry — an unexpected error occurred. Please try again.")

@app.route("/healthz")
def healthz(): return "ok"


# =============================================================
# PUBLIC
# =============================================================
CATEGORIES = [("house_rent","House — Rent"),("house_sale","House — Sale"),("shop_rent","Shop — Rent"),
              ("shop_sale","Shop — Sale"),("stand_sale","Stand — Sale"),("lodge","Lodge")]
CAT_KEYS = {c for c, _ in CATEGORIES}
PUBLIC_STATUSES = ("active", "expired", "closed")


CAT_PHRASE = {"house_rent": "Houses to rent", "house_sale": "Houses for sale", "shop_rent": "Shops to rent",
              "shop_sale": "Shops for sale", "stand_sale": "Stands for sale", "lodge": "Lodges & guesthouses"}


def browse(a, heading=None, seo_title=None, seo_desc=None, canonical=None):
    """Search/browse page used by the home page and the /in/<city> landing pages. `a` is a dict of filters."""
    where, args = ["l.status='active'", "u.blacklisted=0"], []
    city = (a.get("city") or "").strip()
    if city: where.append("lower(l.city)=?"); args.append(city.lower())
    suburb = (a.get("suburb") or "").strip()
    if suburb: where.append("lower(l.suburb) LIKE ?"); args.append(f"%{suburb.lower()}%")
    if a.get("category") in CAT_KEYS: where.append("l.category=?"); args.append(a["category"])
    if a.get("currency") in ("USD", "ZWG"): where.append("l.currency=?"); args.append(a["currency"])
    mn, mx, rooms = pfloat(a.get("min_price")), pfloat(a.get("max_price")), pint(a.get("rooms"))
    if mn is not None: where.append("l.price>=?"); args.append(mn)
    if mx is not None: where.append("l.price<=?"); args.append(mx)
    if rooms is not None: where.append("l.rooms>=?"); args.append(rooms)
    sort = a.get("sort", "")
    order = {"new": "l.created_at DESC, l.id DESC", "price_asc": "l.price ASC", "price_desc": "l.price DESC"}.get(
        sort, "l.is_featured DESC, u.verified_badge DESC, (l.views + l.clicks*2) DESC, l.created_at DESC")
    per_page = 24
    page = max(1, pint(a.get("page"), 1, 100000) or 1)
    base = "FROM listings l JOIN users u ON u.id=l.user_id WHERE " + " AND ".join(where)
    total = q("SELECT COUNT(*) c " + base, args, one=True)["c"]
    listings = q("SELECT l.*, u.verified_badge, "
                 "(SELECT ROUND(AVG(rating),1) FROM reviews WHERE listing_id=l.id) rating, "
                 "(SELECT COUNT(*) FROM reviews WHERE listing_id=l.id) n_reviews " + base +
                 f" ORDER BY {order} LIMIT ? OFFSET ?", args + [per_page, (page - 1) * per_page])
    pages = max(1, -(-total // per_page))
    filtered = any(a.get(k) for k in ("city", "suburb", "category", "min_price", "max_price", "rooms", "currency"))
    # demand log for the admin "Insights" page (page 1 of real searches only, rate limited per visitor)
    if filtered and page == 1 and rate_limit(f"slog:{request.remote_addr}", 40, 3600):
        ex("INSERT INTO search_log(city,category,max_price,results) VALUES(?,?,?,?)",
           (city.lower() or None, a.get("category") if a.get("category") in CAT_KEYS else None, mx, total))
        if rate_limit("slprune", 1, 3600): ex("DELETE FROM search_log WHERE created_at < datetime('now','-90 days')")
    cities = [r["city"] for r in q("SELECT DISTINCT city FROM listings WHERE status='active' ORDER BY city")]
    top_cities, areas = [], []
    if not filtered:
        top_cities = q("SELECT l.city, COUNT(*) n FROM listings l JOIN users u ON u.id=l.user_id "
                       "WHERE l.status='active' AND u.blacklisted=0 GROUP BY l.city ORDER BY n DESC LIMIT 12")
    elif city and not suburb:
        areas = q("SELECT l.suburb, COUNT(*) n FROM listings l JOIN users u ON u.id=l.user_id WHERE l.status='active' "
                  "AND u.blacklisted=0 AND lower(l.city)=? AND l.suburb IS NOT NULL AND l.suburb!='' "
                  "GROUP BY l.suburb ORDER BY n DESC LIMIT 12", (city.lower(),))
    pager_path = urllib.parse.urlparse(canonical).path if canonical else "/"
    landing = pager_path != "/"        # /in/<city>: the city/suburb live in the path, not the query string
    pager_qs = urllib.parse.urlencode({k: v for k, v in a.items()
                                       if v and k != "page" and not (landing and k in ("city", "suburb"))})
    alert_qs = urllib.parse.urlencode({k: a.get(k) for k in ("city", "category", "max_price", "rooms") if a.get(k)})
    return render_page("""
    <div class="hero">
      <h1>{{ h1 or 'Accommodation Link — Find your next home in Zimbabwe' }}</h1>
      <form class="searchbar" method="get" action="/">
        <input name="city" placeholder="City" value="{{ f.city or '' }}" list="cl">
        <datalist id="cl">{% for c in cities %}<option value="{{ c }}">{% endfor %}</datalist>
        <input name="suburb" placeholder="Suburb" value="{{ f.suburb or '' }}">
        <select name="category">
          <option value="">Any category</option>
          {% for k, label in categories %}<option value="{{ k }}" {{ 'selected' if f.category==k }}>{{ label }}</option>{% endfor %}
        </select>
        <select name="currency">
          <option value="">Any currency</option>
          <option value="USD" {{ 'selected' if f.currency=='USD' }}>USD</option>
          <option value="ZWG" {{ 'selected' if f.currency=='ZWG' }}>ZWG</option>
        </select>
        <input name="min_price" type="number" min="0" placeholder="Min price" value="{{ f.min_price or '' }}">
        <input name="max_price" type="number" min="0" placeholder="Max price" value="{{ f.max_price or '' }}">
        <input name="rooms" type="number" min="0" placeholder="Min rooms" value="{{ f.rooms or '' }}">
        <select name="sort">
          <option value="">Trending</option>
          <option value="new" {{ 'selected' if f.sort=='new' }}>Newest</option>
          <option value="price_asc" {{ 'selected' if f.sort=='price_asc' }}>Price: low to high</option>
          <option value="price_desc" {{ 'selected' if f.sort=='price_desc' }}>Price: high to low</option>
        </select>
        <button class="btn">Search</button>
      </form>
    </div>
    {% if top_cities %}<p style="margin-top:12px"><span class="muted">Browse by city:</span>
      {% for c in top_cities %}<a class="badge" style="margin-right:4px" href="/in/{{ slugify(c.city) }}">{{ c.city }} ({{ c.n }})</a>{% endfor %}</p>{% endif %}
    {% if areas %}<p style="margin-top:12px"><span class="muted">Popular areas:</span>
      {% for s in areas %}<a class="badge" style="margin-right:4px" href="/in/{{ slugify(f.city) }}/{{ slugify(s.suburb) }}">{{ s.suburb }} ({{ s.n }})</a>{% endfor %}</p>{% endif %}
    <h2>{{ heading }} <span class="muted">({{ total }})</span></h2>
    <div class="grid">
      {% for l in listings %}
      <div class="listing">
        <a href="/listing/{{ l.id }}"><img loading="lazy" alt="{{ l.title }}" src="/photo_of/{{ l.id }}"></a>
        <div class="body">
          <div class="price">{{ price_label(l) }}</div>
          <div style="font-weight:700;margin:4px 0">{{ l.title }}</div>
          <div class="muted">📍 {{ l.suburb }}{% if l.suburb %}, {% endif %}{{ l.city }}</div>
          {% if l.verified_badge %}<span class="badge">✅ Verified</span>{% endif %}
          {% if l.is_featured %}<span class="badge ok">★ Featured</span>{% endif %}
          {% if l.n_reviews %}<span class="muted">★ {{ l.rating }} ({{ l.n_reviews }})</span>{% endif %}
          <div style="margin-top:8px">
            <a class="btn wa sm" target="_blank" rel="noopener" href="{{ wa_listing_link(l) }}">💬 WhatsApp</a>
          </div>
        </div>
      </div>
      {% else %}
        <div class="card"><p>No listings match your search yet.</p>
        <p><a class="btn" href="/alerts/new?{{ alert_qs }}">🔔 Alert me when one is posted</a></p></div>
      {% endfor %}
    </div>
    {% if listings and filtered %}<p><a class="btn sec sm" href="/alerts/new?{{ alert_qs }}">🔔 Alert me about new listings like these</a></p>{% endif %}
    {% if pages > 1 %}
    <div class="pager">
      {% if page > 1 %}<a class="btn sec sm" href="{{ pager_path }}?{{ pager_qs }}{{ '&' if pager_qs }}page={{ page-1 }}">← Prev</a>{% endif %}
      <span class="muted">Page {{ page }} of {{ pages }}</span>
      {% if page < pages %}<a class="btn sec sm" href="{{ pager_path }}?{{ pager_qs }}{{ '&' if pager_qs }}page={{ page+1 }}">Next →</a>{% endif %}
    </div>
    {% endif %}
    """, listings=listings, cities=cities, categories=CATEGORIES, total=total, page=page, pages=pages,
        pager_qs=pager_qs, pager_path=pager_path, f=a, filtered=filtered, top_cities=top_cities, areas=areas,
        heading=heading or ("Results" if filtered else "Trending / Latest"), h1=None if not seo_title else seo_title.split(" — ")[0],
        page_title=seo_title, page_desc=seo_desc, canonical=canonical, alert_qs=alert_qs)


@app.route("/")
def home():
    return browse(dict(request.args.items()), canonical=request.url_root.rstrip("/") + "/" if not request.args else None)


def _city_from_slug(slug):
    for r in q("SELECT DISTINCT city FROM listings WHERE status='active'"):
        if slugify(r["city"]) == slug: return r["city"]

def _suburb_from_slug(city, slug):
    for r in q("SELECT DISTINCT suburb FROM listings WHERE status='active' AND lower(city)=lower(?) "
               "AND suburb IS NOT NULL AND suburb!=''", (city,)):
        if slugify(r["suburb"]) == slug: return r["suburb"]


@app.route("/in/<city_slug>")
@app.route("/in/<city_slug>/<suburb_slug>")
def browse_city(city_slug, suburb_slug=None):
    """SEO landing pages, e.g. /in/harare and /in/harare/avondale?category=house_rent"""
    city = _city_from_slug(city_slug)
    if not city: abort(404)
    a = dict(request.args.items()); a["city"] = city; a.pop("suburb", None)
    place = city
    if suburb_slug:
        sub = _suburb_from_slug(city, suburb_slug)
        if not sub: abort(404)
        a["suburb"] = sub; place = f"{sub}, {city}"
    phrase = CAT_PHRASE.get(a.get("category"), "Property to rent & buy")
    canonical = request.url_root.rstrip("/") + request.path + (f"?category={a['category']}" if a.get("category") in CAT_KEYS else "")
    return browse(a, heading=f"{phrase} in {place}",
                  seo_title=f"{phrase} in {place} — Accommodation Link",
                  seo_desc=f"Browse {phrase.lower()} in {place}, Zimbabwe. Photos, prices and direct WhatsApp contact with owners and agents.",
                  canonical=canonical)


@app.route("/sitemap.xml")
def sitemap():
    base = request.url_root.rstrip("/")
    urls = [base + "/", base + "/transport"]
    for r in q("SELECT DISTINCT city, suburb FROM listings WHERE status='active'"):
        urls.append(f"{base}/in/{slugify(r['city'])}")
        if r["suburb"]: urls.append(f"{base}/in/{slugify(r['city'])}/{slugify(r['suburb'])}")
    urls += [f"{base}/listing/{r['id']}" for r in q("SELECT id FROM listings WHERE status='active' ORDER BY id DESC LIMIT 5000")]
    urls = list(dict.fromkeys(urls))
    xml = '<?xml version="1.0" encoding="UTF-8"?><urlset xmlns="http://www.sitemaps.org/schemas/sitemap/0.9">' + \
          "".join(f"<url><loc>{u.replace('&', '&amp;')}</loc></url>" for u in urls) + "</urlset>"
    return Response(xml, mimetype="application/xml")


@app.route("/robots.txt")
def robots():
    base = request.url_root.rstrip("/")
    return Response("User-agent: *\nDisallow: /admin\nDisallow: /dashboard\nDisallow: /chat/\nDisallow: /checkout\n"
                    "Disallow: /account\nDisallow: /click/\nDisallow: /alerts/off/\n"
                    f"Sitemap: {base}/sitemap.xml\n", mimetype="text/plain")


PLACEHOLDER_SVG = ('<svg xmlns="http://www.w3.org/2000/svg" width="400" height="300" viewBox="0 0 400 300">'
                   '<rect width="400" height="300" fill="#e9e5d6"/><text x="200" y="160" font-family="sans-serif" '
                   'font-size="22" fill="#8a8470" text-anchor="middle">No photo</text></svg>')

@app.route("/photo_of/<int:lid>")
def photo_of(lid):
    r = q("SELECT p.url, l.status, l.user_id FROM listing_photos p JOIN listings l ON l.id=p.listing_id "
          "WHERE p.listing_id=? ORDER BY p.sort_order, p.id LIMIT 1", (lid,), one=True)
    if r:
        u = current_user()
        if r["status"] in PUBLIC_STATUSES or (u and (u["id"] == r["user_id"] or u["role"] == "admin")):
            resp = redirect(f"/uploads/{best_photo(r['url'])}")
            resp.headers["Cache-Control"] = "public, max-age=300"
            return resp
    return Response(PLACEHOLDER_SVG, mimetype="image/svg+xml", headers={"Cache-Control": "public, max-age=300"})


REPORT_REASONS = ["Scam / fake listing", "Already rented or sold", "Wrong price",
                  "Wrong details or photos", "Inappropriate content", "Other"]


@app.route("/listing/<int:lid>")
def listing_detail(lid):
    l = q("SELECT l.*, u.verified_badge, u.blacklisted AS owner_blocked, u.full_name AS agent_name, "
          "u.role AS agent_role, u.id AS aid, "
          "CAST(julianday('now')-julianday(l.last_confirmed) AS INTEGER) AS confirmed_ago "
          "FROM listings l JOIN users u ON u.id=l.user_id WHERE l.id=?", (lid,), one=True)
    u = current_user()
    if not l or l["status"] == "deleted": 
        if not (l and u and u["role"] == "admin"): abort(404)
    is_admin = bool(u and u["role"] == "admin")
    is_owner = bool(u and u["id"] == l["user_id"])
    if not (is_admin or is_owner):
        if l["status"] not in PUBLIC_STATUSES or l["owner_blocked"]: abort(404)
    photos = q("SELECT * FROM listing_photos WHERE listing_id=? ORDER BY sort_order, id", (lid,))
    if l["status"] == "active" and not (is_admin or is_owner):
        seen = session.get("viewed", [])          # count one view per visitor per listing
        if lid not in seen:
            ex("UPDATE listings SET views=views+1 WHERE id=?", (lid,))
            session["viewed"] = (seen + [lid])[-200:]
    reviews = q("SELECT * FROM reviews WHERE listing_id=? ORDER BY id DESC LIMIT 10", (lid,))
    rstats = q("SELECT ROUND(AVG(rating),1) a, COUNT(*) n FROM reviews WHERE listing_id=?", (lid,), one=True)
    og_image = None
    if photos:
        og_image = request.url_root.rstrip("/") + "/uploads/" + best_photo(photos[0]["url"])
    transports = []
    if l["category"] in ("house_rent","house_sale","shop_rent","shop_sale","stand_sale"):
        transports = q("SELECT * FROM transport_providers WHERE lower(city)=lower(?) AND blacklisted=0 "
                       "AND provider_type IN ('truck','mover','taxi','mixed') LIMIT 4", (l["city"],))
    return render_page("""
    {% if l.status == 'expired' %}<div class="flash err">⏳ This listing has expired and may no longer be available.</div>
    {% elif l.status == 'closed' %}<div class="flash err">This property is no longer available (rented / sold).</div>
    {% elif l.status != 'active' %}<div class="flash">👁 Preview — status: <b>{{ l.status }}</b>. Only you and admins can see this page.</div>{% endif %}
    <div class="card">
      <h1>{{ l.title }}</h1>
      <div class="muted">📍 {{ l.suburb }}{% if l.suburb %}, {% endif %}{{ l.city }} · {{ l.category|replace('_',' ')|title }} · {{ l.rooms or '-' }} rooms · by <a href="/agent/{{ l.aid }}">{{ l.agent_name }}</a></div>
      <div class="price" style="font-size:24px;margin:8px 0">{{ price_label(l) }}</div>
      {% if l.status == 'active' and l.confirmed_ago is not none %}<div class="muted">✅ Owner confirmed this is available {{ 'today' if l.confirmed_ago < 1 else (l.confirmed_ago|string ~ ' day(s) ago') }}</div>{% endif %}
      {% if l.category=='stand_sale' %}
        <p class="muted">Area: {{ l.area_sqm or '—' }} m² · Zoning: {{ l.zoning or '—' }} · Title: {{ l.title_deed_status or '—' }} · Access: {{ l.road_access or '—' }}</p>
        {% if l.services_available %}<p class="muted">Services: {{ l.services_available }}</p>{% endif %}
        {% if l.price_per_sqm %}<p class="muted">≈ {{ l.currency }} {{ '%.2f'|format(l.price_per_sqm) }} / m²</p>{% endif %}
      {% endif %}
      {% if l.category=='lodge' %}
        <p class="muted">Type: {{ l.lodging_kind or '—' }} · ★ {{ l.star_rating or '—' }} · Guests: {{ l.max_guests or '—' }} · Beds: {{ l.beds or '—' }} · Bedrooms: {{ l.bedrooms or '—' }} · Bathrooms: {{ l.bathrooms or '—' }}</p>
        <p class="muted">Check-in {{ l.checkin_time or '—' }} · Check-out {{ l.checkout_time or '—' }}</p>
        {% if l.rate_per_week or l.rate_per_month %}<p class="muted">Rates: {% if l.rate_per_night %}{{ l.currency }} {{ l.rate_per_night }}/night · {% endif %}{% if l.rate_per_week %}{{ l.currency }} {{ l.rate_per_week }}/week · {% endif %}{% if l.rate_per_month %}{{ l.currency }} {{ l.rate_per_month }}/month{% endif %}</p>{% endif %}
        <p class="muted">Amenities:
          {% for k in ['wifi','pool','restaurant','parking','ac','dstv','breakfast','gym','laundry'] %}
            {% if l['has_' + k] %}✅ {{ k }} {% endif %}
          {% endfor %}
        </p>
        {% if l.policies %}<p><b>Policies:</b> {{ l.policies }}</p>{% endif %}
        {% if l.nearby_attractions %}<p><b>Nearby:</b> {{ l.nearby_attractions }}</p>{% endif %}
      {% endif %}
      {% if l.verified_badge %}<span class="badge">✅ Verified</span>{% else %}<span class="badge gray">Owner not ID-verified yet</span>{% endif %}
      {% if rstats.n %}<span class="badge ok">★ {{ rstats.a }} ({{ rstats.n }})</span>{% endif %}
      <div class="grid" style="margin-top:14px">{% for p in photos %}<img alt="" src="/uploads/{{ p.url }}" style="width:100%;border-radius:8px;max-height:340px;object-fit:cover">{% endfor %}</div>
      <p style="margin-top:14px;white-space:pre-wrap">{{ l.description or '' }}</p>
      {% if l.lat is not none and l.lng is not none %}{{ map_view(l.lat, l.lng) }}{% endif %}
      {% if l.amenities %}<p><b>Amenities:</b> {{ l.amenities }}</p>{% endif %}
      <p class="muted" style="color:#7a1f1f"><b>Stay safe:</b> {% if not l.verified_badge %}this owner has not completed ID verification yet. {% endif %}view the property in person before paying anyone. Accommodation Link never collects rent.</p>
      <div class="row" style="margin-top:14px">
        <a class="btn wa" target="_blank" rel="noopener" href="{{ wa_listing_link(l) }}">💬 WhatsApp</a>
        <a class="btn call" href="tel:{{ tel_number(l.contact_phone) }}">📞 Call</a>
        <button class="btn sec" type="button" onclick="saveFav({{ l.id }})">❤ Save</button>
        <a class="btn sec" target="_blank" rel="noopener" href="https://wa.me/?text={{ ('🏠 ' ~ l.title ~ ' — ' ~ price_label(l) ~ ' in ' ~ l.city ~ ' ' ~ request.url_root ~ 'listing/' ~ l.id)|urlencode }}">↗ Share on WhatsApp</a>
        {% if l.category in ['house_rent','house_sale','shop_rent','shop_sale','stand_sale'] %}
          <a class="btn sec" href="/transport/request?city={{ l.city|urlencode }}&linked={{ l.id }}">🚚 Need a truck?</a>
        {% endif %}
      </div>
      {% if l.status == 'active' %}
        <div style="margin-top:14px;border-top:1px solid var(--line);padding-top:14px">
          <h3>{{ 'Booking enquiry' if l.category == 'lodge' else 'Message the owner / agent' }}</h3>
          <form method="post" action="/listing/{{ l.id }}/enquiry">
            {% if l.category == 'lodge' %}
            <div class="row">
              <div><label>Check-in date</label><input type="date" name="check_in"></div>
              <div><label>Check-out date</label><input type="date" name="check_out"></div>
              <div><label>Guests</label><input type="number" name="guests" min="1" max="100"></div>
            </div>
            {% endif %}
            <div class="row">
              <div><label>Your name</label><input name="name" required maxlength="80" value="{{ current_user.full_name if current_user else '' }}"></div>
              <div><label>Your phone (WhatsApp)</label><input name="phone" required maxlength="25" value="{{ current_user.phone if current_user else '' }}"></div>
            </div>
            <label>Message</label><textarea name="body" rows="3" required maxlength="2000"></textarea>
            <div style="margin-top:8px"><button class="btn">Send enquiry</button></div>
          </form>
        </div>
      {% endif %}
      {% if transports %}
        <div style="margin-top:14px;border-top:1px solid var(--line);padding-top:14px">
          <h3>🚚 Transport near {{ l.city }}</h3>
          {% for t in transports %}
            <div class="card" style="padding:10px;margin-bottom:8px">
              <b>{{ t.business_name }}</b> <span class="muted">· {{ t.provider_type }}</span>
              {% if t.vehicle_summary %}<div class="muted">{{ t.vehicle_summary }}</div>{% endif %}
              <a class="btn wa sm" target="_blank" rel="noopener" href="https://wa.me/{{ wa_number(t.whatsapp or t.phone) }}">💬 WhatsApp</a>
            </div>
          {% endfor %}
          <a href="/transport?city={{ l.city|urlencode }}" class="muted">See all transport providers →</a>
        </div>
      {% endif %}
      {% if rstats.n %}
      <div style="margin-top:14px;border-top:1px solid var(--line);padding-top:14px">
        <h3>★ {{ rstats.a }} <span class="muted">({{ rstats.n }} review{{ 's' if rstats.n != 1 }} from people who enquired)</span></h3>
        {% for r in reviews %}<div class="card" style="padding:10px;margin-bottom:8px">
          <b>{{ '★' * r.rating }}{{ '☆' * (5 - r.rating) }}</b>
          {% if r.viewed %}<span class="badge ok">Viewed in person</span>{% endif %}
          {% if r.comment %}<div>{{ r.comment }}</div>{% endif %}
          <div class="muted">{{ r.reviewer_name }} · {{ r.created_at[:10] }}</div></div>{% endfor %}
      </div>
      {% endif %}
      {% if l.status in ['active','expired','closed'] %}
      <details style="margin-top:14px;border-top:1px solid var(--line);padding-top:10px">
        <summary class="muted" style="cursor:pointer">🚩 Report this listing</summary>
        <form method="post" action="/report/{{ l.id }}" style="margin-top:8px">
          <label>Reason</label>
          <select name="reason">{% for r in reasons %}<option>{{ r }}</option>{% endfor %}</select>
          <label>Details (optional)</label><textarea name="note" rows="2" maxlength="500"></textarea>
          <div style="margin-top:8px"><button class="btn sm danger">Send report</button></div>
        </form>
      </details>
      {% endif %}
    </div>
    <script>
      function saveFav(id){ try{ let s = JSON.parse(localStorage.getItem('al_saved')||'[]'); if(!s.includes(id)) s.push(id); localStorage.setItem('al_saved', JSON.stringify(s)); alert('Saved!'); }catch(e){ alert('Could not save on this browser.'); } }
    </script>
    """, l=l, photos=photos, transports=transports, reasons=REPORT_REASONS, reviews=reviews, rstats=rstats,
        og_image=og_image, page_title=f"{l['title']} — {price_label(l)}",
        page_desc=((l["description"] or "")[:155] or f"{l['title']} in {l['city']}"),
        canonical=request.url_root.rstrip("/") + f"/listing/{lid}")


@app.route("/listing/<int:lid>/enquiry", methods=["POST"])
def listing_enquiry(lid):
    l = q("SELECT l.* FROM listings l JOIN users u ON u.id=l.user_id WHERE l.id=? AND l.status='active' AND u.blacklisted=0", (lid,), one=True)
    if not l: abort(404)
    f = request.form
    body = sanitize_text(f.get("body", ""))
    name = sanitize_text(f.get("name", ""), 80)
    phone = normalize_phone(f.get("phone", ""))
    if not body or not name or not phone:
        flash("Please enter your name, a valid phone number and a message.", "error"); return redirect(f"/listing/{lid}")
    if not rate_limit(f"enq:{request.remote_addr}", 5, 3600):
        flash("Too many enquiries — try later.", "error"); return redirect(f"/listing/{lid}")
    extras = []
    ci, co = f.get("check_in", ""), f.get("check_out", "")
    if re.fullmatch(r"\d{4}-\d{2}-\d{2}", ci): extras.append(f"Check-in: {ci}")
    if re.fullmatch(r"\d{4}-\d{2}-\d{2}", co): extras.append(f"Check-out: {co}")
    guests = pint(f.get("guests"), 1, 100)
    if guests: extras.append(f"Guests: {guests}")
    if extras: body = " | ".join(extras) + "\n\n" + body
    token = gen_token()
    cid = ex("INSERT INTO conversations(token,listing_id,agent_id,tenant_name,tenant_phone,tenant_email) VALUES(?,?,?,?,?,?)",
             (token, lid, l["user_id"], name, phone, ""))
    ex("INSERT INTO messages(conversation_id,sender,body) VALUES(?,?,?)", (cid, "tenant", body))
    flash("Enquiry sent! Keep this page (it is also saved on the Saved page) — the owner's reply will appear here.")
    return redirect(f"/chat/{token}")


@app.route("/chat/<token>", methods=["GET","POST"])
def chat_guest(token):
    c = q("SELECT * FROM conversations WHERE token=?", (token,), one=True)
    if not c: abort(404)
    l = q("SELECT * FROM listings WHERE id=?", (c["listing_id"],), one=True)
    if not l: abort(404)
    agent = q("SELECT * FROM users WHERE id=?", (c["agent_id"],), one=True)
    if not agent: abort(404)
    if request.method == "POST":
        if not rate_limit(f"chat:{request.remote_addr}", 30, 3600): flash("Slow down.", "error"); return redirect(f"/chat/{token}")
        body = sanitize_text(request.form.get("body",""))
        if body:
            ex("INSERT INTO messages(conversation_id,sender,body) VALUES(?,?,?)", (c["id"], "tenant", body))
            ex("UPDATE conversations SET last_activity=datetime('now') WHERE id=?", (c["id"],))
        return redirect(f"/chat/{token}")
    msgs = q("SELECT * FROM messages WHERE conversation_id=? ORDER BY id", (c["id"],))
    ex("UPDATE messages SET read_at=datetime('now') WHERE conversation_id=? AND sender='agent' AND read_at IS NULL", (c["id"],))
    review = q("SELECT * FROM reviews WHERE conversation_id=?", (c["id"],), one=True)
    has_reply = any(m["sender"] == "agent" for m in msgs)
    return render_page("""
    <div class="card">
      <h1>Conversation with {{ agent.full_name }}</h1>
      <div class="muted">About: <a href="/listing/{{ l.id }}">{{ l.title }}</a></div>
      <div class="chat-box" style="margin-top:10px">
        {% for m in msgs %}<div class="msg {{ m.sender }}">{{ m.body }}<span class="t">{{ m.sender|capitalize }} · {{ m.created_at }}</span></div>{% endfor %}
      </div>
      <form method="post" style="margin-top:10px"><textarea name="body" rows="3" required maxlength="2000"></textarea><div style="margin-top:8px"><button class="btn">Reply</button></div></form>
    </div>
    {% if review %}
      <div class="card"><b>Your review:</b> {{ '★' * review.rating }}{{ '☆' * (5 - review.rating) }} <span class="muted">{{ review.comment or '' }}</span></div>
    {% elif has_reply %}
      <div class="card"><h3>How was this listing?</h3>
        <p class="muted">Your honest rating helps other tenants spot scams and out-of-date adverts.</p>
        <form method="post" action="/chat/{{ c.token }}/review">
          <label>Rating</label>
          <select name="rating"><option value="5">★★★★★ Excellent</option><option value="4">★★★★ Good</option><option value="3">★★★ OK</option><option value="2">★★ Poor</option><option value="1">★ Bad / misleading</option></select>
          <label style="display:flex;gap:8px;align-items:center"><input type="checkbox" name="viewed" value="1" style="width:auto"> I viewed the property in person</label>
          <label>Comment (optional)</label><textarea name="comment" rows="2" maxlength="500"></textarea>
          <div style="margin-top:8px"><button class="btn sm">Submit review</button></div>
        </form></div>
    {% endif %}
    <script>
      try{ const k='al_chats'; let s=JSON.parse(localStorage.getItem(k)||'[]'); const t={{ c.token|tojson }};
           if(!s.find(x=>x.token===t)){ s.push({token:t,title:{{ l.title|tojson }}}); localStorage.setItem(k,JSON.stringify(s.slice(-30))); } }catch(e){}
      const cb=document.querySelector('.chat-box'); if(cb) cb.scrollTop=cb.scrollHeight;
    </script>
    <script>
      (function(){
        var box=document.querySelector('.chat-box'); if(!box) return;
        setInterval(async function(){
          if(document.hidden) return;
          try{
            var r=await fetch(location.href,{credentials:'same-origin',headers:{'X-Requested-With':'fetch'}}); if(!r.ok) return;
            var doc=new DOMParser().parseFromString(await r.text(),'text/html');
            var nb=doc.querySelector('.chat-box'); if(!nb||nb.innerHTML===box.innerHTML) return;
            var atEnd=box.scrollTop+box.clientHeight>=box.scrollHeight-40;
            box.innerHTML=nb.innerHTML; if(atEnd) box.scrollTop=box.scrollHeight;
          }catch(e){}
        },15000);
      })();
    </script>
    """, c=c, l=l, agent=agent, msgs=msgs, review=review, has_reply=has_reply)


@app.route("/chat/<token>/review", methods=["POST"])
def chat_review(token):
    c = q("SELECT * FROM conversations WHERE token=?", (token,), one=True)
    if not c: abort(404)
    back = f"/chat/{token}"
    if not q("SELECT 1 FROM messages WHERE conversation_id=? AND sender='agent'", (c["id"],), one=True):
        flash("You can leave a review after the owner has replied.", "error"); return redirect(back)
    if q("SELECT 1 FROM reviews WHERE conversation_id=?", (c["id"],), one=True):
        flash("You have already reviewed this listing.", "error"); return redirect(back)
    rating = pint(request.form.get("rating"), 1, 5)
    if rating is None:
        flash("Choose a rating.", "error"); return redirect(back)
    if not rate_limit(f"rev:{request.remote_addr}", 10, 3600):
        flash("Too many reviews — try later.", "error"); return redirect(back)
    name = ((c["tenant_name"] or "Tenant").split() or ["Tenant"])[0][:20]
    ex("INSERT INTO reviews(conversation_id,listing_id,owner_id,reviewer_name,rating,viewed,comment) VALUES(?,?,?,?,?,?,?)",
       (c["id"], c["listing_id"], c["agent_id"], name, rating, 1 if request.form.get("viewed") else 0,
        sanitize_text(request.form.get("comment", ""), 500)))
    flash("Thanks for your review!"); return redirect(back)


@app.route("/agent/<int:aid>")
def agent_profile(aid):
    u = q("SELECT * FROM users WHERE id=? AND role!='admin' AND blacklisted=0", (aid,), one=True)
    if not u: abort(404)
    listings = q("SELECT * FROM listings WHERE user_id=? AND status='active' ORDER BY id DESC", (aid,))
    rating = q("SELECT ROUND(AVG(rating),1) a, COUNT(*) n FROM reviews WHERE owner_id=?", (aid,), one=True)
    return render_page("""
    <div class="card">
      <h1>{{ u.full_name }} {% if u.verified_badge %}<span class="badge">✅ Verified</span>{% endif %}</h1>
      <div class="muted">{{ u.role|capitalize }}{% if u.bio %} · {{ u.bio }}{% endif %}</div>
      {% if rating.n %}<div style="margin-top:6px"><b>★ {{ rating.a }}</b> <span class="muted">from {{ rating.n }} review{{ 's' if rating.n != 1 }} by people who enquired</span></div>{% endif %}
      <div class="row" style="margin-top:10px">
        <a class="btn wa" target="_blank" href="https://wa.me/{{ wa_number(u.phone) }}">💬 WhatsApp</a>
        <a class="btn call" href="tel:{{ tel_number(u.phone) }}">📞 Call</a>
      </div>
    </div>
    <h2>Active listings ({{ listings|length }})</h2>
    <div class="grid">
      {% for l in listings %}
        <div class="listing"><a href="/listing/{{ l.id }}"><img src="/photo_of/{{ l.id }}"></a>
          <div class="body"><div class="price">{{ price_label(l) }}</div>
            <div style="font-weight:700">{{ l.title }}</div>
            <div class="muted">📍 {{ l.suburb }}, {{ l.city }}</div>
            <a class="btn wa sm" target="_blank" href="{{ wa_listing_link(l) }}">💬 WhatsApp</a>
          </div></div>
      {% else %}<p class="muted">No listings.</p>{% endfor %}
    </div>
    """, u=u, listings=listings, rating=rating)


@app.route("/about-developer")
def about_developer():
    return render_page("""
    <div class="card">
      <h1>About the developer</h1>
      <p><b>{{ get_setting('developer_name') }}</b></p>
      <div class="row" style="margin-top:10px">
        <a class="btn wa" target="_blank" href="https://wa.me/{{ get_setting('developer_whatsapp') }}">💬 WhatsApp</a>
        <a class="btn call" href="tel:{{ tel_number(get_setting('developer_whatsapp')) }}">📞 Call</a>
        <a class="btn sec" href="mailto:{{ get_setting('developer_email') }}">✉️ Email</a>
      </div>
    </div>
    """)


@app.route("/terms")
def terms():
    content = """
    <h2>Terms & Conditions</h2>
    <p><b>Advertising only.</b> Accommodation Link does not own properties, does not collect rent, and is not a party to any rental agreement.</p>
    <p style="color:red;font-weight:bold">VIEW BEFORE YOU PAY. Never send money before viewing.</p>
    <h3>Verification & selfie</h3>
    <p>Landlords, agents, lodges and transport providers upload a National ID and a selfie so we can confirm that the account matches the ID document. Facial images are used <b>only</b> for this verification. They are never shown to other users, never sold, and can be deleted on request within 7 days.</p>
    <p>Admin may also manually review every submission. Auto-match is advisory only — it never overrides human review.</p>
    <h3>Documents</h3>
    <p>Title deeds, agent licences, lodge registrations and vehicle papers are private — visible only to Admin/Verification Team.</p>
    <p><a href="/">Back to Home</a></p>
    """
    return render_page(content)

@app.route("/privacy")
def privacy():
    return terms()


@app.route("/saved")
def saved():
    return render_page("""
    <h1>Saved listings</h1><p class="muted">Saved on this device.</p>
    <div id="out" class="grid"></div>
    <h2 style="margin-top:24px">My enquiries</h2>
    <div id="chats" class="card"></div>
    <script>
    const esc = s => String(s==null?'':s).replace(/[&<>"']/g, c => ({'&':'&amp;','<':'&lt;','>':'&gt;','"':'&quot;',"'":'&#39;'}[c]));
    const getSaved = () => { try{ return JSON.parse(localStorage.getItem('al_saved')||'[]'); }catch(e){ return []; } };
    function removeSaved(id){ localStorage.setItem('al_saved', JSON.stringify(getSaved().filter(x => x !== id))); render(); }
    async function render(){
      const ids = getSaved(), out = document.getElementById('out');
      if(!ids.length){ out.innerHTML = '<p class="muted">Nothing saved.</p>'; return; }
      let html = '';
      for(const id of ids){
        try{
          const r = await fetch('/api/listing/'+encodeURIComponent(id));
          if(!r.ok){ html += '<div class="card muted">Listing #'+esc(id)+' is no longer available. <button class="btn sm sec" onclick="removeSaved('+Number(id)+')">Remove</button></div>'; continue; }
          const l = await r.json();
          html += '<div class="listing"><a href="/listing/'+Number(l.id)+'"><img alt="" src="/photo_of/'+Number(l.id)+'"></a><div class="body">'
               + '<div class="price">'+esc(l.price_label)+'</div><div style="font-weight:700">'+esc(l.title)+'</div>'
               + '<div class="muted">📍 '+esc(l.suburb ? l.suburb+', ' : '')+esc(l.city)+'</div>'
               + '<a class="btn wa sm" target="_blank" rel="noopener" href="'+esc(l.wa_link)+'">💬 WhatsApp</a> '
               + '<button class="btn sm sec" onclick="removeSaved('+Number(l.id)+')">Remove</button></div></div>';
        }catch(e){}
      }
      out.innerHTML = html;
    }
    render();
    (function(){
      let chats = []; try{ chats = JSON.parse(localStorage.getItem('al_chats')||'[]'); }catch(e){}
      const el = document.getElementById('chats');
      if(!chats.length){ el.innerHTML = '<span class="muted">No enquiries sent from this device yet.</span>'; return; }
      el.innerHTML = chats.slice().reverse().map(c => '<div><a href="/chat/'+encodeURIComponent(c.token)+'">'+esc(c.title)+'</a></div>').join('');
    })();
    </script>
    """)


@app.route("/api/listing/<int:lid>")
def api_listing(lid):
    l = q("SELECT l.* FROM listings l JOIN users u ON u.id=l.user_id "
          "WHERE l.id=? AND l.status IN ('active','expired','closed') AND u.blacklisted=0", (lid,), one=True)
    if not l: abort(404)
    return jsonify(id=l["id"], title=l["title"], city=l["city"], suburb=l["suburb"] or "",
                   category=l["category"], currency=l["currency"],
                   price_label=price_label(l), wa_link=wa_listing_link(l))


@app.route("/report/<int:lid>", methods=["POST"])
def report_listing(lid):
    if not q("SELECT 1 FROM listings WHERE id=? AND status IN ('active','expired','closed')", (lid,), one=True): abort(404)
    ip = request.remote_addr or ""
    if not rate_limit(f"rep:{ip}", 10, 3600):
        flash("Too many reports — try later.", "error"); return redirect(f"/listing/{lid}")
    if q("SELECT 1 FROM reports WHERE listing_id=? AND reporter_ip=? AND status='open'", (lid, ip), one=True):
        flash("You have already reported this listing.", "error"); return redirect(f"/listing/{lid}")
    reason = request.form.get("reason", "Other")
    if reason not in REPORT_REASONS: reason = "Other"
    ex("INSERT INTO reports(listing_id,reason,note,reporter_ip) VALUES(?,?,?,?)",
       (lid, reason, sanitize_text(request.form.get("note", ""), 500), ip))
    flash("Thanks — our team will review."); return redirect(f"/listing/{lid}")


# =============================================================
# AUTH + KYC
# =============================================================
@app.route("/register", methods=["GET","POST"])
def register():
    if request.method == "POST":
        if not rate_limit(f"reg:{request.remote_addr}", 8, 3600):
            flash("Too many attempts. Please try again later.", "error"); return redirect("/register")
        f = request.form
        role = f.get("role")
        if role not in ("landlord","agent","lodge","transport"):
            flash("Choose a role.", "error"); return redirect("/register")
        name = sanitize_text(f.get("full_name",""), 80)
        email = f.get("email","").strip().lower()
        raw_phone = f.get("phone","").strip()
        phone = normalize_phone(raw_phone)
        nid = f.get("national_id_number","").strip().upper()
        pw = f.get("password","")
        if not (name and email and raw_phone and pw):
            flash("All fields required.", "error"); return redirect("/register")
        if not valid_email(email):
            flash("Enter a valid email address.", "error"); return redirect("/register")
        if not phone:
            flash("Enter a valid phone number (e.g. 0771234567).", "error"); return redirect("/register")
        if len(pw) < 8:
            flash("Password must be at least 8 characters.", "error"); return redirect("/register")
        if not validate_zw_id(nid):
            flash("National ID must be in ZW format (e.g. 63-1234567-A-00).", "error"); return redirect("/register")
        if q("SELECT 1 FROM users WHERE email=? OR phone IN (?,?)", (email, phone, raw_phone), one=True):
            flash("Email or phone already registered.", "error"); return redirect("/register")
        try:
            uid = ex("INSERT INTO users(role,full_name,email,phone,national_id_number,password_hash,verification_status) "
                     "VALUES(?,?,?,?,?,?,'pending')",
                     (role, name, email, phone, nid, generate_password_hash(pw)))
        except sqlite3.IntegrityError:
            flash("Email or phone already registered.", "error"); return redirect("/register")
        session.clear(); session["uid"] = uid; session.permanent = True
        flash("Welcome! You can post your first listing right away. Complete ID verification any time to earn the ✅ Verified badge and rank higher.")
        return redirect("/dashboard")
    return render_page("""
    <div class="card" style="max-width:560px;margin:0 auto">
      <h1>Create account</h1>
      <form method="post">
        <label>I am a</label>
        <select name="role" required>
          <option value="landlord">Landlord</option>
          <option value="agent">Agent</option>
          <option value="lodge">Lodge / Guesthouse</option>
          <option value="transport">Transport provider</option>
        </select>
        <label>Full name</label><input name="full_name" required maxlength="80">
        <label>Email</label><input name="email" type="email" required>
        <label>Phone</label><input name="phone" required placeholder="0771234567">
        <label>National ID number (ZW)</label>
        <input name="national_id_number" placeholder="63-1234567-A-00" required>
        <label>Password (min 8 characters)</label><input name="password" type="password" required minlength="8">
        <div style="margin-top:12px"><button class="btn">Register</button></div>
      </form>
      <p class="muted" style="margin-top:10px">Have an account? <a href="/login">Login</a></p>
    </div>
    """)


@app.route("/login", methods=["GET","POST"])
def login():
    nxt = safe_next(request.values.get("next", ""))
    if request.method == "POST":
        email = request.form.get("email","").strip().lower()
        pw = request.form.get("password","")
        if not (rate_limit(f"login:{request.remote_addr}", 20, 900) and rate_limit(f"loginE:{email}", 8, 900)):
            flash("Too many login attempts. Please wait 15 minutes and try again.", "error")
            return redirect(url_for("login", next=nxt) if nxt else "/login")
        u = q("SELECT * FROM users WHERE email=?", (email,), one=True)
        if u and check_password_hash(u["password_hash"], pw):
            if u["blacklisted"]: flash("Account suspended.", "error"); return redirect("/login")
            session.clear()                       # new session id/CSRF token on login (no fixation)
            session["uid"] = u["id"]; session.permanent = True
            return redirect(nxt or ("/admin" if u["role"] == "admin" else "/dashboard"))
        flash("Invalid credentials.", "error")
    return render_page("""
    <div class="card" style="max-width:420px;margin:0 auto">
      <h1>Login</h1>
      <form method="post">
        <input type="hidden" name="next" value="{{ nxt }}">
        <label>Email</label><input name="email" type="email" required>
        <label>Password</label><input name="password" type="password" required>
        <div style="margin-top:12px"><button class="btn">Login</button></div>
      </form>
      <p class="muted" style="margin-top:10px">New here? <a href="/register">Create an account</a> ·
        {% if smtp_ok %}<a href="/forgot">Forgot your password?</a>{% else %}Forgot your password? <a href="https://wa.me/{{ get_setting('whatsapp_support_number') }}" target="_blank" rel="noopener">Contact support</a>{% endif %}</p>
    </div>
    """, nxt=nxt)


@app.route("/logout")
def logout(): session.clear(); return redirect("/")


@app.route("/account", methods=["GET","POST"])
@login_required()
def account():
    u = current_user()
    if request.method == "POST":
        act = request.form.get("act")
        if act == "password":
            old, new, new2 = request.form.get("old",""), request.form.get("new",""), request.form.get("new2","")
            if not check_password_hash(u["password_hash"], old):
                flash("Current password is incorrect.", "error")
            elif len(new) < 8:
                flash("New password must be at least 8 characters.", "error")
            elif new != new2:
                flash("New passwords don't match.", "error")
            else:
                ex("UPDATE users SET password_hash=? WHERE id=?", (generate_password_hash(new), u["id"]))
                keep = session.get("uid"); session.clear(); session["uid"] = keep; session.permanent = True
                flash("Password changed.")
        elif act == "profile":
            name = sanitize_text(request.form.get("full_name",""), 80)
            bio = sanitize_text(request.form.get("bio",""), 500)
            if not name:
                flash("Name is required.", "error")
            else:
                ex("UPDATE users SET full_name=?, bio=? WHERE id=?", (name, bio, u["id"]))
                flash("Profile updated.")
        return redirect("/account")
    return render_page(tab_bar(u["role"], "/account") + """
    <div class="card" style="max-width:560px">
      <h1>My profile</h1>
      <p class="muted">{{ u.email }} · {{ u.phone }} · {{ u.role|capitalize }}</p>
      <form method="post"><input type="hidden" name="act" value="profile">
        <label>Full name</label><input name="full_name" value="{{ u.full_name }}" required maxlength="80">
        <label>Bio (shown on your public profile)</label><textarea name="bio" rows="3" maxlength="500">{{ u.bio or '' }}</textarea>
        <div style="margin-top:10px"><button class="btn">Save profile</button></div>
      </form>
    </div>
    <div class="card" style="max-width:560px">
      <h2>Change password</h2>
      <form method="post"><input type="hidden" name="act" value="password">
        <label>Current password</label><input type="password" name="old" required>
        <label>New password (min 8 characters)</label><input type="password" name="new" required minlength="8">
        <label>Repeat new password</label><input type="password" name="new2" required minlength="8">
        <div style="margin-top:10px"><button class="btn">Change password</button></div>
      </form>
    </div>
    """, u=u)


@app.route("/verify", methods=["GET","POST"])
@login_required()
def verify():
    u = current_user()
    if u["role"] == "admin": return redirect("/admin")
    if u["verification_status"] == "verified":
        flash("Your account is already verified."); return redirect("/dashboard")
    if request.method == "POST":
        saved = []
        def sv(field, prefix, images_only=False):
            n = save_upload(request.files.get(field), prefix, images_only=images_only)
            if n: saved.append(n)
            return n
        def fail(msg):
            discard_files(saved); flash(msg, "error"); return redirect("/verify")
        role = u["role"]
        id_doc = sv("id_doc", "id")
        selfie = sv("selfie", "selfie", images_only=True)
        if not id_doc or not selfie:
            return fail("A valid National ID (photo/PDF) and a selfie photo are required.")
        td = lic = lodge_lic = vreg = vlic = None
        vmake = vmodel = vplate = vcap = None
        if role == "landlord":
            td = sv("title_deed", "td")
            if not td: return fail("Title deed required for landlords.")
        elif role == "agent":
            lic = sv("license", "lic")
            if not lic: return fail("Agent license required.")
        elif role == "lodge":
            lodge_lic = sv("lodge_license", "lodge")
            if not lodge_lic: return fail("Lodge / business registration required.")
        elif role == "transport":
            vreg = sv("vehicle_reg", "vreg"); vlic = sv("vehicle_licence", "vlic")
            if not vreg or not vlic: return fail("Vehicle registration & licence required.")
            vmake = clip(request.form.get("vehicle_make"), 40); vmodel = clip(request.form.get("vehicle_model"), 40)
            vplate = clip(request.form.get("vehicle_plate"), 20).upper(); vcap = clip(request.form.get("vehicle_capacity"), 40)
        score, status = face_verify(os.path.join(UPLOAD_DIR, selfie), os.path.join(UPLOAD_DIR, id_doc))
        ex("UPDATE verifications SET status='superseded' WHERE user_id=? AND status='pending'", (u["id"],))
        ex("""INSERT INTO verifications(
              user_id, role_snapshot, id_doc_url, selfie_url,
              face_match_score, face_match_status,
              title_deed_url, agent_license_url, lodge_license_url,
              vehicle_reg_url, vehicle_licence_url,
              vehicle_make, vehicle_model, vehicle_plate, vehicle_capacity,
              status)
            VALUES(?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,'pending')""",
           (u["id"], role, id_doc, selfie, score, status, td, lic, lodge_lic, vreg, vlic,
            vmake, vmodel, vplate, vcap))
        ex("UPDATE users SET verification_status='pending' WHERE id=?", (u["id"],))
        flash("Submitted for review. Check back here — your status will change to 'verified' once approved.")
        return redirect("/dashboard")
    last = q("SELECT status, admin_note, created_at FROM verifications WHERE user_id=? ORDER BY id DESC LIMIT 1", (u["id"],), one=True)
    return render_page(tab_bar(u["role"], "/verify") + """
    <div class="card">
      <h1>Get your ✅ Verified badge</h1>
      <p class="muted">Verification is optional for posting, but verified owners get a badge, rank higher in search and win more enquiries.</p>
      <p class="muted">Status: <b>{{ u.verification_status }}</b></p>
      {% if last and last.status == 'rejected' %}<div class="flash err"><b>Your last submission was rejected.</b> {% if last.admin_note %}Reason: {{ last.admin_note }}{% endif %} Please fix this and upload again.</div>{% endif %}
      {% if last and last.status == 'pending' %}<div class="flash">Your documents (submitted {{ last.created_at }}) are awaiting review. Uploading again replaces them.</div>{% endif %}
      <p class="muted">Your ID, selfie and documents are <b>private</b> — only Admin reviews them.</p>
      <form method="post" enctype="multipart/form-data">
        <label>National ID document (photo/PDF)</label><input type="file" name="id_doc" required accept="image/*,application/pdf">
        <label>Selfie (clear face photo)</label><input type="file" name="selfie" required accept="image/*" capture="user">
        {% if u.role == 'landlord' %}
          <label>Title deed</label><input type="file" name="title_deed" required accept="image/*,application/pdf">
        {% elif u.role == 'agent' %}
          <label>Agent license</label><input type="file" name="license" required accept="image/*,application/pdf">
        {% elif u.role == 'lodge' %}
          <label>Lodge / business registration</label><input type="file" name="lodge_license" required accept="image/*,application/pdf">
        {% elif u.role == 'transport' %}
          <label>Vehicle registration</label><input type="file" name="vehicle_reg" required accept="image/*,application/pdf">
          <label>Vehicle licence</label><input type="file" name="vehicle_licence" required accept="image/*,application/pdf">
          <div class="row">
            <div><label>Make</label><input name="vehicle_make"></div>
            <div><label>Model</label><input name="vehicle_model"></div>
            <div><label>Plate</label><input name="vehicle_plate"></div>
            <div><label>Capacity</label><input name="vehicle_capacity" placeholder="e.g. 1.5t / 14 seats"></div>
          </div>
        {% endif %}
        <div style="margin-top:12px"><button class="btn">Submit</button></div>
      </form>
    </div>
    """, u=u, last=last)


# =============================================================
# DASHBOARD
# =============================================================
@app.route("/dashboard")
@login_required()
def dashboard():
    u = current_user()
    if u["role"] == "admin": return redirect("/admin")
    if u["role"] == "transport": return redirect("/transport/my")
    return redirect("/dashboard/listings")


def free_trial_days_for(u, sub=None):
    """Days of free listing the user is entitled to (first listing only; once per person)."""
    if sub: return 0
    days = pint(get_setting("free_trial_days", "14"), 0, 365) or 0
    if not days: return 0
    if q("SELECT 1 FROM listings WHERE user_id=? AND free_days IS NOT NULL", (u["id"],), one=True): return 0
    if u["national_id_number"] and q("SELECT 1 FROM listings l JOIN users x ON x.id=l.user_id "
                                     "WHERE x.national_id_number=? AND l.free_days IS NOT NULL", (u["national_id_number"],), one=True):
        return 0
    return days


def subscription_slot(u):
    """Active subscription that still has free listing slots, else None."""
    sub = active_subscription(u["id"])
    if not sub: return None
    tier = q("SELECT * FROM pricing_tiers WHERE id=?", (sub["tier_id"],), one=True)
    limit = tier["listing_limit"] if tier else None
    if limit:
        used = q("SELECT COUNT(*) c FROM listings WHERE subscription_id=? AND status NOT IN ('deleted','rejected')",
                 (sub["id"],), one=True)["c"]
        if used >= limit: return None
    return sub


@app.route("/dashboard/listings")
@login_required()
def dashboard_listings():
    u = current_user()
    if u["role"] not in ("landlord","agent","lodge"): abort(403)
    listings = q("""SELECT l.*,
        (SELECT id FROM payments WHERE listing_id=l.id AND status IN ('pending_proof','awaiting_verification','rejected') ORDER BY id DESC LIMIT 1) pay_id,
        (SELECT status FROM payments WHERE listing_id=l.id ORDER BY id DESC LIMIT 1) pay_status
        FROM listings l WHERE l.user_id=? AND l.status!='deleted' ORDER BY l.id DESC""", (u["id"],))
    cd = pint(get_setting("confirm_days", "14"), 1, 365) or 14
    soon = f"-{max(1, cd - 5)} days"
    listings = [dict(r, needs_confirm=bool(r["status"] == "active" and r["last_confirmed"] and
                                           db().execute("SELECT ? < datetime('now', ?)", (r["last_confirmed"], soon)).fetchone()[0]))
                for r in listings]
    sub = active_subscription(u["id"])
    return render_page(tab_bar(u["role"], "/dashboard/listings") + """
    {% set nc = listings|selectattr('needs_confirm')|list|length + listings|selectattr('status','equalto','stale')|list|length %}
    {% if nc %}<div class="flash err">⏰ {{ nc }} listing(s) need you to confirm they are still available — otherwise they are hidden from search. Press <b>✅ Still available</b>.</div>{% endif %}
    <div class="card">
      <h1>My listings ({{ listings|length }})</h1>
      <p class="muted">Verification: <b>{{ u.verification_status }}</b>
        {% if sub %} · Subscription active until <b>{{ sub.ends_at }}</b> (UTC){% endif %}</p>
      {% if u.verification_status != 'verified' %}<p class="flash">🛡️ Get the <b>✅ Verified</b> badge — tenants trust verified owners and verified listings rank higher. <a href="/verify"><b>Verify now</b></a></p>{% endif %}
      <p><a class="btn" href="/listing/new">+ New listing</a></p>
    </div>
    <div class="card" style="overflow-x:auto">
      <table>
        <tr><th>Title</th><th>Category</th><th>Price</th><th>Status</th><th>Views / WhatsApp taps</th><th>Expires</th><th></th></tr>
        {% for l in listings %}
        <tr>
          <td><a href="/listing/{{ l.id }}">{{ l.title }}</a></td>
          <td>{{ l.category|replace('_',' ')|title }}</td>
          <td>{{ price_label(l) }}</td>
          <td>
            {% if l.status == 'active' %}<span class="badge ok">live</span>
            {% elif l.status == 'pending_review' %}<span class="badge pending">awaiting admin approval</span>
            {% elif l.status == 'pending_payment' %}<span class="badge pending">awaiting payment</span>
            {% elif l.status == 'rejected' %}<span class="badge rej">rejected</span>
            {% elif l.status == 'expired' %}<span class="badge gray">expired</span>
            {% elif l.status == 'stale' %}<span class="badge pending">hidden — confirm it's still available</span>
            {% elif l.status == 'closed' %}<span class="badge gray">rented / sold</span>
            {% else %}<span class="badge gray">{{ l.status }}</span>{% endif %}
            {% if l.status == 'rejected' and l.admin_note %}<div class="muted">Reason: {{ l.admin_note }}<br>Edit the listing to resubmit.</div>{% endif %}
          </td>
          <td>{{ l.views }} / {{ l.clicks }}</td>
          <td>{{ l.expires_at or '-' }}{% if l.is_featured and l.featured_until %}<div class="muted">★ boosted until {{ l.featured_until }}</div>{% endif %}</td>
          <td style="white-space:nowrap">
            <a class="btn sm sec" href="/listing/{{ l.id }}/edit">Edit</a>
            {% if l.status == 'pending_payment' and l.pay_id %}<a class="btn sm" href="/checkout/{{ l.pay_id }}">Pay now</a>{% endif %}
            {% if l.status == 'expired' %}<a class="btn sm" href="/listing/{{ l.id }}/renew">Renew</a>{% endif %}
            {% if l.status == 'stale' or l.needs_confirm %}<form method="post" action="/listing/{{ l.id }}/confirm" class="inline"><button class="btn sm">✅ Still available</button></form>{% endif %}
            {% if l.status == 'active' %}<a class="btn sm sec" href="/listing/{{ l.id }}/boost">🚀 Boost{% if l.is_featured %} (on){% endif %}</a>{% endif %}
            {% if l.status == 'active' %}
              <form method="post" action="/listing/{{ l.id }}/status" class="inline"><button class="btn sm sec" name="act" value="close" title="Hide it from search once rented or sold">Mark rented/sold</button></form>
            {% elif l.status == 'closed' %}
              <form method="post" action="/listing/{{ l.id }}/status" class="inline"><button class="btn sm sec" name="act" value="reopen">Reopen</button></form>
            {% endif %}
            <form method="post" action="/listing/{{ l.id }}/delete" class="inline" onsubmit="return confirm('Delete this listing?')"><button class="btn sm danger">Delete</button></form>
          </td>
        </tr>
        {% else %}<tr><td colspan="7" class="muted">No listings yet.</td></tr>{% endfor %}
      </table>
    </div>
    """, u=u, listings=listings, sub=sub)


@app.route("/dashboard/messages")
@login_required()
def dashboard_messages():
    u = current_user()
    if u["role"] == "admin": return redirect("/admin")
    convs = q("""SELECT c.*, l.title,
      (SELECT COUNT(*) FROM messages WHERE conversation_id=c.id AND sender='tenant' AND read_at IS NULL) unread,
      (SELECT body FROM messages WHERE conversation_id=c.id ORDER BY id DESC LIMIT 1) last_msg
      FROM conversations c JOIN listings l ON l.id=c.listing_id
      WHERE c.agent_id=? ORDER BY c.last_activity DESC""", (u["id"],))
    return render_page(tab_bar(u["role"], "/dashboard/messages") + """
    <div class="card"><h1>Messages</h1>
      <table>
        <tr><th>Listing</th><th>Tenant</th><th>Last message</th><th>Unread</th><th></th></tr>
        {% for c in convs %}
        <tr><td>{{ c.title }}</td><td>{{ c.tenant_name or 'Anonymous' }}</td>
        <td class="muted">{{ c.last_msg or '' }}</td>
        <td>{% if c.unread %}<span class="badge rej">{{ c.unread }}</span>{% endif %}</td>
        <td><a href="/dashboard/messages/{{ c.id }}">Open</a></td></tr>
        {% else %}<tr><td colspan="5" class="muted">No conversations yet.</td></tr>{% endfor %}
      </table>
    </div>
    """, u=u, convs=convs)


@app.route("/dashboard/messages/<int:cid>", methods=["GET","POST"])
@login_required()
def dashboard_thread(cid):
    u = current_user()
    c = q("SELECT * FROM conversations WHERE id=? AND agent_id=?", (cid, u["id"]), one=True)
    if not c: abort(404)
    l = q("SELECT * FROM listings WHERE id=?", (c["listing_id"],), one=True)
    if not l: abort(404)
    if request.method == "POST":
        body = sanitize_text(request.form.get("body",""), 2000)
        if body and not rate_limit(f"agentmsg:{u['id']}", 60, 3600):
            flash("Slow down — too many messages this hour.", "error"); return redirect(f"/dashboard/messages/{cid}")
        if body:
            ex("INSERT INTO messages(conversation_id,sender,body) VALUES(?,?,?)", (cid, "agent", body))
            ex("UPDATE conversations SET last_activity=datetime('now') WHERE id=?", (cid,))
        return redirect(f"/dashboard/messages/{cid}")
    msgs = q("SELECT * FROM messages WHERE conversation_id=? ORDER BY id", (cid,))
    ex("UPDATE messages SET read_at=datetime('now') WHERE conversation_id=? AND sender='tenant' AND read_at IS NULL", (cid,))
    return render_page(tab_bar(u["role"], "/dashboard/messages") + """
    <div class="card">
      <h1>Conversation · {{ l.title }}</h1>
      <div class="muted">Tenant: {{ c.tenant_name or 'Anonymous' }}{% if c.tenant_phone %} · {{ c.tenant_phone }}{% endif %}</div>
      <div class="chat-box" style="margin-top:10px">
        {% for m in msgs %}<div class="msg {{ m.sender }}">{{ m.body }}<span class="t">{{ m.sender|capitalize }} · {{ m.created_at }}</span></div>{% endfor %}
      </div>
      <form method="post" style="margin-top:10px">
        <textarea name="body" rows="3" required></textarea>
        <div style="margin-top:8px">
          <button class="btn">Send</button>
          {% if c.tenant_phone %}<a class="btn wa" target="_blank" rel="noopener" href="https://wa.me/{{ wa_number(c.tenant_phone) }}?text={{ ('Hi ' ~ (c.tenant_name or '') ~ ', I replied to your enquiry about ' ~ l.title ~ ' on Accommodation Link. Read it here: ' ~ request.url_root ~ 'chat/' ~ c.token)|urlencode }}">💬 Tell tenant on WhatsApp</a>{% endif %}
        </div>
      </form>
    </div>
    <script>
      (function(){
        var box=document.querySelector('.chat-box'); if(!box) return;
        setInterval(async function(){
          if(document.hidden) return;
          try{
            var r=await fetch(location.href,{credentials:'same-origin',headers:{'X-Requested-With':'fetch'}}); if(!r.ok) return;
            var doc=new DOMParser().parseFromString(await r.text(),'text/html');
            var nb=doc.querySelector('.chat-box'); if(!nb||nb.innerHTML===box.innerHTML) return;
            var atEnd=box.scrollTop+box.clientHeight>=box.scrollHeight-40;
            box.innerHTML=nb.innerHTML; if(atEnd) box.scrollTop=box.scrollHeight;
          }catch(e){}
        },15000);
      })();
    </script>
    """, c=c, l=l, msgs=msgs, u=u)


# =============================================================
# LISTING CREATE / EDIT / DELETE
# =============================================================
@app.route("/listing/new", methods=["GET","POST"])
@login_required()
def listing_new():
    u = current_user()
    if u["role"] == "admin": abort(403)
    allowed_cats = {
        "landlord": ["house_rent","house_sale","shop_rent","shop_sale","stand_sale"],
        "agent": ["house_rent","house_sale","shop_rent","shop_sale","stand_sale"],
        "lodge": ["lodge"],
        "transport": [],
    }.get(u["role"], [])
    if not allowed_cats:
        flash("Your role cannot create listings.", "error"); return redirect("/dashboard")
    durations = q("SELECT * FROM listing_durations WHERE active=1 ORDER BY days")
    sub = subscription_slot(u)
    free_days = free_trial_days_for(u, sub)
    if request.method == "POST":
        f = request.form
        cat = f.get("category")
        if cat not in allowed_cats: flash("Invalid category.", "error"); return redirect("/listing/new")
        if not rate_limit(f"newl:{u['id']}", 15, 86400):
            flash("Daily listing limit reached. Try again tomorrow.", "error"); return redirect("/dashboard/listings")
        d = None
        if not sub and not free_days:
            d = q("SELECT * FROM listing_durations WHERE id=? AND active=1", (f.get("duration_id", type=int),), one=True)
            if not d: flash("Choose a duration.", "error"); return redirect("/listing/new")
        try:
            title = clip(f.get("title"), 150)
            city = string.capwords(clip(f.get("city"), 60))
            if not title: raise FormError("Title is required.")
            if not city: raise FormError("City is required.")
            price = ffloat(f, "price", "Price", 0.01, 1e9, required=True)
            cur = f.get("currency", "USD"); cur = cur if cur in ("USD", "ZWG") else "USD"
            fields = {
                "user_id": u["id"], "category": cat, "title": title,
                "description": clip(f.get("description"), 5000),
                "price": price, "currency": cur,
                "rooms": fint(f, "rooms", "Rooms", 0, 100),
                "amenities": clip(f.get("amenities"), 500),
                "city": city, "suburb": clip(f.get("suburb"), 60),
                "lat": ffloat(f, "lat", "Latitude", -90, 90), "lng": ffloat(f, "lng", "Longitude", -180, 180),
                "contact_name": clip(f.get("contact_name"), 80) or u["full_name"],
                "contact_phone": normalize_phone(f.get("contact_phone", "")) or u["phone"],
            }
            if (fields["lat"] is None) != (fields["lng"] is None):
                raise FormError("Please drop the pin on the map (or clear it) — the location was incomplete.")
            if cat == "lodge":
                fields.update({
                    "lodging_kind": clip(f.get("lodging_kind"), 30),
                    "star_rating": fint(f, "star_rating", "Star rating", 1, 5),
                    "checkin_time": clip(f.get("checkin_time"), 10), "checkout_time": clip(f.get("checkout_time"), 10),
                    "rate_per_night": ffloat(f, "rate_per_night", "Rate per night", 0, 1e8),
                    "rate_per_week": ffloat(f, "rate_per_week", "Rate per week", 0, 1e8),
                    "rate_per_month": ffloat(f, "rate_per_month", "Rate per month", 0, 1e8),
                    "max_guests": fint(f, "max_guests", "Max guests", 1, 1000),
                    "bedrooms": fint(f, "bedrooms", "Bedrooms", 0, 100),
                    "bathrooms": fint(f, "bathrooms", "Bathrooms", 0, 100),
                    "beds": fint(f, "beds", "Beds", 0, 200),
                    "policies": clip(f.get("policies"), 1000),
                    "nearby_attractions": clip(f.get("nearby_attractions"), 1000),
                })
                for k in ("wifi","pool","restaurant","parking","ac","dstv","breakfast","gym","laundry"):
                    fields["has_" + k] = 1 if f.get("has_" + k) else 0
            if cat == "stand_sale":
                area = ffloat(f, "area_sqm", "Area", 0.01, 1e9)
                fields.update({
                    "area_sqm": area,
                    "title_deed_status": clip(f.get("title_deed_status"), 30),
                    "zoning": clip(f.get("zoning"), 30),
                    "road_access": clip(f.get("road_access"), 30),
                    "services_available": clip(f.get("services_available"), 200),
                    "price_per_sqm": (price / area) if area else None,
                })
        except FormError as e:
            flash(str(e), "error"); return redirect("/listing/new")
        # photos first, so a listing is never created with broken/missing images
        files = [p for p in request.files.getlist("photos") if p and p.filename][:10]
        saved = []
        for i, fph in enumerate(files):
            n = save_upload(fph, f"l{secrets.token_hex(3)}_{i}", images_only=True, watermark=True)
            if n: saved.append(n)
        if not saved:
            flash("Add at least one valid photo (JPG, PNG or WebP).", "error"); return redirect("/listing/new")
        fields["status"] = "pending_review" if (sub or free_days) else "pending_payment"
        fields["last_confirmed"] = utcnow_str()
        if sub:
            fields["expires_at"] = sub["ends_at"]; fields["subscription_id"] = sub["id"]
        elif free_days:
            fields["free_days"] = free_days
        try:
            lid = ex(f"INSERT INTO listings({','.join(fields)}) VALUES({','.join(['?']*len(fields))})", tuple(fields.values()))
            for i, name in enumerate(saved):
                ex("INSERT INTO listing_photos(listing_id,url,watermarked,sort_order) VALUES(?,?,?,?)", (lid, name, 1, i))
        except Exception:
            discard_files(saved); raise
        if sub:
            flash("Listing submitted for admin review — covered by your subscription, no payment needed.")
            return redirect("/dashboard/listings")
        if free_days:
            flash(f"🎁 Your first listing is FREE for {free_days} days. It goes live as soon as an admin approves it.")
            return redirect("/dashboard/listings")
        pid = ex("""INSERT INTO payments(user_id, listing_id, duration_id, type, amount, currency, ref_code, status)
                    VALUES(?,?,?,'listing_fee',?,?,?,'pending_proof')""",
                 (u["id"], lid, d["id"], d["price_usd"], "USD", gen_ref()))
        return redirect(f"/checkout/{pid}")
    return render_page(tab_bar(u["role"], "/listing/new") + """
    <div class="card">
      <h1>New listing</h1>
      <form method="post" enctype="multipart/form-data" id="nlForm">
        <label>Category</label>
        <select name="category" required onchange="toggleCat(this.value)">
          {% for c in allowed_cats %}<option value="{{ c }}">{{ c|replace('_',' ')|title }}</option>{% endfor %}
        </select>
        <div class="row">
          <div><label>Title</label><input name="title" required></div>
          <div><label>Price ({{ get_setting('default_currency','USD') }})</label><input name="price" type="number" step="0.01" required></div>
        </div>
        <div class="row">
          <div><label>Currency</label><select name="currency"><option>USD</option><option>ZWG</option></select></div>
          <div><label>Rooms</label><input name="rooms" type="number"></div>
        </div>
        <div class="row">
          <div><label>City</label><input name="city" required></div>
          <div><label>Suburb</label><input name="suburb"></div>
        </div>
        {{ map_picker(none, none) }}

        <div id="lodgeFields" style="display:none;border-top:1px dashed var(--line);margin-top:10px;padding-top:10px">
          <h3>Lodge details</h3>
          <div class="row">
            <div><label>Lodging kind</label>
              <select name="lodging_kind">
                <option value="hotel">Hotel</option><option value="lodge">Lodge</option>
                <option value="guesthouse">Guesthouse</option><option value="bnb">B&B</option>
                <option value="backpackers">Backpackers</option><option value="self_catering">Self-catering</option>
                <option value="safari_camp">Safari camp</option><option value="cottage">Cottage</option>
              </select>
            </div>
            <div><label>Star rating</label><input name="star_rating" type="number" min="1" max="5"></div>
          </div>
          <div class="row">
            <div><label>Check-in</label><input name="checkin_time" placeholder="14:00"></div>
            <div><label>Check-out</label><input name="checkout_time" placeholder="10:00"></div>
          </div>
          <div class="row">
            <div><label>Rate/night</label><input name="rate_per_night" type="number" step="0.01"></div>
            <div><label>Rate/week</label><input name="rate_per_week" type="number" step="0.01"></div>
            <div><label>Rate/month</label><input name="rate_per_month" type="number" step="0.01"></div>
          </div>
          <div class="row">
            <div><label>Max guests</label><input name="max_guests" type="number"></div>
            <div><label>Bedrooms</label><input name="bedrooms" type="number"></div>
            <div><label>Bathrooms</label><input name="bathrooms" type="number"></div>
            <div><label>Beds</label><input name="beds" type="number"></div>
          </div>
          <div class="row">
            <label><input type="checkbox" name="has_wifi"> WiFi</label>
            <label><input type="checkbox" name="has_pool"> Pool</label>
            <label><input type="checkbox" name="has_restaurant"> Restaurant</label>
            <label><input type="checkbox" name="has_parking"> Parking</label>
            <label><input type="checkbox" name="has_ac"> A/C</label>
            <label><input type="checkbox" name="has_dstv"> DSTV</label>
            <label><input type="checkbox" name="has_breakfast"> Breakfast</label>
            <label><input type="checkbox" name="has_gym"> Gym</label>
            <label><input type="checkbox" name="has_laundry"> Laundry</label>
          </div>
          <label>Policies</label><textarea name="policies" rows="2"></textarea>
          <label>Nearby attractions</label><textarea name="nearby_attractions" rows="2"></textarea>
        </div>

        <div id="standFields" style="display:none;border-top:1px dashed var(--line);margin-top:10px;padding-top:10px">
          <h3>Stand details</h3>
          <div class="row">
            <div><label>Area (m²)</label><input name="area_sqm" type="number" step="0.01"></div>
            <div><label>Title deed status</label>
              <select name="title_deed_status">
                <option value="titled">Titled</option>
                <option value="offer_letter">Offer letter</option>
                <option value="gazetted">Gazetted</option>
                <option value="not_gazetted">Not gazetted</option>
              </select>
            </div>
          </div>
          <div class="row">
            <div><label>Zoning</label>
              <select name="zoning">
                <option value="residential">Residential</option>
                <option value="commercial">Commercial</option>
                <option value="industrial">Industrial</option>
                <option value="agricultural">Agricultural</option>
              </select>
            </div>
            <div><label>Road access</label>
              <select name="road_access">
                <option value="tarred">Tarred</option>
                <option value="gravel">Gravel</option>
                <option value="earth">Earth</option>
                <option value="none">None</option>
              </select>
            </div>
          </div>
          <label>Services available (water, electricity, sewer…)</label>
          <input name="services_available">
        </div>

        <label>Amenities (comma-separated)</label><input name="amenities">
        <label>Description</label><textarea name="description" rows="4"></textarea>
        <label>Contact name</label><input name="contact_name" value="{{ u.full_name }}">
        <label>Contact phone (WhatsApp)</label><input name="contact_phone" value="{{ u.phone }}">
        <label>Photos (1–10, JPG/PNG/WebP — a site watermark is added)</label><input type="file" name="photos" multiple accept="image/*" required>
        {% if sub %}
          <p class="flash">✅ Covered by your subscription (valid until {{ sub.ends_at }} UTC) — no payment needed for this listing.</p>
        {% elif free_days %}
          <p class="flash">🎁 Your first listing is <b>free for {{ free_days }} days</b> — no payment needed. After that you can renew it.</p>
        {% else %}
          <label>Listing duration (price)</label>
          <select name="duration_id" required>
            {% for d in durations %}
              <option value="{{ d.id }}">{{ d.label }} — USD {{ '%.2f'|format(d.price_usd) }}</option>
            {% endfor %}
          </select>
        {% endif %}
        <div style="margin-top:14px"><button class="btn">{{ 'Submit for review' if (sub or free_days) else 'Submit & continue to payment' }}</button></div>
      </form>
    </div>
    <script>
      function toggleCat(c){
        document.getElementById('lodgeFields').style.display = (c==='lodge')?'block':'none';
        document.getElementById('standFields').style.display = (c==='stand_sale')?'block':'none';
      }
      toggleCat(document.querySelector('[name=category]').value);
    </script>
    """, u=u, allowed_cats=allowed_cats, durations=durations, sub=sub, free_days=free_days)


def _own_listing(lid, u):
    if u["role"] not in ("landlord", "agent", "lodge"): abort(403)
    l = q("SELECT * FROM listings WHERE id=? AND user_id=? AND status!='deleted'", (lid, u["id"]), one=True)
    if not l: abort(404)
    return l


@app.route("/listing/<int:lid>/edit", methods=["GET","POST"])
@login_required()
def listing_edit(lid):
    u = current_user()
    l = _own_listing(lid, u)
    photos = q("SELECT * FROM listing_photos WHERE listing_id=? ORDER BY sort_order, id", (lid,))
    if request.method == "POST":
        f = request.form
        try:
            title = clip(f.get("title"), 150)
            city = string.capwords(clip(f.get("city"), 60))
            if not title: raise FormError("Title is required.")
            if not city: raise FormError("City is required.")
            price = ffloat(f, "price", "Price", 0.01, 1e9, required=True)
            sets = {"price": price, "rooms": fint(f, "rooms", "Rooms", 0, 100), "city": city,
                    "suburb": clip(f.get("suburb"), 60), "amenities": clip(f.get("amenities"), 500)}
            lat, lng = ffloat(f, "lat", "Latitude", -90, 90), ffloat(f, "lng", "Longitude", -180, 180)
            if (lat is None) != (lng is None):
                raise FormError("Please drop the pin on the map (or clear it) — the location was incomplete.")
            sets.update({"lat": lat, "lng": lng})
            if l["category"] == "lodge":
                sets.update({"rate_per_night": ffloat(f, "rate_per_night", "Rate per night", 0, 1e8),
                             "rate_per_week": ffloat(f, "rate_per_week", "Rate per week", 0, 1e8),
                             "rate_per_month": ffloat(f, "rate_per_month", "Rate per month", 0, 1e8),
                             "max_guests": fint(f, "max_guests", "Max guests", 1, 1000)})
            if l["category"] == "stand_sale":
                area = ffloat(f, "area_sqm", "Area", 0.01, 1e9)
                sets.update({"area_sqm": area, "price_per_sqm": (price / area) if area else None})
        except FormError as e:
            flash(str(e), "error"); return redirect(f"/listing/{lid}/edit")
        cur = f.get("currency", l["currency"]); cur = cur if cur in ("USD", "ZWG") else l["currency"]
        desc = clip(f.get("description"), 5000)
        cname = clip(f.get("contact_name"), 80)
        cphone = normalize_phone(f.get("contact_phone", "")) or l["contact_phone"]
        old_norm = normalize_phone(l["contact_phone"] or "")
        if cphone == old_norm: cphone = l["contact_phone"]          # unchanged -> keep stored value
        room = max(0, 10 - len(photos))
        new_files = [p for p in request.files.getlist("photos") if p and p.filename][:room]
        added = []
        for i, fph in enumerate(new_files):
            n = save_upload(fph, f"l{lid}_{secrets.token_hex(3)}", images_only=True, watermark=True)
            if n: added.append(n)
        for n in added:
            ex("INSERT INTO listing_photos(listing_id,url,watermarked,sort_order) VALUES(?,?,?,?)", (lid, n, 1, 100 + len(photos)))
        sets.update({"title": title, "description": desc, "currency": cur,
                     "contact_name": cname, "contact_phone": cphone})
        sensitive = (title != l["title"] or desc != (l["description"] or "") or cname != (l["contact_name"] or "")
                     or normalize_phone(cphone or "") != old_norm or bool(added))
        status, back_to_review = l["status"], False
        if (status == "active" and sensitive) or status == "rejected":
            status, back_to_review = "pending_review", True
            sets["admin_note"] = None
        sets["status"] = status
        ex(f"UPDATE listings SET {','.join(k + '=?' for k in sets)} WHERE id=?", tuple(sets.values()) + (lid,))
        flash("Updated." if not back_to_review else
              "Updated. Changes to the title, description, contact details or photos need admin re-approval, "
              "so the listing is hidden until it is approved again.")
        return redirect("/dashboard/listings")
    return render_page(tab_bar(u["role"], "/dashboard/listings") + """
    <div class="card">
      <h1>Edit listing</h1>
      {% if l.status == 'rejected' and l.admin_note %}<div class="flash err"><b>Rejected:</b> {{ l.admin_note }} — fix the issue and save to resubmit.</div>{% endif %}
      <p class="muted">Price, rooms, location and amenity changes go live immediately. Changing the title, description, contact details or photos of a live listing sends it back for admin approval.</p>
      <h3>Photos ({{ photos|length }}/10)</h3>
      <div class="grid">
        {% for p in photos %}
        <div class="card" style="padding:8px;margin:0">
          <img alt="" src="/uploads/{{ p.url }}" style="width:100%;height:120px;object-fit:cover;border-radius:6px">
          {% if loop.first %}<div class="muted">Cover photo</div>{% endif %}
          <div style="margin-top:6px">
            {% if not loop.first %}<form method="post" action="/listing/{{ l.id }}/photo/{{ p.id }}/cover" class="inline"><button class="btn sm sec">Make cover</button></form>{% endif %}
            {% if photos|length > 1 %}<form method="post" action="/listing/{{ l.id }}/photo/{{ p.id }}/delete" class="inline" onsubmit="return confirm('Delete this photo?')"><button class="btn sm danger">Delete</button></form>{% endif %}
          </div>
        </div>
        {% endfor %}
      </div>
    </div>
    <div class="card">
      <form method="post" enctype="multipart/form-data">
        <label>Title</label><input name="title" value="{{ l.title }}" required maxlength="150">
        <label>Price</label><input name="price" type="number" step="0.01" min="0.01" value="{{ l.price }}" required>
        <div class="row"><div><label>Currency</label><select name="currency"><option {{ 'selected' if l.currency=='USD' }}>USD</option><option {{ 'selected' if l.currency=='ZWG' }}>ZWG</option></select></div>
        <div><label>Rooms</label><input name="rooms" type="number" min="0" value="{{ l.rooms if l.rooms is not none else '' }}"></div></div>
        <div class="row"><div><label>City</label><input name="city" value="{{ l.city }}" required></div>
        <div><label>Suburb</label><input name="suburb" value="{{ l.suburb or '' }}"></div></div>
        {% if l.category == 'lodge' %}
        <div class="row">
          <div><label>Rate/night</label><input name="rate_per_night" type="number" step="0.01" value="{{ l.rate_per_night if l.rate_per_night is not none else '' }}"></div>
          <div><label>Rate/week</label><input name="rate_per_week" type="number" step="0.01" value="{{ l.rate_per_week if l.rate_per_week is not none else '' }}"></div>
          <div><label>Rate/month</label><input name="rate_per_month" type="number" step="0.01" value="{{ l.rate_per_month if l.rate_per_month is not none else '' }}"></div>
          <div><label>Max guests</label><input name="max_guests" type="number" min="1" value="{{ l.max_guests if l.max_guests is not none else '' }}"></div>
        </div>
        {% endif %}
        {% if l.category == 'stand_sale' %}
          <label>Area (m²)</label><input name="area_sqm" type="number" step="0.01" value="{{ l.area_sqm if l.area_sqm is not none else '' }}">
        {% endif %}
        {{ map_picker(l.lat, l.lng) }}
        <label>Amenities</label><input name="amenities" value="{{ l.amenities or '' }}">
        <label>Description</label><textarea name="description" rows="4">{{ l.description or '' }}</textarea>
        <label>Contact name</label><input name="contact_name" value="{{ l.contact_name or '' }}">
        <label>Contact phone</label><input name="contact_phone" value="{{ l.contact_phone or '' }}">
        {% if photos|length < 10 %}<label>Add more photos</label><input type="file" name="photos" multiple accept="image/*">{% endif %}
        <div style="margin-top:12px"><button class="btn">Save</button> <a class="btn sec" href="/dashboard/listings">Cancel</a></div>
      </form>
    </div>
    """, l=l, u=u, photos=photos)


@app.route("/listing/<int:lid>/photo/<int:pid>/<act>", methods=["POST"])
@login_required()
def listing_photo_action(lid, pid, act):
    u = current_user(); _own_listing(lid, u)
    p = q("SELECT * FROM listing_photos WHERE id=? AND listing_id=?", (pid, lid), one=True)
    if not p or act not in ("delete", "cover"): abort(404)
    if act == "delete":
        if q("SELECT COUNT(*) c FROM listing_photos WHERE listing_id=?", (lid,), one=True)["c"] <= 1:
            flash("A listing needs at least one photo.", "error")
        else:
            ex("DELETE FROM listing_photos WHERE id=?", (pid,)); discard_files([p["url"], thumb_name(p["url"])]); flash("Photo deleted.")
    else:
        ex("UPDATE listing_photos SET sort_order=sort_order+1 WHERE listing_id=?", (lid,))
        ex("UPDATE listing_photos SET sort_order=0 WHERE id=?", (pid,)); flash("Cover photo changed.")
    return redirect(f"/listing/{lid}/edit")


@app.route("/listing/<int:lid>/status", methods=["POST"])
@login_required()
def listing_status(lid):
    u = current_user(); l = _own_listing(lid, u)
    act = request.form.get("act")
    if act == "close" and l["status"] == "active":
        ex("UPDATE listings SET status='closed' WHERE id=?", (lid,)); flash("Marked as rented/sold — it no longer appears in search.")
    elif act == "reopen" and l["status"] == "closed":
        cur = db().execute("UPDATE listings SET status='active', last_confirmed=datetime('now'), reminded=0 WHERE id=? AND status='closed' "
                           "AND (expires_at IS NULL OR expires_at > datetime('now'))", (lid,))
        db().commit()
        flash("Listing is live again." if cur.rowcount else "This listing has expired — renew it to publish it again.",
              "message" if cur.rowcount else "error")
    return redirect("/dashboard/listings")


@app.route("/listing/<int:lid>/confirm", methods=["POST"])
@login_required()
def listing_confirm(lid):
    u = current_user(); l = _own_listing(lid, u)
    cur = db().execute("UPDATE listings SET last_confirmed=datetime('now'), reminded=0, status='active' "
                       "WHERE id=? AND status IN ('active','stale') AND (expires_at IS NULL OR expires_at > datetime('now'))", (lid,))
    db().commit()
    flash("Thanks — your listing stays visible." if cur.rowcount else "This listing can't be confirmed (it expired or is not live).",
          "message" if cur.rowcount else "error")
    return redirect("/dashboard/listings")


@app.route("/listing/<int:lid>/boost", methods=["GET","POST"])
@login_required()
def listing_boost(lid):
    u = current_user(); l = _own_listing(lid, u)
    if l["status"] != "active":
        flash("Only live listings can be boosted.", "error"); return redirect("/dashboard/listings")
    plans = q("SELECT * FROM boost_plans WHERE active=1 ORDER BY days")
    if request.method == "POST":
        plan = q("SELECT * FROM boost_plans WHERE id=? AND active=1", (request.form.get("plan_id", type=int),), one=True)
        if not plan: flash("Choose a plan.", "error"); return redirect(f"/listing/{lid}/boost")
        pid = ex("""INSERT INTO payments(user_id, listing_id, duration_id, type, amount, currency, ref_code, status, purpose)
                    VALUES(?,?,?,'listing_fee',?,'USD',?,'pending_proof','boost')""",
                 (u["id"], lid, plan["id"], plan["price_usd"], gen_ref()))
        return redirect(f"/checkout/{pid}")
    return render_page(tab_bar(u["role"], "/dashboard/listings") + """
    <div class="card" style="max-width:560px">
      <h1>🚀 Boost “{{ l.title }}”</h1>
      <p class="muted">Boosted listings get the ★ Featured badge and appear at the top of search results for the period you choose.
         {% if l.is_featured and l.featured_until %}Currently boosted until {{ l.featured_until }} — buying again extends it.{% endif %}</p>
      <form method="post">
        <select name="plan_id">{% for p in plans %}<option value="{{ p.id }}">{{ p.label }} — USD {{ '%.2f'|format(p.price_usd) }}</option>{% endfor %}</select>
        <div style="margin-top:12px"><button class="btn">Continue to payment</button></div>
      </form>
    </div>
    """, l=l, plans=plans)


@app.route("/listing/<int:lid>/renew", methods=["GET","POST"])
@login_required()
def listing_renew(lid):
    u = current_user(); l = _own_listing(lid, u)
    if l["status"] != "expired":
        flash("Only expired listings can be renewed.", "error"); return redirect("/dashboard/listings")
    durations = q("SELECT * FROM listing_durations WHERE active=1 ORDER BY days")
    sub = subscription_slot(u)
    if request.method == "POST":
        if sub:
            ex("UPDATE listings SET status='pending_review', expires_at=?, subscription_id=? WHERE id=?", (sub["ends_at"], sub["id"], lid))
            flash("Renewed with your subscription — awaiting admin approval."); return redirect("/dashboard/listings")
        d = q("SELECT * FROM listing_durations WHERE id=? AND active=1", (request.form.get("duration_id", type=int),), one=True)
        if not d: flash("Choose a duration.", "error"); return redirect(f"/listing/{lid}/renew")
        pid = ex("""INSERT INTO payments(user_id, listing_id, duration_id, type, amount, currency, ref_code, status)
                    VALUES(?,?,?,'listing_fee',?,'USD',?,'pending_proof')""", (u["id"], lid, d["id"], d["price_usd"], gen_ref()))
        return redirect(f"/checkout/{pid}")
    return render_page(tab_bar(u["role"], "/dashboard/listings") + """
    <div class="card" style="max-width:560px">
      <h1>Renew “{{ l.title }}”</h1>
      <form method="post">
        {% if sub %}<p class="flash">✅ Your subscription covers this renewal.</p>
        {% else %}<label>Duration</label>
        <select name="duration_id">{% for d in durations %}<option value="{{ d.id }}">{{ d.label }} — USD {{ '%.2f'|format(d.price_usd) }}</option>{% endfor %}</select>{% endif %}
        <div style="margin-top:12px"><button class="btn">{{ 'Renew' if sub else 'Continue to payment' }}</button></div>
      </form>
    </div>
    """, l=l, durations=durations, sub=sub)


@app.route("/listing/<int:lid>/delete", methods=["POST"])
@login_required()
def listing_delete_own(lid):
    u = current_user(); _own_listing(lid, u)
    # soft delete: payments/conversations keep pointing at a real row (hard delete raised FK errors)
    ex("UPDATE listings SET status='deleted' WHERE id=?", (lid,))
    flash("Listing deleted."); return redirect("/dashboard/listings")


# =============================================================
# CHECKOUT / SUBSCRIPTION
# =============================================================
@app.route("/checkout/<int:pid>", methods=["GET","POST"])
@login_required()
def checkout(pid):
    u = current_user()
    p = q("SELECT p.*, l.title AS listing_title FROM payments p LEFT JOIN listings l ON l.id=p.listing_id "
          "WHERE p.id=? AND p.user_id=?", (pid, u["id"]), one=True)
    if not p: abort(404)

    if p["status"] == "verified":
        return render_page("""
        <div class="card" style="max-width:600px;margin:0 auto">
          <h1>Payment already verified</h1>
          <p>Ref: <b>{{ p.ref_code }}</b> · Amount: <b>{{ p.currency }} {{ '%.2f'|format(p.amount) }}</b></p>
          <p>This payment has been verified. <a href="/dashboard">Go to dashboard</a>.</p>
        </div>
        """, p=p)

    if p["status"] == "rejected":
        return render_page("""
        <div class="card" style="max-width:600px;margin:0 auto">
          <h1>Payment rejected</h1>
          <p>Ref: <b>{{ p.ref_code }}</b> · Reason: {{ p.admin_note or '—' }}</p>
          <form method="post" action="/checkout/{{ p.id }}/retry"><button class="btn">Try again with new proof</button></form>
          <p class="muted" style="margin-top:10px">Need help? <a target="_blank" rel="noopener" href="https://wa.me/{{ get_setting('whatsapp_support_number') }}">Contact support on WhatsApp</a>.</p>
        </div>
        """, p=p)

    if p["status"] == "awaiting_verification" and p["proof_url"]:
        return render_page("""
        <div class="card" style="max-width:600px;margin:0 auto">
          <h1>⏳ Payment under review</h1>
          <p>Ref: <b>{{ p.ref_code }}</b> · Amount: <b>{{ p.currency }} {{ '%.2f'|format(p.amount) }}</b></p>
          <p>We received your proof and EcoCash transaction ID (<b>{{ p.txn_id }}</b>). An admin will verify it shortly; your listing or subscription is activated once it is approved.</p>
          <p><a class="btn" href="/dashboard">Back to dashboard</a></p>
        </div>
        """, p=p)

    if request.method == "POST":
        proof = save_upload(request.files.get("proof"), f"pay{pid}", images_only=True)
        txn = re.sub(r"[^A-Za-z0-9._-]", "", request.form.get("txn_id", "").strip())[:40]
        if not proof or not txn:
            discard_files([proof]); flash("A proof screenshot (image) and the EcoCash transaction ID are required.", "error")
            return redirect(f"/checkout/{pid}")
        if q("SELECT 1 FROM payments WHERE txn_id=? AND id!=?", (txn, pid), one=True):
            discard_files([proof]); flash("That transaction ID was already used on another payment.", "error")
            return redirect(f"/checkout/{pid}")
        ex("UPDATE payments SET proof_url=?, txn_id=?, status='awaiting_verification' WHERE id=?", (proof, txn, pid))
        flash("Submitted for verification."); return redirect("/dashboard")

    return render_page("""
    <div class="card" style="max-width:600px;margin:0 auto">
      <h1>Complete EcoCash payment</h1>
      {% if p.listing_title %}<p class="muted">{{ '🚀 Boost for listing' if p.purpose == 'boost' else 'For listing' }}: {{ p.listing_title }}</p>{% endif %}
      <p>Amount: <b>{{ p.currency }} {{ '%.2f'|format(p.amount) }}</b></p>
      <p>Send to EcoCash:<br><b>{{ get_setting('ecocash_number') }}</b><br>
         Name: <b>{{ get_setting('ecocash_receiver_name') }}</b><br>
         Reference: <b>{{ p.ref_code }}</b></p>
      <hr>
      <form method="post" enctype="multipart/form-data">
        <label>Proof screenshot</label><input type="file" name="proof" accept="image/*" required>
        <label>EcoCash transaction ID</label><input name="txn_id" required maxlength="40">
        <div style="margin-top:12px"><button class="btn">I have paid</button></div>
      </form>
    </div>
    """, p=p)


@app.route("/checkout/<int:pid>/retry", methods=["POST"])
@login_required()
def checkout_retry(pid):
    u = current_user()
    p = q("SELECT * FROM payments WHERE id=? AND user_id=? AND status='rejected'", (pid, u["id"]), one=True)
    if not p: abort(404)
    open_p = q("SELECT id FROM payments WHERE user_id=? AND type=? AND COALESCE(listing_id,0)=COALESCE(?,0) "
               "AND status IN ('pending_proof','awaiting_verification') ORDER BY id DESC LIMIT 1",
               (u["id"], p["type"], p["listing_id"]), one=True)
    if open_p: return redirect(f"/checkout/{open_p['id']}")
    new = ex("""INSERT INTO payments(user_id,listing_id,tier_id,duration_id,type,amount,currency,ref_code,status,purpose)
                VALUES(?,?,?,?,?,?,?,?,'pending_proof',?)""",
             (u["id"], p["listing_id"], p["tier_id"], p["duration_id"], p["type"], p["amount"], p["currency"], gen_ref(), p["purpose"]))
    return redirect(f"/checkout/{new}")


@app.route("/payments")
@login_required()
def my_payments():
    u = current_user()
    if u["role"] == "admin": return redirect("/admin/payments")
    rows = q("SELECT p.*, l.title AS listing_title FROM payments p LEFT JOIN listings l ON l.id=p.listing_id "
             "WHERE p.user_id=? ORDER BY p.id DESC", (u["id"],))
    return render_page(tab_bar(u["role"], "/payments") + """
    <div class="card" style="overflow-x:auto"><h1>My payments</h1>
      <table>
        <tr><th>Date</th><th>For</th><th>Amount</th><th>Ref</th><th>Status</th><th></th></tr>
        {% for p in rows %}
        <tr><td>{{ p.created_at }}</td>
          <td>{{ (p.listing_title or 'Subscription') ~ (' (boost)' if p.purpose == 'boost' else '') }}</td>
          <td>{{ p.currency }} {{ '%.2f'|format(p.amount) }}</td><td>{{ p.ref_code }}</td>
          <td>{% if p.status == 'verified' %}<span class="badge ok">verified</span>
              {% elif p.status == 'rejected' %}<span class="badge rej">rejected</span>
              {% elif p.status == 'awaiting_verification' and p.proof_url %}<span class="badge pending">under review</span>
              {% else %}<span class="badge pending">awaiting your proof</span>{% endif %}
              {% if p.status == 'rejected' and p.admin_note %}<div class="muted">{{ p.admin_note }}</div>{% endif %}</td>
          <td>{% if p.status != 'verified' and not (p.status == 'awaiting_verification' and p.proof_url) %}<a class="btn sm" href="/checkout/{{ p.id }}">{{ 'Retry' if p.status == 'rejected' else 'Pay now' }}</a>{% endif %}</td></tr>
        {% else %}<tr><td colspan="6" class="muted">No payments yet.</td></tr>{% endfor %}
      </table>
    </div>
    """, rows=rows)


@app.route("/subscription")
@login_required()
def subscription():
    u = current_user()
    if u["role"] not in ("landlord", "agent"): abort(403)
    tiers = q("SELECT * FROM pricing_tiers WHERE type='subscription' AND active=1")
    sub = active_subscription(u["id"])
    tier = q("SELECT * FROM pricing_tiers WHERE id=?", (sub["tier_id"],), one=True) if sub else None
    used = q("SELECT COUNT(*) c FROM listings WHERE subscription_id=? AND status NOT IN ('deleted','rejected')",
             (sub["id"],), one=True)["c"] if sub else 0
    return render_page(tab_bar(u["role"], "/subscription") + """
    {% if sub %}
    <div class="card"><h2>✅ Active subscription</h2>
      <p>{{ tier.name if tier else 'Plan' }} — valid until <b>{{ sub.ends_at }}</b> (UTC).
         Listings used: <b>{{ used }}{% if tier and tier.listing_limit %} / {{ tier.listing_limit }}{% endif %}</b>.
         New listings are covered automatically — no per-listing payment. Buying again extends your end date.</p></div>
    {% endif %}
    <div class="card"><h1>Buy subscription</h1>
      <form method="post" action="/subscription/buy">
        <select name="tier_id">
          {% for t in tiers %}<option value="{{ t.id }}">{{ t.name }} — {{ t.duration_days }} days{% if t.listing_limit %} — up to {{ t.listing_limit }} listings{% endif %} — ${{ '%.2f'|format(t.price_usd) }}</option>{% endfor %}
        </select>
        <div style="margin-top:12px"><button class="btn">Continue</button></div>
      </form>
    </div>
    """, tiers=tiers, sub=sub, tier=tier, used=used)


@app.route("/subscription/buy", methods=["POST"])
@login_required()
def subscription_buy():
    u = current_user()
    if u["role"] not in ("landlord", "agent"): abort(403)
    t = q("SELECT * FROM pricing_tiers WHERE id=? AND type='subscription' AND active=1", (request.form.get("tier_id", type=int),), one=True)
    if not t: abort(404)
    pid = ex("INSERT INTO payments(user_id,tier_id,type,amount,currency,ref_code,status) VALUES(?,?,'subscription',?,'USD',?,'pending_proof')",
             (u["id"], t["id"], t["price_usd"], gen_ref()))
    return redirect(f"/checkout/{pid}")


# =============================================================
# TRANSPORT
# =============================================================
@app.route("/transport")
def transport_home():
    city = request.args.get("city","").strip()
    ptype = request.args.get("type","").strip()
    sql = "SELECT * FROM transport_providers WHERE blacklisted=0"
    args = []
    if city: sql += " AND lower(city)=?"; args.append(city.lower())
    if ptype: sql += " AND provider_type=?"; args.append(ptype)
    sql += " ORDER BY verified DESC, id DESC"
    providers = q(sql, args)
    open_requests = q("SELECT * FROM transport_requests WHERE status='open' AND created_at > datetime('now','-30 days') ORDER BY id DESC LIMIT 20")
    return render_page("""
    <h1>🚚 Transport</h1>
    <div class="card">
      <h2>Find a provider</h2>
      <form method="get" class="row">
        <div><label>City</label><input name="city" value="{{ request.args.city or '' }}"></div>
        <div><label>Type</label>
          <select name="type">
            <option value="">Any</option>
            <option value="taxi">Taxi</option><option value="shuttle">Shuttle</option>
            <option value="truck">Truck</option><option value="mover">Mover</option>
            <option value="bus">Bus</option><option value="mixed">Mixed</option>
          </select>
        </div>
        <div style="align-self:flex-end"><button class="btn">Search</button></div>
      </form>
    </div>
    <div class="grid">
      {% for t in providers %}
      <div class="card">
        <b>{{ t.business_name }}</b> <span class="muted">· {{ t.provider_type }}</span>
        {% if t.verified %}<span class="badge ok">✅ Verified</span>{% endif %}
        <div class="muted">📍 {{ t.city }}</div>
        {% if t.vehicle_summary %}<div class="muted">{{ t.vehicle_summary }}</div>{% endif %}
        {% if t.description %}<p class="muted">{{ t.description }}</p>{% endif %}
        <a class="btn wa sm" target="_blank" rel="noopener" href="https://wa.me/{{ wa_number(t.whatsapp or t.phone) }}">💬 WhatsApp</a>
        <a class="btn call sm" href="tel:{{ tel_number(t.phone) }}">📞 Call</a>
      </div>
      {% else %}<p class="muted">No providers.</p>{% endfor %}
    </div>
    <h2>Open requests</h2>
    <div class="card">
      <table>
        <tr><th>Type</th><th>From</th><th>To</th><th>When</th><th>City</th></tr>
        {% for r in open_requests %}
        <tr><td>{{ r.request_type }}</td><td>{{ r.from_location }}</td><td>{{ r.to_location }}</td>
        <td>{{ r.when_date or '' }} {{ r.when_time or '' }}</td><td>{{ r.city or '' }}</td></tr>
        {% else %}<tr><td colspan="5" class="muted">No open requests.</td></tr>{% endfor %}
      </table>
      <p><a class="btn" href="/transport/request">+ Post a transport request</a>
         {% if current_user %}<a class="btn sec" href="/transport/my-requests">My requests &amp; quotes</a>{% endif %}</p>
    </div>
    """)


TRANSPORT_TYPES = ("taxi", "shuttle", "truck", "mover", "bus", "mixed")
TRANSPORT_REQ_TYPES = ("moving", "taxi", "shuttle", "truck", "bus", "other")


@app.route("/transport/request", methods=["GET","POST"])
def transport_request():
    u = current_user()
    if request.method == "POST":
        f = request.form
        back = url_for("transport_request", city=f.get("city", ""), linked=f.get("linked", ""))
        if f.get("request_type") not in TRANSPORT_REQ_TYPES:
            flash("Request type required.", "error"); return redirect(back)
        name = u["full_name"] if u else sanitize_text(f.get("requester_name", ""), 80)
        phone = u["phone"] if u else normalize_phone(f.get("requester_phone", ""))
        if not name or not phone:
            flash("Please give your name and a valid phone number so providers can reach you.", "error"); return redirect(back)
        frm, to = sanitize_text(f.get("from_location", ""), 120), sanitize_text(f.get("to_location", ""), 120)
        if not frm or not to:
            flash("Please say where from and where to.", "error"); return redirect(back)
        when_date = f.get("when_date", "")
        if when_date and not re.fullmatch(r"\d{4}-\d{2}-\d{2}", when_date): when_date = ""
        when_time = f.get("when_time", "")
        if when_time and not re.fullmatch(r"\d{2}:\d{2}", when_time): when_time = ""
        linked = pint(f.get("linked"))
        if linked and not q("SELECT 1 FROM listings WHERE id=?", (linked,), one=True): linked = None
        if not rate_limit(f"treq:{request.remote_addr}", 5, 3600):
            flash("Too many requests — try again later.", "error"); return redirect(back)
        token = secrets.token_urlsafe(9)
        ex("""INSERT INTO transport_requests(
            requester_user_id, requester_name, requester_phone,
            request_type, from_location, to_location, when_date, when_time,
            description, budget, city, linked_listing_id, token)
          VALUES(?,?,?,?,?,?,?,?,?,?,?,?,?)""",
          (u["id"] if u else None, name, phone, f["request_type"], frm, to, when_date, when_time,
           sanitize_text(f.get("description", ""), 1000), sanitize_text(f.get("budget", ""), 40),
           string.capwords(clip(f.get("city"), 60)), linked, token))
        flash("Request posted! Bookmark this page — provider quotes will appear here.")
        return redirect(f"/transport/request/{token}")
    return render_page("""
    <div class="card" style="max-width:600px;margin:0 auto">
      <h1>Post a transport request</h1>
      <form method="post">
        <label>Request type</label>
        <select name="request_type" required>
          <option value="moving">Moving house</option>
          <option value="taxi">Taxi</option>
          <option value="shuttle">Shuttle</option>
          <option value="truck">Truck</option>
          <option value="bus">Bus</option>
          <option value="other">Other</option>
        </select>
        {% if not current_user %}
          <label>Your name</label><input name="requester_name" required maxlength="80">
          <label>Your phone (WhatsApp)</label><input name="requester_phone" required placeholder="0771234567">
        {% endif %}
        <div class="row">
          <div><label>From</label><input name="from_location" required></div>
          <div><label>To</label><input name="to_location" required></div>
        </div>
        <div class="row">
          <div><label>Date</label><input type="date" name="when_date"></div>
          <div><label>Time</label><input type="time" name="when_time"></div>
        </div>
        <label>City</label><input name="city" value="{{ request.args.city or '' }}">
        <label>Description</label><textarea name="description" rows="3" maxlength="1000"></textarea>
        <label>Budget (optional)</label><input name="budget" maxlength="40">
        <input type="hidden" name="linked" value="{{ request.args.linked or '' }}">
        <div style="margin-top:12px"><button class="btn">Post request</button></div>
      </form>
    </div>
    """)


@app.route("/transport/request/<token>")
def transport_request_view(token):
    r = q("SELECT * FROM transport_requests WHERE token=?", (token,), one=True)
    if not r: abort(404)
    quotes = q("""SELECT tq.*, tp.business_name, tp.provider_type, tp.phone, tp.whatsapp, tp.verified
                  FROM transport_quotes tq JOIN transport_providers tp ON tp.id=tq.provider_id
                  WHERE tq.request_id=? AND tp.blacklisted=0 ORDER BY (tq.status='accepted') DESC, tq.price ASC""", (r["id"],))
    return render_page("""
    <div class="card">
      <h1>Your transport request</h1>
      <p><b>{{ r.request_type|capitalize }}</b> · {{ r.from_location }} → {{ r.to_location }} · {{ r.when_date or '' }} {{ r.when_time or '' }} {% if r.city %}· {{ r.city }}{% endif %}</p>
      {% if r.description %}<p>{{ r.description }}</p>{% endif %}
      <p class="muted">Status: <b>{{ r.status }}</b>. Bookmark this page — quotes from providers appear below.</p>
      {% if r.status != 'closed' %}
        <form method="post" action="/transport/request/{{ r.token }}/close" onsubmit="return confirm('Close this request?')"><button class="btn sm sec">Close request</button></form>
      {% endif %}
    </div>
    <div class="card" style="overflow-x:auto"><h2>Quotes ({{ quotes|length }})</h2>
      <table>
        <tr><th>Provider</th><th>Price</th><th>Message</th><th>Contact</th><th></th></tr>
        {% for t in quotes %}
        <tr>
          <td><b>{{ t.business_name }}</b> {% if t.verified %}<span class="badge ok">✅ Verified</span>{% endif %}<div class="muted">{{ t.provider_type }}</div></td>
          <td>${{ '%.2f'|format(t.price or 0) }}</td>
          <td>{{ t.message or '' }}</td>
          <td><a class="btn wa sm" target="_blank" rel="noopener" href="https://wa.me/{{ wa_number(t.whatsapp or t.phone) }}">💬 WhatsApp</a>
              <a class="btn call sm" href="tel:{{ tel_number(t.phone) }}">📞</a></td>
          <td>{% if t.status == 'accepted' %}<span class="badge ok">accepted</span>
              {% elif r.status == 'open' %}<form method="post" action="/transport/request/{{ r.token }}/accept/{{ t.id }}"><button class="btn sm">Accept</button></form>{% endif %}</td>
        </tr>
        {% else %}<tr><td colspan="5" class="muted">No quotes yet — providers will respond soon.</td></tr>{% endfor %}
      </table>
      <p class="muted">Agree the price directly with the provider. Accepting shares your name and phone number with that provider only.</p>
    </div>
    """, r=r, quotes=quotes)


@app.route("/transport/request/<token>/accept/<int:qid>", methods=["POST"])
def transport_accept(token, qid):
    r = q("SELECT * FROM transport_requests WHERE token=?", (token,), one=True)
    if not r: abort(404)
    qt = q("SELECT * FROM transport_quotes WHERE id=? AND request_id=?", (qid, r["id"]), one=True)
    if not qt: abort(404)
    if r["status"] != "open":
        flash("This request is no longer open.", "error")
    else:
        ex("UPDATE transport_quotes SET status='accepted' WHERE id=?", (qid,))
        ex("UPDATE transport_requests SET status='matched' WHERE id=?", (r["id"],))
        flash("Quote accepted — the provider can now see your contact details and will be in touch.")
    return redirect(f"/transport/request/{token}")


@app.route("/transport/request/<token>/close", methods=["POST"])
def transport_close(token):
    r = q("SELECT * FROM transport_requests WHERE token=?", (token,), one=True)
    if not r: abort(404)
    ex("UPDATE transport_requests SET status='closed' WHERE id=?", (r["id"],))
    flash("Request closed."); return redirect(f"/transport/request/{token}")


@app.route("/transport/my-requests")
@login_required()
def transport_my_requests():
    u = current_user()
    rows = q("""SELECT r.*, (SELECT COUNT(*) FROM transport_quotes WHERE request_id=r.id) nq
                FROM transport_requests r WHERE requester_user_id=? ORDER BY id DESC""", (u["id"],))
    return render_page("""
    <div class="card"><h1>My transport requests</h1>
      <table><tr><th>Type</th><th>Route</th><th>Status</th><th>Quotes</th><th></th></tr>
      {% for r in rows %}<tr><td>{{ r.request_type }}</td><td>{{ r.from_location }} → {{ r.to_location }}</td>
        <td>{{ r.status }}</td><td>{{ r.nq }}</td><td><a href="/transport/request/{{ r.token }}">Open</a></td></tr>
      {% else %}<tr><td colspan="5" class="muted">None yet. <a href="/transport/request">Post one</a>.</td></tr>{% endfor %}
      </table></div>
    """, rows=rows)


@app.route("/transport/my")
@login_required()
def transport_my():
    u = current_user()
    if u["role"] != "transport": return redirect("/dashboard")
    p = q("SELECT * FROM transport_providers WHERE user_id=?", (u["id"],), one=True)
    return render_page(tab_bar("transport", "/transport/my") + """
    <div class="card">
      <h1>My transport profile</h1>
      {% if p %}
        <b>{{ p.business_name }}</b> · {{ p.provider_type }} · {{ p.city }}
        {% if p.verified %}<span class="badge ok">✅ Verified</span>{% endif %}
        <p class="muted">{{ p.vehicle_summary or '' }}</p>
        <p class="muted">WhatsApp: {{ p.whatsapp or p.phone }}</p>
        <a class="btn" href="/transport/my/edit">Edit</a>
      {% else %}
        <p>You haven't created your provider profile yet.</p>
        <a class="btn" href="/transport/my/edit">Create profile</a>
      {% endif %}
    </div>
    """, u=u, p=p)


@app.route("/transport/my/edit", methods=["GET","POST"])
@login_required()
def transport_my_edit():
    u = current_user()
    if u["role"] != "transport": abort(403)
    p = q("SELECT * FROM transport_providers WHERE user_id=?", (u["id"],), one=True)
    if request.method == "POST":
        f = request.form
        name = clip(f.get("business_name"), 80)
        ptype = f.get("provider_type")
        city = string.capwords(clip(f.get("city"), 60))
        if not name or not city or ptype not in TRANSPORT_TYPES:
            flash("Business name, city and a valid provider type are required.", "error")
            return redirect("/transport/my/edit")
        phone = normalize_phone(f.get("phone", "")) or u["phone"]
        whatsapp = normalize_phone(f.get("whatsapp", "")) or phone
        email = clip(f.get("email"), 120)
        if not valid_email(email): email = u["email"]
        vals = (name, ptype, city, clip(f.get("service_areas"), 200), clip(f.get("description"), 1000),
                phone, whatsapp, email, clip(f.get("vehicle_summary"), 200))
        if p:
            ex("""UPDATE transport_providers SET business_name=?, provider_type=?, city=?,
                  service_areas=?, description=?, phone=?, whatsapp=?, email=?, vehicle_summary=?
                  WHERE id=?""", vals + (p["id"],))
        else:
            # verified flag follows the owner's KYC status (it used to stay 0 forever if the
            # profile was created after the admin approved the account)
            ex("""INSERT INTO transport_providers(business_name,provider_type,city,
                  service_areas,description,phone,whatsapp,email,vehicle_summary,user_id,verified)
                  VALUES(?,?,?,?,?,?,?,?,?,?,?)""",
               vals + (u["id"], 1 if u["verification_status"] == "verified" else 0))
        flash("Saved."); return redirect("/transport/my")
    return render_page(tab_bar("transport", "/transport/my") + """
    <div class="card">
      <h1>Transport profile</h1>
      <form method="post">
        <label>Business name</label><input name="business_name" value="{{ p.business_name if p else '' }}" required>
        <label>Provider type</label>
        <select name="provider_type">
          {% for t in ['taxi','shuttle','truck','mover','bus','mixed'] %}
          <option value="{{ t }}" {{ 'selected' if p and p.provider_type==t }}>{{ t }}</option>
          {% endfor %}
        </select>
        <label>City</label><input name="city" value="{{ p.city if p else '' }}" required>
        <label>Service areas</label><input name="service_areas" value="{{ p.service_areas if p else '' }}">
        <label>Description</label><textarea name="description" rows="3">{{ p.description if p else '' }}</textarea>
        <div class="row">
          <div><label>Phone</label><input name="phone" value="{{ p.phone if p else '' }}"></div>
          <div><label>WhatsApp</label><input name="whatsapp" value="{{ p.whatsapp if p else '' }}"></div>
        </div>
        <label>Email</label><input name="email" value="{{ p.email if p else '' }}">
        <label>Vehicle summary</label><input name="vehicle_summary" value="{{ p.vehicle_summary if p else '' }}" placeholder="e.g. Toyota Hiace (14 seats), 1.5t truck">
        <div style="margin-top:12px"><button class="btn">Save</button></div>
      </form>
    </div>
    """, p=p, u=u)


@app.route("/transport/requests")
@login_required()
def transport_requests_list():
    u = current_user()
    if u["role"] != "transport": abort(403)
    p = q("SELECT * FROM transport_providers WHERE user_id=?", (u["id"],), one=True)
    reqs = q("SELECT * FROM transport_requests WHERE status='open' AND created_at > datetime('now','-30 days') ORDER BY id DESC")
    quotes, accepted = {}, []
    if p:
        for r in q("SELECT * FROM transport_quotes WHERE provider_id=?", (p["id"],)):
            quotes[r["request_id"]] = r
        accepted = q("""SELECT tq.price AS quote_price, r.* FROM transport_quotes tq
                        JOIN transport_requests r ON r.id=tq.request_id
                        WHERE tq.provider_id=? AND tq.status='accepted' ORDER BY tq.id DESC""", (p["id"],))
    else:
        flash("Create your transport provider profile first to send quotes.", "error")
    return render_page(tab_bar("transport", "/transport/requests") + """
    {% if accepted %}
    <div class="card"><h2>✅ Accepted quotes — customer contacts</h2>
      <table><tr><th>Customer</th><th>Job</th><th>Your price</th><th>Contact</th></tr>
      {% for a in accepted %}<tr><td>{{ a.requester_name }}</td><td>{{ a.request_type }}: {{ a.from_location }} → {{ a.to_location }} · {{ a.when_date or '' }} {{ a.when_time or '' }}</td>
        <td>${{ '%.2f'|format(a.quote_price or 0) }}</td>
        <td><a class="btn wa sm" target="_blank" rel="noopener" href="https://wa.me/{{ wa_number(a.requester_phone) }}">💬 WhatsApp</a>
            <a class="btn call sm" href="tel:{{ tel_number(a.requester_phone) }}">📞 {{ a.requester_phone }}</a></td></tr>{% endfor %}
      </table></div>
    {% endif %}
    <h1>Open requests</h1>
    <div class="card" style="overflow-x:auto">
      <table>
        <tr><th>Type</th><th>From → To</th><th>When</th><th>City</th><th>Budget</th><th>Action</th></tr>
        {% for r in reqs %}
        <tr>
          <td>{{ r.request_type }}</td>
          <td>{{ r.from_location }} → {{ r.to_location }}</td>
          <td>{{ r.when_date or '' }} {{ r.when_time or '' }}</td>
          <td>{{ r.city or '' }}</td>
          <td>{{ r.budget or '—' }}</td>
          <td>
            {% if not has_provider %}
              <a href="/transport/my/edit" class="btn sm">Create profile</a>
            {% elif r.id in quotes %}
              Quoted: ${{ '%.2f'|format(quotes[r.id].price or 0) }} ({{ quotes[r.id].status }})
            {% else %}
              <form method="post" action="/transport/quote/{{ r.id }}">
                <input name="price" type="number" step="0.01" placeholder="Price" style="width:90px;display:inline">
                <input name="message" placeholder="Message" style="width:140px;display:inline">
                <button class="btn sm">Send quote</button>
              </form>
            {% endif %}
          </td>
        </tr>
        {% else %}<tr><td colspan="6" class="muted">No open requests.</td></tr>{% endfor %}
      </table>
    </div>
    """, u=u, reqs=reqs, quotes=quotes, has_provider=bool(p), accepted=accepted)


@app.route("/transport/quote/<int:rid>", methods=["POST"])
@login_required()
def transport_quote(rid):
    u = current_user()
    if u["role"] != "transport": abort(403)
    p = q("SELECT * FROM transport_providers WHERE user_id=?", (u["id"],), one=True)
    if not p: abort(403)
    r = q("SELECT id FROM transport_requests WHERE id=? AND status='open'", (rid,), one=True)
    if not r:
        flash("That request is no longer open.", "error"); return redirect("/transport/requests")
    if q("SELECT 1 FROM transport_quotes WHERE request_id=? AND provider_id=?", (rid, p["id"]), one=True):
        flash("You have already quoted on this request.", "error"); return redirect("/transport/requests")
    price = pfloat(request.form.get("price"), 0.01, 1e7)
    if price is None:
        flash("Enter a valid price.", "error"); return redirect("/transport/requests")
    ex("INSERT INTO transport_quotes(request_id,provider_id,price,message) VALUES(?,?,?,?)",
       (rid, p["id"], price, sanitize_text(request.form.get("message", ""), 300)))
    flash("Quote sent."); return redirect("/transport/requests")


# =============================================================
# ADMIN
# =============================================================
@app.route("/admin")
@admin_required
def admin_home():
    pending_listings = q("SELECT l.*, u.full_name FROM listings l JOIN users u ON u.id=l.user_id WHERE l.status='pending_review' ORDER BY l.id DESC")
    pending_payments = q("SELECT p.*, u.full_name FROM payments p JOIN users u ON u.id=p.user_id WHERE p.status='awaiting_verification' ORDER BY p.id DESC")
    pending_verifs = q("SELECT v.*, u.full_name, u.role, u.email, u.phone, u.national_id_number FROM verifications v JOIN users u ON u.id=v.user_id WHERE v.status='pending' ORDER BY v.id DESC")
    open_reports = q("SELECT r.*, l.title FROM reports r JOIN listings l ON l.id=r.listing_id WHERE r.status='open' ORDER BY r.id DESC")
    stats = {
        "active_listings": q("SELECT COUNT(*) c FROM listings WHERE status='active'", one=True)["c"],
        "revenue": q("SELECT COALESCE(SUM(amount),0) s FROM payments WHERE status='verified'", one=True)["s"],
        "users": q("SELECT COUNT(*) c FROM users WHERE role!='admin'", one=True)["c"],
    }
    default_pw = check_password_hash(current_user()["password_hash"], DEFAULT_ADMIN_PW)
    return render_page(tab_bar("admin", "/admin") + """
    {% if default_pw %}<div class="flash err">⚠️ You are still using the default admin password. <a href="/account"><b>Change it now</b></a> — anyone who has read the source code can log in.</div>{% endif %}
    <h1>Admin Dashboard</h1>
    <div class="grid">
      <div class="card"><div class="muted">Active listings</div><h2>{{ stats.active_listings }}</h2></div>
      <div class="card"><div class="muted">Revenue</div><h2>${{ '%.2f'|format(stats.revenue) }}</h2></div>
      <div class="card"><div class="muted">Users</div><h2>{{ stats.users }}</h2></div>
    </div>

    <div class="card"><h2>Pending verifications ({{ pending_verifs|length }})</h2>
      <table>
        <tr><th>User</th><th>ID number</th><th>Docs</th><th>Auto-match</th><th>Action</th></tr>
        {% for v in pending_verifs %}
        <tr>
          <td>{{ v.full_name }}<br><span class="muted">{{ v.role }} · {{ v.phone }}</span></td>
          <td>{{ v.national_id_number or '—' }}</td>
          <td>
            {% if v.id_doc_url %}<a target="_blank" href="/uploads/{{ v.id_doc_url }}">ID</a>{% endif %}
            {% if v.selfie_url %} · <a target="_blank" href="/uploads/{{ v.selfie_url }}">Selfie</a>{% endif %}
            {% if v.title_deed_url %} · <a target="_blank" href="/uploads/{{ v.title_deed_url }}">Deed</a>{% endif %}
            {% if v.agent_license_url %} · <a target="_blank" href="/uploads/{{ v.agent_license_url }}">Licence</a>{% endif %}
            {% if v.lodge_license_url %} · <a target="_blank" href="/uploads/{{ v.lodge_license_url }}">Lodge</a>{% endif %}
            {% if v.vehicle_reg_url %} · <a target="_blank" href="/uploads/{{ v.vehicle_reg_url }}">VReg</a>{% endif %}
            {% if v.vehicle_licence_url %} · <a target="_blank" href="/uploads/{{ v.vehicle_licence_url }}">VLic</a>{% endif %}
          </td>
          <td>
            {% if v.face_match_status in ('faces_detected','auto_pass') %}<span class="badge gray" title="A face was found in both images. Identity is NOT compared automatically.">faces found · compare by eye</span>
            {% elif v.face_match_status == 'check_manually' %}<span class="badge pending">no clear face · check</span>
            {% else %}<span class="badge pending">manual only</span>{% endif %}
          </td>
          <td>
            <form method="post" action="/admin/verify/{{ v.id }}" style="display:inline"><button class="btn sm" name="act" value="approve">Approve</button></form>
            <form method="post" action="/admin/verify/{{ v.id }}" style="display:inline">
              <input name="reason" placeholder="reason" style="width:90px;display:inline">
              <button class="btn sm danger" name="act" value="reject">Reject</button>
            </form>
          </td>
        </tr>
        {% endfor %}
      </table>
    </div>

    <div class="card"><h2>Pending payments ({{ pending_payments|length }})</h2>
      <table>
        <tr><th>Ref</th><th>User</th><th>Type</th><th>Amount</th><th>Proof</th><th>Action</th></tr>
        {% for p in pending_payments %}
        <tr>
          <td>{{ p.ref_code }}</td><td>{{ p.full_name }}</td><td>{{ p.type }}</td>
          <td>${{ '%.2f'|format(p.amount) }}</td>
          <td>{% if p.proof_url %}<a target="_blank" href="/uploads/{{ p.proof_url }}">view</a>{% endif %}</td>
          <td>
            <form method="post" action="/admin/payment/{{ p.id }}" style="display:inline"><button class="btn sm" name="act" value="approve">Verify</button></form>
            <form method="post" action="/admin/payment/{{ p.id }}" style="display:inline">
              <input name="reason" placeholder="reason" style="width:90px;display:inline">
              <button class="btn sm danger" name="act" value="reject">Reject</button>
            </form>
          </td>
        </tr>
        {% endfor %}
      </table>
    </div>

    <div class="card"><h2>Pending listings ({{ pending_listings|length }})</h2>
      <table>
        <tr><th>Title</th><th>Agent</th><th>Category</th><th>Preview</th><th>Action</th></tr>
        {% for l in pending_listings %}
        <tr>
          <td>{{ l.title }}<br><span class="muted">{{ l.suburb }}, {{ l.city }} — {{ price_label(l) }}</span></td>
          <td>{{ l.full_name }}</td><td>{{ l.category }}</td>
          <td><a target="_blank" rel="noopener" href="/listing/{{ l.id }}">Open</a></td>
          <td>
            <form method="post" action="/admin/listing/{{ l.id }}" style="display:inline"><button class="btn sm" name="act" value="approve">Approve</button></form>
            <form method="post" action="/admin/listing/{{ l.id }}" style="display:inline">
              <input name="reason" placeholder="reason" style="width:90px;display:inline">
              <button class="btn sm danger" name="act" value="reject">Reject</button>
            </form>
          </td>
        </tr>
        {% endfor %}
      </table>
    </div>

    <div class="card"><h2>Open reports ({{ open_reports|length }})</h2>
      <table>
        <tr><th>Listing</th><th>Reason</th><th>Action</th></tr>
        {% for r in open_reports %}
        <tr><td><a href="/listing/{{ r.listing_id }}">{{ r.title }}</a></td><td>{{ r.reason }}</td>
        <td>
          <form method="post" action="/admin/report/{{ r.id }}" style="display:inline"><button class="btn sm sec" name="act" value="dismiss">Dismiss</button></form>
          <form method="post" action="/admin/report/{{ r.id }}" style="display:inline"><button class="btn sm" name="act" value="hide">Hide</button></form>
          <form method="post" action="/admin/report/{{ r.id }}" style="display:inline"><button class="btn sm danger" name="act" value="remove">Remove</button></form>
        </td></tr>
        {% endfor %}
      </table>
    </div>
    """, pending_listings=pending_listings, pending_payments=pending_payments,
         pending_verifs=pending_verifs, open_reports=open_reports, stats=stats, default_pw=default_pw)


@app.route("/admin/verifications")
@admin_required
def admin_verifications():
    pending = q("SELECT v.*, u.full_name, u.role, u.email, u.phone, u.national_id_number FROM verifications v JOIN users u ON u.id=v.user_id WHERE v.status='pending' ORDER BY v.id DESC")
    return render_page(tab_bar("admin","/admin/verifications") + """
    <h1>Verifications</h1>
    {% for v in pending %}
    <div class="card">
      <b>{{ v.full_name }}</b> <span class="muted">· {{ v.role }} · {{ v.phone }} · ID: {{ v.national_id_number or '—' }}</span>
      <div class="row" style="margin-top:10px">
        <div><div class="muted">ID document</div>{% if v.id_doc_url %}<a target="_blank" href="/uploads/{{ v.id_doc_url }}"><img src="/uploads/{{ v.id_doc_url }}" style="max-width:100%;border-radius:6px"></a>{% endif %}</div>
        <div><div class="muted">Selfie</div>{% if v.selfie_url %}<a target="_blank" href="/uploads/{{ v.selfie_url }}"><img src="/uploads/{{ v.selfie_url }}" style="max-width:100%;border-radius:6px"></a>{% endif %}</div>
      </div>
      <p class="muted">Automatic check: <b>{{ {'faces_detected':'a face was found in both images','auto_pass':'a face was found in both images','check_manually':'no clear single face — look closely','manual_only':'not available'}.get(v.face_match_status, '—') }}</b>.
         This does <b>not</b> compare identities — please compare the selfie with the ID photo yourself, and check the ID number ({{ v.national_id_number or '—' }}).</p>
      {% if v.title_deed_url or v.agent_license_url or v.lodge_license_url or v.vehicle_reg_url or v.vehicle_licence_url %}
      <p>Other documents:
        {% for url, label in [(v.title_deed_url,'Title deed'),(v.agent_license_url,'Agent licence'),(v.lodge_license_url,'Lodge registration'),(v.vehicle_reg_url,'Vehicle registration'),(v.vehicle_licence_url,'Vehicle licence')] %}{% if url %}<a target="_blank" rel="noopener" href="/uploads/{{ url }}">{{ label }}</a> · {% endif %}{% endfor %}
      </p>{% endif %}
      <form method="post" action="/admin/verify/{{ v.id }}" style="display:inline"><button class="btn" name="act" value="approve">Approve</button></form>
      <form method="post" action="/admin/verify/{{ v.id }}" style="display:inline">
        <input name="reason" placeholder="reason" style="width:150px;display:inline">
        <button class="btn danger" name="act" value="reject">Reject</button>
      </form>
    </div>
    {% else %}<p class="muted">No pending verifications.</p>{% endfor %}
    """, pending=pending)


@app.route("/admin/payments")
@admin_required
def admin_payments_page():
    ps = q("SELECT p.*, u.full_name FROM payments p JOIN users u ON u.id=p.user_id ORDER BY p.id DESC LIMIT 200")
    return render_page(tab_bar("admin","/admin/payments") + """
    <h1>Payments</h1>
    <div class="card" style="overflow-x:auto"><table>
      <tr><th>Date</th><th>User</th><th>Type</th><th>Amount</th><th>Ref</th><th>Txn ID</th><th>Proof</th><th>Status</th></tr>
      {% for p in ps %}<tr><td>{{ p.created_at }}</td><td>{{ p.full_name }}</td><td>{{ p.type }}</td>
      <td><b>${{ '%.2f'|format(p.amount) }}</b></td><td>{{ p.ref_code }}</td><td>{{ p.txn_id or '—' }}</td>
      <td>{% if p.proof_url %}<a target="_blank" rel="noopener" href="/uploads/{{ p.proof_url }}">view</a>{% else %}—{% endif %}</td>
      <td>{{ p.status }}</td></tr>{% endfor %}
    </table></div>
    """, ps=ps)


@app.route("/admin/listings")
@admin_required
def admin_listings_page():
    status = request.args.get("status", "")
    term = request.args.get("q", "").strip()
    sql, args = "SELECT l.*, u.full_name FROM listings l JOIN users u ON u.id=l.user_id WHERE 1=1", []
    if status: sql += " AND l.status=?"; args.append(status)
    if term:
        sql += " AND (l.title LIKE ? OR l.city LIKE ? OR u.full_name LIKE ?)"; args += [f"%{term}%"] * 3
    ls = q(sql + " ORDER BY l.id DESC LIMIT 200", args)
    return render_page(tab_bar("admin","/admin/listings") + """
    <h1>All listings</h1>
    <form method="get" class="card row">
      <div><label>Search</label><input name="q" value="{{ request.args.q or '' }}" placeholder="title, city or owner"></div>
      <div><label>Status</label><select name="status"><option value="">Any</option>
        {% for s in ['active','pending_review','pending_payment','rejected','expired','closed','stale','hidden','deleted'] %}<option {{ 'selected' if request.args.status==s }}>{{ s }}</option>{% endfor %}</select></div>
      <div style="align-self:flex-end"><button class="btn">Filter</button></div>
    </form>
    <div class="card" style="overflow-x:auto"><table>
      <tr><th>Title</th><th>Agent</th><th>Category</th><th>Price</th><th>Status</th><th>Featured</th><th>Action</th></tr>
      {% for l in ls %}
      <tr>
        <td><a href="/listing/{{ l.id }}">{{ l.title }}</a><br><span class="muted">{{ l.suburb }}, {{ l.city }}</span></td>
        <td>{{ l.full_name }}</td><td>{{ l.category }}</td><td>{{ price_label(l) }}</td>
        <td>{{ l.status }}</td>
        <td>{% if l.is_featured %}<span class="badge ok">★</span>{% else %}—{% endif %}</td>
        <td>
          {% if l.status != 'deleted' %}
          <form method="post" action="/admin/listing_feature/{{ l.id }}" style="display:inline"><button class="btn sm">{% if l.is_featured %}Unfeature{% else %}Feature{% endif %}</button></form>
          <form method="post" action="/admin/listing_delete/{{ l.id }}" style="display:inline" onsubmit="return confirm('Delete?')"><button class="btn sm danger">Delete</button></form>
          {% endif %}
        </td>
      </tr>
      {% else %}<tr><td colspan="7" class="muted">Nothing found.</td></tr>{% endfor %}
    </table></div>
    """, ls=ls)


@app.route("/admin/users")
@admin_required
def admin_users_page():
    term = request.args.get("q", "").strip()
    sql, args = ("SELECT *, (SELECT COUNT(*) FROM listings WHERE user_id=users.id AND status!='deleted') listing_count "
                 "FROM users WHERE role!='admin'"), []
    if term:
        sql += " AND (full_name LIKE ? OR email LIKE ? OR phone LIKE ?)"; args += [f"%{term}%"] * 3
    us = q(sql + " ORDER BY id DESC LIMIT 200", args)
    return render_page(tab_bar("admin","/admin/users") + """
    <h1>Users</h1>
    <form method="get" class="card row">
      <div><label>Search</label><input name="q" value="{{ request.args.q or '' }}" placeholder="name, email or phone"></div>
      <div style="align-self:flex-end"><button class="btn">Search</button></div>
    </form>
    <div class="card" style="overflow-x:auto"><table>
      <tr><th>Name</th><th>Role</th><th>Phone / Email</th><th>Listings</th><th>KYC</th><th>Blocked</th><th>Action</th></tr>
      {% for u in us %}
      <tr>
        <td>{{ u.full_name }}</td><td>{{ u.role }}</td>
        <td>{{ u.phone }}<br><span class="muted">{{ u.email }}</span></td>
        <td>{{ u.listing_count }}</td>
        <td>{% if u.verified_badge %}<span class="badge ok">✅ verified</span>{% else %}<span class="badge gray">{{ u.verification_status }}</span>{% endif %}</td>
        <td>{% if u.blacklisted %}<span class="badge rej">Blocked</span>{% else %}—{% endif %}</td>
        <td>
          <form method="post" action="/admin/user_toggle/{{ u.id }}" style="display:inline">
            <button class="btn sm">{% if u.blacklisted %}Unblock{% else %}Block{% endif %}</button>
          </form>
          <form method="post" action="/admin/user_delete/{{ u.id }}" style="display:inline" onsubmit="return confirm('Permanently delete this user, their listings and KYC documents?')">
            <button class="btn sm danger">Delete</button>
          </form>
        </td>
      </tr>
      {% else %}<tr><td colspan="7" class="muted">No users found.</td></tr>{% endfor %}
    </table></div>
    """, us=us)


@app.route("/admin/transport")
@admin_required
def admin_transport():
    ps = q("SELECT p.*, u.full_name FROM transport_providers p JOIN users u ON u.id=p.user_id ORDER BY p.id DESC")
    return render_page(tab_bar("admin","/admin/transport") + """
    <h1>Transport providers</h1>
    <div class="card"><table>
      <tr><th>Business</th><th>Owner</th><th>Type</th><th>City</th><th>Verified</th><th>Blocked</th><th>Action</th></tr>
      {% for p in ps %}
      <tr>
        <td>{{ p.business_name }}</td><td>{{ p.full_name }}</td><td>{{ p.provider_type }}</td><td>{{ p.city }}</td>
        <td>{% if p.verified %}<span class="badge ok">✅</span>{% else %}—{% endif %}</td>
        <td>{% if p.blacklisted %}<span class="badge rej">Blocked</span>{% else %}—{% endif %}</td>
        <td>
          <form method="post" action="/admin/transport_toggle/{{ p.id }}" style="display:inline"><button class="btn sm">{% if p.blacklisted %}Unblock{% else %}Block{% endif %}</button></form>
        </td>
      </tr>
      {% endfor %}
    </table></div>
    """, ps=ps)


@app.route("/admin/durations", methods=["GET","POST"])
@admin_required
def admin_durations():
    if request.method == "POST":
        label = request.form.get("label","").strip()
        try:
            days = int(request.form["days"])
            price = float(request.form["price_usd"])
        except Exception:
            flash("Invalid numbers.", "error"); return redirect("/admin/durations")
        if not label: flash("Label required.", "error"); return redirect("/admin/durations")
        if not (1 <= days <= 3650) or not (0 <= price <= 100000) or price != price:
            flash("Days must be 1–3650 and price must be a sensible amount.", "error"); return redirect("/admin/durations")
        ex("INSERT INTO listing_durations(label,days,price_usd) VALUES(?,?,?)", (label[:40], days, price))
        audit("duration_add", "listing_durations", None, {"label": label, "days": days, "price": price})
        flash("Added."); return redirect("/admin/durations")
    durs = q("SELECT * FROM listing_durations ORDER BY days")
    return render_page(tab_bar("admin","/admin/durations") + """
    <h1>Listing durations & prices</h1>
    <div class="card">
      <table>
        <tr><th>Label</th><th>Days</th><th>Price (USD)</th><th>Active</th><th>Action</th></tr>
        {% for d in durs %}
        <tr><td>{{ d.label }}</td><td>{{ d.days }}</td><td>{{ '%.2f'|format(d.price_usd) }}</td>
        <td>{{ 'Yes' if d.active else 'No' }}</td>
        <td>
          <form method="post" action="/admin/durations/{{ d.id }}/toggle" style="display:inline"><button class="btn sm">{{ 'Deactivate' if d.active else 'Activate' }}</button></form>
          <form method="post" action="/admin/durations/{{ d.id }}/delete" style="display:inline" onsubmit="return confirm('Delete? (If payments used it, it is deactivated instead.)')"><button class="btn sm danger">Delete</button></form>
        </td></tr>
        {% endfor %}
      </table>
    </div>
    <div class="card">
      <h2>Add duration</h2>
      <form method="post" class="row">
        <div><label>Label</label><input name="label" required></div>
        <div><label>Days</label><input name="days" type="number" required></div>
        <div><label>Price (USD)</label><input name="price_usd" type="number" step="0.01" required></div>
        <div style="align-self:flex-end"><button class="btn">Add</button></div>
      </form>
    </div>
    """, durs=durs)


@app.route("/admin/durations/<int:did>/delete", methods=["POST"])
@admin_required
def admin_duration_delete(did):
    used = q("SELECT COUNT(*) c FROM payments WHERE duration_id=?", (did,), one=True)["c"]
    if used:
        # deleting would make old payments fall back to 30 days; deactivate instead
        ex("UPDATE listing_durations SET active=0 WHERE id=?", (did,))
        flash(f"{used} payment(s) used this duration, so it was deactivated instead of deleted.")
    else:
        ex("DELETE FROM listing_durations WHERE id=?", (did,)); flash("Deleted.")
    audit("duration_remove", "listing_durations", did)
    return redirect("/admin/durations")


@app.route("/admin/durations/<int:did>/toggle", methods=["POST"])
@admin_required
def admin_duration_toggle(did):
    d = q("SELECT * FROM listing_durations WHERE id=?", (did,), one=True)
    if not d: abort(404)
    ex("UPDATE listing_durations SET active=? WHERE id=?", (0 if d["active"] else 1, did))
    audit("duration_toggle", "listing_durations", did)
    return redirect("/admin/durations")


@app.route("/admin/tiers", methods=["GET","POST"])
@admin_required
def admin_tiers():
    if request.method == "POST":
        name = clip(request.form.get("name"), 60)
        days, price = pint(request.form.get("days"), 1, 3650), pfloat(request.form.get("price_usd"), 0, 100000)
        limit_raw = (request.form.get("listing_limit") or "").strip()
        limit = pint(limit_raw, 1, 100000) if limit_raw else None
        if not name or days is None or price is None or (limit_raw and limit is None):
            flash("Enter a name, valid days, price and (optional) listing limit.", "error"); return redirect("/admin/tiers")
        tid = ex("INSERT INTO pricing_tiers(name,type,duration_days,listing_limit,price_usd) VALUES(?,'subscription',?,?,?)",
                 (name, days, limit, price))
        audit("tier_add", "pricing_tiers", tid, {"name": name, "days": days, "price": price, "limit": limit})
        flash("Plan added."); return redirect("/admin/tiers")
    tiers = q("SELECT * FROM pricing_tiers WHERE type='subscription' ORDER BY price_usd")
    return render_page(tab_bar("admin","/admin/tiers") + """
    <h1>Subscription plans</h1>
    <div class="card"><table>
      <tr><th>Name</th><th>Days</th><th>Listing limit</th><th>Price (USD)</th><th>Active</th><th></th></tr>
      {% for t in tiers %}<tr><td>{{ t.name }}</td><td>{{ t.duration_days }}</td><td>{{ t.listing_limit or 'unlimited' }}</td>
        <td>{{ '%.2f'|format(t.price_usd) }}</td><td>{{ 'Yes' if t.active else 'No' }}</td>
        <td><form method="post" action="/admin/tiers/{{ t.id }}/toggle"><button class="btn sm">{{ 'Deactivate' if t.active else 'Activate' }}</button></form></td></tr>
      {% else %}<tr><td colspan="6" class="muted">No plans.</td></tr>{% endfor %}
    </table></div>
    <div class="card"><h2>Add plan</h2>
      <form method="post" class="row">
        <div><label>Name</label><input name="name" required></div>
        <div><label>Days</label><input name="days" type="number" min="1" required></div>
        <div><label>Listing limit (blank = unlimited)</label><input name="listing_limit" type="number" min="1"></div>
        <div><label>Price (USD)</label><input name="price_usd" type="number" step="0.01" min="0" required></div>
        <div style="align-self:flex-end"><button class="btn">Add</button></div>
      </form>
    </div>
    """, tiers=tiers)


@app.route("/admin/tiers/<int:tid>/toggle", methods=["POST"])
@admin_required
def admin_tier_toggle(tid):
    t = q("SELECT * FROM pricing_tiers WHERE id=? AND type='subscription'", (tid,), one=True)
    if not t: abort(404)
    ex("UPDATE pricing_tiers SET active=? WHERE id=?", (0 if t["active"] else 1, tid))
    audit("tier_toggle", "pricing_tiers", tid)
    return redirect("/admin/tiers")


@app.route("/admin/audit")
@admin_required
def admin_audit():
    rows = q("SELECT a.*, u.full_name FROM audit_log a LEFT JOIN users u ON u.id=a.admin_id ORDER BY a.id DESC LIMIT 300")
    return render_page(tab_bar("admin","/admin/audit") + """
    <h1>Audit log</h1>
    <div class="card" style="overflow-x:auto"><table>
      <tr><th>When (UTC)</th><th>Admin</th><th>Action</th><th>Target</th><th>Details</th></tr>
      {% for r in rows %}<tr><td>{{ r.created_at }}</td><td>{{ r.full_name or '—' }}</td><td>{{ r.action }}</td>
        <td>{{ r.target_table or '' }}{% if r.target_id %} #{{ r.target_id }}{% endif %}</td><td class="muted">{{ r.meta or '' }}</td></tr>
      {% else %}<tr><td colspan="5" class="muted">Nothing logged yet.</td></tr>{% endfor %}
    </table></div>
    """, rows=rows)


@app.route("/admin/settings", methods=["GET","POST"])
@admin_required
def admin_settings():
    keys = ["ecocash_number","ecocash_receiver_name","whatsapp_support_number",
            "whatsapp_support_display_name","site_email","default_currency",
            "watermark_text","site_credit","developer_name","developer_whatsapp",
            "developer_email","auto_face_match_enabled","free_trial_days","confirm_days"]
    if request.method == "POST":
        changed = []
        for k in keys:
            if k not in request.form: continue
            val = request.form[k].strip()[:200]
            if k == "auto_face_match_enabled" and val not in ("0", "1"): continue
            if k == "default_currency" and val not in ("USD", "ZWG"): continue
            if k == "free_trial_days" and pint(val, 0, 365) is None: continue
            if k == "confirm_days" and pint(val, 1, 365) is None: continue
            if val != get_setting(k): changed.append(k)
            set_setting(k, val)
        if changed: audit("settings_update", "settings", None, {"keys": changed})
        flash("Saved."); return redirect("/admin/settings")
    return render_page(tab_bar("admin","/admin/settings") + """
    <h1>Settings</h1>
    <div class="card">
      <form method="post">
        {% for k in keys %}
          <label>{{ k }}</label><input name="{{ k }}" value="{{ get_setting(k) }}">
        {% endfor %}
        <div style="margin-top:12px"><button class="btn">Save</button></div>
      </form>
    </div>
    """, keys=keys)


# ---------- Admin action routes ----------
@app.route("/admin/listing_feature/<int:lid>", methods=["POST"])
@admin_required
def admin_listing_feature(lid):
    l = q("SELECT is_featured FROM listings WHERE id=? AND status!='deleted'", (lid,), one=True)
    if not l: abort(404)
    ex("UPDATE listings SET is_featured=? WHERE id=?", (0 if l["is_featured"] else 1, lid))
    audit("listing_feature_toggle", "listings", lid)
    flash("Toggled featured."); return redirect("/admin/listings")


@app.route("/admin/listing_delete/<int:lid>", methods=["POST"])
@admin_required
def admin_listing_delete(lid):
    if not q("SELECT 1 FROM listings WHERE id=?", (lid,), one=True): abort(404)
    ex("UPDATE listings SET status='deleted' WHERE id=?", (lid,))   # soft delete keeps payment history intact
    audit("listing_delete", "listings", lid)
    flash("Listing deleted."); return redirect("/admin/listings")


@app.route("/admin/user_toggle/<int:uid>", methods=["POST"])
@admin_required
def admin_user_toggle(uid):
    u = q("SELECT blacklisted FROM users WHERE id=? AND role!='admin'", (uid,), one=True)
    if not u: abort(404)
    ex("UPDATE users SET blacklisted=? WHERE id=?", (0 if u["blacklisted"] else 1, uid))
    audit("user_unblock" if u["blacklisted"] else "user_block", "users", uid)
    flash("User toggled."); return redirect("/admin/users")


@app.route("/admin/user_delete/<int:uid>", methods=["POST"])
@admin_required
def admin_user_delete(uid):
    u = q("SELECT * FROM users WHERE id=? AND role!='admin'", (uid,), one=True)
    if not u: abort(404)
    if q("SELECT 1 FROM payments WHERE user_id=?", (uid,), one=True):
        flash("This user has payment records, which must be kept for your books. Block the account instead.", "error")
        return redirect("/admin/users")
    docs = []
    for v in q("SELECT * FROM verifications WHERE user_id=?", (uid,)):
        docs += [v[c] for c in PRIVATE_DOC_COLS]
    photos = [r["url"] for r in q("SELECT p.url FROM listing_photos p JOIN listings l ON l.id=p.listing_id WHERE l.user_id=?", (uid,))]
    try:
        ex("UPDATE transport_requests SET requester_user_id=NULL WHERE requester_user_id=?", (uid,))
        ex("UPDATE transport_requests SET linked_listing_id=NULL WHERE linked_listing_id IN (SELECT id FROM listings WHERE user_id=?)", (uid,))
        ex("DELETE FROM messages WHERE conversation_id IN (SELECT id FROM conversations WHERE agent_id=?)", (uid,))
        ex("DELETE FROM conversations WHERE agent_id=?", (uid,))
        ex("DELETE FROM reports WHERE listing_id IN (SELECT id FROM listings WHERE user_id=?)", (uid,))
        ex("DELETE FROM subscriptions WHERE user_id=?", (uid,))
        ex("DELETE FROM users WHERE id=?", (uid,))
    except sqlite3.IntegrityError as e:
        flash(f"Could not delete this user ({e}). Block the account instead.", "error"); return redirect("/admin/users")
    discard_files(docs + photos + [thumb_name(x) for x in photos])            # KYC documents are erased with the account
    audit("user_delete", "users", uid, {"email": u["email"]})
    flash("User deleted."); return redirect("/admin/users")


@app.route("/admin/transport_toggle/<int:tid>", methods=["POST"])
@admin_required
def admin_transport_toggle(tid):
    p = q("SELECT blacklisted FROM transport_providers WHERE id=?", (tid,), one=True)
    if not p: abort(404)
    ex("UPDATE transport_providers SET blacklisted=? WHERE id=?", (0 if p["blacklisted"] else 1, tid))
    audit("transport_toggle", "transport_providers", tid)
    flash("Toggled."); return redirect("/admin/transport")


@app.route("/admin/verify/<int:vid>", methods=["POST"])
@admin_required
def admin_verify(vid):
    v = q("SELECT * FROM verifications WHERE id=?", (vid,), one=True)
    if not v: abort(404)
    if v["status"] != "pending":
        flash("That submission was already processed (or replaced by a newer one).", "error"); return redirect("/admin/verifications")
    me = current_user()["id"]
    if request.form.get("act") == "approve":
        ex("UPDATE verifications SET status='verified', reviewed_by=? WHERE id=?", (me, vid))
        ex("UPDATE users SET verification_status='verified', verified_badge=1, face_verified=1 WHERE id=?", (v["user_id"],))
        ex("UPDATE transport_providers SET verified=1 WHERE user_id=?", (v["user_id"],))
        audit("verification_approve", "verifications", vid, {"user_id": v["user_id"]})
        flash("User verified.")
    else:
        reason = clip(request.form.get("reason"), 300)
        ex("UPDATE verifications SET status='rejected', admin_note=?, reviewed_by=? WHERE id=?", (reason, me, vid))
        ex("UPDATE users SET verification_status='rejected' WHERE id=?", (v["user_id"],))
        audit("verification_reject", "verifications", vid, {"user_id": v["user_id"], "reason": reason})
        flash("Rejected.")
    return redirect("/admin/verifications")


@app.route("/admin/payment/<int:pid>", methods=["POST"])
@admin_required
def admin_payment(pid):
    p = q("SELECT * FROM payments WHERE id=?", (pid,), one=True)
    if not p: abort(404)
    if p["status"] != "awaiting_verification":
        flash("That payment was already processed (or has no proof yet).", "error"); return redirect("/admin/payments")
    me = current_user()["id"]
    if request.form.get("act") == "approve":
        ex("UPDATE payments SET status='verified', verified_by=?, verified_at=datetime('now') WHERE id=?", (me, pid))
        if p["purpose"] == "boost" and p["listing_id"]:
            plan = q("SELECT * FROM boost_plans WHERE id=?", (p["duration_id"],), one=True)
            days = plan["days"] if plan else 7
            cur_l = q("SELECT featured_until FROM listings WHERE id=?", (p["listing_id"],), one=True)
            base = cur_l["featured_until"] if cur_l and cur_l["featured_until"] and cur_l["featured_until"] > utcnow_str() else None
            ex("UPDATE listings SET is_featured=1, featured_until=datetime(CASE WHEN ? IS NOT NULL THEN ? ELSE datetime('now') END, ?) WHERE id=?",
               (base, base, f"+{days} days", p["listing_id"]))
        elif p["type"] == "listing_fee" and p["listing_id"]:
            l = q("SELECT status FROM listings WHERE id=?", (p["listing_id"],), one=True)
            if l and l["status"] in ("pending_payment", "expired"):
                ex("UPDATE listings SET status='pending_review', subscription_id=NULL WHERE id=?", (p["listing_id"],))
            else:
                flash(f"Payment verified, but the listing is '{l['status'] if l else 'missing'}', so it was left unchanged.", "error")
        elif p["type"] == "subscription":
            t = q("SELECT * FROM pricing_tiers WHERE id=?", (p["tier_id"],), one=True)
            days = t["duration_days"] if t else 30
            cur = active_subscription(p["user_id"])            # buying early extends instead of overlapping
            base = cur["ends_at"] if cur else None
            ex("INSERT INTO subscriptions(user_id,tier_id,payment_id,starts_at,ends_at) VALUES(?,?,?,datetime('now'),"
               "datetime(CASE WHEN ? IS NOT NULL AND ? > datetime('now') THEN ? ELSE datetime('now') END, ?))",
               (p["user_id"], p["tier_id"], pid, base, base, base, f"+{days} days"))
        audit("payment_approve", "payments", pid, {"amount": p["amount"], "ref": p["ref_code"]})
        flash("Payment verified.")
    else:
        reason = clip(request.form.get("reason"), 300)
        ex("UPDATE payments SET status='rejected', admin_note=? WHERE id=?", (reason, pid))
        audit("payment_reject", "payments", pid, {"reason": reason})
        flash("Rejected.")
    return redirect("/admin/payments")


@app.route("/admin/listing/<int:lid>", methods=["POST"])
@admin_required
def admin_listing(lid):
    l = q("SELECT * FROM listings WHERE id=?", (lid,), one=True)
    if not l: abort(404)
    if l["status"] != "pending_review":
        flash("That listing is not awaiting review.", "error"); return redirect("/admin")
    if request.form.get("act") == "approve":
        ex("UPDATE listings SET status='active', admin_note=NULL, last_confirmed=datetime('now'), reminded=0 WHERE id=?", (lid,))
        if l["free_days"] and not l["subscription_id"]:
            ex("UPDATE listings SET expires_at=datetime('now', ?) WHERE id=?", (f"+{l['free_days']} days", lid))
        elif not l["subscription_id"]:
            # start the paid period when the listing goes live, not while it waits in the review queue
            pay = q("SELECT d.days FROM payments p JOIN listing_durations d ON d.id=p.duration_id "
                    "WHERE p.listing_id=? AND p.type='listing_fee' AND p.status='verified' AND p.purpose IS NULL "
                    "ORDER BY p.id DESC LIMIT 1", (lid,), one=True)
            if pay:
                ex("UPDATE listings SET expires_at=datetime('now', ?) WHERE id=?", (f"+{pay['days']} days", lid))
        try: match_alerts(lid)
        except Exception as e: print("Alert matching failed:", e)
        audit("listing_approve", "listings", lid)
        flash("Live.")
    else:
        reason = clip(request.form.get("reason"), 300)
        ex("UPDATE listings SET status='rejected', admin_note=? WHERE id=?", (reason, lid))
        audit("listing_reject", "listings", lid, {"reason": reason})
        flash("Rejected — the owner can see your reason and resubmit.")
    return redirect("/admin")


@app.route("/admin/report/<int:rid>", methods=["POST"])
@admin_required
def admin_report(rid):
    r = q("SELECT * FROM reports WHERE id=?", (rid,), one=True)
    if not r: abort(404)
    if r["status"] != "open":
        flash("Already handled.", "error"); return redirect("/admin")
    act, me = request.form.get("act"), current_user()["id"]
    if act == "dismiss":
        ex("UPDATE reports SET status='dismissed', actioned_by=? WHERE id=?", (me, rid))
    elif act == "hide":
        ex("UPDATE reports SET status='actioned', actioned_by=? WHERE id=?", (me, rid))
        ex("UPDATE listings SET status='hidden' WHERE id=?", (r["listing_id"],))
    elif act == "remove":
        ex("UPDATE reports SET status='actioned', actioned_by=? WHERE id=?", (me, rid))
        ex("UPDATE listings SET status='rejected', admin_note='Removed after a report' WHERE id=?", (r["listing_id"],))
    else:
        abort(400)
    audit(f"report_{act}", "reports", rid, {"listing_id": r["listing_id"]})
    flash("Updated."); return redirect("/admin")


# =============================================================
# TENANT ALERTS (saved searches)
# =============================================================
def match_alerts(lid):
    """Called when a listing goes live: queue a match for every alert it satisfies (email sent if SMTP is set up)."""
    l = q("SELECT * FROM listings WHERE id=? AND status='active'", (lid,), one=True)
    if not l: return 0
    rows = q("""SELECT * FROM alerts WHERE active=1
                AND (city IS NULL OR city='' OR lower(city)=lower(?))
                AND (category IS NULL OR category='' OR category=?)
                AND (max_price IS NULL OR (? <= max_price AND (currency IS NULL OR currency='' OR currency=?)))
                AND (min_rooms IS NULL OR COALESCE(?,0) >= min_rooms)""",
             (l["city"], l["category"], l["price"], l["currency"], l["rooms"]))
    base = request.url_root.rstrip("/") if request else ""
    n = 0
    for a in rows:
        cur = db().execute("INSERT OR IGNORE INTO alert_matches(alert_id,listing_id) VALUES(?,?)", (a["id"], lid))
        db().commit()
        if not cur.rowcount: continue
        n += 1
        if a["email"] and send_email(a["email"], f"New listing: {l['title']}",
                f"A new listing matches your alert on Accommodation Link:\n\n{l['title']} — {price_label(l)}\n"
                f"{l['suburb'] or ''} {l['city']}\n{base}/listing/{lid}\n\nStop alerts: {base}/alerts/off/{a['token']}\n"):
            ex("UPDATE alert_matches SET notified=1 WHERE alert_id=? AND listing_id=?", (a["id"], lid))
    return n


@app.route("/alerts/new", methods=["GET","POST"])
def alerts_new():
    if request.method == "POST":
        f = request.form
        phone = normalize_phone(f.get("phone", ""))
        email = f.get("email", "").strip().lower()
        if email and not valid_email(email): email = ""
        if not phone and not email:
            flash("Enter a valid phone number (WhatsApp) or email so we can reach you.", "error")
            return redirect("/alerts/new?" + urllib.parse.urlencode({k: v for k, v in f.items() if k != "csrf_token" and v}))
        if not rate_limit(f"alert:{request.remote_addr}", 5, 3600):
            flash("Too many alerts created — try later.", "error"); return redirect("/alerts/new")
        mine = q("SELECT COUNT(*) c FROM alerts WHERE active=1 AND ((phone!='' AND phone=?) OR (email!='' AND email=?))", (phone, email), one=True)["c"]
        if mine >= 5:
            flash("You already have 5 active alerts. Remove one first.", "error"); return redirect("/alerts/new")
        try:
            max_price = ffloat(f, "max_price", "Max price", 0, 1e9); min_rooms = fint(f, "min_rooms", "Min rooms", 0, 100)
        except FormError as e:
            flash(str(e), "error"); return redirect("/alerts/new")
        cat = f.get("category") if f.get("category") in CAT_KEYS else ""
        cur = f.get("currency") if f.get("currency") in ("USD", "ZWG") else ""
        token = secrets.token_urlsafe(12)
        ex("INSERT INTO alerts(token,name,phone,email,city,category,max_price,currency,min_rooms) VALUES(?,?,?,?,?,?,?,?,?)",
           (token, sanitize_text(f.get("name", ""), 60), phone, email, string.capwords(clip(f.get("city"), 60)), cat,
            max_price, cur, min_rooms))
        return render_page("""
        <div class="card" style="max-width:560px;margin:0 auto">
          <h1>🔔 Alert created</h1>
          <p>We'll let you know when a matching listing goes live —
             {% if email and smtp_ok %}by email{% else %}by WhatsApp message from our team (sent in batches, so allow a little time){% endif %}.</p>
          <p class="muted">Stop alerts any time: <a href="/alerts/off/{{ token }}">/alerts/off/{{ token }}</a></p>
          <p><a class="btn" href="/">Back to browsing</a></p>
        </div>
        """, token=token, email=email)
    a = request.args
    return render_page("""
    <div class="card" style="max-width:560px;margin:0 auto">
      <h1>🔔 Listing alerts</h1>
      <p class="muted">Tell us what you're looking for. We'll message you the moment a matching listing is approved.</p>
      <form method="post">
        <label>City (leave blank for anywhere)</label><input name="city" value="{{ a.city or '' }}" maxlength="60">
        <label>Category</label>
        <select name="category"><option value="">Any</option>
          {% for k, label in categories %}<option value="{{ k }}" {{ 'selected' if a.category==k }}>{{ label }}</option>{% endfor %}</select>
        <div class="row">
          <div><label>Max price</label><input name="max_price" type="number" min="0" value="{{ a.max_price or '' }}"></div>
          <div><label>Currency</label><select name="currency"><option value="">Any</option><option>USD</option><option>ZWG</option></select></div>
          <div><label>Min rooms</label><input name="min_rooms" type="number" min="0" value="{{ a.rooms or '' }}"></div>
        </div>
        <label>Your name</label><input name="name" maxlength="60">
        <label>WhatsApp number</label><input name="phone" placeholder="0771234567">
        <label>Email (optional{% if smtp_ok %} — emailed instantly{% endif %})</label><input name="email" type="email">
        <div style="margin-top:12px"><button class="btn">Create alert</button></div>
      </form>
    </div>
    """, a=a, categories=CATEGORIES)


@app.route("/alerts/off/<token>", methods=["GET","POST"])
def alerts_off(token):
    a = q("SELECT * FROM alerts WHERE token=?", (token,), one=True)
    if not a: abort(404)
    if request.method == "POST":
        ex("UPDATE alerts SET active=0 WHERE id=?", (a["id"],))
        flash("Alert stopped."); return redirect("/")
    return render_page("""
    <div class="card" style="max-width:480px;margin:0 auto"><h1>Stop this alert?</h1>
      <p class="muted">{{ a.category or 'Any category' }} · {{ a.city or 'anywhere' }}{% if a.max_price %} · up to {{ a.max_price }}{% endif %}</p>
      <form method="post"><button class="btn danger">Stop alerts</button></form></div>
    """, a=a)


@app.route("/admin/alerts")
@admin_required
def admin_alerts():
    rows = q("""SELECT m.id mid, m.created_at, a.name, a.phone, a.email, l.id lid, l.title, l.city, l.price, l.currency, l.category
                FROM alert_matches m JOIN alerts a ON a.id=m.alert_id JOIN listings l ON l.id=m.listing_id
                WHERE m.notified=0 AND a.phone!='' ORDER BY m.id DESC LIMIT 200""")
    n_active = q("SELECT COUNT(*) c FROM alerts WHERE active=1", one=True)["c"]
    return render_page(tab_bar("admin", "/admin/alerts") + """
    <h1>Alerts to send ({{ rows|length }})</h1>
    <p class="muted">{{ n_active }} active alerts. {% if smtp_ok %}Email alerts go out automatically; this list is people who gave a phone number only.{% else %}Email isn't configured (set SMTP_* env vars), so send each by WhatsApp below.{% endif %}</p>
    <div class="card" style="overflow-x:auto"><table>
      <tr><th>Person</th><th>Listing</th><th></th></tr>
      {% for r in rows %}<tr><td>{{ r.name or '—' }}<br><span class="muted">{{ r.phone }}</span></td>
        <td><a href="/listing/{{ r.lid }}">{{ r.title }}</a><br><span class="muted">{{ r.city }} · {{ r.currency }} {{ r.price }}</span></td>
        <td style="white-space:nowrap"><a class="btn wa sm" target="_blank" rel="noopener" href="https://wa.me/{{ wa_number(r.phone) }}?text={{ ('Hi ' ~ (r.name or '') ~ ', a new listing matches your alert on Accommodation Link: ' ~ r.title ~ ' (' ~ r.currency ~ ' ' ~ r.price ~ ') ' ~ request.url_root ~ 'listing/' ~ r.lid)|urlencode }}">💬 Send</a>
          <form method="post" action="/admin/alerts/{{ r.mid }}/sent" class="inline"><button class="btn sm sec">Mark sent</button></form></td></tr>
      {% else %}<tr><td colspan="3" class="muted">Nothing waiting.</td></tr>{% endfor %}
    </table></div>
    """, rows=rows, n_active=n_active)


@app.route("/admin/alerts/<int:mid>/sent", methods=["POST"])
@admin_required
def admin_alert_sent(mid):
    ex("UPDATE alert_matches SET notified=1 WHERE id=?", (mid,)); return redirect("/admin/alerts")


# =============================================================
# PASSWORD RESET (needs SMTP)
# =============================================================
import hashlib
def _hash_token(t): return hashlib.sha256(t.encode()).hexdigest()

@app.route("/forgot", methods=["GET","POST"])
def forgot():
    if request.method == "POST":
        email = request.form.get("email", "").strip().lower()
        if smtp_configured() and valid_email(email) and rate_limit(f"forgot:{request.remote_addr}", 5, 3600) \
                and rate_limit(f"forgotE:{email}", 3, 3600):
            u = q("SELECT * FROM users WHERE email=? AND blacklisted=0", (email,), one=True)
            if u:
                tok = secrets.token_urlsafe(24)
                ex("UPDATE users SET reset_token=?, reset_expires=datetime('now','+1 hour') WHERE id=?", (_hash_token(tok), u["id"]))
                send_email(email, "Reset your Accommodation Link password",
                           f"Open this link within 1 hour to choose a new password:\n{request.url_root}reset/{tok}\n\n"
                           "If you didn't ask for this, ignore this email.")
        flash("If that email is registered, a reset link is on its way.")
        return redirect("/login")
    return render_page("""
    <div class="card" style="max-width:420px;margin:0 auto"><h1>Reset password</h1>
      {% if smtp_ok %}<form method="post"><label>Your account email</label><input name="email" type="email" required>
        <div style="margin-top:12px"><button class="btn">Send reset link</button></div></form>
      {% else %}<p>Automatic reset isn't set up yet. <a target="_blank" rel="noopener" href="https://wa.me/{{ get_setting('whatsapp_support_number') }}">Message support on WhatsApp</a> and we'll help you.</p>{% endif %}
    </div>
    """)


@app.route("/reset/<token>", methods=["GET","POST"])
def reset_password(token):
    u = q("SELECT * FROM users WHERE reset_token=? AND reset_expires > datetime('now')", (_hash_token(token),), one=True)
    if not u:
        flash("That reset link is invalid or has expired.", "error"); return redirect("/forgot")
    if request.method == "POST":
        pw = request.form.get("password", "")
        if len(pw) < 8 or pw != request.form.get("password2", ""):
            flash("Password must be at least 8 characters and match.", "error"); return redirect(f"/reset/{token}")
        ex("UPDATE users SET password_hash=?, reset_token=NULL, reset_expires=NULL WHERE id=?", (generate_password_hash(pw), u["id"]))
        flash("Password changed — please log in."); return redirect("/login")
    return render_page("""
    <div class="card" style="max-width:420px;margin:0 auto"><h1>Choose a new password</h1>
      <form method="post"><label>New password (min 8)</label><input name="password" type="password" required minlength="8">
        <label>Repeat</label><input name="password2" type="password" required minlength="8">
        <div style="margin-top:12px"><button class="btn">Save password</button></div></form></div>
    """)


# =============================================================
# ADMIN: boosts, reviews, insights, backups
# =============================================================
@app.route("/admin/boosts", methods=["GET","POST"])
@admin_required
def admin_boosts():
    if request.method == "POST":
        label = clip(request.form.get("label"), 40)
        days, price = pint(request.form.get("days"), 1, 3650), pfloat(request.form.get("price_usd"), 0, 100000)
        if not label or days is None or price is None:
            flash("Enter a label, valid days and price.", "error"); return redirect("/admin/boosts")
        bid = ex("INSERT INTO boost_plans(label,days,price_usd) VALUES(?,?,?)", (label, days, price))
        audit("boost_plan_add", "boost_plans", bid, {"label": label, "days": days, "price": price})
        flash("Added."); return redirect("/admin/boosts")
    plans = q("SELECT * FROM boost_plans ORDER BY days")
    live = q("SELECT COUNT(*) c FROM listings WHERE is_featured=1 AND status='active'", one=True)["c"]
    return render_page(tab_bar("admin", "/admin/boosts") + """
    <h1>Boost plans</h1><p class="muted">{{ live }} listing(s) currently featured. Owners buy boosts from their dashboard; approve the payment to switch it on.</p>
    <div class="card"><table><tr><th>Label</th><th>Days</th><th>Price (USD)</th><th>Active</th><th></th></tr>
      {% for p in plans %}<tr><td>{{ p.label }}</td><td>{{ p.days }}</td><td>{{ '%.2f'|format(p.price_usd) }}</td><td>{{ 'Yes' if p.active else 'No' }}</td>
        <td><form method="post" action="/admin/boosts/{{ p.id }}/toggle"><button class="btn sm">{{ 'Deactivate' if p.active else 'Activate' }}</button></form></td></tr>{% endfor %}
    </table></div>
    <div class="card"><h2>Add plan</h2><form method="post" class="row">
      <div><label>Label</label><input name="label" required></div><div><label>Days</label><input name="days" type="number" min="1" required></div>
      <div><label>Price (USD)</label><input name="price_usd" type="number" step="0.01" min="0" required></div>
      <div style="align-self:flex-end"><button class="btn">Add</button></div></form></div>
    """, plans=plans, live=live)


@app.route("/admin/boosts/<int:bid>/toggle", methods=["POST"])
@admin_required
def admin_boost_toggle(bid):
    b = q("SELECT * FROM boost_plans WHERE id=?", (bid,), one=True)
    if not b: abort(404)
    ex("UPDATE boost_plans SET active=? WHERE id=?", (0 if b["active"] else 1, bid)); audit("boost_plan_toggle", "boost_plans", bid)
    return redirect("/admin/boosts")


@app.route("/admin/reviews")
@admin_required
def admin_reviews():
    rows = q("SELECT r.*, l.title, u.full_name owner FROM reviews r LEFT JOIN listings l ON l.id=r.listing_id "
             "LEFT JOIN users u ON u.id=r.owner_id ORDER BY r.id DESC LIMIT 200")
    return render_page(tab_bar("admin", "/admin/reviews") + """
    <h1>Reviews</h1><p class="muted">Reviews only come from tenants who enquired and received a reply. Remove abusive or fake ones.</p>
    <div class="card" style="overflow-x:auto"><table><tr><th>When</th><th>Listing / owner</th><th>Rating</th><th>Review</th><th></th></tr>
      {% for r in rows %}<tr><td>{{ r.created_at[:10] }}</td><td><a href="/listing/{{ r.listing_id }}">{{ r.title }}</a><br><span class="muted">{{ r.owner }}</span></td>
        <td>{{ '★' * r.rating }}</td><td>{{ r.comment or '' }}<div class="muted">{{ r.reviewer_name }}{% if r.viewed %} · viewed in person{% endif %}</div></td>
        <td><form method="post" action="/admin/reviews/{{ r.id }}/delete" onsubmit="return confirm('Delete review?')"><button class="btn sm danger">Delete</button></form></td></tr>
      {% else %}<tr><td colspan="5" class="muted">No reviews yet.</td></tr>{% endfor %}
    </table></div>
    """, rows=rows)


@app.route("/admin/reviews/<int:rid>/delete", methods=["POST"])
@admin_required
def admin_review_delete(rid):
    ex("DELETE FROM reviews WHERE id=?", (rid,)); audit("review_delete", "reviews", rid)
    return redirect("/admin/reviews")


@app.route("/admin/insights")
@admin_required
def admin_insights():
    d = {
        "cities": q("SELECT city, COUNT(*) n, SUM(results=0) zero FROM search_log WHERE city IS NOT NULL AND created_at > datetime('now','-30 days') GROUP BY city ORDER BY n DESC LIMIT 10"),
        "cats": q("SELECT category, COUNT(*) n, ROUND(AVG(max_price),0) budget FROM search_log WHERE category IS NOT NULL AND created_at > datetime('now','-30 days') GROUP BY category ORDER BY n DESC"),
        "gaps": q("SELECT city, category, COUNT(*) n FROM search_log WHERE results=0 AND created_at > datetime('now','-30 days') GROUP BY city, category ORDER BY n DESC LIMIT 10"),
        "signups": q("SELECT strftime('%Y-%W', created_at) wk, COUNT(*) n FROM users WHERE role!='admin' GROUP BY wk ORDER BY wk DESC LIMIT 8"),
        "status": q("SELECT status, COUNT(*) n FROM listings GROUP BY status ORDER BY n DESC"),
        "top": q("SELECT id, title, views, clicks FROM listings WHERE status='active' ORDER BY views+clicks*2 DESC LIMIT 10"),
        "revenue": q("SELECT strftime('%Y-%m', verified_at) m, ROUND(SUM(amount),2) total, COUNT(*) n FROM payments WHERE status='verified' AND verified_at IS NOT NULL GROUP BY m ORDER BY m DESC LIMIT 6"),
        "enq": q("SELECT COUNT(*) c FROM conversations WHERE created_at > datetime('now','-30 days')", one=True)["c"],
        "searches": q("SELECT COUNT(*) c FROM search_log WHERE created_at > datetime('now','-30 days')", one=True)["c"],
        "alerts": q("SELECT COUNT(*) c FROM alerts WHERE active=1", one=True)["c"],
    }
    return render_page(tab_bar("admin", "/admin/insights") + """
    <h1>Insights <span class="muted">(last 30 days)</span></h1>
    <div class="grid">
      <div class="card"><b>{{ d.searches }}</b><div class="muted">filtered searches</div></div>
      <div class="card"><b>{{ d.enq }}</b><div class="muted">tenant enquiries</div></div>
      <div class="card"><b>{{ d.alerts }}</b><div class="muted">active alerts</div></div>
    </div>
    <div class="card"><h2>🔎 Demand gaps — searches with zero results</h2><p class="muted">Recruit owners here first.</p>
      <table><tr><th>City</th><th>Category</th><th>Searches</th></tr>
      {% for r in d.gaps %}<tr><td>{{ r.city or 'any' }}</td><td>{{ r.category or 'any' }}</td><td>{{ r.n }}</td></tr>{% else %}<tr><td colspan="3" class="muted">No gaps yet.</td></tr>{% endfor %}</table></div>
    <div class="card"><h2>Most searched cities</h2><table><tr><th>City</th><th>Searches</th><th>With no results</th></tr>
      {% for r in d.cities %}<tr><td>{{ r.city }}</td><td>{{ r.n }}</td><td>{{ r.zero }}</td></tr>{% else %}<tr><td colspan="3" class="muted">No data.</td></tr>{% endfor %}</table></div>
    <div class="card"><h2>Categories &amp; typical budget</h2><table><tr><th>Category</th><th>Searches</th><th>Avg max price</th></tr>
      {% for r in d.cats %}<tr><td>{{ r.category }}</td><td>{{ r.n }}</td><td>{{ r.budget or '—' }}</td></tr>{% else %}<tr><td colspan="3" class="muted">No data.</td></tr>{% endfor %}</table></div>
    <div class="card"><h2>Top listings</h2><table><tr><th>Listing</th><th>Views</th><th>WhatsApp taps</th></tr>
      {% for r in d.top %}<tr><td><a href="/listing/{{ r.id }}">{{ r.title }}</a></td><td>{{ r.views }}</td><td>{{ r.clicks }}</td></tr>{% else %}<tr><td colspan="3" class="muted">No data.</td></tr>{% endfor %}</table></div>
    <div class="card"><h2>Sign-ups per week</h2><table>{% for r in d.signups %}<tr><td>{{ r.wk }}</td><td>{{ r.n }}</td></tr>{% else %}<tr><td class="muted">No data.</td></tr>{% endfor %}</table></div>
    <div class="card"><h2>Verified revenue (USD)</h2><table>{% for r in d.revenue %}<tr><td>{{ r.m }}</td><td>${{ r.total }}</td><td class="muted">{{ r.n }} payment(s)</td></tr>{% else %}<tr><td class="muted">No payments yet.</td></tr>{% endfor %}</table></div>
    <div class="card"><h2>Listings by status</h2><table>{% for r in d.status %}<tr><td>{{ r.status }}</td><td>{{ r.n }}</td></tr>{% endfor %}</table></div>
    """, d=d)


@app.route("/admin/backup", methods=["GET","POST"])
@admin_required
def admin_backup():
    if request.method == "POST":
        try:
            name = make_backup(); audit("backup_create", "backup", None, {"file": name}); flash(f"Backup created: {name}")
        except Exception as e:
            flash(f"Backup failed: {e}", "error")
        return redirect("/admin/backup")
    return render_page(tab_bar("admin", "/admin/backup") + """
    <h1>Database backups</h1>
    <p class="muted">A backup is made automatically once a day and the newest {{ keep }} are kept in <code>{{ folder }}</code>.
      <b>Download one regularly and store it off the server</b> — if the server disk is lost, so are on-server backups.
      Uploaded photos/documents are not inside the .db file; snapshot the disk for those.</p>
    <form method="post"><button class="btn">Create backup now</button></form>
    <div class="card" style="margin-top:12px"><table><tr><th>File</th><th>Size</th><th></th></tr>
      {% for b in backups %}<tr><td>{{ b.name }}</td><td>{{ b.size_kb }} KB</td><td><a class="btn sm" href="/admin/backup/{{ b.name }}">Download</a></td></tr>
      {% else %}<tr><td colspan="3" class="muted">No backups yet.</td></tr>{% endfor %}</table></div>
    """, backups=list_backups(), keep=pint(os.environ.get("BACKUP_KEEP"), 1, 365) or 7, folder=BACKUP_DIR)


@app.route("/admin/backup/<name>")
@admin_required
def admin_backup_download(name):
    if not re.fullmatch(r"al_\d{8}_\d{6}\.db", name): abort(404)
    audit("backup_download", "backup", None, {"file": name})
    return send_from_directory(BACKUP_DIR, name, as_attachment=True)


# =============================================================
# BOOT
# =============================================================
if not os.environ.get("SECRET_KEY"):
    print("[INFO] SECRET_KEY not set — using a generated key stored in DATA_DIR/.secret_key. "
          "Set SECRET_KEY explicitly on hosts with an ephemeral disk.")

init_db()   # fail loudly: the old version swallowed errors and ran against an empty/broken database

if __name__ == "__main__":
    print("\n▶  http://127.0.0.1:5000")
    print("   Admin login: admin@accommodationlink.co.zw  (password: ADMIN_PASSWORD env var, "
          "or the default Admin@123 — change it under Account)\n")
    port = int(os.environ.get("PORT", 5000))
    app.run(debug=False, host="0.0.0.0", port=port)
