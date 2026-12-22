import os
import re
import json
import time
import html
import smtplib
import urllib.request
import urllib.parse
import urllib.error
import xml.etree.ElementTree as ET

from datetime import datetime, timedelta, timezone
from html.parser import HTMLParser
from email.message import EmailMessage


# ============================================================
# AYARLAR
# ============================================================

BASE_URL = "https://api.github.com"
GEMINI_URL = "https://generativelanguage.googleapis.com/v1beta/models/"

GEMINI_MODEL = os.getenv("GEMINI_MODEL", "gemini-4-hydrogen")
FALLBACK_MODEL = os.getenv("GEMINI_FALLBACK_MODEL", "gemini-3.8-flash")
GEMINI_API_KEY = os.getenv("GEMINI_API_KEY", "")

GITHUB_REPOSITORY = os.getenv("GITHUB_REPOSITORY", "")
GITHUB_TOKEN = os.getenv("GITHUB_TOKEN", "")
GITHUB_OWNER = os.getenv(
    "GITHUB_REPOSITORY_OWNER",
    GITHUB_REPOSITORY.split("/")[0] if "/" in GITHUB_REPOSITORY else ""
)

GMAIL_ADDRESS = os.getenv("GMAIL_ADDRESS", "")
GMAIL_APP_PASSWORD = os.getenv("GMAIL_APP_PASSWORD", "").replace(" ", "")

USER_AGENT = (
    "Mozilla/5.0 (Windows NT 10.0; Win64; x64) "
    "AppleWebKit/537.36 (KHTML, like Gecko) "
    "Chrome/131.0.0.0 Safari/537.36"
)

TIMEOUT = 30
GEMINI_TIMEOUT = 180
MAX_ITEMS = 60
MAX_DESCRIPTION = 200
MAX_SELECTED = 10

TURKEY_TZ = timezone(timedelta(hours=3))
NOW = datetime.now(TURKEY_TZ)
TODAY = NOW.date()
YESTERDAY = NOW - timedelta(hours=24)


# ============================================================
# YARDIMCI FONKSİYONLAR
# ============================================================

def log(message):
    print(message, flush=True)


def clean_text(value):
    if not value:
        return ""

    value = html.unescape(str(value))
    value = re.sub(r"<[^>]+>", " ", value)
    value = re.sub(r"\s+", " ", value)

    return value.strip()


def parse_date(value):
    """
    RSS tarihlerini standart datetime nesnesine dönüştürür.
    """

    if not value:
        return None

    value = value.strip()

    try:
        parsed = datetime.fromisoformat(
            value.replace("Z", "+00:00")
        )

        if parsed.tzinfo is None:
            parsed = parsed.replace(tzinfo=timezone.utc)

        return parsed.astimezone(TURKEY_TZ)

    except (ValueError, TypeError):
        pass

    formats = [
        "%a, %d %b %Y %H:%M:%S %z",
        "%a, %d %b %Y %H:%M %z",
        "%d %b %Y %H:%M:%S %z",
        "%Y-%m-%d %H:%M:%S",
        "%Y-%m-%d"
    ]

    for date_format in formats:
        try:
            parsed = datetime.strptime(value, date_format)

            if parsed.tzinfo is None:
                parsed = parsed.replace(tzinfo=timezone.utc)

            return parsed.astimezone(TURKEY_TZ)

        except ValueError:
            continue

    return None


def format_date(value):
    if isinstance(value, datetime):
        return value.strftime("%d.%m.%Y %H:%M")

    return str(value or "Tarih belirtilmemiş")


def normalize_url(url, base_url=None):
    if not url:
        return ""

    url = html.unescape(url.strip())
    url = urllib.parse.urljoin(base_url or "", url)

    parsed = urllib.parse.urlparse(url)

    if parsed.scheme not in ("http", "https"):
        return ""

    return url


def is_recent(date_value):
    if date_value is None:
        return False

    return YESTERDAY <= date_value <= NOW


def make_request(url, method="GET", data=None, headers=None,
                 timeout=TIMEOUT, retries=2):

    request_headers = {
        "User-Agent": USER_AGENT,
        "Accept": "*/*"
    }

    if headers:
        request_headers.update(headers)

    last_error = None

    for attempt in range(retries + 1):

        try:
            request = urllib.request.Request(
                url,
                data=data,
                headers=request_headers,
                method=method
            )

            with urllib.request.urlopen(
                request,
                timeout=timeout
            ) as response:

                return response.read()

        except Exception as error:
            last_error = error

            log(
                f"İstek hatası ({attempt + 1}/{retries + 1}): "
                f"{str(error)[:250]}"
            )

            if attempt < retries:
                time.sleep(2)

    raise RuntimeError(str(last_error))


def decode_content(data, url):
    """
    Resmî Gazete eski arşivlerinde Windows-1254 kullanılır.
    Diğer sayfalarda UTF-8 denenir.
    """

    if "/eskiler/" in url.lower():
        try:
            return data.decode("windows-1254")
        except UnicodeDecodeError:
            return data.decode("utf-8", errors="replace")

    try:
        return data.decode("utf-8-sig")
    except UnicodeDecodeError:
        return data.decode("windows-1254", errors="replace")


def read_file(filename):
    try:
        with open(filename, "r", encoding="utf-8") as file:
            return [
                line.strip()
                for line in file
                if line.strip()
                and not line.strip().startswith("#")
            ]

    except FileNotFoundError:
        return []

    except Exception as error:
        log(f"{filename} okunamadı: {error}")
        return []


def get_tag_text(element, tag_names):
    """
    RSS ve Atom alanlarını bulur.
    """

    for tag_name in tag_names:

        for element_child in element.iter():

            if element_child.tag.split("}")[-1].lower() == tag_name.lower():

                if element_child.text:
                    return element_child.text.strip()

                href = element_child.attrib.get("href")

                if href:
                    return href

    return ""


def get_item_date(item):
    return parse_date(
        get_tag_text(
            item,
            ["pubDate", "published", "updated", "date", "dc:date"]
        )
    )


def create_item(title, url, date_value, source, description=""):
    title = clean_text(title)
    description = clean_text(description)[:MAX_DESCRIPTION]
    url = normalize_url(url)

    if not title or not url:
        return None

    return {
        "title": title,
        "url": url,
        "date": format_date(date_value),
        "datetime": date_value,
        "source": source,
        "description": description
    }


# ============================================================
# RESMÎ GAZETE HTML PARSER
# ============================================================

class GazetteParser(HTMLParser):

    def __init__(self):
        super().__init__()

        self.depth = 0
        self.target_depth = None
        self.anchor = None
        self.items = []

    def handle_starttag(self, tag, attrs):

        self.depth += 1

        attributes = dict(attrs)

        if tag == "div":

            classes = attributes.get("class", "").split()

            if "fihrist-item" in classes and self.target_depth is None:
                self.target_depth = self.depth

        if (
            tag == "a"
            and self.target_depth is not None
            and self.anchor is None
        ):

            href = attributes.get("href", "")

            if href:
                self.anchor = {
                    "href": href,
                    "text": []
                }

    def handle_data(self, data):

        if self.anchor is not None:
            self.anchor["text"].append(data)

    def handle_endtag(self, tag):

        if tag == "a" and self.anchor is not None:

            title = clean_text(" ".join(self.anchor["text"]))

            title = re.sub(r"^[\s–—-]+", "", title)

            url = normalize_url(
                self.anchor["href"],
                "https://www.resmigazete.gov.tr"
            )

            if title and url:

                self.items.append({
                    "title": title,
                    "url": url
                })

            self.anchor = None

        if (
            tag == "div"
            and self.target_depth == self.depth
        ):
            self.target_depth = None

        self.depth = max(0, self.depth - 1)


# ============================================================
# KAYNAK 1: RESMÎ GAZETE
# ============================================================

def fetch_gazette(items, source_status):

    source_name = "Resmî Gazete"

    log("Resmî Gazete okunuyor...")

    url = (
        "https://www.resmigazete.gov.tr/fihrist?tarih="
        + TODAY.strftime("%Y-%m-%d")
    )

    try:

        data = make_request(url)

        text = decode_content(data, url)

        parser = GazetteParser()
        parser.feed(text)

        count = 0

        for entry in parser.items:

            item = create_item(
                title=entry["title"],
                url=entry["url"],
                date_value=NOW,
                source=source_name
            )

            if item:
                items.append(item)
                count += 1

        source_status[source_name] = f"{count} madde alındı"

        log(f"Resmî Gazete: {count} madde alındı")

    except Exception as error:

        source_status[source_name] = f"Hata: {str(error)[:250]}"

        log(f"Resmî Gazete atlandı: {error}")


# ============================================================
# RSS OKUYUCU
# ============================================================

def parse_rss(data, source_name, limit, base_url=None):

    root = ET.fromstring(data)

    elements = []

    for element in root.iter():

        tag = element.tag.split("}")[-1].lower()

        if tag == "item" or tag == "entry":
            elements.append(element)

    results = []

    for element in elements:

        title = get_tag_text(element, ["title"])

        link = get_tag_text(element, ["link"])

        if not link:

            for child in element.iter():

                if child.tag.split("}")[-1].lower() == "link":

                    link = child.attrib.get("href", "")

                    if link:
                        break

        if not link:
            link = get_tag_text(element, ["guid", "id"])

        description = get_tag_text(
            element,
            ["description", "summary", "content", "encoded"]
        )

        date_value = get_item_date(element)

        if not is_recent(date_value):
            continue

        link = normalize_url(link, base_url)

        if not link or not title:
            continue

        item = create_item(
            title=title,
            url=link,
            date_value=date_value,
            source=source_name,
            description=description
        )

        if item:
            results.append(item)

        if len(results) >= limit:
            break

    return results


# ============================================================
# KAYNAK 2: OGM RSS
# ============================================================

def fetch_ogm(items, source_status):

    source_name = "OGM - Millî Eğitim Bakanlığı"

    log("OGM duyuru ve haberleri okunuyor...")

    url = (
        "https://ogm.meb.gov.tr/"
        "meb_iys_dosyalar/xml/rss_duyurular.xml"
    )

    try:

        data = make_request(url)

        results = parse_rss(
            data,
            source_name,
            limit=15,
            base_url="https://ogm.meb.gov.tr"
        )

        items.extend(results)

        source_status[source_name] = (
            f"{len(results)} madde alındı"
        )

        log(f"OGM: {len(results)} madde alındı")

    except Exception as error:

        source_status[source_name] = f"Hata: {str(error)[:250]}"

        log(f"OGM RSS atlandı: {error}")


# ============================================================
# KAYNAK 3: GOOGLE HABERLER
# ============================================================

def fetch_google_news(items, interests, source_status):

    source_name = "Google Haberler"

    log("Google Haberler kaynakları okunuyor...")

    total = 0
    errors = []

    for interest in interests:

        query = urllib.parse.quote_plus(interest)

        url = (
            "https://news.google.com/rss/search?q="
            + query
            + "+when:1d&hl=tr&gl=TR&ceid=TR:tr"
        )

        try:

            data = make_request(url)

            results = parse_rss(
                data,
                source_name,
                limit=5
            )

            items.extend(results)

            total += len(results)

            log(
                f"Google Haberler [{interest}]: "
                f"{len(results)} madde"
            )

        except Exception as error:

            errors.append(
                f"{interest}: {str(error)[:150]}"
            )

            log(
                f"Google Haberler araması atlandı: "
                f"{interest} - {error}"
            )

    if errors:
        source_status[source_name] = (
            f"{total} madde alındı. Hatalar: "
            + " | ".join(errors)
        )
    else:
        source_status[source_name] = f"{total} madde alındı"

    log(f"Google Haberler toplam: {total} madde")


# ============================================================
# KAYNAK 4: EK RSS KAYNAKLARI
# ============================================================

def fetch_extra_rss(items, feeds, source_status):

    if not feeds:
        log("Ek RSS kaynağı bulunamadı; bu adım atlanıyor.")
        return

    log("Ek RSS kaynakları okunuyor...")

    for feed_url in feeds:

        source_name = feed_url

        try:

            data = make_request(feed_url)

            results = parse_rss(
                data,
                source_name,
                limit=10,
                base_url=feed_url
            )

            items.extend(results)

            source_status[source_name] = (
                f"{len(results)} madde alındı"
            )

            log(
                f"Ek RSS [{feed_url}]: "
                f"{len(results)} madde alındı"
            )

        except Exception as error:

            source_status[source_name] = (
                f"Hata: {str(error)[:250]}"
            )

            log(f"Ek RSS atlandı: {feed_url} - {error}")


# ============================================================
# DAHA ÖNCE YAYIMLANAN HABERLERİ KONTROL ET
# ============================================================

def get_previous_links():

    log("Önceki 7 GitHub issue kontrol ediliyor...")

    url = (
        f"{BASE_URL}/repos/{GITHUB_REPOSITORY}"
        "/issues?state=all&per_page=7"
    )

    headers = {
        "Authorization": f"Bearer {GITHUB_TOKEN}",
        "Accept": "application/vnd.github+json",
        "X-GitHub-Api-Version": "2022-11-28"
    }

    try:

        data = make_request(
            url,
            headers=headers
        )

        issues = json.loads(data.decode("utf-8"))

        previous_links = set()

        url_pattern = re.compile(
            r"https?://[^\s<>\"']+",
            re.IGNORECASE
        )

        for issue in issues:

            body = issue.get("body") or ""

            found_links = url_pattern.findall(body)

            for link in found_links:

                link = html.unescape(link)

                link = link.rstrip(".,;:!?)]}")

                previous_links.add(link)

        log(
            f"Önceki issue'lardan "
            f"{len(previous_links)} bağlantı bulundu"
        )

        return previous_links, None

    except Exception as error:

        log(f"Önceki issue kontrolünde hata: {error}")

        return set(), str(error)


# ============================================================
# VERİLERİ TEKİLLEŞTİR
# ============================================================

def deduplicate_items(items, previous_links):

    unique_items = []
    seen = set()

    for item in items:

        url = item["url"]

        if url in seen:
            continue

        seen.add(url)

        if url in previous_links:
            continue

        unique_items.append(item)

    # En yeni haberler önce.
    unique_items.sort(
        key=lambda x: x["datetime"] or datetime.min.replace(
            tzinfo=TURKEY_TZ
        ),
        reverse=True
    )

    unique_items = unique_items[:MAX_ITEMS]

    for index, item in enumerate(unique_items, start=1):
        item["number"] = index

    log(
        f"Tekilleştirme tamamlandı: "
        f"{len(unique_items)} yeni madde"
    )

    return unique_items


# ============================================================
# GEMINI API
# ============================================================

class GeminiError(Exception):
    pass


def extract_gemini_text(response):

    candidates = response.get("candidates", [])

    if not candidates:
        raise GeminiError("Gemini boş cevap döndürdü.")

    parts = (
        candidates[0]
        .get("content", {})
        .get("parts", [])
    )

    texts = [
        part["text"]
        for part in parts
        if isinstance(part, dict) and "text" in part
    ]

    if not texts:
        raise GeminiError("Gemini cevabında metin bulunamadı.")

    return "\n".join(texts).strip()


def call_gemini_once(prompt, model):

    url = (
        GEMINI_URL
        + urllib.parse.quote(model, safe="")
        + ":generateContent"
    )

    payload = {
        "contents": [
            {
                "parts": [
                    {
                        "text": prompt
                    }
                ]
            }
        ]
    }

    data = json.dumps(
        payload,
        ensure_ascii=False
    ).encode("utf-8")

    headers = {
        "x-goog-api-key": GEMINI_API_KEY,
        "Content-Type": "application/json"
    }

    response_data = make_request(
        url,
        method="POST",
        data=data,
        headers=headers,
        timeout=GEMINI_TIMEOUT,
        retries=0
    )

    response = json.loads(
        response_data.decode("utf-8")
    )

    return extract_gemini_text(response)


def call_gemini(prompt, task_name):

    if not GEMINI_API_KEY:
        raise GeminiError(
            "GEMINI_API_KEY ortam değişkeni bulunamadı."
        )

    models = [
        GEMINI_MODEL,
        FALLBACK_MODEL
    ]

    errors = []

    for model_index, model in enumerate(models):

        attempts = 3 if model_index == 0 else 1

        for attempt in range(attempts):

            log(
                f"Gemini {task_name}: {model} "
                f"(deneme {attempt + 1}/{attempts})"
            )

            try:

                result = call_gemini_once(
                    prompt,
                    model
                )

                log(
                    f"Gemini {task_name} tamamlandı. "
                    f"Kullanılan model: {model}"
                )

                return result, model

            except Exception as error:

                error_message = (
                    f"{model}, deneme {attempt + 1}: "
                    f"{str(error)[:300]}"
                )

                errors.append(error_message)

                log(
                    f"Gemini hatası: {error_message}"
                )

                if attempt < attempts - 1:

                    log("20 saniye bekleniyor...")

                    time.sleep(20)

        if model_index == 0:
            log(
                f"Ana model başarısız. "
                f"Yedek modele geçiliyor: {FALLBACK_MODEL}"
            )

    raise GeminiError(
        "Gemini'ye ulaşılamadı.\n"
        + "\n".join(errors)
    )


# ============================================================
# GEMINI 1: HABER SEÇİMİ
# ============================================================

def select_news(items, interests):

    log("Gemini haber seçimi yapıyor...")

    news_data = []

    for item in items:

        news_data.append({
            "numara": item["number"],
            "baslik": item["title"],
            "kaynak": item["source"],
            "tarih": item["date"],
            "kisa_aciklama": item["description"]
        })

    prompt = f"""
Sen deneyimli bir eğitim politikaları araştırmacısı ve
haber editörüsün.

Görevin, aşağıdaki ilgi alanlarına göre günlük bülten için
en önemli ve en ilgili haberleri seçmektir.

İLGİ ALANLARI:
{json.dumps(interests, ensure_ascii=False, indent=2)}

HABER LİSTESİ:
{json.dumps(news_data, ensure_ascii=False, indent=2)}

SEÇİM İLKELERİ:

1. Her ilgi alanı için en fazla 3 haber seç.
2. Toplam seçilen haber sayısı en fazla 10 olsun.
3. Her haber yalnızca bir ilgi alanında yer alsın.
4. Eğitim politikası, mevzuat, uygulama değişikliği,
   öğretmen politikası, sınav sistemi ve kurumsal gelişmeler
   gibi konulara öncelik ver.
5. Akademik, uluslararası ve politika düzeyinde önemli
   gelişmeleri de dikkate al.
6. Sadece başlığı benzer olduğu için bir haberi seçme.
   Gerçekten ilgili ve anlamlı olmasına dikkat et.
7. Önemsiz, reklam niteliğindeki veya ilgisiz haberleri seçme.
8. Haber listesinde bulunmayan hiçbir haber uydurma.
9. Yalnızca listede verilen numaraları kullan.
10. Aynı numarayı birden fazla ilgi alanında kullanma.
11. Her ilgi alanını sonuçta mutlaka göster.
    Haber seçilmeyen alanların maddeler listesi boş olsun.

YANIT FORMATI:

Yalnızca geçerli JSON döndür.
Markdown kod bloğu, açıklama veya başka metin ekleme.

[
  {{
    "ilgi_alani": "İlgi alanının adı",
    "maddeler": [1, 3]
  }}
]
"""

    result, model = call_gemini(
        prompt,
        "haber seçimi"
    )

    match = re.search(
        r"\[[\s\S]*\]",
        result
    )

    if not match:
        raise GeminiError(
            "Gemini seçim cevabında JSON dizisi bulunamadı."
        )

    try:

        selection = json.loads(match.group(0))

    except json.JSONDecodeError as error:

        raise GeminiError(
            f"Gemini JSON cevabı okunamadı: {error}"
        )

    if not isinstance(selection, list):
        raise GeminiError(
            "Gemini seçim sonucu liste değil."
        )

    valid_numbers = {
        item["number"]
        for item in items
    }

    valid_interests = set(interests)

    selected_numbers = set()
    clean_selection = []

    for group in selection:

        if not isinstance(group, dict):
            continue

        interest = group.get("ilgi_alani")
        numbers = group.get("maddeler", [])

        if interest not in valid_interests:
            continue

        if not isinstance(numbers, list):
            continue

        valid_group = []

        for number in numbers:

            if (
                isinstance(number, int)
                and not isinstance(number, bool)
                and number in valid_numbers
                and number not in selected_numbers
                and len(valid_group) < 3
                and len(selected_numbers) < MAX_SELECTED
            ):

                valid_group.append(number)
                selected_numbers.add(number)

        clean_selection.append({
            "ilgi_alani": interest,
            "maddeler": valid_group
        })

    # Eksik ilgi alanlarını boş gruplarla tamamla.
    existing = {
        group["ilgi_alani"]
        for group in clean_selection
    }

    for interest in interests:

        if interest not in existing:

            clean_selection.append({
                "ilgi_alani": interest,
                "maddeler": []
            })

    log(
        f"Gemini {len(selected_numbers)} haber seçti."
    )

    return clean_selection, model


# ============================================================
# HABER SAYFALARININ İÇERİĞİNİ GETİR
# ============================================================

class TextExtractor(HTMLParser):

    def __init__(self):

        super().__init__()

        self.parts = []
        self.skip_depth = 0

        self.skip_tags = {
            "script",
            "style",
            "noscript",
            "svg",
            "iframe",
            "nav",
            "footer"
        }

    def handle_starttag(self, tag, attrs):

        if tag in self.skip_tags:
            self.skip_depth += 1

        elif tag in ("p", "div", "br", "h1", "h2", "h3", "li"):
            self.parts.append(" ")

    def handle_endtag(self, tag):

        if tag in self.skip_tags and self.skip_depth > 0:
            self.skip_depth -= 1

        elif tag in ("p", "div", "br", "h1", "h2", "h3", "li"):
            self.parts.append(" ")

    def handle_data(self, data):

        if self.skip_depth == 0:
            self.parts.append(data)


def fetch_article_content(item):

    url = item["url"]

    try:

        data = make_request(url)

        page = decode_content(data, url)

        extractor = TextExtractor()
        extractor.feed(page)

        text = clean_text(
            " ".join(extractor.parts)
        )

        return text[:1500]

    except Exception as error:

        log(
            f"Sayfa içeriği alınamadı: "
            f"{item['title']} - {error}"
        )

        return item["description"] or item["title"]


# ============================================================
# GEMINI 2: BÜLTENİ YAZ
# ============================================================

def write_bulletin(selection, items, interests):

    log("Seçilen haberlerin içerikleri getiriliyor...")

    item_lookup = {
        item["number"]: item
        for item in items
    }

    selected_groups = []

    for group in selection:

        group_articles = []

        for number in group["maddeler"]:

            item = item_lookup.get(number)

            if not item:
                continue

            content = fetch_article_content(item)

            group_articles.append({
                "baslik": item["title"],
                "baglanti": item["url"],
                "kaynak": item["source"],
                "tarih": item["date"],
                "icerik": content
            })

        selected_groups.append({
            "ilgi_alani": group["ilgi_alani"],
            "maddeler": group_articles
        })

    total_selected = sum(
        len(group["maddeler"])
        for group in selected_groups
    )

    if total_selected == 0:

        log("Seçilen haber bulunmadı. Özet çağrısı yapılmayacak.")

        lines = []

        for interest in interests:

            lines.append(f"### {interest}")
            lines.append("")
            lines.append("Bugün yeni bir şey yok.")
            lines.append("")

        return "\n".join(lines), selected_groups, None

    log("Gemini günlük bülteni yazıyor...")

    prompt = f"""
Sen deneyimli bir eğitim politikaları editörüsün.

Aşağıdaki seçilmiş haberleri kullanarak Türkçe bir günlük
eğitim politikaları bülteni hazırla.

İLGİ ALANLARI:
{json.dumps(interests, ensure_ascii=False)}

SEÇİLEN HABERLER VE İÇERİKLER:
{json.dumps(selected_groups, ensure_ascii=False, indent=2)}

YAZIM KURALLARI:

1. Bülten tamamen Türkçe olsun.
2. Her ilgi alanı için aşağıdaki biçimde bir ara başlık kullan:

### İlgi alanı

3. Her haber şu biçimde yazılsın:

**[Haber başlığı](haber bağlantısı)** Kaynak adı · tarih

Altında 2-3 cümlelik açıklayıcı bir özet yer alsın.

4. Her haberin son cümlesi, bu gelişmenin okuyucunun
   mesleki görevleri, eğitim politikaları araştırmaları,
   karar alma süreçleri veya ilgi alanları açısından
   neden önemli olduğunu açıklasın.

5. Özetler haberin temel gelişmesini, varsa alınan kararı,
   değişikliği veya önemli sonucu açıklasın.

6. Yabancı dildeki haberleri anlamını koruyarak Türkçe özetle.

7. Yalnızca sana verilen haber başlıklarına, bağlantılara
   ve içerik metinlerine dayan. Bilgi, tarih, karar,
   kişi, kurum veya istatistik uydurma.

8. Başlıkları ve bağlantıları aynen koru.
   Başlıkları yeniden yazma veya bağlantıları değiştirme.

9. İçeriği olmayan ilgi alanlarında tam olarak şu cümleyi yaz:

Bugün yeni bir şey yok.

10. Gereksiz giriş, sonuç, genel değerlendirme veya
    haber listesi dışında yeni başlık ekleme.

11. Dili doğal, akıcı, profesyonel ve analitik tut.
    Yapay ve tekrarlayan ifadeler kullanma.

12. Her haberin son cümlesinde okuyucu açısından
    somut önemi açıkça belirt.

Yalnızca Markdown biçimindeki bülteni döndür.
"""

    bulletin, model = call_gemini(
        prompt,
        "bülten yazımı"
    )

    return bulletin, selected_groups, model


# ============================================================
# KAYNAK DURUMU RAPORU
# ============================================================

def create_source_report(source_status):

    lines = [
        "## Kaynak durumu",
        ""
    ]

    for source, status in source_status.items():

        lines.append(
            f"- **{source}:** {status}"
        )

    return "\n".join(lines)


def create_headline_report(items, limit=20):

    lines = [
        "## Toplanan başlıklar",
        ""
    ]

    for item in items[:limit]:

        lines.append(
            f"- [{item['title']}]({item['url']}) "
            f"({item['source']})"
        )

    if not items:
        lines.append("- Hiçbir başlık toplanamadı.")

    return "\n".join(lines)


# ============================================================
# GITHUB ISSUE OLUŞTUR
# ============================================================

def create_github_issue(title, body):

    if not GITHUB_REPOSITORY:
        raise RuntimeError(
            "GITHUB_REPOSITORY bulunamadı."
        )

    if not GITHUB_TOKEN:
        raise RuntimeError(
            "GITHUB_TOKEN bulunamadı."
        )

    url = (
        f"{BASE_URL}/repos/{GITHUB_REPOSITORY}/issues"
    )

    payload = {
        "title": title,
        "body": body,
        "assignees": [GITHUB_OWNER] if GITHUB_OWNER else []
    }

    data = json.dumps(
        payload,
        ensure_ascii=False
    ).encode("utf-8")

    headers = {
        "Authorization": f"Bearer {GITHUB_TOKEN}",
        "Accept": "application/vnd.github+json",
        "X-GitHub-Api-Version": "2022-11-28",
        "Content-Type": "application/json"
    }

    log("GitHub üzerinde günlük bülten issue'su açılıyor...")

    response_data = make_request(
        url,
        method="POST",
        data=data,
        headers=headers
    )

    response = json.loads(
        response_data.decode("utf-8")
    )

    issue_url = response.get("html_url")

    if not issue_url:
        raise RuntimeError(
            "GitHub issue oluşturuldu ancak bağlantısı alınamadı."
        )

    log(f"GitHub issue oluşturuldu: {issue_url}")

    return issue_url


# ============================================================
# E-POSTA GÖNDER
# ============================================================

def markdown_to_html(markdown_text):

    """
    Basit Markdown -> HTML dönüştürücü.
    Harici paket kullanılmaz.
    """

    escaped = html.escape(markdown_text)

    escaped = re.sub(
        r"\*\*(.*?)\*\*",
        r"<strong>\1</strong>",
        escaped
    )

    escaped = re.sub(
        r"\[([^\]]+)\]\((https?://[^)]+)\)",
        r'<a href="\2">\1</a>',
        escaped
    )

    lines = escaped.splitlines()

    output = []
    in_list = False

    for line in lines:

        if line.startswith("### "):

            if in_list:
                output.append("</ul>")
                in_list = False

            output.append(
                "<h3>" + line[4:] + "</h3>"
            )

        elif line.startswith("- "):

            if not in_list:
                output.append("<ul>")
                in_list = True

            output.append(
                "<li>" + line[2:] + "</li>"
            )

        elif not line.strip():

            if in_list:
                output.append("</ul>")
                in_list = False

        else:

            if in_list:
                output.append("</ul>")
                in_list = False

            output.append(
                "<p>" + line + "</p>"
            )

    if in_list:
        output.append("</ul>")

    return "\n".join(output)


def send_email(bulletin, issue_url):

    if not GMAIL_ADDRESS or not GMAIL_APP_PASSWORD:

        log(
            "Gmail ayarları bulunamadı. "
            "E-posta gönderimi atlanıyor."
        )

        return

    log("Günlük bülten Gmail üzerinden gönderiliyor...")

    try:

        subject = (
            "Günlük Eğitim Politikaları Bülteni - "
            + TODAY.strftime("%d.%m.%Y")
        )

        plain_text = (
            bulletin
            + "\n\n"
            + "GitHub issue: "
            + issue_url
        )

        html_body = (
            "<html><body>"
            "<div style='font-family:Arial,sans-serif;"
            "line-height:1.6;max-width:800px;'>"
            + markdown_to_html(bulletin)
            + "<hr>"
            + "<p><strong>GitHub bülteni:</strong> "
            + f"<a href='{html.escape(issue_url, quote=True)}'>"
            + "Günlük bülteni görüntüle</a></p>"
            + "</div></body></html>"
        )

        message = EmailMessage()

        message["Subject"] = subject
        message["From"] = GMAIL_ADDRESS
        message["To"] = GMAIL_ADDRESS

        message.set_content(plain_text)

        message.add_alternative(
            html_body,
            subtype="html"
        )

        with smtplib.SMTP_SSL(
            "smtp.gmail.com",
            465,
            timeout=30
        ) as server:

            server.login(
                GMAIL_ADDRESS,
                GMAIL_APP_PASSWORD
            )

            server.send_message(message)

        log("E-posta başarıyla gönderildi.")

    except Exception as error:

        log(
            f"E-posta gönderilemedi. "
            f"İşlem devam ediyor: {error}"
        )


# ============================================================
# ANA İŞ AKIŞI
# ============================================================

def main():

    log("=" * 55)
    log("GECE AJANI BAŞLATILDI")
    log(f"Tarih: {NOW.strftime('%d.%m.%Y %H:%M:%S')} (TR)")
    log("=" * 55)

    source_status = {}

    # 1. İlgi alanlarını oku.

    log("İlgi alanları okunuyor...")

    interests = read_file("ilgi_alanlari.txt")

    if not interests:

        raise RuntimeError(
            "ilgi_alanlari.txt bulunamadı veya boş."
        )

    log(f"{len(interests)} ilgi alanı yüklendi.")

    # 2. Kaynak adreslerini oku.

    feeds = read_file("kaynaklar.txt")

    log(f"{len(feeds)} ek RSS kaynağı bulundu.")

    # 3. Haberleri topla.

    items = []

    fetch_gazette(items, source_status)

    fetch_ogm(items, source_status)

    fetch_google_news(
        items,
        interests,
        source_status
    )

    fetch_extra_rss(
        items,
        feeds,
        source_status
    )

    log(f"Toplam {len(items)} ham haber toplandı.")

    # 4. Önceki issue bağlantılarını kontrol et.

    previous_links, history_error = get_previous_links()

    if history_error:

        source_status["Önceki issue kontrolü"] = (
            f"Hata: {history_error[:250]}. "
            "Tekrar kontrolü yapılamadı."
        )

    else:

        source_status["Önceki issue kontrolü"] = (
            "Başarılı - son 7 issue kontrol edildi."
        )

    # 5. Tekilleştir ve en fazla 60 haber tut.

    items = deduplicate_items(
        items,
        previous_links
    )

    log(
        f"Gemini'ye gönderilecek haber sayısı: "
        f"{len(items)}"
    )

    # 6. Gemini seçim ve özet aşamaları.

    bulletin = None
    selected_groups = []
    used_models = []
    gemini_failure = None

    try:

        if not GEMINI_API_KEY:

            raise GeminiError(
                "GEMINI_API_KEY bulunamadı."
            )

        if not items:

            log(
                "Yeni haber bulunamadı. "
                "Gemini çağrısı yapılmayacak."
            )

            bulletin = "\n\n".join(
                f"### {interest}\n\nBugün yeni bir şey yok."
                for interest in interests
            )

        else:

            # İlk Gemini çağrısı: seçim.

            selection, selection_model = select_news(
                items,
                interests
            )

            used_models.append(
                f"Seçim: {selection_model}"
            )

            # İki Gemini işlemi arasında en az 5 saniye.

            log(
                "Gemini seçiminden sonra 5 saniye bekleniyor..."
            )

            time.sleep(5)

            # İkinci Gemini çağrısı: özet.

            bulletin, selected_groups, summary_model = (
                write_bulletin(
                    selection,
                    items,
                    interests
                )
            )

            if summary_model:
                used_models.append(
                    f"Özet: {summary_model}"
                )

    except Exception as error:

        gemini_failure = str(error)

        log(
            f"Gemini işlemi başarısız: {gemini_failure}"
        )

    # 7. Başlık ve issue içeriğini hazırla.

    date_title = TODAY.strftime("%d.%m.%Y")

    if gemini_failure:

        issue_title = (
            f"Gemini'ye ulaşılamadı - {date_title}"
        )

        body = (
            "# Gemini'ye ulaşılamadı\n\n"
            "Günlük bülten oluşturulamadı.\n\n"
            "## Hata mesajı\n\n"
            f"```text\n{gemini_failure[:4000]}\n```\n\n"
        )

        if used_models:

            body += (
                "## Kullanılan modeller\n\n"
                + "\n".join(
                    f"- {model}"
                    for model in used_models
                )
                + "\n\n"
            )

        body += (
            create_source_report(source_status)
            + "\n\n"
            + create_headline_report(items, 20)
        )

    else:

        issue_title = (
            f"Günlük bülten - {date_title}"
        )

        body = (
            "# Günlük Eğitim Politikaları Bülteni\n\n"
            f"**Tarih:** {date_title}\n\n"
            + bulletin
            + "\n\n"
            + create_source_report(source_status)
        )

        if used_models:

            body += (
                "\n\n## Kullanılan Gemini modelleri\n\n"
                + "\n".join(
                    f"- {model}"
                    for model in used_models
                )
            )

    # 8. GitHub issue oluştur.

    issue_url = None

    try:

        issue_url = create_github_issue(
            issue_title,
            body
        )

    except Exception as error:

        log(
            f"GitHub issue oluşturulamadı: {error}"
        )

        # Issue oluşturulamazsa e-posta gönderilmez.
        # Böylece geçersiz bir issue bağlantısı paylaşılmaz.

    # 9. E-postayı gönder.

    if issue_url and not gemini_failure:

        send_email(
            bulletin,
            issue_url
        )

    elif issue_url and gemini_failure:

        log(
            "Gemini başarısız olduğu için "
            "normal bülten e-postası gönderilmiyor."
        )

    log("=" * 55)
    log("GECE AJANI TAMAMLANDI")
    log("=" * 55)


if __name__ == "__main__":

    try:

        main()

    except Exception as error:

        log("=" * 55)
        log(f"KRİTİK HATA: {error}")
        log("=" * 55)

        raise
