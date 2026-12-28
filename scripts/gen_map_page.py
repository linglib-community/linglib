#!/usr/bin/env python3
"""Write the front page of `/docs/`, a relief map of the library over the list of its subjects, and
the page of each subject and each language.

A subject is a directory of a theory area, `Linglib/Semantics/Degree/`. On the map it is a hill
in the color of its area: the more files it has the wider, and the more studies import it the
higher. A triangle is a study, beside the least common subject it imports; a study that imports no
subject is in the list of papers and the search only. The subjects are listed under the map, with
the files that lie directly in an area, and after them the languages.

Where a subject stands is kept in `docs_page/map.json`, so the map looks the same from build to
build while its hills grow. A subject that is not in the file is put in the free place nearest the
subject of its area that it shares most studies with; `--save` records the places of all of them.

Everything is read from the sources and `references.bib`. In a composed site, one that has
doc-gen4's output, a link to a page that is not there fails the run.

Usage, from the repository root:

    python3 scripts/gen_map_page.py --out SITE    # SITE/docs/ is written
    python3 scripts/gen_map_page.py --save        # record the places of the subjects
"""

import argparse
import html
import json
import math
import posixpath
import re
import sys
from collections import Counter, defaultdict
from pathlib import Path

import gen_bibliography_page as gb
import gen_docs_pages as gd
import site_shell

ROOT = Path(__file__).resolve().parent.parent
PAGE = ROOT / "scripts" / "docs_page"
PLACES = PAGE / "map.json"
AREAS = ("Semantics", "Syntax", "Phonology", "Morphology", "Pragmatics", "Discourse", "Processing",
         "Logic")
# The directories of `Languages/` that hold languages, and those that hold varieties of one.
FAMILIES = ("Bantu", "Mayan", "Romance", "Slavic")
VARIETIES = ("Arabic", "Dargwa", "Greek")
STEP = 4                                   # the grid the heights are computed on
SHORE = 0.55                               # the height of the coast
CONTOURS = (2, 5, 10, 20, 40)              # a contour line at each of these numbers of studies
CHAR, LINE = 6.9, 22                       # the width of a letter and the height of a name
SPREAD = 1.25                              # hills are wider than they are deep, as names are


def esc(s):
    return html.escape(s, quote=True)


def words(name):
    """`ArgumentStructure` as `Argument structure`, leaving an acronym as it is."""
    first, *rest = re.sub(r"(?<=[a-z])(?=[A-Z])", " ", name).split(" ")
    return " ".join([first] + [w if w.isupper() else w.lower() for w in rest])


def language(name):
    return {"HindiUrdu": "Hindi-Urdu"}.get(name) or re.sub(r"(?<=[a-z])(?=[A-Z])", " ", name)


def title(path):
    """The first heading of a file's module docstring, or the file's name."""
    doc = re.search(r"/-!(.*?)-/", path.read_text(encoding="utf-8"), re.S)
    head = re.search(r"^#\s+(.+)", doc.group(1), re.M) if doc else None
    return re.sub(r"[*`]", "", head.group(1)).strip() if head else path.stem


def imports(path):
    return re.findall(r"^(?:public )?(?:meta )?import (\S+)", path.read_text(encoding="utf-8"), re.M)


class Study:
    """A study: its citation, its title, and the subjects and languages it imports."""

    def __init__(self, path, bib, subjects, languages):
        text = path.read_text(encoding="utf-8")
        self.name, self.href = path.stem, f"Studies/{path.stem}.html"
        keys = [k for k in dict.fromkeys(re.findall(r"\[([\w-]+)\]", text))
                if k in bib and gd.match_study(k, {path.stem})]
        if keys:
            key = min(keys, key=len)
            year = re.search(r"\d{4}[a-z]?", key)
            self.label = gd.bib_label(bib[key], year.group(0) if year else bib[key].get("year", ""))
            self.title = gb.tex_text(bib[key].get("title", ""))
        else:
            self.label = re.sub(r"(?<=[a-z])(?=[A-Z\d])", " ", path.stem)
            self.title = re.sub(r"^.*?\(\d{4}\w?\):\s*", "", title(path))
        used = {tuple(m.split(".")[1:]) for m in imports(path) if m.startswith("Linglib.")}
        self.subjects = {"/".join(m[:2]) for m in used} & set(subjects)
        self.languages = {lang for lang in languages
                          if any(("Languages", *lang.split("/")) == m[:lang.count("/") + 2] for m in used)}


class Library:
    def __init__(self):
        lib = ROOT / "Linglib"
        self.subjects = {f"{a}/{d.name}": sorted(d.rglob("*.lean"))
                         for a in AREAS for d in sorted((lib / a).iterdir()) if d.is_dir()}
        # A file beside a directory of its name belongs to that subject.
        self.loose = {a: [] for a in AREAS}
        for a in AREAS:
            for p in sorted((lib / a).glob("*.lean")):
                self.subjects.get(f"{a}/{p.stem}", self.loose[a]).append(p)
        self.languages = {}
        for d in sorted((lib / "Languages").iterdir()):
            for x in ([d] if d.is_dir() else []) + (
                    [y for y in sorted(d.iterdir()) if y.is_dir()] if d.name in FAMILIES + VARIETIES else []):
                self.languages[x.relative_to(lib / "Languages").as_posix()] = sorted(x.rglob("*.lean"))
        bib = {k: f for _, k, f in gb.parse_bib(gb.BIB.read_text(encoding="utf-8"))}
        self.studies = [Study(p, bib, self.subjects, self.languages)
                        for p in sorted((ROOT / "Studies").glob("*.lean"))]
        self.users = defaultdict(list)
        for s in self.studies:
            for x in s.subjects:
                self.users[x].append(s)
            for x in s.languages:
                self.users["Languages/" + x].append(s)

    def shared(self, subject):
        """The other subjects its studies import, by how many of them do."""
        return Counter(x for s in self.users[subject] for x in s.subjects if x != subject)


# ---------------------------------------------------------------- the map


def half_width(subject):
    return len(words(subject.split("/")[1])) * CHAR / 2 + 7


def places(lib):
    """The place of each subject: the recorded one, or the free one nearest its closest kin."""
    kept = {s: tuple(p) for s, p in json.loads(PLACES.read_text(encoding="utf-8")).items()
            if s in lib.subjects}
    for s in sorted(set(lib.subjects) - set(kept)):
        area = [x for x in kept if x.split("/")[0] == s.split("/")[0]] or list(kept)
        near = [x for x, _ in sorted(lib.shared(s).items(), key=lambda kv: (-kv[1], kv[0])) if x in area]
        x0, y0 = kept[near[0]] if near else (sum(kept[x][i] for x in area) / len(area) for i in (0, 1))
        free = ((x, y) for x in range(40, 1160, 5) for y in range(30, 900, 5)
                if all(abs(x - p) > half_width(s) + half_width(t) or abs(y - q) > LINE + 8
                       for t, (p, q) in kept.items()))
        kept[s] = min(free, key=lambda p: (math.hypot(p[0] - x0, (p[1] - y0) * 1.6), p))
    return kept


def level(studies):
    return math.log2(2 + studies)


class Relief:
    """The heights on a grid: at each point the hills together, and the hills of each area."""

    def __init__(self, lib, at):
        self.w = int(max(x + half_width(s) for s, (x, _) in at.items()) + 60) // STEP + 1
        self.h = int(max(y for _, y in at.values()) + 70) // STEP + 1
        q = 4
        self.of = [[0.0] * (self.w * self.h) for _ in AREAS]
        for s, (x, y) in at.items():
            field = self.of[AREAS.index(s.split("/")[0])]
            top = level(len(lib.users[s])) + 0.35
            r = (20 + 6.2 * math.sqrt(len(lib.subjects[s]))) / math.sqrt(2 * math.log(top / SHORE))
            # The hill, and a low plain that keeps the whole name on land.
            plain = SHORE * 1.45
            flat = math.sqrt(2 * math.log(plain / SHORE))
            for height, rx, ry in ((top, r * SPREAD, r), (plain, (half_width(s) + 9) / flat, 20 / flat)):
                reach = math.sqrt(2 * math.log(height / 0.02))
                for j in range(max(0, int((y - reach * ry) / STEP)),
                               min(self.h, int((y + reach * ry) / STEP) + 2)):
                    dy = ((j * STEP - y) / ry) ** 2
                    for i in range(max(0, int((x - reach * rx) / STEP)),
                                   min(self.w, int((x + reach * rx) / STEP) + 2)):
                        v = height * math.exp(-(((i * STEP - x) / rx) ** 2 + dy) / 2)
                        field[j * self.w + i] += v ** q
        self.all = [sum(f[k] for f in self.of) ** (1 / q) for k in range(self.w * self.h)]
        self.of = [[v ** (1 / q) for v in f] for f in self.of]

    def area(self, a):
        """How far the hills of an area stand over those of the others."""
        rest = [f for b, f in enumerate(self.of) if b != a]
        return [v - max(f[k] for f in rest) for k, v in enumerate(self.of[a])]

    def index(self, x, y):
        return round(y / STEP) * self.w + round(x / STEP)

    def outline(self, z):
        """The closed curves where `z`, taken as negative at the edge of the grid, is zero, as an SVG
        path: marching squares, each curve followed from side to side of the squares."""
        w, h = self.w, self.h

        def val(i, j):
            return z[j * w + i] if 0 < i < w - 1 and 0 < j < h - 1 else -1.0

        def cut(a, b):
            (i, j), (k, m) = a, b
            t = val(i, j) / (val(i, j) - val(k, m))
            return (i + (k - i) * t) * STEP, (j + (m - j) * t) * STEP

        nxt = {}
        for j in range(h - 1):
            row = [val(i, j) > 0 for i in range(w)]
            low = [val(i, j + 1) > 0 for i in range(w)]
            for i in range(w - 1):
                corners = (row[i], row[i + 1], low[i + 1], low[i])
                if all(corners) or not any(corners):
                    continue
                pts = ((i, j), (i + 1, j), (i + 1, j + 1), (i, j + 1))
                enter = [n for n in range(4) if not corners[n] and corners[(n + 1) % 4]]
                leave = [n for n in range(4) if corners[n] and not corners[(n + 1) % 4]]
                for n in enter:
                    # Land is kept on one side: leave by the next side where it ends.
                    m = min(leave, key=lambda k: (k - n) % 4)
                    a, b = pts[n], pts[(n + 1) % 4]
                    c, d = pts[m], pts[(m + 1) % 4]
                    nxt[(min(a, b), max(a, b))] = (min(c, d), max(c, d))
        out = []
        while nxt:
            start, side = next(iter(nxt.items()))
            curve = [start]
            del nxt[start]
            while side != start:
                curve.append(side)
                side = nxt.pop(side)
            if len(curve) >= 14:
                pts = [cut(*s) for s in curve[::2]]
                out.append("M" + "L".join(f"{x:.0f} {y:.0f}" for x, y in pts) + "Z")
        return "".join(out)


def summits(lib, at, land):
    """A place for each study that imports a subject, clear of the names and of each other."""
    taken, out = [], []
    tone = [max(range(len(AREAS)), key=lambda a: land.of[a][k]) for k in range(len(land.all))]
    spots = [(x, y) for y in range(12, (land.h - 3) * STEP, 5) for x in range(12, (land.w - 3) * STEP, 5)
             if land.all[land.index(x, y)] > SHORE * 1.05
             and all(abs(x - p) > half_width(s) or abs(y - q) > 14 for s, (p, q) in at.items())]
    free = set(spots)
    for s in sorted(lib.studies, key=lambda s: (len(s.subjects), gd.year_of(s.name) or 0, s.name)):
        if not s.subjects:
            continue
        home = min(s.subjects, key=lambda x: (len(lib.users[x]), x))
        (x, y), area = at[home], AREAS.index(home.split("/")[0])
        spot = min(free, key=lambda p: (math.hypot(p[0] - x, (p[1] - y) * 1.25)
                                        + 60 * (tone[land.index(*p)] != area), p))
        out.append((s, *spot))
        free -= {(p, q) for p in range(spot[0] - 10, spot[0] + 11, 5)
                 for q in range(spot[1] - 5, spot[1] + 6, 5)}
    return out


def draw(lib):
    """The map as an SVG, with the box of each area for a narrow screen."""
    at = places(lib)
    land = Relief(lib, at)
    levels = [SHORE] + [level(n) for n in CONTOURS]
    ids = {s: n for n, s in enumerate(lib.subjects)}
    svg = []
    for a in range(len(AREAS)):
        over = land.area(a)
        svg.append(f'<g class="ar a{a}" data-a="{a}">' + "".join(
            f'<path class="f" d="{d}"/>' for lv in levels
            if (d := land.outline([min(v - lv, o * 3) for v, o in zip(land.all, over)]))) + "</g>")
    svg += [f'<path class="c{" coast" if lv == SHORE else ""}" d="{land.outline([v - lv for v in land.all])}"/>'
            for lv in levels]
    svg.append('<g id="names">')
    for s, (x, y) in sorted(at.items(), key=lambda kv: ids[kv[0]]):
        a, w = AREAS.index(s.split("/")[0]), half_width(s)
        name = words(s.split("/")[1])
        svg.append(f'<a href="{subject_href(s)}" class="s" data-i="{ids[s]}" data-a="{a}">'
                   f'<rect x="{x - w:.0f}" y="{y - 11:.0f}" width="{2 * w:.0f}" height="{LINE}"/>'
                   f'<text x="{x:.0f}" y="{y + 4.5:.0f}">{esc(name)}</text></a>')
    svg.append('</g><g id="papers" aria-hidden="true">')
    drawn = summits(lib, at, land)
    svg += [f'<a href="{esc(s.href)}" tabindex="-1" class="p" data-p="{n}" '
            f'data-s="{" ".join(str(ids[x]) for x in sorted(s.subjects, key=ids.get))}">'
            f'<path d="M{x} {y - 4}l4.2 7.4h-8.4z"/></a>' for n, (s, x, y) in enumerate(drawn)]
    svg.append("</g>")
    boxes = []
    for a, area in enumerate(AREAS):
        mine = [(x, y, half_width(s)) for s, (x, y) in at.items() if s.startswith(area + "/")]
        boxes.append([round(min(x - w for x, _, w in mine)), round(min(y for _, y, _ in mine)) - 16,
                      round(max(x + w for x, _, w in mine)), round(max(y for _, y, _ in mine)) + 16])
        svg.append(f'<text class="big" data-a="{a}" x="{sum(x for x, _, _ in mine) / len(mine):.0f}" '
                   f'y="{sum(y for _, y, _ in mine) / len(mine) + 12:.0f}">{area}</text>')
    shore = [(k % land.w, k // land.w) for k, v in enumerate(land.all) if v > SHORE]
    x0, x1 = min(i for i, _ in shore) * STEP - 14, max(i for i, _ in shore) * STEP + 14
    y0, y1 = min(j for _, j in shore) * STEP - 10, max(j for _, j in shore) * STEP + 10
    view = f"{x0} {y0} {x1 - x0} {y1 - y0}"
    return view, "".join(svg), boxes, [[s.label, s.title] for s, _, _ in drawn]


# ---------------------------------------------------------------- the pages


def subject_href(subject):
    return f"Linglib/{subject}/"


def language_href(lang):
    return f"Linglib/Languages/{lang}/"


def language_name(lang):
    """`Greek/Ancient` as `Ancient Greek`, and `Slavic/Czech` as `Czech`."""
    head, _, tail = lang.partition("/")
    return f"{language(tail)} {language(head)}" if tail and head in VARIETIES else language(tail or head)


def page_of(path):
    return path.relative_to(ROOT).with_suffix(".html").as_posix()


def entry(href, name):
    return f'<a href="{esc(href)}" data-n="{esc(name.lower())}">{esc(name)}</a>'


def front(lib, template, sha):
    view, svg, boxes, papers = draw(lib)
    subjects = [dict(t=words(s.split("/")[1]), a=s.split("/")[0], f=len(files), p=len(lib.users[s]),
                     near=[words(x.split("/")[1]) for x, n in
                           sorted(lib.shared(s).items(), key=lambda kv: (-kv[1], kv[0]))[:3] if n > 1])
                for s, files in lib.subjects.items()]
    sections = []
    for area in AREAS:
        rows = [(words(s.split("/")[1]), subject_href(s)) for s in lib.subjects if s.startswith(area + "/")]
        rows += [(words(p.stem), page_of(p)) for p in lib.loose[area]]
        sections.append((area, sorted(rows, key=lambda r: r[0].lower())))
    sections.append(("Languages", sorted((language_name(x), language_href(x)) for x in lib.languages)))
    listed = "\n".join(f'<section data-s><h2>{head}</h2><p>{" ".join(entry(h, n) for n, h in rows)}</p></section>'
                       for head, rows in sections)
    key = "".join(f'<button type="button" data-a="{a}"><i class="k{a}"></i>{area}</button>'
                  for a, area in enumerate(AREAS))

    def js(x):
        return json.dumps(x, ensure_ascii=False, separators=(",", ":")).replace("</", "<\\/")

    return (site_shell.render(template, "../", "Docs", sha).replace("<!--VIEW-->", view)
            .replace("<!--MAP-->", svg).replace("<!--KEY-->", key).replace("<!--LIST-->", listed)
            .replace("/*SUBJECTS*/[]", js(subjects)).replace("/*PAPERS*/[]", js(papers))
            .replace("/*BOXES*/[]", js(boxes)))


def index(lib):
    """What the search of the front page covers, a row `[group, name, note, address]` for each
    subject and language, study and file."""
    rows = [[0, words(s.split("/")[1]), s.split("/")[0], subject_href(s)] for s in lib.subjects]
    rows += [[0, language_name(x), "Language", language_href(x)] for x in lib.languages]
    rows += [[1, s.title, s.label, s.href] for s in lib.studies]
    for files, name in [(f, words) for f in lib.subjects.values()] + [
            (f, words) for f in lib.loose.values()] + [
            (f, language) for x, f in lib.languages.items() if "/" not in x]:
        rows += [[2, title(p), " / ".join(name(x) for x in p.relative_to(ROOT / "Linglib").with_suffix("").parts),
                  page_of(p)] for p in files]
    return rows


def contents(lib, template, href, name, area, files, base, sha):
    """The page of a subject or a language: its files, then the studies that import it."""
    up = "../" * (href.count("/"))
    rows = "\n".join(
        f'<li><a href="{esc(up + page_of(p))}">{esc(title(p))}</a> '
        f'<span class="ti">{esc(p.relative_to(base if p.is_relative_to(base) else base.parent).with_suffix("").as_posix())}</span></li>' for p in files)
    users = sorted(lib.users[href.removeprefix("Linglib/").rstrip("/")], key=lambda s: s.label.lower())
    papers = "\n".join(f'<li><a href="{esc(up + s.href)}">{esc(s.label)}</a> '
                       f'<span class="ti">{esc(s.title)}</span></li>' for s in users)
    body = f"<h2>Files</h2>\n<ul>\n{rows}\n</ul>"
    if papers:
        body += f"\n<h2>Papers</h2>\n<ul>\n{papers}\n</ul>"
    return (site_shell.render(template, up + "../", "Docs", sha).replace("<!--TITLE-->", esc(name))
            .replace("<!--CRUMBS-->", f'<a href="{up}">Docs</a> / {esc(area)}').replace("<!--BODY-->", body))


def main():
    ap = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    ap.add_argument("--out", type=Path, help="the site's root directory")
    ap.add_argument("--save", action="store_true", help="record the places of the subjects")
    args = ap.parse_args()
    if not (args.out or args.save):
        ap.error("give --out or --save")
    lib = Library()
    if args.save:
        rows = [f" {json.dumps(s)}: {json.dumps(list(p))}" for s, p in sorted(places(lib).items())]
        PLACES.write_text("{\n" + ",\n".join(rows) + "\n}\n", encoding="utf-8")
    if not args.out:
        return
    sha = site_shell.git_commit()
    docs = args.out / "docs"
    pages = {"": front(lib, (PAGE / "front.html").read_text(encoding="utf-8"), sha)}
    listing = (PAGE / "contents.html").read_text(encoding="utf-8")
    for s, files in lib.subjects.items():
        pages[subject_href(s)] = contents(lib, listing, subject_href(s), words(s.split("/")[1]),
                                          s.split("/")[0], files, ROOT / "Linglib" / s, sha)
    for x, files in lib.languages.items():
        pages[language_href(x)] = contents(lib, listing, language_href(x), language_name(x),
                                           "Languages", files, ROOT / "Linglib" / "Languages" / x, sha)
    rows = index(lib)
    for path, page in pages.items():
        (docs / path).mkdir(parents=True, exist_ok=True)
        (docs / path / "index.html").write_text(page, encoding="utf-8")
    (docs / "front.json").write_text(json.dumps(rows, ensure_ascii=False, separators=(",", ":")),
                                     encoding="utf-8")
    print(f"wrote the map of {len(lib.subjects)} subjects, {sum(bool(s.subjects) for s in lib.studies)} of "
          f"{len(lib.studies)} studies drawn, and {len(pages) - 1} contents pages to {docs}")
    if (docs / "declarations").exists():
        links = {(p, posixpath.normpath(posixpath.join(p, html.unescape(h))))
                 for p, page in pages.items() for h in re.findall(r'href="([^"#?]+)', page) if ":" not in h}
        links |= {("front.json", posixpath.normpath(r[3])) for r in rows}
        dead = sorted((p, t) for p, t in links if not t.startswith("..")
                      and not (docs / t).is_file() and not (docs / t / "index.html").is_file())
        for p, t in dead:
            print(f"{p or 'index.html'}: no page at {t}", file=sys.stderr)
        sys.exit(1 if dead else 0)


if __name__ == "__main__":
    main()
