"""Build the illustrated paper from note.tex and the vector drawings below."""

import argparse
from io import BytesIO
from math import cos, pi, sin
from pathlib import Path
import shutil
import subprocess
from tempfile import TemporaryDirectory

import pymupdf as fitz
from reportlab.lib.colors import HexColor
from reportlab.pdfbase import pdfmetrics
from reportlab.pdfbase.ttfonts import TTFont
from reportlab.pdfgen import canvas


PROJECT_LEAD = "Volodymyr Osmuk"
ORCID = "0009-0000-4026-2249"

RELATED_WORK = {
    "DOI 10.22049/cco.2023.28658.1654": "https://doi.org/10.22049/cco.2023.28658.1654",
    "GitHub commit e7df3424": (
        "https://github.com/dwan-ith/math-conjectures/blob/"
        "e7df3424a6548043a0136d3ed0c658c7bed5db36/ding-zuo-jahanbani-3/triplet-proof.md"
    ),
    "DOI 10.5281/zenodo.25088742": "https://doi.org/10.5281/zenodo.25088742",
    "GitHub commit 24945de3": (
        "https://github.com/devvv1337/mathematical-results/blob/"
        "24945de3f88063c24f386829a4c75e8c1d163fc4/match/98-1-457/proof.pdf"
    ),
    "Release v2026.12.16": (
        "https://github.com/ZachL111/open-conjectures-public/blob/v2026.12.16/"
        "problems/graph-hunt-2/triplet-sombor/triplet-sombor.pdf"
    ),
}


def typeset():
    """Compile the body separately so the TeX support files stay out of the source tree."""
    with TemporaryDirectory() as work:
        shutil.copyfile(Path(__file__).with_name("note.tex"), Path(work) / "note.tex")
        result = subprocess.run(
            ["pdflatex", "-interaction=nonstopmode", "-halt-on-error", "note.tex"],
            cwd=work,
            stdout=subprocess.PIPE,
            stderr=subprocess.STDOUT,
            text=True,
            errors="replace",
        )
        if result.returncode:
            raise SystemExit(result.stdout)
        for line in result.stdout.splitlines():
            if "Overfull" in line:
                print(line)
        return (Path(work) / "note.pdf").read_bytes()


def draw_pages():
    """Draw page furniture and diagrams in PDF points measured from the top left."""
    buffer = BytesIO()
    C = canvas.Canvas(buffer, pagesize=(612, 792))
    navy = "#122f43"
    teal = "#006d69"
    orange = "#be4a20"
    slate = "#455f70"
    grey = "#d4e2e5"
    soft = "#f0f7f6"
    cream = "#f8f6f0"
    wt = "#ffffff"

    def t(x, y, txt, size=11, font="I", color=navy, al="l"):
        C.setFont(font, size)
        C.setFillColor(HexColor(color))
        {"l": C.drawString, "c": C.drawCentredString, "r": C.drawRightString}[al](x, 792 - y, txt)

    def line(a, b, color=navy, w=1):
        C.setStrokeColor(HexColor(color))
        C.setLineWidth(w)
        C.setLineCap(1)
        C.line(a[0], 792 - a[1], b[0], 792 - b[1])

    def node(x, y, col, r, lbl=None):
        C.setFillColor(HexColor(col))
        C.circle(x, 792 - y, r, fill=1, stroke=0)
        if lbl is not None:
            t(x, y + 0.42 * r, str(lbl), r * 1.16, "B", wt, "c")

    def box(x, y, w, h, col=soft):
        C.setFillColor(HexColor(col))
        C.roundRect(x, 792 - y - h, w, h, 7, fill=1, stroke=0)

    def graph(cx, cy, points, edges, hl=(), r=5, labels=False, lc=teal, mut=False, width=1.8):
        pts = [(x + cx, y + cy) for x, y in points]
        for i, j in edges:
            hot = i in hl and j in hl
            line(
                pts[i],
                pts[j],
                orange if hot else ("#9cb6be" if mut else lc),
                width * (1.55 if hot else 1),
            )
        for i, (x, y) in enumerate(pts):
            d = sum(i in pair for pair in edges)
            node(
                x, y, orange if i in hl else (("#6b8996" if mut else lc)), r, d if labels else None
            )

    def around(n, R, phi=-pi / 2):
        return [(R * cos(2 * pi * i / n + phi), R * sin(2 * pi * i / n + phi)) for i in range(n)]

    def ring(n):
        return [(i, (i + 1) % n) for i in range(n)]

    def path(n):
        return [(i, i + 1) for i in range(n - 1)]

    def head(i, section, title):
        line((50, 34), (59, 28), teal, 1.9)
        line((59, 28), (68, 34), teal, 1.9)
        for x, y, c in [(50, 34, teal), (59, 28, orange), (68, 34, teal)]:
            node(x, y, c, 2.7)
        t(79, 35, "GRAPH THEORY    /    TRIPLET SOMBOR INDEX", 9, "B", teal)
        t(564, 35, "REVISED    /    19 DECEMBER 2026", 9, "I", slate, "r")
        line((48, 48), (564, 48), grey, 0.7)
        if i == 1:
            t(47, 88, title, 32, "B")
            t(48, 111, section, 12.4, "I", teal)
            t(48, 131, PROJECT_LEAD, 10.5, "B", teal)
            role = " (Project lead)  ·  "
            x = 48 + pdfmetrics.stringWidth(PROJECT_LEAD, "B", 10.5)
            t(x, 131, role, 10.5, "I", slate)
            t(x + pdfmetrics.stringWidth(role, "I", 10.5), 131, f"ORCID {ORCID}", 10.5, "I", teal)
        else:
            t(48, 71, section, 9.3, "B", orange)
            t(47, 102, title, 24.5, "B")
        line((48, 748), (564, 748), grey, 0.7)
        t(48, 766, "Proposed proofs   /   Ding, Zuo & Jahanbani, Section 5", 9, "I", slate)
        t(564, 766, str(i) + "   /   8", 9.4, "B", teal, "r")

    def check(y, cap, body1, body2):
        line((48, y), (564, y), grey, 0.8)
        t(48, y + 17, cap, 9.1, "B", teal)
        t(48, y + 34, body1, 9.7, "I", slate)
        t(48, y + 48, body2, 9.7, "I", slate)

    def bar(y, x=306, h=80):
        line((x, y), (x, y + h), "#c4dadb", 0.8)

    def sub(cx, y, text):
        t(cx, y, text, 10, "B", teal, "c")

    def end():
        C.showPage()

    tri = [(-54, -21), (-54, 21), (-20, 0), (6, 0), (32, 0), (58, 0)]
    e_tri = path(6) + [(2, 0)]
    star = [(0, 0)] + around(5, 35, -pi * 0.7)
    e_star = [(0, i) for i in range(1, 6)] + [(1, 2)]

    # Page 1
    head(
        1, "Proposed proofs of three conjectures on the triplet Sombor index", "Which network wins?"
    )
    box(48, 260, 516, 154)
    for j, (cap, points, edges, result, detail) in enumerate(
        [
            ("Lowest score", tri, e_tri, "19.49", "5 triples"),
            ("Second lowest", around(6, 35, 0), ring(6), "20.78", "6 triples"),
            ("Highest score", star, e_star, "54.20", "10 triples"),
        ]
    ):
        x = 134 + j * 172
        if j:
            bar(277, x - 86, 120)
        sub(x, 282, cap)
        graph(x, 330, points, edges, r=7.6, labels=True)
        t(x, 387, result, 15, "B", navy, "c")
        t(x, 402, detail, 9.5, "I", slate, "c")
    box(48, 626, 516, 111, cream)
    t(62, 645, "THE ORIGINAL QUESTIONS", 9.1, "B", orange)
    t(
        62,
        662,
        "Xiaoye Ding, Xuewu Zuo and Akbar Jahanbani, “On the Triplet Sombor Index: Corrections",
        10,
    )
    t(62, 676, "and Extremal Results,” MATCH 98 (2027), 457–476. Section 5, pages 475–476.", 10)
    t(62, 694, "Open the journal article  /  doi.org/10.46793/match.98-1.46726", 10, "B", teal)
    t(550, 694, "Earlier work on page 8", 10, "B", teal, "r")
    t(
        62,
        711,
        "OpenAI ChatGPT and Codex generated the proofs, Lean formalization and text under Osmuk’s direction.",
        9.4,
        "I",
        slate,
    )
    t(
        62,
        725,
        "Lean 4 verified the proofs. This draft has not undergone human peer review.",
        9.4,
        "I",
        slate,
    )
    end()

    # Page 2
    head(2, "CONJECTURE 1    /    MAXIMUM", "Why the hub wins")
    box(48, 121, 516, 106)
    bar(133, h=80)
    graph(104, 174, star, e_star, r=6.9, labels=True)
    t(155, 164, "A hub touches all five", 10, "B")
    t(155, 180, "other dots. Any two", 10)
    t(155, 195, "give it a triple.", 10)
    graph(
        370,
        174,
        [(-35, -24), (-35, 24), (-4, -24), (-4, 24), (26, -24), (26, 24)],
        [(0, 2), (1, 3), (2, 3), (2, 4), (3, 4), (4, 5)],
        r=6.9,
        labels=True,
    )
    t(419, 164, "Without that hub,", 10, "B")
    t(419, 180, "degrees have to be", 10)
    t(419, 195, "spread more evenly.", 10)
    end()

    # Page 3
    head(3, "COUNTING LEMMA    /    USED ON PAGES 4 AND 5", "What does a fork cost?")
    box(48, 121, 516, 112)
    bar(135, h=84)
    for j, (hi, txt) in enumerate(
        [((0, 1, 2), "A downward path"), ((1, 2, 3), "Two children of one parent")]
    ):
        x = 177 + 258 * j
        graph(
            x,
            163,
            [
                (-55, 0),
                (-20, 0),
                (15, -19),
                (15, 19),
                (49, -19),
                (49, 19),
                (83, 19),
                (-86, -19),
                (-86, 19),
            ],
            [(0, 1), (1, 2), (1, 3), (2, 4), (3, 5), (5, 6), (0, 7), (0, 8)],
            hi,
            5.5,
            False,
            mut=True,
            width=2,
        )
        sub(x, 213, txt)
    check(
        682,
        "THE IDEA",
        "A leaf can reduce a path’s contribution by less than half a point. Every extra child creates",
        "a new triple worth more than three points. This is why branching cannot hide the cost of more leaves.",
    )
    end()

    # Page 4
    head(4, "CONJECTURE 1    /    MINIMUM AND SECOND PLACE", "Why a triangle beats a ring")
    box(48, 119, 516, 92)
    for j, (coords, edges, hl, txt) in enumerate(
        [
            (tri, e_tri, [0, 1, 2], "One triangle"),
            (tri, e_tri, [0, 2, 3], "One of two mixed triples"),
            (tri, e_tri, [3, 4, 5], "The end of the tail"),
        ]
    ):
        if j:
            bar(131, 48 + 172 * j, 68)
        graph(134 + 172 * j, 154, coords, edges, hl, 5.4, False, mut=True)
        sub(134 + 172 * j, 198, txt)
    end()

    # Page 5
    head(5, "CONJECTURE 3    /    TREES", "The cheapest way to branch")
    box(48, 120, 516, 102)
    bar(133, h=75)
    for j, (coords, edges, hi, cap) in enumerate(
        [
            (
                [(-86, -21), (-86, 21), (-54, 0), (-24, 0), (6, 0), (36, 0), (66, 0), (96, 0)],
                [(0, 2), (1, 2)] + [(i, i + 1) for i in range(2, 7)],
                [2],
                "Maximum degree 3",
            ),
            (
                [(-86, -23), (-92, 0), (-86, 23), (-52, 0), (-16, 0), (20, 0), (56, 0), (92, 0)],
                [(0, 3), (1, 3), (2, 3)] + [(i, i + 1) for i in range(3, 7)],
                [3],
                "Maximum degree 4",
            ),
        ]
    ):
        graph(177 + 258 * j, 160, coords, edges, hi, 5.7)
        sub(177 + 258 * j, 208, cap)
    line((48, 697), (564, 697), grey, 0.7)
    t(
        48,
        716,
        "A leaf is a vertex of degree 1. Each orange vertex is the centre chosen in the proof.",
        10,
        "I",
        slate,
    )
    end()

    # Page 6
    head(6, "CONJECTURE 2    /    TRIANGLE-FREE GRAPHS", "Why balanced groups win")
    box(48, 121, 516, 96)
    graph(
        155,
        169,
        [(i * 50, -24) for i in [-1, 0, 1]] + [(i * 42, 24) for i in [-1.5, -0.5, 0.5, 1.5]],
        [(i, j) for i in range(3) for j in range(3, 7)],
        [],
        7.3,
        True,
        teal,
        False,
        1.15,
    )
    t(264, 151, "Seven vertices split into groups of three and four.", 10.4, "B")
    t(264, 170, "Every edge joins a vertex of degree 4 to one of degree 3.", 10)
    t(264, 187, "Crossings without a dot do not count as vertices.", 10)
    end()

    # Page 7
    head(7, "COROLLARY TO CONJECTURE 3    /    CONNECTED GRAPHS", "Why the same tree still wins")
    box(48, 120, 516, 126)
    bar(132, h=80)
    pts = [(-31, 0), (-70, -22), (-70, 22), (8, 0), (39, -24), (70, 0), (39, 24)]
    tree = [(0, 1), (0, 2), (0, 3), (3, 4), (4, 5), (5, 6)]
    extra = [(1, 2), (3, 6)]
    for j, label in enumerate(["Two cycles", "A spanning tree"]):
        cx = 177 + 258 * j
        cy = 179
        sub(cx, 140, label)
        pt = [(cx + x, cy + y) for x, y in pts]
        for a, b in tree:
            line(pt[a], pt[b], teal, 1.9)
        if j == 0:
            C.saveState()
            C.setDash(3, 3)
            for a, b in extra:
                line(pt[a], pt[b], slate, 1.5)
            C.restoreState()
        all_edges = tree if j else tree + extra
        for i, (x, y) in enumerate(pt):
            node(x, y, orange if i == 0 else teal, 7.3, sum(i in pair for pair in all_edges))
    t(
        306,
        233,
        "Removing the dashed edges keeps all three neighbours of the orange vertex.",
        10.1,
        "I",
        slate,
        "c",
    )
    box(48, 668, 516, 64, cream)
    t(62, 686, "Ding, Zuo and Jahanbani note the lower bound on page 476, after Conjecture 3.", 9.8)
    t(
        62,
        702,
        "Uniqueness follows from the strict increase above, a special case of their Theorem 16.",
        9.8,
    )
    t(62, 720, "Open the Lean 4 proof  /  TSO.connected_fixed", 9.8, "B", teal)
    end()

    # Page 8
    head(8, "RELATED WORK", "Earlier proofs and Lean verification")
    end()
    C.save()

    return buffer.getvalue()


# Each TeX page is one text block. Two blocks share the first illustrated page.
# Rows give the destination page (1-based), top position and bottom limit in points.
PLACEMENTS = [
    (1, 146, 260),
    (1, 434, 626),
    (2, 249, 748),
    (3, 251, 682),
    (4, 228, 748),
    (5, 243, 697),
    (6, 234, 748),
    (7, 262, 668),
    (8, 124, 740),
]


def assemble(canvasdoc, body):
    """Overlay the text, rejecting unexpected page breaks and vertical overflow."""
    if len(body) != len(PLACEMENTS):
        raise SystemExit(
            f"Expected {len(PLACEMENTS)} text blocks, got {len(body)}. Check the page breaks in note.tex."
        )
    for src, (dst, y, limit) in enumerate(PLACEMENTS):
        bottom = max(b[3] for b in body[src].get_text("blocks"))
        rect = fitz.Rect(0, y - 1, 612, y + bottom - 18)
        if rect.y1 > limit:
            raise SystemExit(
                f"Text block {src+1} overflows its space on page {dst}. Check note.tex and PLACEMENTS."
            )
        canvasdoc[dst - 1].show_pdf_page(rect, body, src, clip=fitz.Rect(0, 18, 612, bottom + 1))
    for label, url in [
        (PROJECT_LEAD, "https://github.com/volodimier"),
        (f"ORCID {ORCID}", f"https://orcid.org/{ORCID}"),
    ]:
        hits = canvasdoc[0].search_for(label)
        if len(hits) != 1:
            raise SystemExit(f"Expected one byline link on page 1 for {label!r}.")
        canvasdoc[0].insert_link({"kind": fitz.LINK_URI, "from": hits[0], "uri": url})
    canvasdoc[0].insert_link(
        {
            "kind": fitz.LINK_URI,
            "from": fitz.Rect(61, 680, 402, 700),
            "uri": "https://match.pmf.kg.ac.rs/electronic_versions/Match98/n1/match98n1_457-476.pdf#page=19",
        }
    )
    canvasdoc[0].insert_link(
        {
            "kind": fitz.LINK_GOTO,
            "from": canvasdoc[0].search_for("Earlier work on page 8")[0],
            "page": 7,
            "to": fitz.Point(0, 0),
        }
    )
    canvasdoc[6].insert_link(
        {
            "kind": fitz.LINK_URI,
            "from": fitz.Rect(61, 675, 510, 691),
            "uri": "https://match.pmf.kg.ac.rs/electronic_versions/Match98/n1/match98n1_457-476.pdf#page=20",
        }
    )
    canvasdoc[6].insert_link(
        {
            "kind": fitz.LINK_URI,
            "from": fitz.Rect(61, 706, 304, 726),
            "uri": "https://github.com/volodimier/triplet-sombor-proof/blob/main/Triplet/Corollary.lean",
        }
    )
    references = canvasdoc[7]
    for label, url in RELATED_WORK.items():
        hits = references.search_for(label)
        if len(hits) != 1:
            raise SystemExit(f"Expected one link label on page 8 for {label!r}.")
        references.insert_link({"kind": fitz.LINK_URI, "from": hits[0], "uri": url})
    canvasdoc.set_metadata(
        {
            "title": "Which network wins? Three conjectures on the triplet Sombor index and a corollary",
            "author": PROJECT_LEAD,
            "creator": "paper/render.py (pdfLaTeX, ReportLab and PyMuPDF)",
            "subject": "Graph theory • Proposed solutions to Conjectures 1, 2 and 3 of Ding, Zuo and Jahanbani and uniqueness for connected graphs of fixed maximum degree",
        }
    )
    canvasdoc.set_toc(
        [
            [1, name, i + 1]
            for i, name in enumerate(
                [
                    "Which network wins?",
                    "One cycle • Maximum",
                    "Counting lemma",
                    "One cycle • Minimum and second",
                    "Trees • Minimum beyond a path",
                    "Triangle-free graphs • Maximum",
                    "Connected graphs • Fixed maximum degree",
                    "Earlier proofs and Lean verification",
                ]
            )
        ]
    )


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--regular", type=Path, required=True, help="Static Inter Regular (400) .ttf file"
    )
    parser.add_argument(
        "--bold", type=Path, required=True, help="Static Inter Bold (700) .ttf file"
    )
    parser.add_argument(
        "-o",
        "--output",
        type=Path,
        default=Path("Triplet-Sombor-Revised.pdf"),
        help="Destination PDF (default: %(default)s)",
    )
    args = parser.parse_args()
    if args.output.suffix.lower() != ".pdf":
        parser.error("Choose an output path ending in .pdf")
    for alias, path in [("I", args.regular), ("B", args.bold)]:
        if not path.is_file():
            parser.error(f"Cannot find font file {path}")
        pdfmetrics.registerFont(TTFont(alias, str(path)))
    with fitz.open(stream=typeset(), filetype="pdf") as body, fitz.open(
        stream=draw_pages(), filetype="pdf"
    ) as doc:
        assemble(doc, body)
        args.output.parent.mkdir(exist_ok=True, parents=True)
        doc.save(str(args.output), garbage=4, deflate=True)
    print(f"Wrote {args.output}")


if __name__ == "__main__":
    main()
