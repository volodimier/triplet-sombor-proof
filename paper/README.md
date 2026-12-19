# Building the illustrated paper

Edit [note.tex](note.tex) for the proofs, equations and references. Edit
[render.py](render.py) for the byline, PDF metadata, diagrams, captions, links and layout.
The renderer compiles the TeX in a temporary directory, then places nine
text blocks on eight pages. The first two blocks share page 1. If a block
outgrows its space, adjust the text or its entry in `PLACEMENTS`.
The five link labels on page 8 must match the keys in `RELATED_WORK`.

## Prerequisites

- Python 3.12 and the packages in the command below.
- `pdflatex` on your PATH, with `geometry`, `fontenc`, `lmodern`, `amsmath`,
  `amssymb` and `xcolor`. The published build used TeX Live 2025.
- Two static TrueType files for Inter Regular (400) and Bold (700). The
  published build used Inter 4.001 (git-66647c0bb).
  Supply their paths with `--regular` and `--bold`. Fonts are not bundled.

## Build

Run from the repository root in a Python virtual environment. Replace the
example font paths with your own.

```sh
python3 -m pip install reportlab==4.4.10 PyMuPDF==1.26.6
python3 paper/render.py \
  --regular fonts/Inter_400Regular.ttf \
  --bold fonts/Inter_700Bold.ttf \
  --output build/Triplet-Sombor-Revised.pdf
```

The example writes a separate copy, leaving the [published PDF](../artifacts/Triplet-Sombor-Revised.pdf)
untouched. Font and TeX versions can change the layout. PDF identifiers can
also differ between builds with identical rendered pages.
