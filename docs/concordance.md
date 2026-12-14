# Source concordance

Brice Pouly, [Selective normality and algebraic rigidity of multiplicative traces](https://doi.org/10.5281/zenodo.23318326). The statement headings and source locations refer to the [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) Zenodo release. This index pairs the printed headings with TeX environments in input order. It includes 29 entries. Labels, when shown, are taken from the statement. A heading may introduce an external input, a conditional statement or a result proved in the paper. The index records their locations without assigning proof status.

Page numbers count PDF pages starting at one. File paths are relative to the root of the source ZIP. [The machine-readable index](statements.json) includes full paths and SHA-256 digests of the inclusive line spans, with LF line endings and no final newline. The `refs` field lists explicit LaTeX cross-references in the statement only. It does not describe the proof dependencies.

## `selective_normality_algebraic_rigidity_doi_en.pdf`


### `N2_source_package_doi_P3_2026-09-28/sections/01_introduction.tex`

| Statement | PDF page | TeX lines | Heading or label |
|---|---:|---:|---|
| Theorem 1.1 | 3 | 47–69 | `Two norms intact, one trace normal` |
| Theorem 1.2 | 3 | 80–102 | `Algebraic dichotomy and common completion` |

### `N2_source_package_doi_P3_2026-09-28/sections/02_fibres.tex`

| Statement | PDF page | TeX lines | Heading or label |
|---|---:|---:|---|
| Lemma 2.1 | 7 | 20–22 | `Exact fibre` |
| Proposition 2.2 | 7 | 40–46 | `Norm factorisation` |
| Lemma 2.3 | 8 | 67–73 | `Fixed points above an abelian quotient` |
| Proposition 2.4 | 9 | 91–106 | `Root-weighted coefficient` |

### `N2_source_package_doi_P3_2026-09-28/sections/03_moments.tex`

| Statement | PDF page | TeX lines | Heading or label |
|---|---:|---:|---|
| Lemma 3.1 | 10 | 14–30 | `The moment and its forbidden local event` |
| Lemma 3.2 | 12 | 108–115 | `A bound uniform in the even moment order` |

### `N2_source_package_doi_P3_2026-09-28/sections/04_availability.tex`

| Statement | PDF page | TeX lines | Heading or label |
|---|---:|---:|---|
| Lemma 4.1 | 14 | 19–24 | `Vanishing moment norm` |
| Proposition 4.2 | 14 | 40–46 | `One realisation at every size` |
| Corollary 4.3 | 16 | 117–124 | `Fixed-order rates` |

### `N2_source_package_doi_P3_2026-09-28/sections/05_selection.tex`

| Statement | PDF page | TeX lines | Heading or label |
|---|---:|---:|---|
| Proposition 5.1 | 18 | 66–72 | `Irrevocable computable selection` |
| Proposition 5.2 | 20 | 129–135 | `Infinite harmonic cost of the actual changes` |

### `N2_source_package_doi_P3_2026-09-28/sections/06_sparse.tex`

| Statement | PDF page | TeX lines | Heading or label |
|---|---:|---:|---|
| Proposition 6.1 | 21 | 26–34 | `Counting, harmonic mass and availability` |
| Corollary 6.2 | 22 | 71–79 | `Fixed-depth sparse completion` |

### `N2_source_package_doi_P3_2026-09-28/sections/07_universal.tex`

| Statement | PDF page | TeX lines | Heading or label |
|---|---:|---:|---|
| Lemma 7.1 | 23 | 33–41 | `Root-weighted thinning discrepancy` |
| Proposition 7.2 | 23 | 46–53 | `Properties of the common support` |
| Corollary 7.3 | 25 | 113–119 | `The finite polynomial channel` |

### `N2_source_package_doi_P3_2026-09-28/sections/08_obstruction.tex`

| Statement | PDF page | TeX lines | Heading or label |
|---|---:|---:|---|
| Theorem 8.1 | 26 | 12–29 | `A reservoir without a convergent completion` |
| Proposition 8.2 | 26 | 34–42 | `What harmonic divergence alone gives` |
| Lemma 8.3 | 27 | 73–80 | `A supply of private large prime factors` |
| Corollary 8.4 | 30 | 195–197 | `cor:bad-robust` |

### `N2_source_package_doi_P3_2026-09-28/sections/09_collective.tex`

| Statement | PDF page | TeX lines | Heading or label |
|---|---:|---:|---|
| Proposition 9.1 | 31 | 10–19 | `A collective norm constraint` |
| Theorem 9.2 | 32 | 66–78 | `Descent certificates` |
| Theorem 9.3 | 33 | 113–119 | `A functional obstruction` |
| Corollary 9.4 | 33 | 132–134 | `Infinitely many independent functional classes` |

### `N2_source_package_doi_P3_2026-09-28/sections/10_families.tex`

| Statement | PDF page | TeX lines | Heading or label |
|---|---:|---:|---|
| Lemma 10.1 | 34 | 14–20 | `Exact general fibre` |
| Proposition 10.2 | 34 | 41–43 | `All norms in the odd closure are protected` |
| Theorem 10.3 | 35 | 57–65 | `Polynomial dichotomy for a finite family` |

## Reproduce the source check

Run `python3 scripts/check_sources.py` from the project root, or supply a directory containing the original ZIP and PDF files as its argument. It checks every artifact against [the pinned release](source.json), reads the TeX in memory and verifies the span digests. This is a source-integrity check. Correct interpretation of every statement still requires reading the paper.
