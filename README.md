# Density localisation and linear colouring bounds for graphs with excluded clique minors

Qian Peng and Peiwei Wu. Preprint, 10 December 2026. Release 1.0.0.

[Read the paper](main.pdf) or [open the LaTeX source](main.tex). The earlier paper introducing the lexicographic odometer and integral-flow assignment of overlaps is [*Linear paintability and improper correspondence coloring for graphs with excluded clique minors*, Zenodo, version 2.0.0](https://doi.org/10.5281/zenodo.25019983).

## Main theorem

Let $h(G)$ be the largest order of a complete minor of a finite simple graph. Each uniform coefficient below multiplies $h(G)$ with zero additive constant. On the empty graph all four parameters are zero.

| Parameter | Uniform coefficient | Asymptotic upper coefficient | One-level uniform coefficient |
| --- | ---: | ---: | ---: |
| Chromatic number | 67.584 | 67.583251 | 78.13 |
| List chromatic number | 87.993 | 87.992509 | 97.53 |
| Paint number | 130.724 | 130.723273 | 141.28 |

The proof localises 99.65 percent of the edge density of a graph excluding a clique minor of order $P$ on at most $10^{100}P(\log P)^3$ vertices when the initial density is at least $P$ and $\log P\ge735$. Two dominating sets and a matching control cuts after random vertex deletions. A common reserve of colours or offers pays for a prescribed separator and the paths used to assemble a clique model. The finite density argument gives paint number strictly below $49.99h(G)$ for $1\le h(G)\le e^{760}$.

## Reproduce the results

Use Python 3.8 or later to generate [the numerical results](verification_results.json). The [checker](verify_bounds.py) uses only the standard library.

```sh
python3 -W error verify_bounds.py
```

Integers and fractions decide every numerical test. The report records exact fractions and decimal approximations for the stage budgets, density windows, extraction and plane calculations. Inputs on the millionth grid are recorded as exact six-place decimals. The finite edge recurrence records its minimum slack over every tested order. The general graph constructions and probabilistic arguments are proved in the paper.

Build the article with Tectonic. Setting the build timestamp reproduces the release PDF with Tectonic 0.17.0 and the same TeX bundle.

```sh
SOURCE_DATE_EPOCH=1796860800 tectonic main.tex
```

From the release directory's parent, check the archive and manuscript files with

```sh
shasum -a 256 -c release/SHA256SUMS.txt
```

## Authors and citation

Qian Peng is the corresponding author. [Email](mailto:qianpeng@student.unimelb.edu.au) and [ORCID 0009-0009-2486-2485](https://orcid.org/0009-0009-2486-2485).

Peiwei Wu. [ORCID 0009-0008-3096-1669](https://orcid.org/0009-0008-3096-1669).

Bibliographic metadata are provided in [CITATION.cff](CITATION.cff). This work is distributed under the [Creative Commons Attribution 4.0 International licence](LICENSE).
