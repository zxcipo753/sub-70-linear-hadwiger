# Cumulative thinning, density localisation, and linear colouring bounds for graphs with excluded clique minors

Qian Peng and Peiwei Wu · 10 December 2026 · v2.0.0

[Paper (PDF)](main.pdf) · [LaTeX source](main.tex) · [Concept DOI for all versions](https://doi.org/10.5281/zenodo.25021926)

## Results

Let $h(G)$ be the largest order of a clique minor in a finite simple graph. The uniform inequalities are strict for nonempty graphs. Each parameter is zero on the empty graph.

| Parameter | Uniform coefficient of $h(G)$ | Upper limit as $h(G)\to\infty$ | Small-graph coefficient of $P$ |
| --- | ---: | ---: | ---: |
| Chromatic number | 53.695 | 53.694 | 9.95 |
| List chromatic number | 72.780 | 72.779 | 9.96 |
| Paint number | 95.098 | 95.097 | 23.55 |

The last column applies to graphs excluding $K_P$ with $|G|\le P^{7/5}$ and $\log P\ge735$. The proof tracks cumulative survival under fractional colouring, samples a routing district at intake $13.1P+2$, and transfers boundary prescriptions through overlaps. In ordinary colouring the contracted separator stars and the routing paths share a secondary palette.

For $h(G)$ through $33$, $65535$, $e^{400}$, $e^{500}$, $e^{650}$ and $e^{760}$ the strict paint coefficients are respectively $10$, $20$, $38.79$, $41.39$, $44.99$ and $47.39$. The four exponential ranges use a telescoping common-neighbour estimate in a finite density argument.

The prior release, v1.0.0, gave the uniform coefficients $67.584$, $87.993$ and $130.724$. [Prior version DOI](https://doi.org/10.5281/zenodo.25021927) · [Companion paper on linear paintability](https://doi.org/10.5281/zenodo.25019983)

## Reproduce the numerical certificates

From the directory containing the paper, run the following command with Python 3.8 or later.

~~~sh
python3 -W error verify_bounds.py
~~~

The standard-library verifier writes deterministic JSON. It checks the thinning schedules, finite density windows, integer edge recurrence, path and district estimates, eight-interval ordinary reserves, rooted and outer designs, one-level bounds, and the order-three obstruction at input 50. Integers and fractions decide the tests. The manuscript proves the graph constructions and stopping arguments. [Verifier](verify_bounds.py) · [Numerical results](verification_results.json)

Build the PDF with Tectonic. The release uses Tectonic 0.17.0 and a fixed build timestamp.

~~~sh
SOURCE_DATE_EPOCH=1796860800 tectonic main.tex
~~~

In the repository root, check the eight source and release files and their archive with

~~~sh
shasum -a 256 -c release/SHA256SUMS.txt
~~~

## Authors and citation

Qian Peng, corresponding author. [Email](mailto:qianpeng@student.unimelb.edu.au) · [ORCID 0009-0009-2486-2485](https://orcid.org/0009-0009-2486-2485)

Peiwei Wu. [ORCID 0009-0008-3096-1669](https://orcid.org/0009-0008-3096-1669)

[Citation metadata](CITATION.cff) · [Creative Commons Attribution 4.0 International](LICENSE)
