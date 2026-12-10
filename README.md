# Explicit linear bounds for colouring, list colouring and painting in terms of the Hadwiger number

Qian Peng (corresponding author) and Peiwei Wu · 10 December 2026 · v3.1.0

[Manuscript](main.pdf) · [LaTeX source](main.tex) · [Zenodo version DOI 10.5281/zenodo.25040971](https://doi.org/10.5281/zenodo.25040971) · [All versions](https://doi.org/10.5281/zenodo.25021926)

## Results

Let $h$ be the largest order of a clique minor of a nonempty finite simple graph. In the small-graph column the graph excludes $K_P$, has at most $P^{7/5}$ vertices, and satisfies $\log P\ge735$. All endpoints in the table are strict.

| Parameter | Every $h\ge1$ | $h+1>e^{755}$ | Small graphs |
| --- | ---: | ---: | ---: |
| Chromatic number | $44.210h$ | $43.911h$ | $9.032603P$ |
| List chromatic number | $48.618h$ | $48.618h$ | $9.032694P$ |
| Paint number | $73.952h$ | $73.952h$ | $22.713533P$ |

| Upper endpoint for $h$ | $33$ | $65535$ | $e^{400}$ | $e^{500}$ | $e^{620}$ | $e^{650}$ | $e^{760}$ |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Strict bound for paint number divided by $h$ | 10 | 20 | 38.79 | 41.39 | 44.21 | 44.99 | 47.39 |

The assembly charges each port to a surviving mark of the same label. Splitting a point of the projective plane changes the maximum load of one label but preserves the total budget. Directly joining terminal groups at density $4.0701m$ gives cheaper junctions in both the small-graph thinning schedule and the large-graph assembly. Assigning overlapping vertices with Hall's theorem and serving two sets of vertices at different rates reduce the loss at a separator. A second ordinary induction at $\log P=606$ meets the finite density bound at $e^{620}$.

## Reproduction

From the source directory, run the following commands.

~~~sh
python3 -W error verify_bounds.py
SOURCE_DATE_EPOCH=1796860800 tectonic -X compile main.tex --keep-logs
~~~

The verifier requires Python 3.8 or later and its standard library. It recomputes the finite inequalities, including all 992 thinning transitions, the geometric tail, the bounded-order prices, the resource rows and the bridge through $e^{620}$. The JSON contains the exact rational witnesses used in the calculations. The graph constructions and probabilistic arguments are proved in the manuscript. [Verifier](verify_bounds.py) · [Results](verification_results.json)

From the repository root, check the release files and source archive with the following command. For separately downloaded release assets, run the same checksum command against the manifest alongside the downloads.

~~~sh
shasum -a 256 -c release/SHA256SUMS.txt
~~~

## Authors and versions

Qian Peng (corresponding author). [Email](mailto:qianpeng@student.unimelb.edu.au)

Peiwei Wu.

Earlier versions are archived on Zenodo. [v3.0.1](https://doi.org/10.5281/zenodo.25036466) · [v1.0.0](https://doi.org/10.5281/zenodo.25021927) · [v2.0.0](https://doi.org/10.5281/zenodo.25024678) · [v3.0.0](https://doi.org/10.5281/zenodo.25034971)

[Citation metadata](CITATION.cff) · [Creative Commons Attribution 4.0 International](LICENSE)
