# A Zero-Error Gap for Two Unicast Pairs in a Noiseless Directed Acyclic Network

[Qian Peng](https://orcid.org/0009-0009-2486-2485) and [Peiwei Wu](https://orcid.org/0009-0008-3096-1669)  
December 26, 2026 · Correspondence to [Qian Peng](mailto:qianpeng@student.unimelb.edu.au)

[Paper](main.pdf) · [LaTeX source](main.tex) · [Verification program](verify.py) · [Citation](CITATION.cff) · [Software license](LICENSE)

[Published release](https://doi.org/10.5281/zenodo.25746754) · [All editions](https://doi.org/10.5281/zenodo.25660619) · [Repository](https://github.com/zxcipo753/two-unicast-zero-error-network-coding)

## What two unicast pairs can do

A single unicast pair has the same capacity under both error criteria by max-flow min-cut. For two pairs, the network in Table 1 separates the closed regions. The two independent sources have different destinations, and a relay may use a different nonlinear function on each outgoing edge.

| On the 76-vertex graph | Theorem 1 | Sharper bounds in the text |
| --- | --- | --- |
| Joint average error at $(168,168)$ in $n$ uses | At most $2^{-n/27}$ | At most $2^{-n/24}$ in Section 6.3 |
| Sum rate of any zero-error code | At most $336-1/26$ | At most $336-1/16$ in Section 5 |
| Coordination on $a_V\to a_A$ for $168n$ bits per source in $n+1$ uses | Nine bits with a fixed matrix | Five bits with a choice of matrix in Section 7 |

Applying the earlier binary codes with one padded port gives the zero-error rate pairs $(168-1/2,168)$ and $(168,168-1/3)$. Thus the loss in zero-error sum capacity lies between $1/16$ and $1/3$.

The base graph has 160 edges. The coordination edge is the only addition. Its capacity can be any fixed $\eta>0$ since $(n+1)\eta$ eventually covers the indicated bit budget. Neither the optimum coordination cost on this edge nor the full zero-error region of the base graph is determined here.

The [four-source paper](https://doi.org/10.5281/zenodo.25705540) gives both regions for a graph with seven sinks. It supplies the field construction and the two translation arguments. In the present graph a source can correlate its ports and a sink can use all its inputs jointly. Lemma 1 bounds the two outputs sharing a common word. Lemma 2 gives a bound for every coupling of the two source projections. This lets Section 5 control the ambiguous pairs created by resampling.

A [subsequent paper](https://doi.org/10.5281/zenodo.25670348) uses a different graph with 31 vertices and 67 edges to show that a single bit can suffice. That result does not determine the minimum on the graph studied here. The proof here is independent of the subsequent construction.

## Lean 4 companion

The [archive](two-unicast-lean4-v112.tar.gz) proves Theorem 1 and both lemmas for Table 1. The model permits arbitrary recoding on each outgoing relay edge. The converse obtains $n\le 22\Delta$ internally and deduces the stated $n\le 26\Delta$. The stronger bounds in the right column, the examples in Sections 4 and 6.2, the short-list obstruction in Section 7 and the appendices are outside the formal claims.

The archived proof sources, proof export and kernel transcripts are unchanged. The numbered statements and Table 1 agree byte for byte with the original TeX. The manuscript binding and finite checks refer to the files supplied here. See `LEAN_BUNDLE/SCOPE.md` and `LEAN_BUNDLE/verification.json` after unpacking for the precise correspondence and the provenance of the checks.

## Reproduction

Use Python 3.8 or later with its standard library. Run these commands in an empty directory containing the downloaded release files.

```sh
shasum -a 256 -c SHA256SUMS.txt
python3 -I -B -W error verify.py
tar -xzf two-unicast-lean4-v112.tar.gz
(cd LEAN_BUNDLE && shasum -a 256 -c SHA256SUMS)
shasum -a 256 -c LEAN_BUNDLE/manuscript.sha256
python3 -I -B LEAN_BUNDLE/supplementary/check_table.py main.tex
```

The Python program expands the printed graph, checks the budgets, depths and fan-out, and runs small tests of the shared word, masks, conditional resampling and marginal-preserving couplings. It tests the field identities on all $8^6$ scalar inputs, checks all seven recovery conditions for each binary code by matrix ranks, reproduces the nonlinear collision, and checks the arithmetic of the deficit, moment and covering bounds. The table check compares the printed rows to the recorded arcs of both graphs. Neither test enumerates all codes or checks the proof terms. The mathematical arguments for general block lengths are in the paper. Instructions for the archived proofs are in `LEAN_BUNDLE/README.md`.

Both figures and the bibliography are in the source. Rebuild separately with Tectonic.

```sh
mkdir -p build
SOURCE_DATE_EPOCH=1798243200 tectonic --keep-logs --outdir build main.tex
```
