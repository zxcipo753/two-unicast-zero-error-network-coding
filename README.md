# A Zero-Error Gap for Two Unicast Pairs in a Noiseless Directed Acyclic Network

[Qian Peng](https://orcid.org/0009-0009-2486-2485) and [Peiwei Wu](https://orcid.org/0009-0008-3096-1669)  
December 26, 2026 · Correspondence to [Qian Peng](mailto:qianpeng@student.unimelb.edu.au)

[Paper](main.pdf) · [LaTeX source](main.tex) · [Verification program](verify.py) · [Citation](CITATION.cff) · [MIT license](LICENSE)

## Result

Two independent unicast pairs are enough for the closed zero-error and vanishing-average-error capacity regions to differ. With one pair, max-flow min-cut gives the same capacity under both criteria. Each sink in the construction demands just its own source message, and every relay can use arbitrary nonlinear functions on its outgoing edges.

| Network | Error criterion | Guarantee |
| --- | --- | --- |
| $G$ with 76 vertices and 160 edges | Vanishing joint average error | Both rates equal 168 bits per use and the block error is at most $2^{-n/27}$. |
| $G$ | Zero error | Every block code satisfies $R_L+R_R\le 336-1/26$. |
| $G$ with the single extra edge $a_V\to a_A$ of capacity $\eta>0$ | Zero error | Nine bits on the new edge suffice for both rates to reach $168n/(n+1)$ whenever $(n+1)\eta\ge9$. |

Theorem 1 proves the finite-length bound $\Delta=336n-\log_2(N_LN_R)\ge n/26$. It excludes a neighborhood of $(168,168)$ even after taking the zero-error closure. Removing the new edge causes a discontinuity in the zero-error sum capacity. The minimum of two refers to the number of pairs. The exact zero-error region of $G$ and the optimal coordination cost remain open.

The [earlier four-source paper](https://doi.org/10.5281/zenodo.25657358) determines both regions for a network with seven receivers. Here a single source can correlate its own ports and a single receiver can decode jointly across all its inputs. Lemma 1 bounds what two terminal wires must convey together. Lemma 2 lifts arbitrary couplings of two source projections to full messages, which makes the bound usable after resampling.

## Reading guide

- Table 1 and Figure 1 specify the graph and the pairing of the terminal wires. Sections 3–5 prove the converse.
- Section 6 gives the code over the field of eight elements. Figure 2 in Section 7 traces the shift index to the encoders that read it.
- Appendices A and B give a three-source comparison and an alternative finite-list argument. Appendix C illustrates two ways that decoding can fail.

## Reproduce the finite checks

Run from the directory containing both `verify.py` and `main.tex`. Python 3.8 or later and its standard library suffice.

```sh
OMP_NUM_THREADS=1 python3 -I -B -W error verify.py
```

The last line of a successful run is `PASS`. The program reads the three parts of Table 1 and selected constants in the LaTeX source. It checks the corresponding graph templates and numerical identities independently of the typesetting.

| Check | Scope |
| --- | --- |
| Graph | Both graphs, source and sink budgets of 168, depths 9 and 10, parent reachability, four copies of $A$ and six of $W$. The extra edge is marked with its nine-bit block cost for the topology check. |
| Binary projections | 661 normalized three-source choices and 1,262 admissible fibers. The two-source test counts 679,040 weighted cases, including 20,160 where crossing creates ambiguity. These are tests of local maps and fibers. |
| Couplings and masks | 4,140 partitions, with 37 grid couplings for each of 279 eligible partitions. Separate finite tests exercise paired terminal wires and two auxiliary ports sharing a mask. |
| Field code | All 262,144 scalar inputs, unordered-pair packing, interpolation, secondary recovery, bitwise masks, short shifts and a nonlinear recoding that produces a collision at the entire left sink. |
| Inequalities | Integer coefficients of chain-rule identities, exact rational moment comparisons at selected lengths, the decay and covering constants, and the arithmetic of the rate and list bounds. |

The all-code converse, conditional independence arguments, existence of suitable matrices and shifts at every block length, and passage to closed regions are analytic proofs in the paper. The finite tests do not enumerate arbitrary network codes.

## Integrity and build

Check the seven files in [the manifest](SHA256SUMS.txt) before rebuilding.

```sh
shasum -a 256 -c SHA256SUMS.txt
```

The bibliography and both diagrams are included in `main.tex`. Build a separate copy with Tectonic.

```sh
mkdir -p build
SOURCE_DATE_EPOCH=1798243200 tectonic --keep-logs --outdir build main.tex
```

The result is `build/main.pdf`. A different engine or TeX bundle may produce different PDF bytes.


## Lean 4 Formalization Archive (`v1.1.0`)

The verified Lean 4 companion archive `TwoUnicastZeroError_L81_4K_verified.tar.gz` proves every clause of Theorem 1, the zero-error sum-capacity jump under edge deletion, and the minimality of two unicast pairs (`paper_complete = true` for the main theorem scope) under standard axioms only (`propext`, `Classical.choice`, `Quot.sound`), independently checked across Lean 4 (`lake --wfail build`), `leanchecker`, `leanchecker-paranoid`, and `nanoda_bin` (passed independent post-4K fidelity audit with `0 P0 / 0 P1`). Appendix comparisons and finite illustrative examples remain analytic alongside `verify.py`.
