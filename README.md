# A Zero-Error Gap for Two Unicast Pairs in a Noiseless Directed Network

**Qian Peng and Peiwei Wu**

Sole corresponding author — [Qian Peng](mailto:qianpeng@student.unimelb.edu.au)

[Preprint v1.1.1](https://doi.org/10.5281/zenodo.25694248) · [All versions](https://doi.org/10.5281/zenodo.25660619) · [Challenge](TwoUnicastChallenge.lean) · [Solution](TwoUnicastSolution.lean) · [Metadata](formalization.yaml)

Can two senders gain rate by allowing a vanishing probability of error on noiseless links? On the directed acyclic network in Table 1, each sender can transmit 168 bits per use with vanishing joint average error. Requiring both receivers to succeed on every message pair costs at least 1/26 bit per use in sum rate. The loss persists in the closed region, even if every relay changes its encoding function.

All three numbered results concern **deterministic local block codes**. Each source sees only its own message. Nodes may use different, possibly nonlinear functions on different outgoing edges. Each sink may use its entire incoming tuple to recover its own source's message. The messages are independent and uniform. The probability law in Lemma 2 changes the pairing of observations for analysis, without giving the encoders any randomness.

## What the comparison checks

The [Comparator configuration](comparator.json) selects the three numbered results and three local supporting theorems, in the order below. Line numbers in the first column refer to the deposited `main.tex`. The final three rows make proofs that were inline in the Lean bundle separately checkable.

| Source in v1.1.1 | Declaration and proof | Mathematical content |
| --- | --- | --- |
| Theorem 1, lines 73–84 | [`TwoUnicast.theorem1`](TwoUnicast.lean#L11) | The graph, the finite error and rate bounds, separation of the closed regions and restoration by one edge. |
| Lemma 1, lines 289–290 and 316–322 | [`TwoUnicast.Net.lemma1`](TwoUnicast/Pair.lean#L168) | Two conditional entropy bounds for each of the nine rows in Table 1. |
| Lemma 2, lines 458–463 | [`TwoUnicast.Net.lemma2`](TwoUnicast/Coupling.lean#L122) | Two conditional entropy bounds for every coupling with the specified projection marginals. |
| Table 1 and vertex count, lines 151–230 | [`TwoUnicast.SpecDefs.mem_vertices`](TwoUnicast/SpecDefs.lean#L103) | Every vertex occurs in the list used to construct the finite vertex type. |
| Uniform inputs, lines 70, 138 and 289 | [`TwoUnicast.Law.uniform_pos`](TwoUnicast/Entropy.lean#L43) | For every nonempty finite type $A$, the real weight $1/\lvert A\rvert$ is positive. |
| Same uniform law | [`TwoUnicast.Law.uniform_total`](TwoUnicast/Entropy.lean#L46) | For every such $A$, summing that weight over all elements gives one. |

### Theorem 1

Let $N_L,N_R$ be the sizes of the two finite nonempty message sets. The messages are independent and uniform. At length $n>0$ write $R_s=\log_2(N_s)/n$ and $\Delta=336n-\log_2(N_LN_R)$.

* The base graph has 76 vertices and 160 edges. A strictly increasing layer number along every edge certifies acyclicity.
* For each positive integer $n$ there is a code with $N_L=N_R=2^{168n}$. The fraction of all message pairs on which **either** sink errs is at most $2^{-n/27}$.
* Every exact length-$n$ base code satisfies $\Delta\ge n/26$ and $R_L+R_R\le336-1/26$. Thus $(168,168)$ belongs to the closed vanishing-error region and lies outside the closed zero-error region.
* Add just $a_V\to a_A$. For every real capacity $\eta>0$ the corner belongs to the augmented closed zero-error region. Whenever $n>0$ and $(n+1)\eta\ge9$, both sets can still have size $2^{168n}$ in **$n+1$ uses**, with zero error and at most 512 symbols on the new edge. The rates are $168n/(n+1)$. Nine bits per block suffice, with no assertion of optimality.

### Lemma 1

Fix any exact base code. Let $i$ range over $C,X,Y,K,P_C,P_X,P_Y,Q_B,Q_C$. Its owner sends $i$ and the opposite source sends $E_i$. The common encoder sees $(O_i,E_i)$, where $O_i$ is the observation in Table 1. Write $\Delta_s=168n-H(S_s)$ for the deficit of source $s$. Under the original uniform product law the two bounds are

$$
H(i\mid O_i,E_i)\le\Delta,\qquad
H(i\mid O_i)\le\Delta+\Delta_{\overline{s(i)}}.
$$

In [Pair](TwoUnicast/Pair.lean), `observation` takes the actual parent list of the common encoder and drops the last entry, $E_i$. The extra term in the second bound charges the source that owns this omitted port. Ports belonging to one source may be dependent.

### Lemma 2

For any exact base code put $m=(C,X)$ and $y=Y$. Couple these two projections in **any** way that preserves their two original marginals. Evaluate $A,B$ on the coupled inputs. Under that law $\nu$,

$$
H_\nu(m\mid A,B)\le\Delta,\qquad H_\nu(y\mid A,B)\le\Delta.
$$

A [`Law`](TwoUnicast/Entropy.lean#L35) assigns positive real weights summing to one on a finite support. Drop zero-mass pairs. For each remaining pair choose a left message realizing $m$ and a right message realizing $y$. Every such message pair is legal. This gives the map `f` in the statement. Conversely, mapping each atom through `f` and the two projections gives a coupling by the two [`Matches`](TwoUnicast/Coupling.lean#L16) conditions. [`abDep`](TwoUnicast/Ports.lean#L107) ensures that the representatives give the same $A,B$ values. The two projections may be dependent. The hypotheses impose no marginal law on the full messages chosen by the map. The deficit is still calculated from the original message sizes.

Both lemmas quantify over every natural $n$, including zero. At length zero all base words are constant, so exact decoding forces both message sets to be singletons. Neither lemma divides by $n$.

## Reading the model

* **Locality.** A word is the partition of message pairs into classes giving equal outputs. In [SpecDefs](TwoUnicast/SpecDefs.lean#L55), $X\le Y$ means that knowing $Y$ determines $X$. This gives a function on reachable inputs, which can be extended arbitrarily elsewhere. A join observes both words. `Fits` requires a finite alphabet of at most the indicated size. `P.cost X Y` computes $H(X,Y)-H(Y)$ in bits.
* **Wiring.** The 54 original outputs and 106 separate copies expand the [parent lists](TwoUnicast/SpecDefs.lean#L197). Each copy has the parent's capacity. [`physical_iff`](TwoUnicast/Wiring.lean#L26) proves that allowing a separate recoding on each copy gives the same constraints on the named words. Every recoding depends on the parent and forwarding the full parent is feasible.
* **Random tapes.** Section 1.2 of the paper fixes input-independent tapes, including shared randomness. The separate [`RandomBlock`](TwoUnicast/SpecDefs.lean#L395) model assigns a deterministic block to each tape value, with fixed message cardinalities and a monotone mean that preserves constants. [`fixTape` and `fixExact`](TwoUnicast/Regions.lean#L15) give a tape with error no larger than the mean and an exact block when the mean is zero. These are library results outside the six targets. The comparison makes no claim about message-dependent side information.
* **The extra edge.** The integer field of `mainArc .J` is a placeholder. At length $N$, [`budget`](TwoUnicastChallenge.lean#L151) allows at most $\lfloor 2^{\eta N}\rfloor$ letters on $J$ and at most $2^{hN}$ on an old wire of width $h$. Only $A$ reads $J$, directly from the encoder shared with $V$. At $\eta=0$ the alphabet is a singleton. [Deletion](TwoUnicast/Deletion.lean#L17) proves equivalence with removing this edge.
* **Limits.** [`supports`](TwoUnicast/SpecDefs.lean#L343) requires nonnegative target rates. For every $\varepsilon>0$ and threshold $N$, one positive length $n\ge N$ and one code meet both rate lower bounds within $\varepsilon$, with exact decoding or error at most $\varepsilon$ as specified. Taking $N=k+1$ and $\varepsilon=1/(k+1)$ gives the paper's sequence convention. Conversely, the two liminf bounds and error condition eventually meet any fixed positive tolerance together. `region` then takes the closure.

## Proof guide and limits

[Rows](TwoUnicast/Rows.lean) bounds both receivers' uncertainty using the common word once. [Pair](TwoUnicast/Pair.lean) also proves the bound after dropping the private port. [Coupling](TwoUnicast/Coupling.lean) completes the projections to source messages and uses the two remainder cuts. For the main converse ([`finiteGap`](TwoUnicast/Rows.lean#L279)), [Rows](TwoUnicast/Rows.lean) first derives the row-based conditional entropy bounds (`dC`, `dX`, `dY`, `kA`, `kB`, `kC`) under the original uniform product law; [`crossed`](TwoUnicast/Lift.lean#L123) applies the [lifting estimates](TwoUnicast/Lift.lean) to its resampled law and re-expresses the resulting bound in terms of entropies under the original law; and [`coreBound`](TwoUnicast/Bound.lean#L20) combines those original-law row bounds with `crossed` to derive $n\le22\Delta$ internally, yielding the $n\le26\Delta$ bound stated in Theorem 1. Lemma 1 (`omitPort`) and Lemma 2 have their own direct proofs.

[Syndrome](TwoUnicast/Syndrome.lean) counts binary matrices to obtain one that recovers missing slopes over the field of eight elements with the required error bound. [Encoder](TwoUnicast/Encoder.lean) checks the local functions and budgets. [Delivery](TwoUnicast/Delivery.lean#L185) uses a cover by 512 translations for exact delivery. The code fixes a successful index by choice, while the paper picks the least such index. The theorem asks only for existence. [Regions](TwoUnicast/Regions.lean) passes to the closed regions.

The library also proves depth and cut bounds, a jump in the zero-error sum-capacity supremum and equality of the one-pair regions on finite acyclic networks by [expurgation](TwoUnicast/Single.lean). These results lie outside the comparison. The three-source comparison in Appendix A, the alternative list argument with multiplicities in Appendix B, and the finite examples and checks in Appendix C are also excluded. No finite test is a proof premise.

The [later 31-vertex, 67-edge construction](https://doi.org/10.5281/zenodo.25670348) (v1.1.0, [all versions](https://doi.org/10.5281/zenodo.25668768)) uses a one-bit helper on a different graph. It is outside this formalization. The results here leave the full base zero-error region, the smallest separating network and the least coordination cost for this graph undetermined.

## Sources and provenance

The release title is *A Zero-Error Gap for Two Unicast Pairs in a Noiseless Directed Acyclic Network*, v1.1.1, 26 December 2026. The [earlier four-source paper](https://doi.org/10.5281/zenodo.25657358) determines both regions for four independent sources and seven receivers. This construction adapts its five internal words, field code and fixed-matrix translations. Here one sender may correlate its ports and one receiver may decode across all nine inputs. The earlier recovery conditions do not follow from the two demands.

The proof adapts conditional resampling and line–parabola methods associated with [Kaced and Romashchenko](https://doi.org/10.1109/TIT.2013.2274614). The common-word arrangement varies the [paired-output construction in §4](https://github.com/anadim/information-theory/blob/afdd40a1ec3bff310383716546e023a02926839b/multi-user-channels/network-coding/manuscript/PAPER-NETWORK-CODING.md), conditioning on just one opposite port in Lemma 1. The preprint's §1.1 gives these comparisons. The code proves the required bounds internally.

Langberg and Effros prove [equality for colocated sources and for index coding](https://arxiv.org/abs/1102.3162) and relate the general question to [edge removal](https://doi.org/10.1109/TIT.2019.2949803). The [two-unicast reduction of Kamath, Anantharam, Tse and Wang](https://arxiv.org/abs/1506.01105) treats exact zero-error feasibility. Their Theorem 6, Table II and Remark 5 explain the limits of that reduction for nonlinear capacity. Here the senders and sinks are distinct. A uniform finite-length converse rules out even a sequence of exact codes approaching the corner, and one specified edge restores it in the closure.

For network information theorists studying multiuser converses, Lemma 1 bounds uncertainty in every row despite joint decoding. Lemma 2 remains applicable after resampling changes which projections occur together. These bounds address the difficulty of controlling every local recoding when the two senders cannot jointly discard bad message pairs. Novelty and priority have not been assessed.

The [v1.1.1 proof archive](https://zenodo.org/records/25694248/files/two-unicast-lean4-v111.tar.gz) cites the [v1.0.0 manuscript](https://doi.org/10.5281/zenodo.25660620) and extends the [v1.1.0 Lean development](https://doi.org/10.5281/zenodo.25661527). Those two manuscripts have the same digest. Comparing the deposited TeX files shows that v1.1.1 adds a formalization note and updates the acknowledgments. Table 1 and the three numbered statements are unchanged.

| Manuscript | SHA-256 of `main.tex` |
| --- | --- |
| Earlier digest recorded by the proof bundle | `ba2a904d84fe35f999440befacaf750e36491088f6e0ba7c952d90d0375da15b` |
| v1.1.1 text used for alignment | `15d645776cbda1dc782e3ba49632c8f377b1fd8fe54adba389ea0d8655f378c3` |

## Package and review

The proof archive supplies 23 modules in `TwoUnicast/` plus the root `TwoUnicast.lean`. Fourteen of the 23 files match the archive byte for byte. Across the other nine files and the root, this package names the three supporting proofs, adjusts finite graph checks and makes casts of natural numerals to real numbers explicit. The mathematical bounds are unchanged.

Lean 4.35.0 and the [pinned Mathlib revision](lake-manifest.json) come from the proof release. [Lake](lakefile.toml) builds `TwoUnicast` and `TwoUnicastSolution` by default with warnings treated as errors. The Solution publicly imports the proof library. The separate `TwoUnicastChallenge` target imports only Mathlib modules and suppresses warnings for its six `sorry` placeholders. All six are selected. Comparator permits only `propext`, `Quot.sound` and `Classical.choice`.

Qian Peng and Peiwei Wu developed the framework and proof strategy and reviewed and revised the manuscript and formalization scope. Antigravity and Codex assisted with proof exploration, Lean formalization, verification scripts and drafting. Codex prepared the comparison, revised the finite graph proofs and performed a static review of the statements, wiring, source differences and metadata.

The supplied Git bundle identifies the proof revision as `c77f877e15fc3726a4c660b0663a086aca2b4e46`. The project reports a Colab pass of `lake comparator --paranoid` for this snapshot. The transcript records exit code zero and acceptance by Lean paranoid, lean4lean (17,658 declarations), nanoda, con-leche and con-ron (17,661 each with `--verified`), and Lean default.

**The sandbox was disabled.** The transcript warns of a Mathlib URL change and includes neither the commit hash nor the command line. The revision and invocation are therefore reported details. No protected Palomar verification, registration or independent human review is claimed.

Qian Peng, first author and maintainer, expressly grants the [MIT license](LICENSE) for this Lean 4 repository. The [Zenodo preprint record](https://zenodo.org/records/25694248) lists CC BY 4.0 for the publication.
