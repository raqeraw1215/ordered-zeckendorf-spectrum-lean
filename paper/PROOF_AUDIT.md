# Proof and computation review

The manuscript and the Lean library describe games on all finite words, including the empty word. The four named theorems and the ballot-count corollary are kernel-checked. The finite reduction in Section 7 has a written proof and a separate executable computation. It is not claimed as a Lean theorem.

## Correspondence of statements

| Obligation | Check |
| --- | --- |
| A letter is a positive Fibonacci index | `indices` maps every stored letter to its successor. `indices_inj`, `indices_surj` and `indices_positive` check bijectivity onto positive words. `Upstream.step_iff` uses the published `StepAt` at the same position. Splitting paper index 2 and merging ones have separate clauses there. |
| Count moves with their positions | The play datum is a list of positions. `Move.unique` and `Walk.unique` make states and endpoints unambiguous. A legal play with a terminal endpoint is complete. No quotient by commuting moves is taken. |
| Progress on arbitrary words | `Move.stats` checks preservation of value, potential decrease and the one-letter bound. `completion` and `spectrum_finite` give a nonempty bounded spectrum. `normal_form` relates the endpoint to Mathlib's Zeckendorf list by a reversal and index shift. |
| Critical triples and disjoint operations | `critical` handles all pairs of rules on three letters. `refined_join` uses either a close join or an oriented detour. `Detour.walk` supplies exactly two additional moves. Disjoint positions are transported by the length of the rewritten pair. |
| Theorem A | `Change` has a shared suffix, same block endpoints and a constructor that passes under a common prefix. `Change.valid` checks completeness and the change of length. `coherence` joins arbitrary complete plays by a finite chain. `Chain.barrier` proves the numerical implication in `gaps`. |
| Theorem B | `merges_iff` checks exact shrinkage. `build_all` constructs an arbitrary target from its value in ones. `suffix_fill` does not assume a prescribed longest strategy. `standard_interval` includes the existence of a maximum and both directions of the interval identity, also at zero. |
| Theorem C | `state_moves` is an iff, including both boundary coordinates. `state_reachable`, `state_injective`, `finish_terminal` and `component` rule out extra or conflated vertices. `realize` and `decode` handle all lists. `code_injective` separates move positions. `dyckEquiv` is the fixed-length equivalence, and `allEquiv` is its graded version. `P` sums over complete scripts. `length_polynomial` evaluates that sum. |
| Ballot extension | `ballot_mem` checks the first-step recurrence against actual path constraints. `ballot_card` proves the binomial identity in additive form. `ballotEquiv` and `triangle_spectrum` cover all valid coordinates. |
| Local witness | `hole_witness` descends to the last mixed prefix. `separate` excludes all close joins. In `Witness` the quantification over *all* moves is essential, as is the singleton spectrum of the right branch. |
| Theorem D | `Thin` bounds the excess over the terminal word size. `Thin.bound` bounds shrinkage along every path. `Rigid.force` and `Rigid.run` move an available switch, or the earliest equal split, to the front of isolated prefixes. `prefer_join` gives equal-length joins within the auxiliary relation. `Anchor.unique` checks that distinct holes cannot use the same position. `one_merge_bound`, `no_merge_interval` and `equality_family` give the conclusions. |

## Stress tests and review notes

* The interval fails for general words already at $(2,2,3)$. The first-gap argument only uses an upper bound of two on the change of length, without any monotonicity assumption on the connecting chain.
* Some short joins with discrepancy two can be improved. For instance the triple $(b+2,b,b+1)$ also has a three-versus-two join. [peaks.py](../experiments/peaks.py) replays the improved table and checks both endpoints. The classification in Lean has unbounded inputs.
* Returning to the diagonal does not force a merge. For $m=3$, the position lists in Figure 1 give different plays with the same length. [check.py](../experiments/check.py) tests both, as well as the zero-coordinate conventions and every ballot polynomial for $0\le m\le40$.
* With two merges a switch-type witness can remain. The example $(2,4,6,8,7,8)$ has holes 3, 6, 8 and 10. Applying the one-merge proof to general words would lose its forbidden-triple hypothesis.
* For the separated-groups lemma the number of cross-group switches need not be the initial inversion count. Interpolation across a merge is necessary. The shift reduction uses the minimum over all reachable multisets, since just knowing the current smallest letter would be insufficient.
* The larger search stores whole packed words for cache identity, iterates distinct permutations, checks the multinomial count and aborts on a bit overflow. The independent Python implementation omits the coarse rank filter and uses unbounded integers.

## Verification evidence

[Clean project build](../logs/lake-build.log) · [Axiom transcript](../logs/axioms.log) · [Dependency summary](../logs/audit-summary.log) · [Triangle and interval checks](../logs/check.log) · [Table replay](../logs/peaks.log) · [Reduced search](../logs/reduction-cpp.log) · [Independent small search](../logs/reduction-python.log)

The audit covers 180 declarations, including every public theorem in the project files. Of these, 29 are axiom-free. The others use subsets of `propext`, `Classical.choice` and `Quot.sound`. The project uses no proof placeholders, extra axioms or native decision shortcuts. The kernel checks are reproducible with the pinned dependencies. This review was performed by the authoring AI with Lean and executable checks, without an independent referee.
