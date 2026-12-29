# Sharp Length Gaps and Catalan Distributions in the Ordered Zeckendorf Game

[Read the paper](paper/main.pdf) · [LaTeX](paper/main.tex) · [Lean entry point](Ordered.lean) · [Prior work](PRIOR_ART.md) · [Proof audit](paper/PROOF_AUDIT.md)

From the word **(2, 2, 3)** there are exactly two complete plays.

```text
(2,2,3) ───────────────────────────────→ (2,4)
(2,2,3) → (1,3,3) → (1,1,4) ──────────→ (2,4)
```

The lengths are 1 and 3. This is the smallest example of the largest possible gap.

## Verified results

Write $S(w)$ for the set of complete play lengths from $w$. Let $Z(N)$ count the terms in the Zeckendorf representation of the value $N$ of $w$, with $Z(0)=0$. Positions are counted from zero in the current word and distinguish plays.

* **Arbitrary words.** Consecutive elements of $S(w)$ differ by at most two. Two complete plays are connected by replacements of one to three moves by one to three moves with the same endpoints. Every hole has a prefix to a state with exactly two legal positions, in a triple $(x,x,x+1)$ for $x\ge2$ or $(x+1,x,x+1)$ for $x\ge1$. The right successor has a singleton spectrum.
* **Standard start.** From $n$ ones the spectrum is the entire integer interval from $n-Z(n)$ to the maximum. At successive cuts of a longest play, replace the prefix by merges alone.
* **Catalan family.** For $U_m=(2,4,\ldots,2m,2m,2m+1)$ the length polynomial is

$$P_m(q)=\sum_{d=0}^m \frac{1}{d+1}\binom{2d}{d}q^{2d+1}.$$

  The bijection records splits as up- and down-steps and leaves the last merge implicit. All odd lengths from 1 through $2m+1$ occur. There are exactly $m$ holes. The extension $U_0=(1,1)$ is included.
* **Every triangular state.** At $(i,i+h)$ the length $2d+h+1$ occurs for $0\le d\le i$, with multiplicity $\binom{2d+h}{d}-\binom{2d+h}{d+h+1}$. There are no other lengths.
* **Total holes with at most one merge.** For $\ell=|w|\le Z(N)+1$ the number of missing lengths between the minimum and maximum is at most $\max(0,\ell-2)$. With no merge it is zero. The one-merge bound is sharp for every $\ell\ge3$.

The same bound on the **total** number of holes for arbitrary words remains a conjecture. The paper gives a reduction to finitely many cases at each word length. The independent computation rules out counterexamples through nine letters with no bound on the positive indices. For nine letters it covered 158,483 reduced multisets and 6,159,113,367 distinct ordered words, of which 55,440 attain seven holes. The reduction and computation are separate from the Lean proofs.

## Where to look

| Topic | Lean source and main declarations in `Ordered` |
| --- | --- |
| Rule equivalence | [Conventions](Ordered/Conventions.lean), [Upstream](Ordered/Upstream.lean) · `move_iff_paper`, `Upstream.step_iff` |
| Game and termination | [Game](Ordered/Game.lean) · `Move.decrease`, `termination`, `completion`, `spectrum_finite` |
| Critical pairs and length gaps | [Local](Ordered/Local.lean), [Spectrum](Ordered/Spectrum.lean) · `critical`, `refined_join`, `coherence`, `gaps` |
| Standard start | [Interval](Ordered/Interval.lean) · `normal_form`, `build_all`, `suffix_fill`, `standard_interval` |
| State graph | [Triangle](Ordered/Triangle.lean) · `component`, `state_injective`, `state_moves` |
| Positional bijection | [Paths](Ordered/Paths.lean), [Bijection](Ordered/Bijection.lean) · `code`, `decode`, `dyckEquiv`, `allEquiv` |
| Enumeration | [Catalan](Ordered/Catalan.lean), [Ballot](Ordered/Ballot.lean) · `length_polynomial`, `play_count_binomial`, `ballot_count`, `triangle_spectrum` |
| Local witness | [Witness](Ordered/Witness.lean) · `hole_witness`, `Witness.neighbors` |
| Isolated lengths | [Thin](Ordered/Thin.lean), [Priority](Ordered/Priority.lean), [Rigid](Ordered/Rigid.lean) · `Rigid.force`, `prefer_join`, `rigid_unique` |
| One-merge theorem | [OneMerge](Ordered/OneMerge.lean) · `one_merge_bound`, `no_merge_interval`, `equality_family` |

In the paper and Python programs a letter $i$ represents $F_i$ with $F_1=1, F_2=2$. In Lean a stored letter $a$ represents paper index $a+1$. Thus every natural-number list is valid. For example the first example above is `[1,1,2]` in Lean. The bridge uses the source paper's positive-index rules at each position. The root library imports no experimental output.

## Reproduce

Lean is pinned to `leanprover/lean4:v4.24.0`, with [Mathlib at f897ebcf72cd](https://github.com/leanprover-community/mathlib4/tree/f897ebcf72cd16f89ab4577d0c826cd14afaafc7). The manifest also pins transitive dependencies. In a clone with Git and Elan installed, run

```sh
lake exe cache get
lake clean Ordered
lake build
lake env lean Audit.lean > audit-local.txt
python experiments/audit.py audit-local.txt
```

The first command obtains the Mathlib cache. The clean step removes this project's build products while retaining the dependencies. [Audit.lean](Audit.lean) requests the axioms for all public theorem declarations and the named noncomputable maps. The [recorded transcript](logs/axioms.log) contains 180 results, all within the standard Lean axiom set. See the [build log](logs/lake-build.log) and [audit summary](logs/audit-summary.log).

The Python programs use only the standard library (Python 3.10 or later). Run from the repository root with assertions enabled.

```sh
python experiments/check.py
python experiments/peaks.py
python experiments/reduction.py 7
```

The first two recompute positions and polynomials through $m=40$, check both diagram routes, test the interval through $n=18$, and replay the critical table for all 9,061 competing triples through index 35. The third is an independent check of the reduction in Section 7. Python integers have arbitrary precision.

To inspect a specific word, request an attainable length and an interior hole. For example,

```sh
python experiments/play.py 2 4 6 8 7 8 --length 9 --hole 10
```

prints all coefficients, a nine-move play and an eight-move prefix leading to the fork $(2,2,3,6,10)$. Its residual hole is 2. Both flags are optional. The program explores the reachable graph, which can grow quickly. See the [example transcript](logs/example.log).

For the larger search use a C++17 compiler with the GCC/Clang bit-count intrinsics. The recorded run used Zig 0.14.1 as a C++ driver. For a short smoke test replace 9 by 6. The full run uses about 1 GB of memory and checks billions of words.

```sh
g++ -O3 -std=c++17 experiments/holes.cpp -o holes
./holes 9
```

[Experiment logs](logs) contain the histograms. The large run uses a fixed-size cache with full-key comparisons and aborts on support overflow. Its outcome does not enter the proof checker.

Build the [manuscript](paper/main.tex) with `tectonic paper/main.tex` or run pdfLaTeX twice from `paper/` with the usual AMS, Latin Modern, booktabs, TikZ, geometry, microtype, fancyhdr and hyperref packages. No shell escape or external figure is needed.

## Provenance

The research brief supplied the main proposals, candidate bijection, prefix idea and preliminary tests. OpenAI Codex developed the proofs and software, checked the literature, ran the verification and prepared the manuscript. No independent peer review is claimed. [Prior work](PRIOR_ART.md) distinguishes the already known potential, longest strategy, merge-only construction and unordered results. [Third-party material](THIRD_PARTY.md) documents the two reused upstream definitions and license.
