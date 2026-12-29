# Third-party material

[Ordered/Upstream.lean](Ordered/Upstream.lean) includes the two definitions
`MoveKind` and `StepAt` from Google DeepMind,
[formal-papers-2025, Game.lean](https://github.com/google-deepmind/formal-papers-2025/blob/2b76adaaed316373e74e4d8467083fc1f8d8b6c7/arxiv/2508.20222/Papers/arxiv_2508_20222/Game.lean).
The source blob is `02558ee9f97b9eeef45e5d3526376a948e1615ba`. The definitions
appear inside the namespace `Ordered.Upstream` with different surrounding
imports and new proofs. The upstream [repository license](https://github.com/google-deepmind/formal-papers-2025/blob/2b76adaaed316373e74e4d8467083fc1f8d8b6c7/LICENSE)
is included in [LICENSES/Apache-2.0.txt](LICENSES/Apache-2.0.txt) for this material.

The upstream [attribution](https://github.com/google-deepmind/formal-papers-2025/tree/2b76adaaed316373e74e4d8467083fc1f8d8b6c7/arxiv/2508.20222)
identifies the source paper as Ivan Bortnovskyi, Michael Lucas, Steven J. Miller,
Iana Vranesko, Ren Watson and Cameron White, [The Ordered Zeckendorf Game](https://arxiv.org/abs/2508.20222v2).
Copyright © 2025–2026 the authors, [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/)
([legal code](https://creativecommons.org/licenses/by/4.0/legalcode)). The upstream
formalization is an AI-generated adaptation and comes without warranties.
No endorsement by these authors or by the projects cited here is implied.

The project imports [Mathlib](https://github.com/leanprover-community/mathlib4/tree/f897ebcf72cd16f89ab4577d0c826cd14afaafc7)
through Lake. Its source and compiled dependencies are not distributed in this repository.
The LaTeX style follows the requester's [SymmetricFour.tex](https://github.com/raqeraw1215/symmetric-four-fake-gaussian-lean/blob/main/paper/SymmetricFour.tex).
