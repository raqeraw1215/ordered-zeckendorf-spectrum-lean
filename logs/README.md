# Reproduction record

These are transcripts from 29 December 2026 UTC. All commands run at the repository root, apart from the TeX command in the paper directory. The logs contain no dependency binaries.

## Formal library

Lean 4.24.0 (797c613eb9b6d4ec95db23e3e00af9ac6657f24b), Lake 5.0.0-src+797c613, Windows x86-64. All nine dependency checkouts were matched to their manifest revisions. The clean step targets the project and retains cached dependencies.

```sh
lake clean Ordered
lake build
lake env lean Audit.lean
python experiments/audit.py logs/axioms.log
```

The build output is [lake-build.log](lake-build.log). The Lean audit produced [axioms.log](axioms.log). The parser checks the transcript against the public declarations, rejects unexpected axioms and reports the [summary](audit-summary.log). On a new run, save the output of the third command to a fresh file and give its path to the fourth.

## Independent computations

Python 3.11.0 was run with assertions enabled.

| Command | Output |
| --- | --- |
| `python experiments/check.py` | [Counts, supports, states and example routes](check.log) |
| `python experiments/peaks.py` | [Symbolic table replay](peaks.log) |
| `python experiments/play.py 2 4 6 8 7 8 --length 9 --hole 10` | [Sample play and last fork](example.log) |
| `python experiments/reduction.py 7` | [Small reduced search](reduction-python.log) |
| `zig c++ -std=c++17 -O3 experiments/holes.cpp -o holes.exe` followed by `./holes.exe 9` | [Large reduced search, standard output](reduction-cpp.log) |

The C++ driver was Zig 0.14.1. Progress counters on standard error are omitted. In each C++ frequency line the first entry counts words with zero holes, the second counts words with one hole, and so on. The additional terminal-size statistic is exploratory. Neither computation is used as an oracle by Lean.

## Manuscript

Tectonic 0.17.0 compiled [main.tex](../paper/main.tex) with cached packages, using `tectonic --only-cached --keep-logs main.tex`. The [compilation transcript](paper-build.log) records the final run. Remove the cache-only flag on a machine that still needs the TeX bundle. The PDF uses embedded fonts and a native TikZ diagram.
