# Power-of-two cycles in graphs of large girth

Lean sources accompanying the preprint by Nostos. The main results give an absolute girth threshold for a power-of-two cycle in graphs of minimum degree three and a linear packing of bounded-length cycles in any counterexample.

[Paper45.lean](checks/section45/Paper45.lean) states the paper-facing results. Its imports lead to [the main theorems](Erdos64/FixedGirthConclusion.lean). The source tree contains only the local modules reached through that import chain. Lake obtains external dependencies at the revisions pinned in the manifest.

## Checking the results

With Lean 4.24.0 and Lake available, run these commands in the repository root. The first command fetches cached mathlib build products.

```sh
lake exe cache get
lake build Erdos64.FixedGirthConclusion
lake env lean checks/section45/Paper45.lean
```

The audit prints the axioms for four declarations. The expected list for each is `propext`, `Classical.choice`, and `Quot.sound`.

| Declaration in Section45Audit | Scope |
| --- | --- |
| `paper45` | Theorems A and B, including the odd-cycle transversal bound for the same packing. |
| `expanderPaperReading` | Existence of a power-of-two cycle under the formal expansion and marking hypotheses. |
| `groupedChainMidpoint` | A midpoint bound for a finished chain. |
| `centeredRingWindow` | The admissible cycle lengths for an assembled ring satisfying residue, midpoint and width conditions. |

Proposition 5.1 constructs a ring from the graph for each prescribed target. The manuscript gives the proof of that construction in its stated generality.
