# The triplet Sombor index in Lean 4

**Volodymyr Osmuk** (Project lead) · [@volodimier](https://github.com/volodimier) · [ORCID 0009-0000-4026-2249](https://orcid.org/0009-0000-4026-2249) · [Citation](CITATION.cff)

Lean 4 verifies the three conjectures and the connected-graph corollary for every allowed order. All equality cases are unique up to relabelling.

**The corollary.** Fix the number of vertices n and the maximum degree d, with 3 ≤ d ≤ n−3. Among all connected simple graphs in this class, the unique minimizer is a tree with d−1 short leaves and one arm of length n−d. Every graph in the class that contains a cycle has strictly larger index.

These are proposed solutions to Section 5 of Xiaoye Ding, Xuewu Zuo and Akbar Jahanbani, [On the Triplet Sombor Index: Corrections and Extremal Results](https://match.pmf.kg.ac.rs/electronic_versions/Match98/n1/match98n1_457-476.pdf#page=19), MATCH 98 (2027), 457–476, [DOI 10.46793/match.98-1.46726](https://doi.org/10.46793/match.98-1.46726). The source questions are on pages 475–476. This AI-generated development has not been peer reviewed.

[Read the revised paper (PDF)](artifacts/Triplet-Sombor-Revised.pdf) · [Inspect the verification log](artifacts/Lean-Verification.txt) · [Download the project (ZIP)](https://github.com/volodimier/triplet-sombor-proof/raw/refs/heads/main/artifacts/Triplet-Sombor-Lean4.zip)

## Reviewing the formalization

Start with [Challenge.lean](Challenge.lean). It gives the index, the graphs and the eight claims in 145 lines using only Mathlib imports. Five claims give the bounds and all equality cases. The other three show that the proposed extremal graphs really do belong to the classes being compared. For example, the first claim proves that each of the three examples has exactly one cycle and that their scores are strictly ordered.

The eight `sorry` placeholders in that file mark the questions for [Palomar](https://palomar-registry.org/how-to-submit). [Solution.lean](Solution.lean) proves all eight without importing the question file. Lean's Comparator checks that the proofs answer those exact questions. The proof modules contain no placeholders.

[comparator.json](comparator.json) lists the claims and permitted axioms. [formalization.yaml](formalization.yaml) maps each claim to the published source and records prior work, authorship, automation and review. All submission files use the default paths at the repository root. [Local check results](artifacts/Palomar-Checks.txt) are included for reproducibility. Only Palomar can issue a registry entry.

The repository uses the [MIT license](LICENSE). Volodymyr Osmuk initiated and directed this project. ChatGPT and Codex generated the mathematical arguments, Lean code, checks and illustrated paper. No independent human peer review has taken place.

## Earlier proofs and Lean verification

**An earlier result for trees.** Meiling You and Hanyuan Deng proved the fixed-maximum-degree part of Conjecture 3, including uniqueness, in [*On higher-order Sombor index*](https://doi.org/10.22049/cco.2023.28658.1654), *Communications in Combinatorics and Optimization* **9** (3), 579–594 (2024), first published online on 10 September 2023. Their [Corollary 3, p. 589](https://comb-opt.azaruniv.ac.ir/article_14623_f60f8a2ae984bcb21f7626feb8c776a2.pdf#page=11) gives the same tree as `TSO.conjecture3_fixed`. For 3 ≤ d ≤ n−3 it has d−1 arms of length one and one arm of length n−d.

The two indices agree on trees. In [equation (4), p. 580](https://comb-opt.azaruniv.ac.ir/article_14623_f60f8a2ae984bcb21f7626feb8c776a2.pdf#page=2), take paths of length two. Every connected triple in a tree gives exactly one such path, and both sums use the original vertex degrees. A triangle gives three such paths but only one triplet. Our connected-graph corollary uses a separate spanning-tree argument.

Their results also imply the minimum among nonpath trees for n ≥ 6. While there are more than three leaves, choose a branching vertex farthest from a fixed leaf. At least two of its outward branches are paths to leaves. Detach the shorter of two such paths and attach it to the far end of the other. This removes one leaf and strictly lowers the score by their Lemma 2. A tree with three leaves has exactly one branching vertex, of degree three. Their Theorem 4 then gives the unique arm lengths 1, 1 and n−3. This deduction is separate from the explicit statement of their Corollary 3.

**Scope of the Lean contribution.** To the best of our knowledge, this is the first complete Lean 4 formalization of all three conjectures of Ding, Zuo and Jahanbani, including their equality cases and the connected-graph consequence of Conjecture 3.

This assessment is limited to the combined formalization and the public work we could locate as of 18 December 2026. Earlier manuscripts cover all three conjectures. Two projects already give Lean 4 proofs of Conjecture 2.

- **dwan-ith**, [*Proof of Ding–Zuo–Jahanbani Conjecture 3*](https://github.com/dwan-ith/math-conjectures/blob/e7df3424a6548043a0136d3ed0c658c7bed5db36/ding-zuo-jahanbani-3/triplet-proof.md), 7 December 2026, commit `e7df3424`. The written proof covers both tree results with uniqueness. The [Lean development](https://github.com/dwan-ith/math-conjectures/tree/e7df3424a6548043a0136d3ed0c658c7bed5db36/ding-zuo-jahanbani-3) verifies five local inequalities.
- **Pengcheng Zhou**, [*The Mantel-Turán Problem for the Triplet Sombor Index: Resolution and Lean 4 Formalization of a Conjecture of Ding, Zuo, and Jahanbani*](https://doi.org/10.5281/zenodo.25088742), [v1.0.0](https://doi.org/10.5281/zenodo.25088743), 11 December 2026, revised as [v1.0.1](https://doi.org/10.5281/zenodo.25273354), 16 December 2026. The [Lean theorem](https://github.com/meanpickle/triplet-sombor-conjecture-lean4/blob/v1.0.1/lean_tso/TripletSombor/Extremal.lean#L617-L621) strengthens Conjecture 2 to all triangle-free graphs on at least three vertices, including disconnected graphs, with uniqueness.
- **devvv1337**, [*Extremal triplet Sombor indices of trees and unicyclic graphs*](https://github.com/devvv1337/mathematical-results/blob/24945de3f88063c24f386829a4c75e8c1d163fc4/match/98-1-457/proof.pdf), 12 December 2026, commit `24945de3`. Propositions 1 and 2 give written proofs of Conjectures 1 and 3 with all equality cases.
- **Zachary J. Lewis**, [*Three conjectures on the triplet Sombor index*](https://github.com/ZachL111/open-conjectures-public/blob/v2026.12.16/problems/graph-hunt-2/triplet-sombor/triplet-sombor.pdf), 16 December 2026, 19:39:06 UTC, [release v2026.12.16](https://github.com/ZachL111/open-conjectures-public/tree/v2026.12.16/problems/graph-hunt-2/triplet-sombor). Theorems 1–3 cover all three conjectures. Theorem 3 includes the connected-graph corollary with uniqueness. The accompanying Lean 4 proofs cover Conjecture 2.

## Where to start

The repository root is a buildable Lean project. The ZIP contains the same proof modules, statement checks, verification logs, paper and [editable paper sources](paper/README.md).

Read [Results.lean](Triplet/Results.lean) for the conjectures and [Corollary.lean](Triplet/Corollary.lean) for the extension. The two files use `N` and `numVertices`, respectively, for the number of vertices. The expression `Nonempty (G ≃g H)` means that the vertices can be renamed to make the two graphs identical. [Models.lean](Triplet/Models.lean) proves that the comparison graphs belong to the relevant classes for every allowed size.

| Paper | Lean theorem | What it proves |
| --- | --- | --- |
| Pages 2–4 | `TSO.conjecture1` | Among connected graphs with one cycle and at least five vertices, a triangle with a tail minimizes the score. The cycle comes second with score 2√3 times the order. The star with one extra edge maximizes it. |
| Page 6 | `TSO.conjecture2` | Among connected triangle-free graphs on at least four vertices, the balanced complete bipartite graph maximizes the score. The parts differ in size by at most one. |
| Page 5 | `TSO.conjecture3` | Among trees on at least six vertices other than the path, the minimum occurs on the tree with three arms of lengths 1, 1 and n−3. |
| Page 5 | `TSO.conjecture3_fixed` | For maximum degree d between 3 and n−3, the minimizing tree has d−1 short leaves and one arm of length n−d. |
| Page 7 | `TSO.connected_fixed` | Among all connected graphs with the same n and d, that tree remains the unique minimizer. |

Each row includes an if-and-only-if statement for equality. In the first row the runner-up comparison excludes the minimizing shape. The strict separation of the three values is proved in `TSO.models1`.

## Why the corollary holds

Ding, Zuo and Jahanbani point out the lower bound on [page 476](https://match.pmf.kg.ac.rs/electronic_versions/Match98/n1/match98n1_457-476.pdf#page=20), following Conjecture 3. The proof here includes uniqueness.

1. [Spanning.lean](Triplet/Spanning.lean) constructs a spanning tree retaining every edge at a chosen vertex of maximum degree. Its maximum degree is therefore still d.
2. [Monotonicity.lean](Triplet/Monotonicity.lean) proves the spanning case of the authors’ Theorem 16. In a connected graph of order at least three, removing any nonempty collection of edges strictly lowers the score.
3. [Corollary.lean](Triplet/Corollary.lean) applies the tree bound to this spanning tree. Any extra edge makes equality impossible. The tree equality case then gives the unique shape.

The theorem `TSO.connected_fixed_strict` gives the strict inequality for a connected graph containing a cycle. The theorem `TSO.connected_fixed_value` gives the equivalent numerical bound in terms of [`treeMin`](Triplet/Trees.lean).

## What was checked

The public definition `TSO.tripletIndex` sums over all three-element vertex sets inducing a connected graph. It uses the original vertex degrees, takes the square root of the sum of their squares, and counts each set once. [Triples.lean](Triplet/Triples.lean) proves that the centred sum with a triangle correction equals that direct definition. It also proves invariance under relabelling.

[Unicyclic.lean](Triplet/Unicyclic.lean) proves the equivalence between a unique cycle and equally many vertices and edges for connected graphs. A cycle is identified by its undirected edge set, regardless of starting point or direction. [BroomIso.lean](Triplet/BroomIso.lean) proves the exact equivalence between excluding the path and having a branch vertex in the tree setting. The comparison graphs are explicit in [Witness.lean](Triplet/Witness.lean), [HubExact.lean](Triplet/HubExact.lean) and Mathlib.

Some formal proofs use different arguments from those on pages 2–7 of the paper.

- The paper bounds the largest unicyclic score by moving degree units. [Hub.lean](Triplet/Hub.lean) instead bounds the squares of the excess degrees above two.
- The counting lemma on page 3 motivates the lower bounds. [Local.lean](Triplet/Local.lean) transfers a credit of √12−3 from each leaf to its neighbour. The total is unchanged. The resulting local inequalities are used in [CycleMin.lean](Triplet/CycleMin.lean) and [Trees.lean](Triplet/Trees.lean).
- The paper uses derivatives for the triangle-free bound. [Balance.lean](Triplet/Balance.lean) proves algebraically that, for fixed sum, the bound increases with the product of the two degrees.
- Page 7 grows a tree from a star. The formal proof chooses a minimal connected spanning subgraph retaining that star and proves it has no cycle.

Lean checks the formal theorem statements and proofs. A mathematical referee can still assess how those statements match the original questions, the alternative arguments in the paper, and the literature.

## Comparing the formal statements with the paper

[StatementCheck.lean](StatementCheck.lean) restates the three conjectures and the corollary using a second expression for the score and explicit descriptions of the edges. It derives these statements from the project theorems. In particular, it rules out any score strictly between the minimum and the cycle's score, checks the two part sizes for odd and even orders, and verifies the tree formula at every permitted degree. The corollary check uses an explicit cycle as its witness for strictness.

[StatementCheck.txt](artifacts/StatementCheck.txt) records the comparison, the 13 axiom checks for these restatements and the fresh build of the proof modules. This checks how the results translate between two formal descriptions. Matching them to the published wording still calls for mathematical judgment.

## Reproduce the verification

[lean-toolchain](lean-toolchain) selects Lean 4.37.0. The [Lake manifest](lake-manifest.json) pins Mathlib v4.37.0 and its dependencies. With [elan](https://github.com/leanprover/elan), Git and Python 3.10 or later installed, run the following in the project root. The first command downloads the cache for the Mathlib imports the proofs need.

```sh
lake exe cache get $(awk '/^public import Mathlib\./ {print $3}' Triplet/*.lean Challenge.lean | sort -u)
lake build
lake env python3 verify.py
```

The default build includes both the proof library and `Solution`. The [verification script](verify.py) recompiles them in a fresh directory, treats warnings as errors, checks the axiom lists and replays the proofs. A successful run ends with `VERIFICATION PASSED`. The script runs the two memory-intensive replay passes one at a time.

To inspect the individual checks after the default build, use these commands.

```sh
lake env lean -DwarningAsError=true Audit.lean
lake env lean -DwarningAsError=true StatementCheck.lean
lake env lean -DwarningAsError=true --run Replay.lean
lake env lean -DwarningAsError=true --run Replay.lean --solution
lake build Challenge
```

Only the last command should warn about the eight deliberate placeholders. For an independent comparison, use a **separate fresh checkout** with no existing `.lake` directory. Run as an unprivileged user on Linux with bubblewrap available.

```sh
lake comparator --paranoid
```

## Verification evidence

- [Lean-Verification.txt](artifacts/Lean-Verification.txt) records the clean build and 45 axiom checks. These cover 24 project results and supporting facts, the eight public proofs in `Solution` and 13 comparisons with alternative definitions. The only reported axioms are `propext`, `Classical.choice` and `Quot.sound`.
- [Replay.lean](Replay.lean) checks 651 declarations in the 27 library modules, then 693 in 28 modules when `Solution` is included. Each pass uses Lean's own kernel with only the external imports loaded. It also checks that the proof modules do not import `Challenge`. The statement comparison runs separately.
- [Palomar-Checks.txt](artifacts/Palomar-Checks.txt) records the local metadata, source, import, Comparator and external proof checks. This host could not start Comparator's nested sandbox. The local run used an outer bubblewrap sandbox with socket creation blocked and compared separately generated exports. Lean’s kernel and all five bundled external checkers accepted the same proof export. Palomar runs its own checks on the submitted Git commit.
- The separate Lake run produced the [build](lake-build.log), [axiom audit](lake-audit.log), [statement comparison](lake-statements.log) and [kernel replay](lake-replay.log) logs.

The local verification reports predate the ORCID update. The Lean files are unchanged. [SHA256SUMS](SHA256SUMS) lists the distributed files and their checksums. On Linux, run `sha256sum -c SHA256SUMS` inside the project directory to check the contents. The ZIP contains its own checksum list for the files inside it.
