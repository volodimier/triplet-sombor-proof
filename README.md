# The triplet Sombor index in Lean 4

Lean verified all three conjectures for arbitrary finite simple graphs in the stated ranges, including uniqueness up to relabelling. The tree conjecture has two parts, so there are four main theorem statements.

These are proposed solutions to Section 5 of Xiaoye Ding, Xuewu Zuo and Akbar Jahanbani, [On the Triplet Sombor Index: Corrections and Extremal Results](https://match.pmf.kg.ac.rs/electronic_versions/Match98/n1/match98n1_457-476.pdf#page=19), MATCH 98 (2027), 457–476, [DOI 10.46793/match.98-1.46726](https://doi.org/10.46793/match.98-1.46726). The source questions are on pages 475–476. This AI-generated development has not been peer reviewed. Priority has not been established.

[Read the revised paper (PDF)](artifacts/Triplet-Sombor-Revised.pdf) · [Inspect the verification log](artifacts/Lean-Verification.txt) · [Download the original Lean project (ZIP)](artifacts/Triplet-Sombor-Lean4.zip)

## Where to start

The repository root is a buildable Lean project. The ZIP preserves the original distribution. Both contain the same proof modules. The repository also includes a separate check of the conjecture statements.

Read [Results.lean](Triplet/Results.lean) for the actual statements. In that file, `N` is the number of vertices. The expression `Nonempty (G ≃g H)` means that the vertices can be renamed to make the two graphs identical. [Models.lean](Triplet/Models.lean) proves that the comparison graphs belong to the relevant classes for every allowed size.

| Paper | Lean theorem | What it proves |
| --- | --- | --- |
| Pages 2–4 | `TSO.conjecture1` | Among connected graphs with one cycle and at least five vertices, a triangle with a tail minimizes the score. The cycle comes second with score 2√3 times the order. The star with one extra edge maximizes it. |
| Page 6 | `TSO.conjecture2` | Among connected triangle-free graphs on at least four vertices, the balanced complete bipartite graph maximizes the score. The parts differ in size by at most one. |
| Page 5 | `TSO.conjecture3` | Among trees on at least six vertices other than the path, the minimum occurs on the tree with three arms of lengths 1, 1 and n−3. |
| Page 5 | `TSO.conjecture3_fixed` | For maximum degree d between 3 and n−3, the minimizing tree has d−1 short leaves and one arm of length n−d. |

Each row includes an if-and-only-if statement for equality. In the first row the runner-up comparison excludes the minimizing shape. The strict separation of the three values is proved in `TSO.models1`.

## What was checked

The public definition `TSO.tripletIndex` sums over all three-element vertex sets inducing a connected graph. It uses the original vertex degrees, takes the square root of the sum of their squares, and counts each set once. [Triples.lean](Triplet/Triples.lean) proves that the centred sum with a triangle correction equals that direct definition. It also proves invariance under relabelling.

[Unicyclic.lean](Triplet/Unicyclic.lean) proves the equivalence between a unique cycle and equally many vertices and edges for connected graphs. A cycle is identified by its undirected edge set, regardless of starting point or direction. [BroomIso.lean](Triplet/BroomIso.lean) proves the exact equivalence between excluding the path and having a branch vertex in the tree setting. The comparison graphs are explicit in [Witness.lean](Triplet/Witness.lean), [HubExact.lean](Triplet/HubExact.lean) and Mathlib.

The formal proofs take some different routes from the six-page paper.

- The paper bounds the largest unicyclic score by moving degree units. [Hub.lean](Triplet/Hub.lean) instead bounds the squares of the excess degrees above two.
- The counting lemma on page 3 motivates the lower bounds. [Local.lean](Triplet/Local.lean) transfers a credit of √12−3 from each leaf to its neighbour. The total is unchanged. The resulting local inequalities are used in [CycleMin.lean](Triplet/CycleMin.lean) and [Trees.lean](Triplet/Trees.lean).
- The paper uses derivatives for the triangle-free bound. [Balance.lean](Triplet/Balance.lean) proves algebraically that, for fixed sum, the bound increases with the product of the two degrees.

Lean checks the formal theorem statements and proofs. A mathematical referee can still assess how those statements match the original questions, the alternative arguments in the paper, and the literature.

## Comparing the formal statements with the paper

[StatementCheck.lean](StatementCheck.lean) restates the three conjectures using a second expression for the score and explicit descriptions of the edges. It derives these statements from the project theorems. In particular, it rules out any score strictly between the minimum and the cycle's score, checks the two part sizes for odd and even orders, and verifies the tree formula at every permitted degree.

[StatementCheck.txt](artifacts/StatementCheck.txt) records the comparison, the 12 axiom checks and the fresh build of the proof modules. This checks how the results translate between two formal descriptions. Matching them to the published wording still calls for mathematical judgment.

## Reproduce the verification

The toolchain is Lean 4.24.0 with Mathlib v4.24.0. With [elan](https://github.com/leanprover/elan) and Git installed, open a terminal in the folder containing this README. Initial setup requires network access and enough space for Lean and Mathlib.

```sh
lake update
lake exe cache get
lake build
lake env lean -DwarningAsError=true Audit.lean
lake env lean -DwarningAsError=true StatementCheck.lean
lake env lean --run Replay.lean
```

For a separate clean build of the original proof modules with Python 3.10 or later, run the following command after fetching the dependencies. The statement comparison runs separately with the Lean command above.

```sh
lake env python3 verify.py
```

The Python driver uses a fresh temporary directory for compiled project modules, treats Lean warnings as errors, checks the output of 18 axiom queries and runs the kernel replay. It exits with failure if a check fails. The last line of a successful run is `VERIFICATION PASSED`.

## Evidence included

[Lean-Verification.txt](artifacts/Lean-Verification.txt) records the clean source build, the definitions and theorem statements printed by Lean, all 18 axiom queries and the replay. All 24 project modules compiled. All 642 distinct project declarations passed a second check with Lean's kernel in an environment containing only the external imports. Mathlib and the Lean toolchain are dependencies. The replay uses the same kernel implementation.

The only axioms reported were `propext`, `Classical.choice` and `Quot.sound`. These are Lean's standard principles for equivalent propositions, choosing witnesses and quotient types. No project axiom, unfinished proof or native-code shortcut is used.

A separate Lake build of the same sources also passed. [lake-build.log](lake-build.log), [lake-audit.log](lake-audit.log) and [lake-replay.log](lake-replay.log) contain its output. The dependency-source warning in these logs comes from using a local Mathlib v4.24.0 checkout with the released Mathlib cache in the verification environment. The portable Lake configuration requests the same release from Git. The machine-specific manifest and compiled objects are excluded.

[SHA256SUMS](SHA256SUMS) lists the distributed files and their checksums. On Linux, run `sha256sum -c SHA256SUMS` inside the project directory to check the contents.
