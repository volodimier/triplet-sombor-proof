module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph

/-!
# Extremal graphs for the triplet Sombor index

Ding, Zuo and Jahanbani, MATCH 98 (2027), 457–476, Section 5, Conjectures 1–3
and the observation following Conjecture 3. DOI 10.46793/match.98-1.46726.

All graphs are finite, simple and undirected. Equality of shapes means that
there exists a graph isomorphism, so vertex labels do not matter. The example
theorems establish that each proposed extremizer belongs to its stated class.

This file is a specification. The eight theorem bodies are intentional
placeholders, one for each statement in `comparator.json`. All definitions
are given in full. `Solution.lean` imports the proofs without importing this
file. Comparator checks that the solution proves these same statements
using only the permitted axioms. The placeholders play no role in the proofs.
-/

@[expose] public section

noncomputable section
namespace TripletSombor
open Finset SimpleGraph
open scoped Classical

variable {V : Type} [Fintype V] (G : SimpleGraph V)
local notation "N" => Fintype.card V

/-- Sum over unordered sets of three vertices with connected induced graph.
Each set contributes once, even a triangle. Degrees are taken in the full graph. -/
def index : ℝ :=
  ∑ s ∈ (univ.powersetCard 3).filter (fun s : Finset V => (G.induce (↑s : Set V)).Connected),
    Real.sqrt (∑ x ∈ s, (G.degree x : ℝ) ^ 2)

/-- There is exactly one cycle, identified by its set of undirected edges.
Changing the start or orientation leaves this set unchanged. -/
def oneCycle [DecidableEq V] : Prop :=
  ∃! s : Finset (Sym2 V), ∃ (x : V) (w : G.Walk x x), w.IsCycle ∧ w.edges.toFinset = s

/-- No three vertices form a triangle. Adjacency already excludes equal endpoints. -/
def triangleFree : Prop := ∀ a b c, ¬ (G.Adj a b ∧ G.Adj b c ∧ G.Adj c a)

/-- Undirected graph on the labels 0 through n−1. The predicate specifies
the edges in increasing endpoint order, and `fromRel` adds the reverse direction. -/
def graph (n : ℕ) (edge : ℕ → ℕ → Prop) : SimpleGraph (Fin n) :=
  SimpleGraph.fromRel fun i j => i.val < j.val ∧ edge i.val j.val

/-- Triangle 0,1,2 with one path 0,3,4,...,n−1 attached at 0. -/
def pendant (n : ℕ) := graph n fun i j =>
  j ≤ 2 ∨ (i = 0 ∧ j = 3) ∨ (3 ≤ i ∧ j = i + 1)

/-- Star with centre 0 and one extra edge between leaves 1 and 2. -/
def augmentedStar (n : ℕ) := graph n fun i j =>
  i = 0 ∨ (i = 1 ∧ j = 2)

/-- Complete bipartite graph with parts of sizes floor(n/2) and ceil(n/2).
Natural number division rounds down, so the second size is n minus the first. -/
def balanced (n : ℕ) := completeBipartiteGraph (Fin (n / 2)) (Fin (n - n / 2))

/-- The spider F(n,d) has d−1 one-edge arms and one path 0,d,d+1,...,n−1
of length n−d. For d = 3 it is a path on n−1 vertices with one leaf added
at its second vertex. -/
def spider (n d : ℕ) := graph n fun i j =>
  (i = 0 ∧ j ≤ d) ∨ (d ≤ i ∧ j = i + 1)

/-- For every n ≥ 5 the three unicyclic examples are admissible, and their
scores are strictly ordered from the minimum through second place to the maximum. -/
theorem unicyclic_examples (n : ℕ) (hn : 5 ≤ n) :
    ((pendant n).Connected ∧ oneCycle (pendant n)) ∧
    ((cycleGraph n).Connected ∧ oneCycle (cycleGraph n)) ∧
    ((augmentedStar n).Connected ∧ oneCycle (augmentedStar n)) ∧
    index (pendant n) < index (cycleGraph n) ∧
    index (cycleGraph n) < index (augmentedStar n) := by
  sorry

/-- Conjecture 1. The triangle with a path minimizes the score. Among all
other unicyclic graphs the cycle minimizes it, with score 2√3 n. The star
with one extra edge maximizes it. Each of the three ranks is unique. -/
theorem conjecture1 (hc : G.Connected) (hu : oneCycle G) (hn : 5 ≤ N) :
    index (pendant N) ≤ index G ∧
    (index G = index (pendant N) ↔ Nonempty (G ≃g pendant N)) ∧
    index (cycleGraph N) = 2 * Real.sqrt 3 * N ∧
    (¬ Nonempty (G ≃g pendant N) →
      index (cycleGraph N) ≤ index G ∧
      (index G = index (cycleGraph N) ↔ Nonempty (G ≃g cycleGraph N))) ∧
    index G ≤ index (augmentedStar N) ∧
    (index G = index (augmentedStar N) ↔ Nonempty (G ≃g augmentedStar N)) := by
  sorry

/-- The balanced comparison graph has n vertices, is connected and has no triangle. -/
theorem balanced_example (n : ℕ) (hn : 4 ≤ n) :
    Fintype.card (Fin (n / 2) ⊕ Fin (n - n / 2)) = n ∧
    (balanced n).Connected ∧ triangleFree (balanced n) := by
  sorry

/-- Conjecture 2. The unique maximizer among connected triangle-free graphs
on at least four vertices is the balanced complete bipartite graph. -/
theorem conjecture2 (hc : G.Connected) (ht : triangleFree G) (hn : 4 ≤ N) :
    index G ≤ index (balanced N) ∧
    (index G = index (balanced N) ↔ Nonempty (G ≃g balanced N)) := by
  sorry

/-- Throughout the allowed degree range the spider is a nonpath tree of
maximum degree d. Its score is the explicit expression on page 475. -/
theorem spider_example (n d : ℕ) (hn : 6 ≤ n) (hl : 3 ≤ d) (hu : d ≤ n - 3) :
    (spider n d).IsTree ∧ (spider n d).maxDegree = d ∧
    ¬ Nonempty (spider n d ≃g pathGraph n) ∧
    index (spider n d) =
      ((d : ℝ) - 1) * ((d : ℝ) - 2) / 2 * Real.sqrt ((d : ℝ) ^ 2 + 2) +
      ((d : ℝ) - 1) * Real.sqrt ((d : ℝ) ^ 2 + 5) + Real.sqrt ((d : ℝ) ^ 2 + 8) +
      3 + 2 * Real.sqrt 3 * ((n : ℝ) - d - 3) := by
  sorry

/-- Conjecture 3, first part. Among trees other than the path, the unique
minimizer has arm lengths 1, 1 and n−3. There is no degree restriction here. -/
theorem conjecture3 (ht : G.IsTree) (hn : 6 ≤ N)
    (hp : ¬ Nonempty (G ≃g pathGraph N)) :
    index (spider N 3) ≤ index G ∧
    (index G = index (spider N 3) ↔ Nonempty (G ≃g spider N 3)) := by
  sorry

/-- Conjecture 3, fixed-degree part, with uniqueness. Trees of prescribed
maximum degree d in the inclusive range 3 to n−3 have minimum at F(n,d). -/
theorem conjecture3_fixed (ht : G.IsTree) (hn : 6 ≤ N)
    (hl : 3 ≤ G.maxDegree) (hu : G.maxDegree ≤ N - 3) :
    index (spider N G.maxDegree) ≤ index G ∧
    (index G = index (spider N G.maxDegree) ↔ Nonempty (G ≃g spider N G.maxDegree)) := by
  sorry

/-- Corollary to Conjecture 3. Among all connected graphs with the same
order and maximum degree, the same tree uniquely minimizes the score.
A graph containing a cycle scores strictly more. -/
theorem connected_corollary (hc : G.Connected) (hn : 6 ≤ N)
    (hl : 3 ≤ G.maxDegree) (hu : G.maxDegree ≤ N - 3) :
    index (spider N G.maxDegree) ≤ index G ∧
    (index G = index (spider N G.maxDegree) ↔ Nonempty (G ≃g spider N G.maxDegree)) ∧
    ((∃ (x : V) (w : G.Walk x x), w.IsCycle) → index (spider N G.maxDegree) < index G) := by
  sorry

end TripletSombor
