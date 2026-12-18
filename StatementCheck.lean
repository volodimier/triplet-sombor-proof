module

public import Triplet

@[expose] public section

/-!
# Cross-check of the triplet Sombor statements

After building the project, run
`lake env lean -DwarningAsError=true StatementCheck.lean` in its root.

Source: Ding, Zuo and Jahanbani, MATCH 98 (2027), pp. 457–458 and 475–476,
https://doi.org/10.46793/match.98-1.46726.

This file restates the three conjectures and the connected-graph
corollary with a separate sum and explicit edge lists.
It derives those statements from the repository theorems. Matching a
natural-language question to a formal statement still requires human judgment.
-/

noncomputable section
namespace StatementCheck
open SimpleGraph Finset
open scoped Classical

variable {V : Type} [Fintype V] (G : SimpleGraph V)
local notation "N" => Fintype.card V

/-- Start with all vertex subsets. Select sets of size three whose induced
graph is connected. Square the original integer degrees before converting
the sum to a real number. -/
def index : ℝ :=
  ∑ s ∈ (univ : Finset (Finset V)).filter
      (fun s : Finset V => s.card = 3 ∧ (G.induce (↑s : Set V)).Connected),
    Real.sqrt (↑(∑ v ∈ s, G.degree v ^ 2 : ℕ) : ℝ)

theorem index_agrees : index G = TSO.tripletIndex G := by
  unfold index TSO.tripletIndex
  simp only [Nat.cast_sum, Nat.cast_pow]
  refine sum_congr ?_ fun _ _ => rfl
  ext s
  simp [mem_powersetCard]

/-- Specify each undirected edge once, with its smaller endpoint first. -/
def graph (n : ℕ) (edge : ℕ → ℕ → Prop) : SimpleGraph (Fin n) where
  Adj i j := (i.val < j.val ∧ edge i.val j.val) ∨ (j.val < i.val ∧ edge j.val i.val)
  symm := by constructor; intro i j h; exact h.symm
  loopless := by constructor; intro i h; rcases h with h | h <;> exact (lt_irrefl _ h.1)

/-- All edges on 0,1,2 plus a path from 0 through 3,4,...,n−1. -/
def pendant (n : ℕ) := graph n fun i j =>
  j ≤ 2 ∨ (i = 0 ∧ j = 3) ∨ (3 ≤ i ∧ j = i + 1)

/-- All edges from 0, with just one additional edge between 1 and 2. -/
def augmentedStar (n : ℕ) := graph n fun i j =>
  i = 0 ∨ (i = 1 ∧ j = 2)

/-- The d−1 leaves at 0 have labels 1 through d−1. The long arm is
0,d,d+1,...,n−1 and has n−d edges. When d=3 the path 1,0,3,...,n−1
is a path on n−1 vertices, and the extra leaf 2 meets its second vertex. -/
def spider (n d : ℕ) := graph n fun i j =>
  (i = 0 ∧ j < d) ∨ (i = 0 ∧ j = d) ∨ (d ≤ i ∧ j = i + 1)

theorem pendant_agrees (n : ℕ) (hn : 5 ≤ n) : pendant n = TSO.Witness.tail n hn := by
  ext i j
  simp only [pendant, graph, TSO.Witness.tail, sup_adj, TSO.Witness.broom,
    fromEdgeSet_adj, Set.mem_singleton_iff, Sym2.eq_iff, ne_eq, Fin.ext_iff]
  omega

theorem star_agrees (n : ℕ) (hn : 5 ≤ n) :
    augmentedStar n = TSO.Witness.starPlus n hn := by
  ext i j
  simp only [augmentedStar, graph, TSO.Witness.starPlus, ne_eq, Fin.ext_iff]
  omega

theorem spider_agrees (n d : ℕ) : spider n d = TSO.Witness.broom n d := by
  ext i j
  simp only [spider, graph, TSO.Witness.broom]
  omega

theorem edgeCount_iff [DecidableEq V] (hc : G.Connected) :
    Nat.card G.edgeSet = N ↔ TSO.OneCycle G := by
  rw [Nat.card_eq_fintype_card, ← edgeFinset_card]
  exact TSO.unicyclic_iff G hc

/-- Check attainment, including that both inequalities are strict. -/
theorem oneCycle_examples (n : ℕ) (hn : 5 ≤ n) :
    ((pendant n).Connected ∧ Nat.card (pendant n).edgeSet = n) ∧
    ((cycleGraph n).Connected ∧ Nat.card (cycleGraph n).edgeSet = n) ∧
    ((augmentedStar n).Connected ∧ Nat.card (augmentedStar n).edgeSet = n) ∧
    index (pendant n) < index (cycleGraph n) ∧
    index (cycleGraph n) < index (augmentedStar n) := by
  obtain ⟨⟨a,b⟩,⟨c,d⟩,⟨e,f⟩,h⟩ := TSO.models1 n hn
  rw [pendant_agrees n hn, star_agrees n hn]
  simp only [index_agrees]
  exact ⟨⟨a,((edgeCount_iff _ a).mpr b).trans (Fintype.card_fin n)⟩,
    ⟨c,((edgeCount_iff _ c).mpr d).trans (Fintype.card_fin n)⟩,
    ⟨e,((edgeCount_iff _ e).mpr f).trans (Fintype.card_fin n)⟩,h⟩

/-- Connected graphs with n vertices and n edges. The last conjunct rules
out every score strictly between the minimum and the cycle's score. -/
theorem conjecture_one (hc : G.Connected) (he : Nat.card G.edgeSet = N) (hn : 5 ≤ N) :
    index (pendant N) ≤ index G ∧ index G ≤ index (augmentedStar N) ∧
    index (cycleGraph N) = 2 * Real.sqrt 3 * N ∧
    ¬ (index (pendant N) < index G ∧ index G < index (cycleGraph N)) := by
  obtain ⟨_,v,lo,eq,next,hi,_⟩ := TSO.conjecture1 G hc ((edgeCount_iff G hc).mp he) hn
  simp only [index_agrees, pendant_agrees N hn, star_agrees N hn]
  refine ⟨lo,hi,v,?_⟩
  rintro ⟨h₁,h₂⟩
  have hniso := fun iso => h₁.ne' (eq.mpr iso)
  exact (not_lt_of_ge (next hniso).1) h₂

/-- For odd n, the larger part has (n+1)/2 vertices, using integer division.
Triangle exclusion is phrased using three explicitly distinct vertices. -/
theorem conjecture_two (hc : G.Connected) (hn : 4 ≤ N)
    (ht : ¬∃ x y z, x ≠ y ∧ y ≠ z ∧ z ≠ x ∧ G.Adj x y ∧ G.Adj y z ∧ G.Adj z x) :
    index G ≤ index (completeBipartiteGraph (Fin (N / 2)) (Fin ((N + 1) / 2))) := by
  have h : TSO.NoTri G := by
    intro x y z t
    exact ht ⟨x,y,z,t.1.ne,t.2.1.ne,t.2.2.ne,t⟩
  rw [show (N+1)/2 = N - N/2 by omega, index_agrees, index_agrees]
  exact (TSO.conjecture2 G hc h hn).1

/-- Every nonpath tree is included regardless of its maximum degree. -/
theorem conjecture_three (ht : G.IsTree) (hn : 6 ≤ N)
    (hp : ¬Nonempty (G ≃g pathGraph N)) :
    index (spider N 3) ≤ index G ∧
    (index G = index (spider N 3) ↔ Nonempty (G ≃g spider N 3)) := by
  rw [spider_agrees, index_agrees, index_agrees]
  exact TSO.conjecture3 G ht hn hp

/-- Use the paper's inclusive upper limit n−3 literally. -/
theorem conjecture_three_fixed (ht : G.IsTree) (hn : 6 ≤ N)
    (hl : 3 ≤ G.maxDegree) (hu : G.maxDegree ≤ N - 3) :
    index (spider N G.maxDegree) ≤ index G := by
  rw [spider_agrees, index_agrees, index_agrees]
  exact (TSO.conjecture3_fixed G ht hl (by omega) rfl).1

/-- The comparison graph has n vertices, is connected, and contains
no triangle, including at the smallest allowed order n = 4. -/
theorem balanced_example (n : ℕ) (hn : 4 ≤ n) :
    let K := completeBipartiteGraph (Fin (n / 2)) (Fin ((n + 1) / 2))
    Fintype.card (Fin (n / 2) ⊕ Fin ((n + 1) / 2)) = n ∧ K.Connected ∧
    ¬∃ x y z, K.Adj x y ∧ K.Adj y z ∧ K.Adj z x := by
  rw [show (n+1)/2 = n - n/2 by omega]
  obtain ⟨hc, hk, ht⟩ := TSO.model2 n hn
  exact ⟨hc, hk, fun ⟨x,y,z,t⟩ => ht x y z t⟩

/-- Check the displayed formula on page 475 for the whole family of
spiders. The first coefficient is (d−1 choose 2), in real arithmetic. -/
theorem spider_example (n d : ℕ) (hn : 6 ≤ n) (hl : 3 ≤ d) (hu : d ≤ n - 3) :
    (spider n d).IsTree ∧ (spider n d).maxDegree = d ∧
    ¬Nonempty (spider n d ≃g pathGraph n) ∧
    index (spider n d) =
      ((d:ℝ)-1)*((d:ℝ)-2)/2 * Real.sqrt ((d:ℝ)^2+2) +
      ((d:ℝ)-1)*Real.sqrt ((d:ℝ)^2+5) + Real.sqrt ((d:ℝ)^2+8) +
      3 + 2 * Real.sqrt 3 * ((n:ℝ)-d-3) := by
  obtain ⟨ht,hm,hp,he⟩ := TSO.model3 n d hl (by omega)
  rw [spider_agrees, index_agrees, he]
  refine ⟨ht, ?_, hp, ?_⟩
  · exact Eq.trans (by congr! 8) hm
  · have hb : TSO.B = 2 * Real.sqrt 3 := by
      unfold TSO.B
      rw [show (12:ℝ) = 4*3 by norm_num, Real.sqrt_mul (by norm_num)]
      norm_num
    rw [TSO.treeMin, TSO.R, hb]
    ring

/-- The extension following Conjecture 3 on page 476, with uniqueness.
There is no tree or acyclicity hypothesis. The final clause checks that
a connected graph with a cycle cannot tie the minimizing spider. -/
theorem connected_corollary (hc : G.Connected) (hn : 6 ≤ N)
    (hl : 3 ≤ G.maxDegree) (hu : G.maxDegree ≤ N - 3) :
    index (spider N G.maxDegree) ≤ index G ∧
    (index G = index (spider N G.maxDegree) ↔ Nonempty (G ≃g spider N G.maxDegree)) ∧
    ((∃ (x : V) (w : G.Walk x x), w.IsCycle) → index (spider N G.maxDegree) < index G) := by
  have hd : G.maxDegree + 3 ≤ N := by omega
  rw [spider_agrees, index_agrees, index_agrees]
  obtain ⟨le,eq⟩ := TSO.connected_fixed G hc hl hd rfl
  refine ⟨le,eq,?_⟩
  rintro ⟨x,w,hw⟩
  exact TSO.connected_fixed_strict G hc hl hd rfl (fun h => h.isAcyclic w hw)

#print axioms index_agrees
#print axioms pendant_agrees
#print axioms star_agrees
#print axioms spider_agrees
#print axioms edgeCount_iff
#print axioms balanced_example
#print axioms spider_example
#print axioms oneCycle_examples
#print axioms conjecture_one
#print axioms conjecture_two
#print axioms conjecture_three
#print axioms conjecture_three_fixed
#print axioms connected_corollary

end StatementCheck
