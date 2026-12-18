module

public import Triplet.Models
public import Triplet.Monotonicity
public import Triplet.Spanning

@[expose] public section

/-!
# Connected graphs with prescribed maximum degree

Ding, Zuo and Jahanbani point out the lower bound after Conjecture 3
(MATCH 98, p. 476). Retaining all edges at a vertex of maximum degree
gives a spanning tree in the same degree class. A graph with a cycle
scores strictly more than that tree. This also settles uniqueness.
-/

noncomputable section
namespace TSO
open SimpleGraph Witness
open scoped Classical

variable {V : Type} [Fintype V] (G : SimpleGraph V)
local notation "numVertices" => Fintype.card V

/-- A connected graph containing a cycle is strictly above the minimum. -/
theorem connected_fixed_strict (hc : G.Connected) {d : ℕ} (hd : 3 ≤ d)
    (hu : d + 3 ≤ numVertices) (hm : G.maxDegree = d) (hnt : ¬G.IsTree) :
    tripletIndex (broom numVertices d) < tripletIndex G := by
  obtain ⟨T, hle, ht, hmax⟩ := spanning_maxDegree G hc
  have hlt : T < G := lt_of_le_of_ne hle (fun e => hnt (e ▸ ht))
  have lower := (conjecture3_fixed T ht hd hu (hmax.trans hm)).1
  exact lower.trans_lt (tripletIndex_lt_of_lt T G hc (by omega) hlt)

/-- Corollary to Conjecture 3. Among all connected simple graphs on n
vertices with maximum degree d in [3, n−3], the unique minimizer up to
isomorphism is the tree with d−1 short leaves and one arm of length n−d. -/
theorem connected_fixed (hc : G.Connected) {d : ℕ} (hd : 3 ≤ d)
    (hu : d + 3 ≤ numVertices) (hm : G.maxDegree = d) :
    tripletIndex (broom numVertices d) ≤ tripletIndex G ∧
    (tripletIndex G = tripletIndex (broom numVertices d) ↔ Nonempty (G ≃g broom numVertices d)) := by
  by_cases ht : G.IsTree
  · exact conjecture3_fixed G ht hd hu hm
  have hlt := connected_fixed_strict G hc hd hu hm ht
  refine ⟨hlt.le, fun eq => (hlt.ne' eq).elim, ?_⟩
  rintro ⟨e⟩
  rw [index_eq_score, index_eq_score]
  exact score_iso _ _ e

/-- The same result with the explicit numerical bound from the tree formula. -/
theorem connected_fixed_value (hc : G.Connected) {d : ℕ} (hd : 3 ≤ d)
    (hu : d + 3 ≤ numVertices) (hm : G.maxDegree = d) :
    treeMin numVertices d ≤ tripletIndex G ∧
    (tripletIndex G = treeMin numVertices d ↔ Nonempty (G ≃g broom numVertices d)) := by
  rw [← (model3 numVertices d hd hu).2.2.2]
  exact connected_fixed G hc hd hu hm

end TSO
