module

public import Triplet.CycleMin
public import Triplet.CoreIso

@[expose] public section

/-!
# Uniqueness of the minimizing unicyclic graph up to isomorphism

The two neighbours of the junction in the triangle form a two-vertex clique.
Both have degree two, so all edges leaving the triangle meet the junction.
-/

namespace TSO
open Finset SimpleGraph
variable {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
variable (G : SimpleGraph V) [DecidableRel G.Adj]
variable (H : SimpleGraph W) [DecidableRel H.Adj]

theorem triangle_core {a b c : V} (t : Tri G a b c) (da : G.degree a = 3)
    (hd : ∀ x, x ≠ a → G.degree x ≤ 2) : CoreAt G a {b, c} true := by
  have db := le_antisymm (hd b t.1.ne.symm) (tri_degree G ⟨t.2.1, t.2.2, t.1⟩)
  have dc := le_antisymm (hd c t.2.2.ne) (tri_degree G ⟨t.2.2, t.1, t.2.1⟩)
  have nb := neighbors_of_two G db t.1.symm t.2.1 t.2.2.ne.symm
  have nc := neighbors_of_two G dc t.2.2 t.2.1.symm t.1.ne
  refine ⟨by simp [t.1.ne, t.2.2.ne.symm], ?_, ?_, ?_, by simp [da, t.2.1.ne], hd⟩
  · simp [t.1, t.2.2.symm]
  · simp [t.2.1, t.2.1.symm]
  · intro v hv w hw
    replace hw := (G.mem_neighborFinset _ _).mpr hw
    simp only [mem_insert, mem_singleton] at hv
    rcases hv with rfl | rfl <;> simp [nb, nc] at hw ⊢ <;> tauto

/-- A triangle with a single path attached is unique at each order. -/
theorem triangleTail_iso (hc : G.Connected) (ht : TriangleTail G)
    (hc' : H.Connected) (ht' : TriangleTail H)
    (hn : Fintype.card V = Fintype.card W) : Nonempty (G ≃g H) := by
  obtain ⟨a, b, c, t, da, hd⟩ := ht
  obtain ⟨r, s, u, t', dr, hd'⟩ := ht'
  exact core_iso G H hc hc' hn (triangle_core G t da hd) (triangle_core H t' dr hd')
    (by simp [t.2.1.ne, t'.2.1.ne])

end TSO
