module

public import Triplet.Results

@[expose] public section

/-!
# Strict increase of the triplet Sombor index

This is the spanning-subgraph case of Theorem 16 of Ding, Zuo and Jahanbani.
In a connected graph on at least three vertices, each edge belongs to a
connected triple. Deleting any edge lowers the degrees at its endpoints.
-/

noncomputable section
namespace TSO
open Finset SimpleGraph
open scoped Classical

variable {V : Type} [Fintype V] (H G : SimpleGraph V)

private theorem triples_inclusion (h : H ≤ G) :
    connectedTriples H ⊆ connectedTriples G := by
  intro s hs
  obtain ⟨card, x, y, z, xy, xz, rfl⟩ := (mem_connectedTriples H).mp hs
  exact (mem_connectedTriples G).mpr ⟨card, x, y, z, h xy, h xz, rfl⟩

/-- Some edge joins one of the endpoints to a third vertex. Otherwise
the endpoints would form a whole connected component of order two. -/
private theorem triple_at_edge (hc : G.Connected) (hn : 3 ≤ Fintype.card V)
    {u v : V} (uv : G.Adj u v) : ∃ s ∈ connectedTriples G, u ∈ s := by
  have third : ∃ w, w ≠ u ∧ w ≠ v ∧ (G.Adj u w ∨ G.Adj v w) := by
    by_contra h
    have pair : ({u,v} : Finset V) = univ := by
      apply closed_univ G hc _ ⟨u, by simp⟩
      intro x hx w xw
      by_contra hw
      simp only [mem_insert, mem_singleton, not_or] at hx hw
      exact h ⟨w, hw.1, hw.2, hx.elim (fun e => .inl (e ▸ xw)) (fun e => .inr (e ▸ xw))⟩
    have small := congrArg Finset.card pair
    simp [uv.ne] at small
    omega
  obtain ⟨w, wu, wv, hw⟩ := third
  refine ⟨{u,v,w}, (mem_connectedTriples G).mpr ⟨?_, ?_⟩, by simp⟩
  · exact card_eq_three.mpr ⟨u, v, w, uv.ne, wu.symm, wv.symm, rfl⟩
  · rcases hw with uw | vw
    · exact ⟨u,v,w,uv,uw,rfl⟩
    · exact ⟨v,u,w,uv.symm,vw,Finset.insert_comm _ _ _⟩

/-- Every proper spanning subgraph of a connected graph of order at
least three has strictly smaller triplet Sombor index. The smaller
graph need not be connected. -/
theorem tripletIndex_lt_of_lt (hc : G.Connected) (hn : 3 ≤ Fintype.card V) (hlt : H < G) :
    tripletIndex H < tripletIndex G := by
  have missing : ∃ u v, G.Adj u v ∧ ¬ H.Adj u v := by
    by_contra! h
    exact hlt.not_ge (fun ⦃u v⦄ uv => h u v uv)
  obtain ⟨u,v,uv,absent⟩ := missing
  have inc : H.degree u < G.degree u := by
    have sub : H.neighborFinset u ⊆ G.neighborFinset u :=
      fun x hx => (G.mem_neighborFinset u x).mpr (hlt.le ((H.mem_neighborFinset u x).mp hx))
    exact card_lt_card ((ssubset_iff_of_subset sub).mpr
      ⟨v,(G.mem_neighborFinset u v).mpr uv, fun h => absent ((H.mem_neighborFinset u v).mp h)⟩)
  have sq_le (x : V) : (H.degree x : ℝ)^2 ≤ (G.degree x : ℝ)^2 := by
    have dx : H.degree x ≤ G.degree x := degree_le_of_le hlt.le
    gcongr
  obtain ⟨s,hs,us⟩ := triple_at_edge G hc hn uv
  rw [index_eq_score, index_eq_score, score_eq_connectedTriples, score_eq_connectedTriples]
  -- First enlarge the set of summands, retaining the degrees from H.
  -- Then increase the degrees. The triple s gives a strict increase.
  calc
    _ ≤ ∑ t ∈ connectedTriples G, tripleWeight H t :=
      sum_le_sum_of_subset_of_nonneg (triples_inclusion H G hlt.le)
        (fun _ _ _ => Real.sqrt_nonneg _)
    _ < _ := by
      refine sum_lt_sum (fun t _ => Real.sqrt_le_sqrt (sum_le_sum (fun x _ => sq_le x)))
        ⟨s,hs,?_⟩
      unfold tripleWeight
      refine Real.sqrt_lt_sqrt (by positivity)
        (sum_lt_sum (fun x _ => sq_le x) ⟨u,us,?_⟩)
      exact pow_lt_pow_left₀ (Nat.cast_lt.mpr inc) (Nat.cast_nonneg _) (by decide)

end TSO
