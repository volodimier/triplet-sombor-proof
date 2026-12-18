module

public import Triplet.Results

@[expose] public section

/-!
# Admissibility of the comparison graphs

These statements make explicit that the optima are attained at every
allowed order, with distinct first, second, and last values in Conjecture 1.
-/

noncomputable section
namespace TSO
open SimpleGraph Witness
open scoped Classical

/-- All three unicyclic comparison graphs belong to the required class. -/
theorem models1 (n : ℕ) (hn : 5 ≤ n) :
    ((tail n hn).Connected ∧ OneCycle (tail n hn)) ∧
    ((cycleGraph n).Connected ∧ OneCycle (cycleGraph n)) ∧
    ((starPlus n hn).Connected ∧ OneCycle (starPlus n hn)) ∧
    tripletIndex (tail n hn) < tripletIndex (cycleGraph n) ∧
    tripletIndex (cycleGraph n) < tripletIndex (starPlus n hn) := by
  obtain ⟨tc,te,tt⟩ := tail_spec n hn
  obtain ⟨rc,re,rd⟩ := ring_spec n hn
  obtain ⟨sc,se,r,sr⟩ := starPlus_spec n hn
  have he := se.trans (Fintype.card_fin n).symm
  have hv : 5 ≤ Fintype.card (Fin n) := by simpa
  refine ⟨⟨tc,(unicyclic_iff _ tc).mp te⟩, ⟨rc,(unicyclic_iff _ rc).mp re⟩,
    ⟨sc,(unicyclic_iff _ sc).mp he⟩, ?_, ?_⟩
  · rw [index_eq_score, index_eq_score, triangleTail_score _ tc te hv tt, regular2_score _ rc re hv rd]
    exact triangleTailScore_lt _
  · rw [index_eq_score, index_eq_score]
    exact hub_gt _ _ sc he rc re hv rfl (v := r) (by simpa using sr)
      (fun x => by rw [rd, Fintype.card_fin]; omega)

/-- The balanced comparison graph has order n, is connected and has no triangle. -/
theorem model2 (n : ℕ) (hn : 4 ≤ n) :
    Fintype.card (Fin (n/2) ⊕ Fin (n-n/2)) = n ∧
    (balanced n).Connected ∧ NoTri (balanced n) := by
  have hv : 4 ≤ Fintype.card (Fin n) := by simpa
  obtain ⟨K,inst,hc,ht,hs⟩ := triangleFree_max_exists hv
  let := inst
  have he : Nonempty (K ≃g balanced (Fintype.card (Fin n))) := triangleFree_max_iso K hc ht hv hs
  rw [Fintype.card_fin] at he
  obtain ⟨e⟩ := he
  refine ⟨e.card_eq.symm.trans (Fintype.card_fin _), e.connected_iff.mp hc, ?_⟩
  intro a b c t
  exact ht _ _ _ ⟨e.symm.map_adj_iff.mpr t.1, e.symm.map_adj_iff.mpr t.2.1,
    e.symm.map_adj_iff.mpr t.2.2⟩

/-- The comparison tree has the prescribed degree and is not a path. -/
theorem model3 (n d : ℕ) (hd : 3 ≤ d) (hu : d + 3 ≤ n) :
    (broom n d).IsTree ∧ (broom n d).maxDegree = d ∧
    ¬Nonempty (broom n d ≃g pathGraph n) ∧
    tripletIndex (broom n d) = treeMin n d := by
  obtain ⟨ht,hm,r,hr,hb⟩ := broom_spec n d hd hu
  have hv : 6 ≤ Fintype.card (Fin n) := by rw [Fintype.card_fin]; omega
  have hp := (not_path_iff _ ht hv).mpr ⟨r, hd.trans_eq hr.symm⟩
  have he := (tree_fixed _ ht hv hd (by simpa using hu) hm).2.mpr ⟨r,hr,hb⟩
  rw [Fintype.card_fin] at hp he
  exact ⟨ht,hm,hp,(index_eq_score _).trans he⟩

end TSO
