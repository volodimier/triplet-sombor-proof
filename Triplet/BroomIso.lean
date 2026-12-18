module

public import Triplet.CoreIso
public import Mathlib.Combinatorics.SimpleGraph.Hasse

@[expose] public section

/-!
# Brooms and paths

The side neighbours of a broom are leaves. Removing them from the
neighbourhood of the root leaves a single possible direction to extend
the path. With no side neighbours the same argument gives the usual
path graph characterization of nonbranching trees.
-/

namespace TSO
open Finset SimpleGraph

variable {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
variable (G : SimpleGraph V) [DecidableRel G.Adj]
variable (H : SimpleGraph W) [DecidableRel H.Adj]

private theorem broom_core {r : V} (hg : BroomAt G r) :
    ∃ S, CoreAt G r S false := by
  obtain ⟨x, hx⟩ := card_eq_one.mp hg.1
  have hxm := (mem_filter.mp (show x ∈ innerN G r by simp [hx])).1
  let S := (G.neighborFinset r).erase x
  have hn : ∀ v ∈ S, G.Adj r v :=
    fun v hv => (G.mem_neighborFinset _ _).mp (mem_of_mem_erase hv)
  have hl : ∀ v ∈ S, ∀ w, G.Adj v w → w = r := by
    intro v hv w hw
    by_contra hne
    have hd : 2 ≤ G.degree v := one_lt_card.mpr
      ⟨w, (G.mem_neighborFinset _ _).mpr hw, r, (G.mem_neighborFinset _ _).mpr
        (hn v hv).symm, hne⟩
    have hmem : v ∈ innerN G r := mem_filter.mpr ⟨mem_of_mem_erase hv, hd⟩
    rw [hx] at hmem
    exact (mem_erase.mp hv).1 (mem_singleton.mp hmem)
  refine ⟨S, fun h => (hn r h).ne rfl, hn, ?_, ?_, ?_, hg.2⟩
  · intro v hv w hw _
    exact iff_of_false (fun h => (hn w hw).ne' (hl v hv w h)) (by decide)
  · intro v hv w hw
    exact mem_insert.mpr (.inl (hl v hv w hw))
  · exact (card_erase_add_one hxm).symm

/-- Two trees of equal order satisfying the sharp shape condition at roots
of the same degree are isomorphic. -/
theorem broom_iso (hG : G.IsTree) (hH : H.IsTree) (hn : Fintype.card V = Fintype.card W)
    {r : V} {s : W} (hg : BroomAt G r) (hh : BroomAt H s) (he : G.degree r = H.degree s) :
    Nonempty (G ≃g H) := by
  obtain ⟨S, hs⟩ := broom_core G hg
  obtain ⟨T, ht⟩ := broom_core H hh
  refine core_iso G H hG.connected hH.connected hn hs ht ?_
  rw [hs.2.2.2.2.1, ht.2.2.2.2.1] at he
  omega

private theorem path_core {r : V} (hr : G.degree r = 1) (hd : ∀ v, G.degree v ≤ 2) :
    CoreAt G r ∅ false := by
  simp [CoreAt, hr, hd]

omit [DecidableEq V] [DecidableEq W] in
private theorem iso_degree_le_two (e : G ≃g H) (hd : ∀ v, H.degree v ≤ 2) :
    ∀ x, G.degree x ≤ 2 := by
  intro x
  by_contra! h
  obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := two_lt_card.mp h
  have hm : ∀ t ∈ G.neighborFinset x, e t ∈ H.neighborFinset (e x) := by
    intro t ht
    simpa [e.map_adj_iff] using ht
  exact (hd (e x)).not_gt (two_lt_card.mpr
    ⟨e a, hm a ha, e b, hm b hb, e c, hm c hc,
      e.injective.ne hab, e.injective.ne hac, e.injective.ne hbc⟩)

private theorem path_degrees (n : ℕ) [DecidableRel (pathGraph n).Adj] (hn : 2 ≤ n) :
    (∃ r, (pathGraph n).degree r = 1) ∧ (∀ v, (pathGraph n).degree v ≤ 2) := by
  constructor
  · let r : Fin n := ⟨0, by omega⟩
    let x : Fin n := ⟨1, by omega⟩
    refine ⟨r, card_eq_one.mpr ⟨x, ?_⟩⟩
    ext a
    simp [pathGraph_adj, Fin.ext_iff, r, x, eq_comm]
  · intro v
    by_contra! h
    obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := two_lt_card.mp h
    simp only [mem_neighborFinset, pathGraph_adj] at ha hb hc
    omega

/-- The nonpath hypothesis can literally exclude the isomorphism class
of the path on the same number of vertices. -/
theorem not_path_iff (ht : G.IsTree) (hn : 6 ≤ Fintype.card V) :
    ¬Nonempty (G ≃g pathGraph (Fintype.card V)) ↔ ∃ v, 3 ≤ G.degree v := by
  classical
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨⟨s, hs⟩, hp⟩ := path_degrees (Fintype.card V) (by omega)
  constructor
  · intro h
    by_contra! hg
    obtain ⟨r, hr⟩ := ht.exists_vert_degree_one_of_nontrivial
    have hcon : (pathGraph (Fintype.card V)).Connected := by
      obtain ⟨n, he⟩ : ∃ n, Fintype.card V = n + 1 := ⟨Fintype.card V - 1, by omega⟩
      rw [he]
      exact connected_pathGraph_add_one n
    exact h (core_iso G _ ht.connected hcon (Fintype.card_fin _).symm
      (path_core G hr (fun v => Nat.le_of_lt_succ (hg v))) (path_core _ hs hp) rfl)
  · rintro ⟨v, hd⟩ ⟨e⟩
    have h := iso_degree_le_two G _ e hp v
    omega

end TSO
