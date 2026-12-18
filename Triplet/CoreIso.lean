module

public import Triplet.Core

@[expose] public section

/-!
# Uniqueness by extending the isomorphism along the remaining path

A partial matching is represented by a bijection of the whole vertex
sets. Outside the matched vertices the bijection may be changed freely.
At every step, a transposition matches the next two vertices, preserving
everything already matched. The remaining vertices have degree at most two,
so there is at most one possible next step in either graph.
-/

namespace TSO
open Finset SimpleGraph

variable {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
variable (G : SimpleGraph V) [DecidableRel G.Adj]
variable (H : SimpleGraph W) [DecidableRel H.Adj]

omit [Fintype V] [Fintype W] [DecidableEq V] in
private theorem extend_equiv {S : Finset V} {T : Finset W} {a : V} {b : W}
    (e : V ≃ W) (hm : ∀ x ∈ S, e x ∈ T) (ha : a ∉ S) (hb : b ∉ T) :
    ∃ f : V ≃ W, f a = b ∧ ∀ x ∈ S, f x = e x := by
  refine ⟨e.trans (Equiv.swap (e a) b), Equiv.swap_apply_left _ _, ?_⟩
  intro x hx
  exact Equiv.swap_apply_of_ne_of_ne
    (fun h => ha (e.injective h ▸ hx)) (fun h => hb (h ▸ hm x hx))

private theorem match_sets (hn : Fintype.card V = Fintype.card W)
    (S : Finset V) (T : Finset W) (he : #S = #T) : ∃ e : V ≃ W, ∀ x ∈ S, e x ∈ T := by
  induction S using Finset.induction_on generalizing T with
  | empty => exact ⟨Fintype.equivOfCardEq hn, by simp⟩
  | @insert a S ha ih =>
    rw [card_insert_of_notMem ha] at he
    obtain ⟨b, hb⟩ := card_pos.mp (show 0 < #T by omega)
    obtain ⟨e, hm⟩ := ih (T.erase b) (by rw [card_erase_of_mem hb]; omega)
    obtain ⟨f, hf, heq⟩ := extend_equiv e hm ha (notMem_erase b T)
    refine ⟨f, ?_⟩
    intro x hx
    rcases mem_insert.mp hx with rfl | hx
    · rwa [hf]
    · rw [heq x hx]
      exact mem_of_mem_erase (hm x hx)

/-- All edges from the set to the outside pass through the distinguished
vertex, which has at most one neighbour outside the set. -/
private structure Frontier (r : V) (S : Finset V) : Prop where
  mem : r ∈ S
  closed : ∀ v ∈ S, v ≠ r → ∀ w, G.Adj v w → w ∈ S
  unique : ∀ a, a ∉ S → G.Adj r a → ∀ b, b ∉ S → G.Adj r b → a = b
  degree : ∀ v, v ∉ S → G.degree v ≤ 2

private theorem next_vertex (hc : G.Connected) {r : V} {S : Finset V}
    (h : Frontier G r S) (hne : S ≠ univ) : ∃ a, a ∉ S ∧ G.Adj r a := by
  by_contra! hno
  apply hne
  refine closed_univ G hc ?_ ⟨r, h.mem⟩
  intro v hv w hw
  by_cases hr : v = r
  · subst v
    exact by_contra fun h' => hno w h' hw
  · exact h.closed v hv hr w hw

private theorem step_vertex {r a : V} {S : Finset V}
    (h : Frontier G r S) (ha : a ∉ S) (hra : G.Adj r a) :
    Frontier G a (insert a S) := by
  refine ⟨mem_insert_self _ _, ?_, ?_, ?_⟩
  · intro v hv hne w hw
    have hv' := (mem_insert.mp hv).resolve_left hne
    by_cases hwr : w ∈ S
    · exact mem_insert_of_mem hwr
    by_cases hvr : v = r
    · subst v
      exact mem_insert.mpr (.inl (h.unique w hwr hw a ha hra))
    · exact (hwr (h.closed v hv' hvr w hw)).elim
  · intro x hx hax y hy hay
    by_contra hne
    have ht : 2 < (G.neighborFinset a).card := two_lt_card.mpr
      ⟨r, (G.mem_neighborFinset _ _).mpr hra.symm, x, (G.mem_neighborFinset _ _).mpr hax,
        y, (G.mem_neighborFinset _ _).mpr hay, by rintro rfl; exact hx (mem_insert_of_mem h.mem),
        by rintro rfl; exact hy (mem_insert_of_mem h.mem), hne⟩
    exact (h.degree a ha).not_gt ht
  · exact fun v hv => h.degree v (fun hv' => hv (mem_insert_of_mem hv'))

private theorem adjacent_next {r a v : V} {S : Finset V} (h : Frontier G r S)
    (ha : a ∉ S) (hra : G.Adj r a) (hv : v ∈ S) : G.Adj v a ↔ v = r := by
  refine ⟨fun hva => ?_, by rintro rfl; exact hra⟩
  by_contra hne
  exact ha (h.closed v hv hne a hva)

private theorem match_path (hG : G.Connected) (hH : H.Connected)
    (hn : Fintype.card V = Fintype.card W)
    {r : V} {s : W} {S : Finset V} {T : Finset W}
    (hg : Frontier G r S) (hh : Frontier H s T) (he : #S = #T)
    (e : V ≃ W) (hm : ∀ v ∈ S, e v ∈ T) (hr : e r = s)
    (hadj : ∀ v ∈ S, ∀ w ∈ S, H.Adj (e v) (e w) ↔ G.Adj v w) :
    ∃ f : G ≃g H, ∀ x ∈ S, f x = e x := by
  by_cases hs : S = univ
  · have hf : ∀ {v w}, H.Adj (e v) (e w) ↔ G.Adj v w := by
      intro v w
      exact hadj v (by simp [hs]) w (by simp [hs])
    exact ⟨⟨e, hf⟩, fun _ _ => rfl⟩
  have ht : T ≠ univ := by
    intro ht
    apply hs
    apply eq_of_subset_of_card_le (subset_univ _)
    rw [he, ht, card_univ, card_univ, hn]
  obtain ⟨a, ha, hra⟩ := next_vertex G hG hg hs
  obtain ⟨b, hb, hsb⟩ := next_vertex H hH hh ht
  obtain ⟨p, hp, hpold⟩ := extend_equiv e hm ha hb
  have hm' : ∀ v ∈ insert a S, p v ∈ insert b T := by
    intro v hv
    rcases mem_insert.mp hv with rfl | hv
    · rw [hp]
      exact mem_insert_self _ _
    · rw [hpold v hv]
      exact mem_insert_of_mem (hm v hv)
  have he' : #(insert a S) = #(insert b T) := by
    rw [card_insert_of_notMem ha, card_insert_of_notMem hb, he]
  have hnew : ∀ v ∈ S, H.Adj (p v) (p a) ↔ G.Adj v a := by
    intro v hv
    rw [hp, hpold v hv, adjacent_next H hh hb hsb (hm v hv),
      adjacent_next G hg ha hra hv, ← hr, e.injective.eq_iff]
  have hadj' : ∀ v ∈ insert a S, ∀ w ∈ insert a S, H.Adj (p v) (p w) ↔ G.Adj v w := by
    intro v hv w hw
    rcases mem_insert.mp hv with hv | hv <;> rcases mem_insert.mp hw with hw | hw
    · subst v; subst w; simp
    · subst v
      rw [adj_comm, adj_comm (G := G)]
      exact hnew _ hw
    · subst w
      exact hnew _ hv
    · rw [hpold v hv, hpold w hw]
      exact hadj v hv w hw
  obtain ⟨f, hf⟩ := match_path hG hH hn (step_vertex G hg ha hra) (step_vertex H hh hb hsb)
    he' p hm' hp hadj'
  exact ⟨f, fun x hx => (hf x (mem_insert_of_mem hx)).trans (hpold x hx)⟩
termination_by Fintype.card V - #S
decreasing_by
  have hlt : #S < Fintype.card V :=
    (card_lt_card (ssubset_insert ha)).trans_le (card_le_univ _)
  rw [card_insert_of_notMem ha]
  omega

private theorem frontier_core {r : V} {S : Finset V} {flag : Bool} (hg : CoreAt G r S flag) :
    Frontier G r (insert r S) := by
  obtain ⟨_, hnb, _, hc, hdeg, hd⟩ := hg
  refine ⟨mem_insert_self _ _, ?_, ?_, ?_⟩
  · intro v hv hne
    exact hc v ((mem_insert.mp hv).resolve_left hne)
  · intro a ha hra b hb hrb
    have hs : S ⊆ G.neighborFinset r :=
      fun x hx => (G.mem_neighborFinset _ _).mpr (hnb _ hx)
    have hcard : #(G.neighborFinset r \ S) = 1 := by
      rw [card_sdiff_of_subset hs, card_neighborFinset_eq_degree, hdeg, Nat.add_sub_cancel_left]
    obtain ⟨x, hx⟩ := card_eq_one.mp hcard
    have hu : ∀ v, v ∉ insert r S → G.Adj r v → v = x := by
      intro v hv hv'
      have hvm : v ∈ G.neighborFinset r \ S :=
        mem_sdiff.mpr ⟨(G.mem_neighborFinset _ _).mpr hv', fun h => hv (mem_insert_of_mem h)⟩
      rw [hx] at hvm
      exact mem_singleton.mp hvm
    exact (hu a ha hra).trans (hu b hb hrb).symm
  · exact fun v hv => hd v (by rintro rfl; exact hv (mem_insert_self _ _))

/-- The order, the common size of the two cores and the core adjacency
rule determine the whole graph. -/
theorem core_iso (hG : G.Connected) (hH : H.Connected)
    (hn : Fintype.card V = Fintype.card W)
    {r : V} {s : W} {S : Finset V} {T : Finset W} {flag : Bool}
    (hg : CoreAt G r S flag) (hh : CoreAt H s T flag) (he : #S = #T) :
    Nonempty (G ≃g H) := by
  obtain ⟨e, hm⟩ := match_sets hn S T he
  obtain ⟨p, hp, hop⟩ := extend_equiv e hm hg.1 hh.1
  have hn' : #(insert r S) = #(insert s T) := by
    rw [card_insert_of_notMem hg.1, card_insert_of_notMem hh.1, he]
  have hpt : ∀ v ∈ S, p v ∈ T := by
    intro v hv
    rw [hop v hv]
    exact hm v hv
  have hm' : ∀ v ∈ insert r S, p v ∈ insert s T := by
    intro v hv
    rcases mem_insert.mp hv with hv | hv
    · subst v
      rw [hp]
      exact mem_insert_self _ _
    · exact mem_insert_of_mem (hpt v hv)
  have heq : ∀ v ∈ insert r S, ∀ w ∈ insert r S, H.Adj (p v) (p w) ↔ G.Adj v w := by
    intro v hv w hw
    by_cases h : v = w
    · subst w
      simp
    rcases mem_insert.mp hv with hv | hv <;> rcases mem_insert.mp hw with hw | hw
    · exact (h (hv.trans hw.symm)).elim
    · subst v
      rw [hp]
      exact iff_of_true (hh.2.1 _ (hpt w hw)) (hg.2.1 w hw)
    · subst w
      rw [hp]
      exact iff_of_true (hh.2.1 _ (hpt v hv)).symm (hg.2.1 v hv).symm
    · exact (hh.2.2.1 _ (hpt v hv) _ (hpt w hw) (p.injective.ne h)).trans
        (hg.2.2.1 v hv w hw h).symm
  obtain ⟨f, _⟩ := match_path G H hG hH hn (frontier_core G hg) (frontier_core H hh)
    hn' p hm' hp heq
  exact ⟨f⟩

end TSO
