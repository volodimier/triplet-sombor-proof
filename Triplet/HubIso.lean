module

public import Triplet.Hub
public import Triplet.HubExact

@[expose] public section

/-!
# Sharp maximum and uniqueness in the unicyclic class

A hub attains the stated value, and a graph without a hub scores strictly
less. To prove uniqueness, map the hub and the two other triangle vertices
to their counterparts. The remaining vertices are interchangeable leaves.
-/

noncomputable section
namespace TSO
open Finset SimpleGraph

/-- Attainment of the upper bound at every order under consideration. -/
theorem hub_sharp (n : ℕ) (hn : 5 ≤ n) :
    ∃ (H : SimpleGraph (Fin n)) (_ : DecidableRel H.Adj),
      H.Connected ∧ H.edgeFinset.card = n ∧ score H = hubValue n := by
  obtain ⟨H, inst, hc, he, r, hr⟩ := exists_hub n hn
  let _ := inst
  refine ⟨H, inst, hc, he, ?_⟩
  simpa using score_hub H hc (by simpa using he) (by simpa using hn) r (by simpa using hr)

variable {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The sharp upper bound and the characterization of equality. -/
theorem hub_max (hc : G.Connected) (he : G.edgeFinset.card = Fintype.card V)
    (hn : 5 ≤ Fintype.card V) :
    score G ≤ hubValue (Fintype.card V) ∧
      (score G = hubValue (Fintype.card V) ↔ ∃ r, G.degree r = Fintype.card V - 1) := by
  by_cases hu : ∃ r, G.degree r = Fintype.card V - 1
  · obtain ⟨r, hr⟩ := hu
    have h := score_hub G hc he hn r hr
    exact ⟨h.le, iff_of_true h ⟨r, hr⟩⟩
  obtain ⟨H, inst, hc', he', r, hr⟩ := exists_hub (Fintype.card V) hn
  let _ := inst
  have hcard := Fintype.card_fin (Fintype.card V)
  have he'' := he'.trans hcard.symm
  have hn' := hn.trans_eq hcard.symm
  have hr' : H.degree r = Fintype.card (Fin (Fintype.card V)) - 1 := by rw [hcard, hr]
  have hlt := hub_gt H G hc' he'' hc he hn' hcard hr' (not_exists.mp hu)
  rw [score_hub H hc' he'' hn' r hr', hcard] at hlt
  exact ⟨hlt.le, iff_of_false hlt.ne hu⟩

omit [DecidableEq V] in
private theorem match_three (hs : Fintype.card V = Fintype.card W)
    {r a b : V} {s c d : W} (hra : r ≠ a) (hrb : r ≠ b) (hab : a ≠ b)
    (hsc : s ≠ c) (hsd : s ≠ d) (hcd : c ≠ d) :
    ∃ e : V ≃ W, e r = s ∧ e a = c ∧ e b = d := by
  let e := Fintype.equivOfCardEq hs
  let f := e.trans (Equiv.swap (e r) s)
  have hfr : f r = s := by simp [f]
  let g := f.trans (Equiv.swap (f a) c)
  have hgr : g r = s := by
    have h : f r ≠ c := by rw [hfr]; exact hsc
    exact (Equiv.swap_apply_of_ne_of_ne (f.injective.ne hra) h).trans hfr
  have hga : g a = c := by simp [g]
  have h₁ : g r ≠ d := by rw [hgr]; exact hsd
  have h₂ : g a ≠ d := by rw [hga]; exact hcd
  exact ⟨g.trans (Equiv.swap (g b) d),
    (Equiv.swap_apply_of_ne_of_ne (g.injective.ne hrb) h₁).trans hgr,
    (Equiv.swap_apply_of_ne_of_ne (g.injective.ne hab) h₂).trans hga, by simp⟩

variable (H : SimpleGraph W) [DecidableRel H.Adj]

/-- Two graphs of equal order and size, each with a universal vertex, are
isomorphic. This proof uses only their neighbourhoods. -/
theorem hub_iso (he : G.edgeFinset.card = Fintype.card V)
    (he' : H.edgeFinset.card = Fintype.card W) (hn : 5 ≤ Fintype.card V)
    (hs : Fintype.card V = Fintype.card W)
    {r : V} {s : W} (hr : G.degree r = Fintype.card V - 1)
    (hs' : H.degree s = Fintype.card W - 1) : Nonempty (G ≃g H) := by
  obtain ⟨a, b, ht, ha, hb, hl⟩ := hub_neighbors G he hn r hr
  obtain ⟨c, d, hu, hc, hd, hm⟩ := hub_neighbors H he' (hn.trans_eq hs) s hs'
  obtain ⟨e, er, ea, eb⟩ := match_three hs ht.1.ne ht.2.2.ne.symm ht.2.1.ne
    hu.1.ne hu.2.2.ne.symm hu.2.1.ne
  refine ⟨⟨e, ?_⟩⟩
  intro x y
  rw [← H.mem_neighborFinset, ← G.mem_neighborFinset]
  by_cases hxr : x = r
  · subst x
    rw [er, hub_neighbors_all G hr, hub_neighbors_all H hs']
    simp [← er]
  by_cases hxa : x = a
  · subst x
    rw [ea, ha, hc]
    simp [← er, ← eb]
  by_cases hxb : x = b
  · subst x
    rw [eb, hb, hd]
    simp [← er, ← ea]
  have hxs : e x ≠ s := er ▸ e.injective.ne hxr
  have hxc : e x ≠ c := ea ▸ e.injective.ne hxa
  have hxd : e x ≠ d := eb ▸ e.injective.ne hxb
  rw [hl _ hxr hxa hxb, hm _ hxs hxc hxd]
  simp [← er]

/-- Any two graphs attaining the sharp upper bound at a fixed order
are isomorphic, even on different vertex types. -/
theorem hub_max_unique (hc : G.Connected) (he : G.edgeFinset.card = Fintype.card V)
    (hc' : H.Connected) (he' : H.edgeFinset.card = Fintype.card W)
    (hn : 5 ≤ Fintype.card V) (hs : Fintype.card V = Fintype.card W)
    (hg : score G = hubValue (Fintype.card V)) (hh : score H = hubValue (Fintype.card W)) :
    Nonempty (G ≃g H) := by
  obtain ⟨_, hr⟩ := (hub_max G hc he hn).2.mp hg
  obtain ⟨_, hs'⟩ := (hub_max H hc' he' (hn.trans_eq hs)).2.mp hh
  exact hub_iso G H he he' hn hs hr hs'

end TSO
