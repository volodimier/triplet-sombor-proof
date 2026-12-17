import Triplet.Structure
import Mathlib.Combinatorics.SimpleGraph.Circulant

/-!
# Uniqueness of the ring

Read the vertices of a cycle in order. This gives an injective homomorphism
from the standard cycle graph. Its image is closed under adjacency because
both graphs are 2-regular. Connectivity therefore makes it an isomorphism.
-/

noncomputable section
namespace TSO
open Finset SimpleGraph

variable {V W : Type} [Fintype V] [Fintype W]
variable (G : SimpleGraph V) [DecidableRel G.Adj]
variable (H : SimpleGraph W) [DecidableRel H.Adj]

/-- An injective homomorphism preserving degrees exhausts all neighbours
of every vertex in its range. -/
theorem iso_of_injective_degree [Nonempty V] (hc : H.Connected)
    (f : V → W) (hinj : Function.Injective f)
    (hadj : ∀ ⦃x y⦄, G.Adj x y → H.Adj (f x) (f y))
    (hdeg : ∀ x, G.degree x = H.degree (f x)) :
    ∃ e : G ≃g H, ∀ x, e x = f x := by
  classical
  have hn (x : V) : (G.neighborFinset x).image f = H.neighborFinset (f x) := by
    refine eq_of_subset_of_card_le ?_ ?_
    · intro z hz
      obtain ⟨y, hy, rfl⟩ := mem_image.mp hz
      exact (H.mem_neighborFinset _ _).mpr (hadj ((G.mem_neighborFinset _ _).mp hy))
    · rw [card_image_of_injective _ hinj, card_neighborFinset_eq_degree,
        card_neighborFinset_eq_degree, hdeg]
  have hr : univ.image f = univ := by
    apply closed_univ H hc
    · intro x hx z hz
      obtain ⟨v, _, rfl⟩ := mem_image.mp hx
      have hm := (H.mem_neighborFinset _ _).mpr hz
      rw [← hn] at hm
      obtain ⟨y, _, rfl⟩ := mem_image.mp hm
      exact mem_image_of_mem f (mem_univ _) 
    · exact univ_nonempty.image f
  have hsurj : Function.Surjective f := by
    intro w
    have hw : w ∈ univ.image f := hr.symm ▸ mem_univ w
    obtain ⟨v, _, hv⟩ := mem_image.mp hw
    exact ⟨v, hv⟩
  refine ⟨⟨Equiv.ofBijective f ⟨hinj, hsurj⟩, ?_⟩, fun _ => rfl⟩
  intro x y
  change H.Adj (f x) (f y) ↔ G.Adj x y
  rw [← H.mem_neighborFinset, ← hn, mem_image]
  simp [hinj.eq_iff]

omit [Fintype V] [DecidableRel G.Adj] in
private theorem adj_cycle_steps {x : V} (p : G.Walk x x)
    {i j : Fin p.length} (h : (j - i).val = 1) :
    G.Adj (p.getVert i.val) (p.getVert j.val) := by
  have ha := p.adj_getVert_succ i.isLt
  rcases le_or_gt i j with hij | hij
  · rw [Fin.coe_sub_iff_le.mpr hij] at h
    rwa [show j.val = i.val + 1 by omega]
  · rw [Fin.coe_sub_iff_lt.mpr hij] at h
    rw [show i.val + 1 = p.length by omega, p.getVert_length] at ha
    rwa [show j.val = 0 by omega, p.getVert_zero]

private theorem iso_cycle_of_walk (hc : G.Connected) (hd : ∀ v, G.degree v = 2)
    {x : V} {p : G.Walk x x} (hp : p.IsCycle) :
    Nonempty (cycleGraph p.length ≃g G) := by
  have hl := hp.three_le_length
  haveI : NeZero p.length := ⟨by omega⟩
  let f : Fin p.length → V := fun i => p.getVert i.val
  have hf : Function.Injective f := by
    intro i j h
    apply Fin.ext
    exact hp.getVert_injOn' (by simp only [Set.mem_setOf_eq]; omega)
      (by simp only [Set.mem_setOf_eq]; omega) h
  have hadj : ∀ ⦃i j⦄, (cycleGraph p.length).Adj i j → G.Adj (f i) (f j) := by
    intro i j h
    rcases cycleGraph_adj'.mp h with h | h
    · exact (adj_cycle_steps G p h).symm
    · exact adj_cycle_steps G p h
  have hreg : ∀ (n : ℕ), 3 ≤ n → ∀ i, (cycleGraph n).degree i = 2 := by
    intro n hn
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
    exact fun _ => cycleGraph_degree_three_le
  obtain ⟨e, _⟩ := iso_of_injective_degree _ G hc f hf hadj
    (fun i => (hreg _ hl i).trans (hd _).symm)
  exact ⟨e⟩

/-- A finite connected graph in which every vertex has degree two is
isomorphic to the standard cycle graph on the same number of vertices. -/
theorem iso_cycleGraph (hc : G.Connected) (hd : ∀ v, G.degree v = 2) :
    Nonempty (cycleGraph (Fintype.card V) ≃g G) := by
  have hs := G.sum_degrees_eq_twice_card_edges
  simp only [hd, sum_const, card_univ, smul_eq_mul] at hs
  have hcycle : ∃ x, ∃ p : G.Walk x x, p.IsCycle := by
    by_contra hn
    have ht : G.IsTree := ⟨hc, fun x p hp => hn ⟨x, p, hp⟩⟩
    have := ht.card_edgeFinset
    omega
  obtain ⟨_, p, hp⟩ := hcycle
  obtain ⟨e⟩ := iso_cycle_of_walk G hc hd hp
  have he : p.length = Fintype.card V := by simpa using e.card_eq
  rw [← he]
  exact ⟨e⟩

/-- Uniqueness of the cycle up to relabelling. -/
theorem ring_iso (hc : G.Connected) (hd : ∀ v, G.degree v = 2)
    (hc' : H.Connected) (hd' : ∀ v, H.degree v = 2)
    (hn : Fintype.card V = Fintype.card W) : Nonempty (G ≃g H) := by
  obtain ⟨e⟩ := iso_cycleGraph G hc hd
  have hf := iso_cycleGraph H hc' hd'
  rw [← hn] at hf
  obtain ⟨f⟩ := hf
  exact ⟨e.symm.trans f⟩

end TSO
