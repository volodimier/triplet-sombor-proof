module

public import Triplet.Basic

@[expose] public section

/-!
# Counting unordered triples directly

A three-element vertex set induces a connected graph exactly when it
contains two edges sharing a vertex. We regroup the ordered pairs in each
centre sum by their underlying vertex sets, then count the possible centres.
-/

noncomputable section
namespace TSO
open Finset SimpleGraph

variable {V : Type} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Three-element subsets containing at least two edges. -/
def connectedTriples : Finset (Finset V) := by
  classical
  exact (univ.powersetCard 3).filter (fun s =>
    ∃ v x y, G.Adj v x ∧ G.Adj v y ∧ s = {v, x, y})

/-- The degrees in the summand are computed in the original graph. -/
def tripleWeight (s : Finset V) : ℝ := Real.sqrt (∑ x ∈ s, (G.degree x : ℝ)^2)

theorem mem_connectedTriples {s : Finset V} :
    s ∈ connectedTriples G ↔ s.card = 3 ∧
      ∃ v x y, G.Adj v x ∧ G.Adj v y ∧ s = {v, x, y} := by
  classical
  simp [connectedTriples]

private lemma triangles_subset : triangles G ⊆ connectedTriples G := by
  classical
  intro s hs
  obtain ⟨a, b, c, ⟨hab, hbc, hca⟩, rfl⟩ := (Finset.mem_filter.mp hs).2
  exact (mem_connectedTriples G).mpr ⟨Finset.card_eq_three.mpr
    ⟨a, b, c, hab.ne, hca.ne', hbc.ne, rfl⟩, a, b, c, hab, hca.symm, rfl⟩

private def centres (s : Finset V) : Finset V :=
  s.filter (fun v => ∀ x ∈ s, x ≠ v → G.Adj v x)

private lemma self_mem_centres {v x y : V} (hx : G.Adj v x) (hy : G.Adj v y) :
    v ∈ centres G {v, x, y} := by
  simp [centres, hx, hy]

private lemma centres_card {s : Finset V} (hs : s ∈ connectedTriples G) :
    (centres G s).card = if s ∈ triangles G then 3 else 1 := by
  classical
  obtain ⟨hcard, v, x, y, hx, hy, he⟩ := (mem_connectedTriples G).mp hs
  by_cases ht : s ∈ triangles G
  · rw [ite_eq_left ht, ← hcard]
    suffices centres G s = s by rw [this]
    obtain ⟨a, b, c, ⟨hab, hbc, hca⟩, rfl⟩ := (Finset.mem_filter.mp ht).2
    apply Finset.Subset.antisymm (Finset.filter_subset _ _)
    intro w hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl
    · exact self_mem_centres G hab hca.symm
    · rw [Finset.insert_comm]
      exact self_mem_centres G hab.symm hbc
    · rw [Finset.pair_comm b _, Finset.insert_comm]
      exact self_mem_centres G hca hbc.symm
  · rw [ite_eq_right ht]
    subst s
    have hxy : x ≠ y := by
      rintro rfl
      simp [Finset.card_pair hx.ne] at hcard
    have hna : ¬ G.Adj x y := by
      intro h
      exact ht (Finset.mem_filter.mpr ⟨Finset.mem_univ _, v, x, y, ⟨hx, h, hy.symm⟩, rfl⟩)
    apply Finset.card_eq_one.mpr
    use v
    ext w
    rw [Finset.mem_singleton]
    constructor
    · intro hw
      obtain ⟨hm, ha⟩ := Finset.mem_filter.mp hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with he | rfl | rfl
      · exact he
      · exact (hna (ha y (by simp) hxy.symm)).elim
      · exact (hna (ha x (by simp) hxy).symm).elim
    · rintro rfl
      exact self_mem_centres G hx hy

private def pairsAt (v : V) : Finset (V × V) :=
  (G.neighborFinset v ×ˢ G.neighborFinset v).filter (fun p => p.1 ≠ p.2)

private def underlyingTriple (v : V) (p : V × V) : Finset V := {v, p.1, p.2}

private lemma mem_pairsAt {v x y : V} :
    (x, y) ∈ pairsAt G v ↔ (G.Adj v x ∧ G.Adj v y) ∧ x ≠ y := by
  simp [pairsAt]

private lemma underlyingTriple_mem (v : V) :
    ∀ p ∈ pairsAt G v, underlyingTriple v p ∈ connectedTriples G := by
  rintro ⟨x, y⟩ hp
  obtain ⟨⟨hx, hy⟩, hxy⟩ := (mem_pairsAt G).mp hp
  exact (mem_connectedTriples G).mpr ⟨Finset.card_eq_three.mpr
    ⟨v, x, y, hx.ne, hy.ne, hxy, rfl⟩, v, x, y, hx, hy, rfl⟩

private lemma center_pairsAt (v : V) :
    center G v = (∑ p ∈ pairsAt G v, tripleWeight G (underlyingTriple v p)) / 2 := by
  rw [center, pairsAt, Finset.sum_filter, Finset.sum_product]
  congr 1
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [← Finset.filter_ne, ← Finset.sum_filter (fun y => x ≠ y)
    (fun y => tripleWeight G (underlyingTriple v (x, y)))]
  refine Finset.sum_congr rfl fun y hy => ?_
  obtain ⟨hy, hxy⟩ := Finset.mem_filter.mp hy
  have hvx := ((G.mem_neighborFinset v x).mp hx).ne
  have hvy := ((G.mem_neighborFinset v y).mp hy).ne
  rw [tripleWeight, underlyingTriple]
  simp [wt, hvx, hvy, hxy, add_assoc]

/-- For each possible centre in a fixed triple, the two other vertices
are enumerated in both orders. -/
private lemma pair_fiber_card (v : V) {s : Finset V} (hs : s ∈ connectedTriples G) :
    ((pairsAt G v).filter (fun p => underlyingTriple v p = s)).card =
      if v ∈ centres G s then 2 else 0 := by
  by_cases hv : v ∈ centres G s
  · rw [ite_eq_left hv]
    obtain ⟨hm, ha⟩ := Finset.mem_filter.mp hv
    have hc : (s.erase v).card = 2 := by
      rw [Finset.card_erase_of_mem hm, ((mem_connectedTriples G).mp hs).1]
    obtain ⟨x, y, hxy, he⟩ := Finset.card_eq_two.mp hc
    have hx : G.Adj v x := by
      have hh := Finset.mem_erase.mp (show x ∈ s.erase v by rw [he]; simp)
      exact ha x hh.2 hh.1
    have hy : G.Adj v y := by
      have hh := Finset.mem_erase.mp (show y ∈ s.erase v by rw [he]; simp)
      exact ha y hh.2 hh.1
    have hs' : ({v, x, y} : Finset V) = s := by rw [← he, Finset.insert_erase hm]
    refine Finset.card_eq_two.mpr ⟨(x, y), (y, x), by simp [hxy], ?_⟩
    ext p
    obtain ⟨a, b⟩ := p
    rw [Finset.mem_filter, mem_pairsAt, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨⟨hva, hvb⟩, hab⟩, habs⟩
      have ma : a ∈ s.erase v :=
        Finset.mem_erase.mpr ⟨hva.ne', by rw [← habs]; simp [underlyingTriple]⟩
      have mb : b ∈ s.erase v :=
        Finset.mem_erase.mpr ⟨hvb.ne', by rw [← habs]; simp [underlyingTriple]⟩
      simp only [he, Finset.mem_insert, Finset.mem_singleton] at ma mb
      rcases ma with rfl | rfl <;> rcases mb with rfl | rfl <;> first | contradiction | simp
    · rintro (h | h)
      · cases h
        exact ⟨⟨⟨hx, hy⟩, hxy⟩, hs'⟩
      · cases h
        exact ⟨⟨⟨hy, hx⟩, hxy.symm⟩, by rw [underlyingTriple]; simpa [Finset.pair_comm y x] using hs'⟩
  · rw [ite_eq_right hv, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    rintro ⟨x, y⟩ hp
    obtain ⟨hpair, rfl⟩ := Finset.mem_filter.mp hp
    obtain ⟨⟨hx, hy⟩, _⟩ := (mem_pairsAt G).mp hpair
    exact hv (self_mem_centres G hx hy)

private lemma center_per_triple (v : V) :
    center G v = ∑ s ∈ connectedTriples G,
      if v ∈ centres G s then tripleWeight G s else 0 := by
  rw [center_pairsAt, ← Finset.sum_fiberwise_of_maps_to' (underlyingTriple_mem G v),
      div_eq_mul_inv, Finset.sum_mul]
  refine Finset.sum_congr rfl fun s hs => ?_
  rw [Finset.sum_const, nsmul_eq_mul, pair_fiber_card G v hs]
  split <;> push_cast <;> ring

/-- The corrected centre formula counts every unordered connected
three-element subset once, including triangles. -/
theorem score_eq_connectedTriples :
    score G = ∑ s ∈ connectedTriples G, tripleWeight G s := by
  rw [score, sub_eq_iff_eq_add, raw]
  simp_rw [center_per_triple G]
  rw [Finset.sum_comm]
  have hcorr : correction G = ∑ s ∈ connectedTriples G,
      if s ∈ triangles G then 2 * tripleWeight G s else 0 := by
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter,
        Finset.inter_eq_right.mpr (triangles_subset G)]
    rfl
  rw [hcorr, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s hs => ?_
  rw [← Finset.sum_filter (fun v => v ∈ centres G s) (fun _ => tripleWeight G s),
    Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const,
    nsmul_eq_mul, centres_card G hs]
  split <;> push_cast <;> ring

/-- For order three, the two-edge criterion is exactly connectivity of
the induced graph in Mathlib. -/
theorem mem_connectedTriples_iff_induce {s : Finset V} :
    s ∈ connectedTriples G ↔ s.card = 3 ∧ (G.induce (↑s : Set V)).Connected := by
  classical
  rw [mem_connectedTriples]
  refine and_congr_right fun hcard => ?_
  constructor
  · rintro ⟨v, x, y, hx, hy, he⟩
    let a : (↑s : Set V) := ⟨v, by simp [he]⟩
    have hreach (w : (↑s : Set V)) : (G.induce (↑s : Set V)).Reachable a w := by
      have hw : w.val ∈ s := w.property
      conv at hw => lhs; rw [he]
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with hw | hw | hw
      · rw [show w = a from Subtype.ext hw]
      · apply SimpleGraph.Adj.reachable
        change G.Adj v w.val
        rwa [hw]
      · apply SimpleGraph.Adj.reachable
        change G.Adj v w.val
        rwa [hw]
    let : Nonempty (↑s : Set V) := ⟨a⟩
    exact ⟨fun u w => (hreach u).symm.trans (hreach w)⟩
  · intro hc
    let : Nontrivial (↑s : Set V) :=
      Fintype.one_lt_card_iff_nontrivial.mp (by
        change 1 < Fintype.card {x // x ∈ s}
        rw [Fintype.card_coe, hcard]
        norm_num)
    have has (v x y : V) (he : s = {v, x, y}) : G.Adj v x ∨ G.Adj v y := by
      let a : (↑s : Set V) := ⟨v, by simp [he]⟩
      obtain ⟨w, hw⟩ := ((G.induce (↑s : Set V)).degree_pos_iff_exists_adj a).mp
        (hc.preconnected.degree_pos_of_nontrivial a)
      change G.Adj v w.val at hw
      have hm : w.val ∈ s := w.property
      conv at hm => lhs; rw [he]
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with hm | hm | hm
      · exact (hw.ne' hm).elim
      · exact Or.inl (hm ▸ hw)
      · exact Or.inr (hm ▸ hw)
    obtain ⟨a, b, c, _, _, _, habc⟩ := Finset.card_eq_three.mp hcard
    have hbac : s = {b, a, c} := by rw [habc, Finset.insert_comm]
    have hcab : s = {c, a, b} := by rw [habc, Finset.pair_comm b c, Finset.insert_comm]
    rcases has a b c habc with hab | hac
    · rcases has c a b hcab with hca | hcb
      · exact ⟨a, b, c, hab, hca.symm, habc⟩
      · exact ⟨b, a, c, hab.symm, hcb.symm, hbac⟩
    · rcases has b a c hbac with hba | hbc
      · exact ⟨a, b, c, hba.symm, hac, habc⟩
      · exact ⟨c, a, b, hac.symm, hbc.symm, hcab⟩

open scoped Classical in
/-- The direct definition as a sum over all connected induced triples. -/
theorem score_eq_induced_sum :
    score G = ∑ s ∈ (univ.powersetCard 3).filter
        (fun s : Finset V => (G.induce (↑s : Set V)).Connected),
      Real.sqrt (∑ x ∈ s, (G.degree x : ℝ)^2) := by
  rw [score_eq_connectedTriples]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext s
  simp [mem_connectedTriples_iff_induce]

section Relabel
variable {W : Type} [Fintype W] [DecidableEq W] (G' : SimpleGraph W) [DecidableRel G'.Adj]

private lemma map_triple (e : G ≃g G') (s : Finset V) (hs : s ∈ connectedTriples G) :
    s.map e.toEquiv.toEmbedding ∈ connectedTriples G' := by
  obtain ⟨hc, v, x, y, hx, hy, rfl⟩ := (mem_connectedTriples G).mp hs
  rw [mem_connectedTriples, Finset.card_map]
  exact ⟨hc, e v, e x, e y, e.map_rel_iff.mpr hx, e.map_rel_iff.mpr hy,
    by rw [Finset.map_insert, Finset.map_insert, Finset.map_singleton]; rfl⟩

omit [DecidableEq V] [DecidableEq W] in
private lemma iso_degree (e : G ≃g G') (x : V) : G'.degree (e x) = G.degree x := by
  have hn : G'.neighborFinset (e x) = (G.neighborFinset x).map e.toEquiv.toEmbedding := by
    ext y
    obtain ⟨z, rfl⟩ := e.surjective y
    rw [G'.mem_neighborFinset, e.map_rel_iff, ← G.mem_neighborFinset]
    exact (Finset.mem_map' e.toEquiv.toEmbedding).symm
  rw [← G'.card_neighborFinset_eq_degree, hn, Finset.card_map, G.card_neighborFinset_eq_degree]

/-- Relabelling the vertices preserves the triplet Sombor index. -/
theorem score_iso (e : G ≃g G') : score G = score G' := by
  rw [score_eq_connectedTriples, score_eq_connectedTriples]
  refine Finset.sum_bij (fun s _ => s.map e.toEquiv.toEmbedding)
    (map_triple G G' e) (fun _ _ _ _ he => Finset.map_inj.mp he) ?_ ?_
  · intro s hs
    refine ⟨_, map_triple G' G e.symm s hs, ?_⟩
    ext y
    rw [Finset.mem_map_equiv, Finset.mem_map_equiv]
    change e (e.symm y) ∈ s ↔ y ∈ s
    rw [e.apply_symm_apply]
  · intro s _
    rw [tripleWeight, tripleWeight, Finset.sum_map]
    congr 1
    refine Finset.sum_congr rfl fun x _ => ?_
    change (G.degree x : ℝ)^2 = (G'.degree (e x) : ℝ)^2
    rw [iso_degree G G' e]

end Relabel
end TSO
