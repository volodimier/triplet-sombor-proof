module

public import Triplet.Structure

@[expose] public section

/-!
# Unicyclic graphs with a universal vertex

Deleting all edges at a universal vertex leaves just one edge. The two
endpoints form a triangle with the hub. Its three copies in the centred
sum reduce to one copy in the score.
-/

noncomputable section
namespace TSO
open Finset SimpleGraph

/-- The score of a star with one extra edge between two leaves. -/
def hubValue (n : ℕ) : ℝ :=
  ((n : ℝ) - 3) * ((n : ℝ) - 4) / 2 * Real.sqrt (((n : ℝ) - 1) ^ 2 + 2) +
  2 * ((n : ℝ) - 3) * Real.sqrt (((n : ℝ) - 1) ^ 2 + 5) +
  Real.sqrt (((n : ℝ) - 1) ^ 2 + 8)

variable {V : Type} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

theorem hub_neighbors_all {r : V} (hr : G.degree r = Fintype.card V - 1) :
    G.neighborFinset r = univ.erase r := by
  apply eq_of_subset_of_card_le
  · exact subset_erase.mpr ⟨subset_univ _, G.notMem_neighborFinset_self r⟩
  · rw [card_erase_of_mem (mem_univ r), card_univ, G.card_neighborFinset_eq_degree, hr]

/-- Every neighbour except the two endpoints of the remaining edge is a leaf. -/
theorem hub_neighbors (he : G.edgeFinset.card = Fintype.card V) (hn : 5 ≤ Fintype.card V)
    (r : V) (hr : G.degree r = Fintype.card V - 1) :
    ∃ a b, Tri G r a b ∧ G.neighborFinset a = {r, b} ∧ G.neighborFinset b = {r, a} ∧
      ∀ x, x ≠ r → x ≠ a → x ≠ b → G.neighborFinset x = {r} := by
  have hall (x : V) (h : r ≠ x) : G.Adj r x := by
    rw [← G.mem_neighborFinset, hub_neighbors_all G hr]
    exact mem_erase.mpr ⟨h.symm, mem_univ x⟩
  have hcard : (G.deleteIncidenceSet r).edgeFinset.card = 1 := by
    rw [edgeFinset_deleteIncidenceSet_eq_sdiff, card_sdiff_of_subset (G.incidenceFinset_subset r),
      G.card_incidenceFinset_eq_degree, hr, he]
    omega
  obtain ⟨e, heq⟩ := card_eq_one.mp hcard
  induction e using Sym2.ind with
  | _ a b =>
    have hrest (x y : V) : G.Adj x y ∧ r ≠ x ∧ r ≠ y ↔
        x = a ∧ y = b ∨ x = b ∧ y = a := by
      have h : s(x, y) ∈ (G.deleteIncidenceSet r).edgeFinset ↔ s(x, y) = s(a, b) := by
        rw [heq, mem_singleton]
      simpa [edgeFinset_deleteIncidenceSet_eq_filter, Sym2.eq_iff] using h
    obtain ⟨hab, hra, hrb⟩ := (hrest a b).mpr (.inl ⟨rfl, rfl⟩)
    refine ⟨a, b, ⟨hall _ hra, hab, (hall _ hrb).symm⟩, ?_, ?_, ?_⟩
    · ext x
      rw [G.mem_neighborFinset, mem_insert, mem_singleton]
      by_cases hx : x = r
      · exact iff_of_true (hx.symm ▸ (hall _ hra).symm) (.inl hx)
      simpa [hx, hra, Ne.symm hx, hab.ne] using hrest a x
    · ext x
      rw [G.mem_neighborFinset, mem_insert, mem_singleton]
      by_cases hx : x = r
      · exact iff_of_true (hx.symm ▸ (hall _ hrb).symm) (.inl hx)
      simpa [hx, hrb, Ne.symm hx, hab.ne.symm] using hrest b x
    · intro x hxr hxa hxb
      ext y
      rw [G.mem_neighborFinset, mem_singleton]
      constructor
      · intro h
        by_contra hy
        have hbad := (hrest x y).mp ⟨h, hxr.symm, Ne.symm hy⟩
        simp [hxa, hxb] at hbad
      · rintro rfl
        exact (hall _ hxr.symm).symm

private theorem hub_center_two {v x y : V} (hne : x ≠ y) (h : G.neighborFinset v = {x, y}) :
    center G v = wt G v x y := by
  have hw : wt G v y x = wt G v x y := by
    unfold wt
    congr 1
    ring
  simp [center, h, hne, hne.symm, hw]

private theorem score_eq_hubCenter (hc : G.Connected) (he : G.edgeFinset.card = Fintype.card V)
    {r a b : V} (ht : Tri G r a b)
    (ha : G.neighborFinset a = {r, b}) (hb : G.neighborFinset b = {r, a})
    (hl : ∀ x, x ≠ r → x ≠ a → x ≠ b → G.neighborFinset x = {r}) :
    score G = center G r := by
  have ha' : center G a = wt G r a b := by
    rw [hub_center_two G ht.2.2.ne.symm ha]
    unfold wt
    congr 1
    ring
  have hb' : center G b = wt G r a b := by
    rw [hub_center_two G ht.1.ne hb]
    unfold wt
    congr 1
    ring
  have h₁ := ht.1.ne
  have h₂ := ht.2.1.ne
  have h₃ := ht.2.2.ne
  have hl' : ∑ v ∈ ((univ.erase r).erase a).erase b, center G v = 0 := by
    refine sum_eq_zero fun x hx => ?_
    simp only [mem_erase, mem_univ, and_true] at hx
    simp [center, hl _ hx.2.2 hx.2.1 hx.1]
  rw [score_of_tri G hc he ht, raw, ← add_sum_erase _ _ (mem_univ r),
    ← add_sum_erase _ _ (mem_erase.mpr ⟨h₁.symm, mem_univ _⟩),
    ← add_sum_erase _ _ (mem_erase.mpr ⟨h₂.symm, mem_erase.mpr ⟨h₃, mem_univ _⟩⟩), hl', ha', hb']
  ring

/-- Adding a neighbour contributes both orders of each new pair. -/
private theorem insert_pairs (v x : V) (s : Finset V) (hx : x ∉ s) :
    (∑ y ∈ insert x s, ∑ z ∈ (insert x s).erase y, wt G v y z) =
    2 * (∑ y ∈ s, wt G v x y) + ∑ y ∈ s, ∑ z ∈ s.erase y, wt G v y z := by
  have hi (y : V) (hy : y ∈ s) :
      (∑ z ∈ (insert x s).erase y, wt G v y z) =
        wt G v x y + ∑ z ∈ s.erase y, wt G v y z := by
    have hne : x ≠ y := by rintro rfl; contradiction
    rw [erase_insert_of_ne hne, sum_insert (fun h => hx (mem_of_mem_erase h))]
    unfold wt
    congr 2
    ring
  rw [sum_insert hx, erase_insert hx, sum_congr rfl hi, sum_add_distrib]
  ring

private theorem leaf_pairs (r : V) (s : Finset V) (hl : ∀ x ∈ s, G.degree x = 1) :
    (∑ x ∈ s, ∑ y ∈ s.erase x, wt G r x y) =
      (s.card : ℝ) * ((s.card : ℝ) - 1) * Real.sqrt ((G.degree r : ℝ) ^ 2 + 2) := by
  have hv (x : V) (hx : x ∈ s) :
      (∑ y ∈ s.erase x, wt G r x y) =
      ((s.card : ℝ) - 1) * Real.sqrt ((G.degree r : ℝ) ^ 2 + 2) := by
    have hw (y : V) (hy : y ∈ s.erase x) :
        wt G r x y = Real.sqrt ((G.degree r : ℝ) ^ 2 + 2) := by
      unfold wt
      rw [hl _ hx, hl _ (mem_of_mem_erase hy)]
      congr 1
      push_cast
      ring
    have hs : 1 ≤ s.card := card_pos.mpr ⟨x, hx⟩
    rw [sum_congr rfl hw, sum_const, nsmul_eq_mul, card_erase_of_mem hx, Nat.cast_sub hs, Nat.cast_one]
  rw [sum_congr rfl hv, sum_const, nsmul_eq_mul, mul_assoc]

omit [DecidableEq V] in
private theorem mixed_pairs (r a : V) (s : Finset V) (ha : G.degree a = 2)
    (hl : ∀ x ∈ s, G.degree x = 1) :
    (∑ x ∈ s, wt G r a x) = (s.card : ℝ) * Real.sqrt ((G.degree r : ℝ) ^ 2 + 5) := by
  have hw (x : V) (hx : x ∈ s) : wt G r a x = Real.sqrt ((G.degree r : ℝ) ^ 2 + 5) := by
    unfold wt
    rw [ha, hl _ hx]
    congr 1
    push_cast
    ring
  rw [sum_congr rfl hw, sum_const, nsmul_eq_mul]

/-- At a universal vertex, all connected triples are accounted for by its
neighbour pairs, in the three possible degree classes. -/
theorem score_hub (hc : G.Connected) (he : G.edgeFinset.card = Fintype.card V)
    (hn : 5 ≤ Fintype.card V) (r : V) (hr : G.degree r = Fintype.card V - 1) :
    score G = hubValue (Fintype.card V) := by
  obtain ⟨a, b, ht, ha, hb, hl⟩ := hub_neighbors G he hn r hr
  let s := ((univ.erase r).erase a).erase b
  have hab := ht.2.1.ne
  have har := ht.1.ne.symm
  have hbr := ht.2.2.ne
  have hda : G.degree a = 2 := by rw [← G.card_neighborFinset_eq_degree, ha]; simp [hbr.symm]
  have hdb : G.degree b = 2 := by rw [← G.card_neighborFinset_eq_degree, hb]; simp [har.symm]
  have ha' : a ∉ insert b s := by simp [s, hab]
  have hb' : b ∉ s := notMem_erase _ _
  have hs : G.neighborFinset r = insert a (insert b s) := by
    rw [hub_neighbors_all G hr]
    exact (by simp [s, har, hbr, hab.symm])
  have hs' : s.card = Fintype.card V - 3 := by
    unfold s
    rw [card_erase_of_mem (by simp [hab.symm, hbr]), card_erase_of_mem (by simp [har]),
      card_erase_of_mem (mem_univ r), card_univ]
    omega
  have hdl (x : V) (hx : x ∈ s) : G.degree x = 1 := by
    simp only [s, mem_erase, mem_univ, and_true] at hx
    rw [← G.card_neighborFinset_eq_degree, hl _ hx.2.2 hx.2.1 hx.1, card_singleton]
  have hw : wt G r a b = Real.sqrt ((G.degree r : ℝ) ^ 2 + 8) := by
    unfold wt
    rw [hda, hdb]
    congr 1
    push_cast
    ring
  rw [score_eq_hubCenter G hc he ht ha hb hl, center, hs, insert_pairs G _ _ _ ha',
    sum_insert hb', insert_pairs G _ _ _ hb', mixed_pairs G r a s hda hdl,
    mixed_pairs G r b s hdb hdl, leaf_pairs G r s hdl, hw, hr, hs', hubValue,
    Nat.cast_sub (show 1 ≤ Fintype.card V by omega),
    Nat.cast_sub (show 3 ≤ Fintype.card V by omega)]
  push_cast
  ring

/-- The witness on `Fin n` has the star at zero and the extra edge joining
one to two. The edge count follows by deleting the edges at zero. -/
def Witness.starPlus (n : ℕ) (hn : 5 ≤ n) : SimpleGraph (Fin n) := by
  let r : Fin n := ⟨0, by omega⟩
  let a : Fin n := ⟨1, by omega⟩
  let b : Fin n := ⟨2, by omega⟩
  exact {
    Adj := fun x y => x ≠ y ∧ (x = r ∨ y = r ∨ (x = a ∧ y = b) ∨ (x = b ∧ y = a))
    symm := by
      constructor
      rintro x y ⟨hne, h | h | ⟨h, k⟩ | ⟨h, k⟩⟩
      · exact ⟨hne.symm, .inr (.inl h)⟩
      · exact ⟨hne.symm, .inl h⟩
      · exact ⟨hne.symm, .inr (.inr (.inr ⟨k, h⟩))⟩
      · exact ⟨hne.symm, .inr (.inr (.inl ⟨k, h⟩))⟩
    loopless := ⟨fun _ h => h.1 rfl⟩
  }

instance (n : ℕ) (hn : 5 ≤ n) : DecidableRel (Witness.starPlus n hn).Adj :=
  fun _ _ => Classical.propDecidable _

theorem starPlus_spec (n : ℕ) (hn : 5 ≤ n) :
    (Witness.starPlus n hn).Connected ∧ (Witness.starPlus n hn).edgeFinset.card = n ∧
    ∃ x, (Witness.starPlus n hn).degree x = n - 1 := by
  classical
  let r : Fin n := ⟨0, by omega⟩
  let a : Fin n := ⟨1, by omega⟩
  let b : Fin n := ⟨2, by omega⟩
  have hra : r ≠ a := by simp [r, a]
  have hrb : r ≠ b := by simp [r, b]
  have hab : a ≠ b := by simp [a, b]
  let H := Witness.starPlus n hn
  have hx (x : Fin n) : H.Reachable r x := by
    by_cases h : r = x
    · rw [h]
    · exact Adj.reachable (show H.Adj r x from ⟨h, .inl rfl⟩)
  have hall : H.neighborFinset r = univ.erase r := by
    ext x
    rw [H.mem_neighborFinset]
    simp [H, Witness.starPlus, r, ne_comm]
  have hd : H.degree r = n - 1 := by
    rw [← H.card_neighborFinset_eq_degree, hall, card_erase_of_mem (mem_univ r),
      card_univ, Fintype.card_fin]
  have hrest : (H.deleteIncidenceSet r).edgeFinset = {s(a, b)} := by
    rw [edgeFinset_deleteIncidenceSet_eq_filter]
    ext e
    induction e using Sym2.ind with
    | _ x y =>
      simp only [mem_filter, mem_edgeFinset, mem_edgeSet, Sym2.mem_iff, not_or,
        mem_singleton, Sym2.eq_iff]
      constructor
      · rintro ⟨⟨_, hx | hy | h⟩, hxr, hyr⟩
        · exact (hxr hx.symm).elim
        · exact (hyr hy.symm).elim
        · exact h
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact ⟨⟨hab, .inr (.inr (.inl ⟨rfl, rfl⟩))⟩, hra, hrb⟩
        · exact ⟨⟨hab.symm, .inr (.inr (.inr ⟨rfl, rfl⟩))⟩, hrb, hra⟩
  refine ⟨@Connected.mk _ H (fun x y => (hx x).symm.trans (hx y)) ⟨r⟩, ?_, r, hd⟩
  have he := card_sdiff_add_card_eq_card (H.incidenceFinset_subset r)
  rw [← edgeFinset_deleteIncidenceSet_eq_sdiff, hrest, card_singleton,
    H.card_incidenceFinset_eq_degree, hd] at he
  change H.edgeFinset.card = n
  omega

theorem exists_hub (n : ℕ) (hn : 5 ≤ n) :
    ∃ (H : SimpleGraph (Fin n)) (_ : DecidableRel H.Adj),
      H.Connected ∧ H.edgeFinset.card = n ∧ ∃ x, H.degree x = n - 1 :=
  ⟨Witness.starPlus n hn, inferInstance, starPlus_spec n hn⟩

end TSO
