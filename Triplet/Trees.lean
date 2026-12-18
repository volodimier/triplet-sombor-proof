module

public import Triplet.Structure
public import Triplet.Split
public import Triplet.Local

@[expose] public section

/-!
# Minimum scores for trees

A root of degree at least three has one term for each pair of neighbours.
For every other vertex, subtract the guaranteed increment for adjacency to
the root, when applicable, from its surplus. The resulting terms are all
nonnegative, and each additional branch gives a strictly positive term.
-/

noncomputable section
namespace TSO
open Finset SimpleGraph

/-- Triplet Sombor index of the broom with order `n` and maximum degree `d`. -/
def treeMin (n d : ℕ) : ℝ :=
  R d + Real.sqrt ((d : ℝ)^2 + 8) + 3 + ((n : ℝ) - d - 3) * B

variable {V : Type} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

theorem broom_maxDegree {r : V} (hr : 3 ≤ G.degree r) (h : BroomAt G r) :
    G.maxDegree = G.degree r := by
  refine le_antisymm (G.maxDegree_le_of_forall_degree_le _ ?_) (G.degree_le_maxDegree r)
  intro v
  by_cases hv : v = r
  · rw [hv]
  · exact (h.2 v hv).trans (by omega)

private def armCost (r v : V) : ℝ :=
  surplus G v - if v ∈ innerN G r then delta (G.degree r) else 0

private theorem armCost_nonneg (ht : G.IsTree) (hn : 6 ≤ Fintype.card V)
    {r : V} (hr : 3 ≤ G.degree r) (v : V) : 0 ≤ armCost G r v := by
  unfold armCost
  apply sub_nonneg.mpr
  split
  next h =>
    obtain ⟨hm, hd⟩ := mem_filter.mp h
    exact surplus_adj G hd hr ((G.mem_neighborFinset _ _).mp hm).symm
  next => exact surplus_nonneg G ht.connected (by omega) v

private theorem armCost_pos {r v : V} (hr : 3 ≤ G.degree r) (hv : 3 ≤ G.degree v) :
    0 < armCost G r v := by
  unfold armCost
  apply sub_pos.mpr
  split
  next h =>
    have hm := (mem_filter.mp h).1
    exact surplus_adj_strict G hv hr ((G.mem_neighborFinset _ _).mp hm).symm
  next => exact lt_trans (by norm_num) (surplus_branch G hv)

/-- A score identity at a branch vertex. The last sum vanishes on a broom
whose long arm has at least three edges. -/
private theorem tree_identity (ht : G.IsTree) {r : V} (hr : 3 ≤ G.degree r) :
    score G = center G r + ((Fintype.card V : ℝ) - G.degree r - 1) * B +
      ((innerN G r).card : ℝ) * (delta (G.degree r) - eps) +
      ∑ v ∈ univ.erase r, armCost G r v := by
  have hh : innerN G r ⊆ univ.erase r := by
    intro v hv
    have hm := (mem_filter.mp hv).1
    exact mem_erase.mpr ⟨((G.mem_neighborFinset _ _).mp hm).ne', mem_univ _⟩
  have hd : (↑(∑ v, G.degree v) : ℝ) = 2 * (Fintype.card V : ℝ) - 2 := by
    rw [G.sum_degrees_eq_twice_card_edges, ← ht.card_edgeFinset]
    push_cast
    ring
  have hl : (leafN G r : ℝ) + (innerN G r).card = G.degree r := by
    exact_mod_cast leaf_inner G r
  have hs : (∑ v ∈ univ.erase r, if v ∈ innerN G r then delta (G.degree r) else 0) =
      ((innerN G r).card : ℝ) * delta (G.degree r) := by
    rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr hh, sum_const, nsmul_eq_mul]
  unfold armCost
  rw [score_of_noTri G (tree_noTri G ht), sum_sub_distrib, hs,
    sum_erase_eq_sub (mem_univ _), surplus_sum, hd]
  unfold surplus base
  rw [ite_eq_right (by omega : G.degree r ≠ 1)]
  linear_combination eps * hl

omit [DecidableEq V] in
private theorem leaf_unique {a x y : V} (ha : G.degree a = 1)
    (hx : G.Adj a x) (hy : G.Adj a y) : y = x := by
  obtain ⟨v, h⟩ := card_eq_one.mp (show (G.neighborFinset a).card = 1 by simpa using ha)
  have he : ∀ t, G.Adj a t → t = v := by
    intro t ht
    simpa [h] using (G.mem_neighborFinset a t).mpr ht
  exact (he y hy).trans (he x hx).symm

/-- The second vertex on the long arm cannot be a leaf, since otherwise
the root and its neighbours together with this leaf would exhaust the tree. -/
private theorem long_arm (ht : G.IsTree) (hn : 6 ≤ Fintype.card V) {r x : V}
    (hu : G.degree r + 3 ≤ Fintype.card V) (hb : BroomAt G r) (hi : innerN G r = {x})
    (hx : G.degree x = 2) (ha : G.Adj r x) :
    ∃ w, G.Adj x w ∧ r ≠ w ∧ G.degree w = 2 := by
  have hc : ((G.neighborFinset x).erase r).card = 1 := by
    rw [card_erase_of_mem ((G.mem_neighborFinset _ _).mpr ha.symm),
      card_neighborFinset_eq_degree, hx]
  obtain ⟨w, hw⟩ := card_eq_one.mp hc
  obtain ⟨hwr, hwm⟩ := mem_erase.mp (show w ∈ (G.neighborFinset x).erase r by simp [hw])
  have haw := (G.mem_neighborFinset _ _).mp hwm
  refine ⟨w, haw, hwr.symm, ?_⟩
  have hwpos := dpos G ht.connected (by omega) w
  have hwle := hb.2 w hwr
  by_contra hne
  have hw1 : G.degree w = 1 := by omega
  let S := insert w (insert r (G.neighborFinset r))
  have hrS : r ∈ S := mem_insert_of_mem (mem_insert_self _ _)
  have hfull : S = univ := by
    refine closed_univ G ht.connected ?_ ⟨r, hrS⟩
    intro v hv y hy
    rcases mem_insert.mp hv with rfl | hv
    · have h := leaf_unique G hw1 haw.symm hy
      rw [h]
      exact mem_insert_of_mem (mem_insert_of_mem ((G.mem_neighborFinset _ _).mpr ha))
    rcases mem_insert.mp hv with rfl | hv
    · exact mem_insert_of_mem (mem_insert_of_mem ((G.mem_neighborFinset _ _).mpr hy))
    by_cases hyr : y = r
    · rwa [hyr]
    by_cases hvx : v = x
    · subst v
      have hym := mem_erase.mpr ⟨hyr, (G.mem_neighborFinset _ _).mpr hy⟩
      rw [hw] at hym
      rw [mem_singleton.mp hym]
      exact mem_insert_self _ _
    have hv1 : G.degree v = 1 := by
      have hpos := dpos G ht.connected (by omega) v
      have hlt : ¬2 ≤ G.degree v := by
        intro hd
        have hmem : v ∈ innerN G r := mem_filter.mpr ⟨hv, hd⟩
        rw [hi] at hmem
        exact hvx (mem_singleton.mp hmem)
      omega
    exact (hyr (leaf_unique G hv1 ((G.mem_neighborFinset _ _).mp hv).symm hy)).elim
  have hupp : #S ≤ G.degree r + 2 := by
    have h1 := card_insert_le w (insert r (G.neighborFinset r))
    have h2 := card_insert_le r (G.neighborFinset r)
    rw [card_neighborFinset_eq_degree] at h2
    exact h1.trans (Nat.succ_le_succ h2)
  rw [hfull, card_univ] at hupp
  omega

private theorem armCost_eq_zero (ht : G.IsTree) (hn : 6 ≤ Fintype.card V)
    {r x : V} (hr : 3 ≤ G.degree r) (hu : G.degree r + 3 ≤ Fintype.card V)
    (hb : BroomAt G r) (hi : innerN G r = {x}) (hx : G.degree x = 2)
    (ha : G.Adj r x) {v : V} (hv : v ≠ r) : armCost G r v = 0 := by
  unfold armCost
  simp only [hi, mem_singleton]
  split
  next h =>
    subst v
    exact sub_eq_zero.mpr (surplus_adj_eq G hx ha.symm hr (long_arm G ht hn hu hb hi hx ha))
  next h =>
    rw [sub_zero]
    by_cases hvr : G.Adj v r
    · have hlt : ¬2 ≤ G.degree v := by
        intro hd
        have hmem : v ∈ innerN G r :=
          mem_filter.mpr ⟨(G.mem_neighborFinset _ _).mpr hvr.symm, hd⟩
        rw [hi] at hmem
        exact h (mem_singleton.mp hmem)
      have hd := dpos G ht.connected (by omega) v
      exact surplus_leaf G ht.connected (by omega) (by omega)
    · apply surplus_small G ht.connected (by omega) (hb.2 v hv)
      intro a ha'
      exact hb.2 a (by rintro rfl; contradiction)

private theorem treeMin_eq (n d : ℕ) :
    treeMin n d = R d + ((n : ℝ) - d - 1) * B + (delta d - eps) := by
  unfold treeMin delta eps
  ring

theorem broom_score (ht : G.IsTree) (hn : 6 ≤ Fintype.card V) {r : V}
    (hr : 3 ≤ G.degree r) (hu : G.degree r + 3 ≤ Fintype.card V) (hb : BroomAt G r) :
    score G = treeMin (Fintype.card V) (G.degree r) := by
  obtain ⟨x, hi⟩ := card_eq_one.mp hb.1
  obtain ⟨hm, hd⟩ := mem_filter.mp (show x ∈ innerN G r by simp [hi])
  have ha := (G.mem_neighborFinset _ _).mp hm
  have hx := le_antisymm (hb.2 x ha.ne') hd
  have hz : (∑ v ∈ univ.erase r, armCost G r v) = 0 :=
    sum_eq_zero fun _ hv => armCost_eq_zero G ht hn hr hu hb hi hx ha (mem_erase.mp hv).1
  rw [tree_identity G ht hr, hz, center_R_eq G hi hx, hb.1, Nat.cast_one, one_mul,
    add_zero, treeMin_eq]

private theorem delta_gt_eps {d : ℕ} (hd : 3 ≤ d) : eps < delta d := by
  have hd' : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hb : B < 7 / 2 := (Real.sqrt_lt (by norm_num) (by norm_num)).mpr (by norm_num)
  have hs : (4 : ℝ) < Real.sqrt ((d : ℝ)^2 + 8) :=
    Real.lt_sqrt_of_sq_lt (by nlinarith)
  unfold eps delta
  linarith

/-- The comparison and both directions of equality work at any vertex
of the given degree, whether or not its degree is maximal. -/
theorem tree_bound (ht : G.IsTree) (hn : 6 ≤ Fintype.card V) {r : V}
    (hr : 3 ≤ G.degree r) (hu : G.degree r + 3 ≤ Fintype.card V) :
    treeMin (Fintype.card V) (G.degree r) ≤ score G ∧
    (score G = treeMin (Fintype.card V) (G.degree r) ↔ BroomAt G r) := by
  obtain ⟨x, hm, hd⟩ := inner_nb G ht.connected r (by omega)
  have hne : (innerN G r).Nonempty := ⟨x, mem_filter.mpr ⟨hm, hd⟩⟩
  have hk : 1 ≤ (innerN G r).card := card_pos.mpr hne
  have hk' : (1 : ℝ) ≤ (innerN G r).card := by exact_mod_cast hk
  have hc := center_R G hne
  have hp := sub_pos.mpr (delta_gt_eps hr)
  have hmul := le_mul_of_one_le_left hp.le hk'
  have hnneg : ∀ v ∈ univ.erase r, 0 ≤ armCost G r v :=
    fun v _ => armCost_nonneg G ht hn hr v
  have hsum := sum_nonneg hnneg
  have hid := tree_identity G ht hr
  have hmin := treeMin_eq (Fintype.card V) (G.degree r)
  refine ⟨?_, ?_, broom_score G ht hn hr hu⟩
  · linarith only [hc, hmul, hsum, hid, hmin]
  intro heq
  constructor
  · by_contra he
    have hg : (1 : ℝ) < (innerN G r).card := by
      exact_mod_cast (show 1 < (innerN G r).card by omega)
    have hgt := lt_mul_of_one_lt_left hp hg
    linarith only [heq, hc, hgt, hsum, hid, hmin]
  · have hz : (∑ v ∈ univ.erase r, armCost G r v) = 0 := by
      linarith only [heq, hc, hmul, hsum, hid, hmin]
    intro v hv
    have hzv := (sum_eq_zero_iff_of_nonneg hnneg).mp hz v (mem_erase.mpr ⟨hv, mem_univ _⟩)
    by_contra hgt
    exact (armCost_pos G hr (show 3 ≤ G.degree v by omega)).ne' hzv

/-- Conjecture 3 with specified maximum degree. -/
theorem tree_fixed (ht : G.IsTree) (hn : 6 ≤ Fintype.card V) {d : ℕ} (hl : 3 ≤ d)
    (hu : d + 3 ≤ Fintype.card V) (hmax : G.maxDegree = d) :
    treeMin (Fintype.card V) d ≤ score G ∧
    (score G = treeMin (Fintype.card V) d ↔ ∃ r, G.degree r = d ∧ BroomAt G r) := by
  have : Nonempty V := ht.connected.nonempty
  obtain ⟨r, hr⟩ := G.exists_maximal_degree_vertex
  have hd := hr.symm.trans hmax
  have h := tree_bound G ht hn (r := r) (by omega) (by omega)
  rw [hd] at h
  refine ⟨h.1, fun he => ⟨r, hd, h.2.mp he⟩, ?_⟩
  rintro ⟨v, hv, hb⟩
  rw [← hv]
  exact broom_score G ht hn (by omega) (by omega) hb

private theorem high_degree_center {r : V} (hr : 4 ≤ G.degree r) :
    ((G.degree r : ℝ) + 1) * B < center G r := by
  have hd : (4 : ℝ) ≤ G.degree r := by exact_mod_cast hr
  have hle : (G.degree r : ℝ) + 1 ≤ (G.degree r : ℝ) * ((G.degree r : ℝ) - 1) / 2 := by
    nlinarith
  have hlt : B < Real.sqrt ((G.degree r : ℝ)^2 + 2) :=
    Real.sqrt_lt_sqrt (by norm_num) (by nlinarith)
  calc
    _ < ((G.degree r : ℝ) + 1) * Real.sqrt ((G.degree r : ℝ)^2 + 2) :=
      mul_lt_mul_of_pos_left hlt (by positivity)
    _ ≤ _ := (mul_le_mul_of_nonneg_right hle (Real.sqrt_nonneg _)).trans (center_lo G r)

/-- Includes the cases of maximum degree `n - 2` and `n - 1`. -/
theorem tree_high_degree (ht : G.IsTree) (hn : 6 ≤ Fintype.card V) {r : V}
    (hr : 4 ≤ G.degree r) : (Fintype.card V : ℝ) * B < score G := by
  have hr' : 3 ≤ G.degree r := by omega
  have hc := high_degree_center G hr
  have hp := sub_pos.mpr (delta_gt_eps hr')
  have hk := mul_nonneg (Nat.cast_nonneg (α := ℝ) (innerN G r).card) hp.le
  have hsum : 0 ≤ ∑ v ∈ univ.erase r, armCost G r v :=
    sum_nonneg fun v _ => armCost_nonneg G ht hn hr' v
  rw [tree_identity G ht hr']
  linarith only [hc, hk, hsum]

theorem treeMin_three (n : ℕ) :
    treeMin n 3 = Real.sqrt 11 + 2 * Real.sqrt 14 + Real.sqrt 17 + 3 +
      ((n : ℝ) - 6) * B := by
  unfold treeMin R
  norm_num [show (n : ℝ) - 3 - 3 = (n : ℝ) - 6 by ring]

theorem treeMin_three_lt (n : ℕ) : treeMin n 3 < (n : ℝ) * B := by
  have h1 : Real.sqrt 11 < 4 :=
    (Real.sqrt_lt (by norm_num) (by norm_num)).mpr (by norm_num)
  have h2 : Real.sqrt 14 < 4 :=
    (Real.sqrt_lt (by norm_num) (by norm_num)).mpr (by norm_num)
  have h3 : Real.sqrt 17 < 5 :=
    (Real.sqrt_lt (by norm_num) (by norm_num)).mpr (by norm_num)
  have h4 : 10 / 3 < B := Real.lt_sqrt_of_sq_lt (by norm_num)
  rw [treeMin_three]
  linarith

/-- Conjecture 3 without fixing the maximum degree. In a tree the nonpath
condition is the presence of a branch vertex. -/
theorem tree_nonpath (ht : G.IsTree) (hn : 6 ≤ Fintype.card V)
    (hb : ∃ v, 3 ≤ G.degree v) :
    treeMin (Fintype.card V) 3 ≤ score G ∧
    (score G = treeMin (Fintype.card V) 3 ↔ ∃ r, G.degree r = 3 ∧ BroomAt G r) := by
  obtain ⟨v, hv⟩ := hb
  by_cases hm : G.maxDegree = 3
  · exact tree_fixed G ht hn (by decide) (by omega) hm
  have : Nonempty V := ⟨v⟩
  obtain ⟨r, hr⟩ := G.exists_maximal_degree_vertex
  have hle := G.degree_le_maxDegree v
  have hgt := tree_high_degree G ht hn (r := r) (by omega)
  have hlt := (treeMin_three_lt _).trans hgt
  refine ⟨hlt.le, fun he => (hlt.ne' he).elim, ?_⟩
  rintro ⟨x, hx, hbx⟩
  exact (hm ((broom_maxDegree G (by omega) hbx).trans hx)).elim

end TSO
