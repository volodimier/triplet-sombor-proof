module

public import Triplet.Structure
public import Triplet.Split
public import Triplet.Local

@[expose] public section

/-!
# The two smallest scores of connected unicyclic graphs

A triangle removes two of the three contributions centred at its vertices.
We separate these three centres and estimate the excess over the cycle score
using the local surplus on every other vertex.
-/

noncomputable section
namespace TSO
open Finset SimpleGraph
variable {V : Type} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Among connected unicyclic graphs, this describes a triangle with one path
attached. Only the junction has degree greater than two. -/
def TriangleTail : Prop :=
  ∃ a b c, Tri G a b c ∧ G.degree a = 3 ∧ ∀ x, x ≠ a → G.degree x ≤ 2

def triangleTailScore (n : ℕ) : ℝ :=
  if n = 5 then 3 * Real.sqrt 17 + Real.sqrt 14
  else 4 * Real.sqrt 17 + 3 + ((n : ℝ) - 6) * B

/-! ## The neighbourhood of a triangle -/

omit [DecidableEq V] in
theorem tri_degree {a b c : V} (t : Tri G a b c) :
    2 ≤ G.degree a :=
  one_lt_card.mpr ⟨b, (G.mem_neighborFinset _ _).mpr t.1, c,
    (G.mem_neighborFinset _ _).mpr t.2.2.symm, t.2.1.ne⟩

theorem neighbors_of_two {v x y : V} (d : G.degree v = 2)
    (hx : G.Adj v x) (hy : G.Adj v y) (hne : x ≠ y) :
    G.neighborFinset v = {x, y} := by
  apply Eq.symm
  apply eq_of_subset_of_card_le
  · exact insert_subset ((G.mem_neighborFinset _ _).mpr hx)
      (singleton_subset_iff.mpr ((G.mem_neighborFinset _ _).mpr hy))
  · simp [d, hne]

omit [DecidableEq V] in
private theorem neighbors_of_one {v x : V} (d : G.degree v ≤ 1) (hx : G.Adj v x) :
    G.neighborFinset v = {x} := by
  exact (eq_of_subset_of_card_le
    (singleton_subset_iff.mpr ((G.mem_neighborFinset _ _).mpr hx)) (by simpa using d)).symm

private theorem tri_branch (hc : G.Connected) (hn : 5 ≤ Fintype.card V)
    {a b c : V} (t : Tri G a b c) :
    3 ≤ G.degree a ∨ 3 ≤ G.degree b ∨ 3 ≤ G.degree c := by
  by_contra! h
  have na := neighbors_of_two G (le_antisymm (Nat.le_of_lt_succ h.1)
    (tri_degree G t)) t.1 t.2.2.symm t.2.1.ne
  have nb := neighbors_of_two G
    (le_antisymm (Nat.le_of_lt_succ h.2.1) (tri_degree G ⟨t.2.1, t.2.2, t.1⟩))
    t.1.symm t.2.1 t.2.2.ne.symm
  have nc := neighbors_of_two G
    (le_antisymm (Nat.le_of_lt_succ h.2.2) (tri_degree G ⟨t.2.2, t.1, t.2.1⟩))
    t.2.2 t.2.1.symm t.1.ne
  have hu : ({a, b, c} : Finset V) = univ := by
    refine closed_univ G hc ?_ ⟨a, mem_insert_self _ _⟩
    intro v hv x hx
    replace hx := (G.mem_neighborFinset _ _).mpr hx
    simp only [mem_insert, mem_singleton] at hv
    rcases hv with rfl | rfl | rfl <;> simp [na, nb, nc] at hx ⊢ <;> tauto
  have he := congrArg Finset.card hu
  simp [t.1.ne, t.2.1.ne, t.2.2.ne.symm] at he
  omega

/-- Local data when the triangle has only one edge leaving it. -/
private structure Attachment (a b c x : V) : Prop where
  t : Tri G a b c
  da : G.degree a = 3
  db : G.degree b = 2
  dc : G.degree c = 2
  ax : G.Adj a x
  xb : x ≠ b
  xc : x ≠ c
  na : G.neighborFinset a = {x, b, c}
  nb : G.neighborFinset b = {a, c}
  nc : G.neighborFinset c = {a, b}
  dx : 2 ≤ G.degree x

private theorem attachment_exists (hc : G.Connected) (hn : 5 ≤ Fintype.card V)
    {a b c : V} (t : Tri G a b c) (da : G.degree a = 3)
    (db : G.degree b = 2) (dc : G.degree c = 2) : ∃ x, Attachment G a b c x := by
  have nb := neighbors_of_two G db t.1.symm t.2.1 t.2.2.ne.symm
  have nc := neighbors_of_two G dc t.2.2 t.2.1.symm t.1.ne
  have hh : ({b, c} : Finset V).card < (G.neighborFinset a).card := by
    simp [da, t.2.1.ne]
  obtain ⟨x, hx, hxc⟩ := exists_mem_notMem_of_card_lt_card hh
  have ax := (G.mem_neighborFinset _ _).mp hx
  simp only [mem_insert, mem_singleton, not_or] at hxc
  have na : G.neighborFinset a = {x, b, c} := by
    symm
    apply eq_of_subset_of_card_le
    · exact insert_subset hx (insert_subset ((G.mem_neighborFinset _ _).mpr t.1)
        (singleton_subset_iff.mpr ((G.mem_neighborFinset _ _).mpr t.2.2.symm)))
    · simp [da, hxc, t.2.1.ne]
  refine ⟨x, t, da, db, dc, ax, hxc.1, hxc.2, na, nb, nc, ?_⟩
  by_contra! dx
  have nx := neighbors_of_one G (Nat.le_of_lt_succ dx) ax.symm
  have hu : ({x, a, b, c} : Finset V) = univ := by
    refine closed_univ G hc ?_ ⟨x, mem_insert_self _ _⟩
    intro v hv y hy
    replace hy := (G.mem_neighborFinset _ _).mpr hy
    simp only [mem_insert, mem_singleton] at hv
    rcases hv with rfl | rfl | rfl | rfl <;> simp [na, nb, nc, nx] at hy ⊢ <;> tauto
  have he := congrArg Finset.card hu
  simp [t.1.ne, t.2.1.ne, t.2.2.ne.symm, hxc, ax.ne.symm] at he
  omega

/-- The second vertex on the tail is a leaf precisely in the five-vertex case. -/
private theorem next_on_tail (hc : G.Connected) (he : G.edgeFinset.card = Fintype.card V)
    {a b c x : V} (h : Attachment G a b c x) (dx : G.degree x = 2) :
    ∃ z, G.Adj x z ∧ a ≠ z ∧ (G.degree z = 1 ↔ Fintype.card V = 5) := by
  obtain ⟨z, hz, hza⟩ := exists_mem_notMem_of_card_lt_card
    (show ({a} : Finset V).card < (G.neighborFinset x).card by simp [dx])
  replace hza := (show z ≠ a by simpa using hza)
  have xz := (G.mem_neighborFinset x z).mp hz
  have nx := neighbors_of_two G dx h.ax.symm xz hza.symm
  have hzb : z ≠ b := by
    rintro rfl
    have hm := (G.mem_neighborFinset _ _).mpr xz.symm
    simp [h.nb, h.ax.ne.symm, h.xc] at hm
  have hzc : z ≠ c := by
    rintro rfl
    have hm := (G.mem_neighborFinset _ _).mpr xz.symm
    simp [h.nc, h.ax.ne.symm, h.xb] at hm
  let S : Finset V := {z, x, a, b, c}
  have hs : S.card = 5 := by
    simp [S, xz.ne.symm, hza, hzb, hzc, h.ax.ne.symm, h.xb, h.xc,
      h.t.1.ne, h.t.2.1.ne, h.t.2.2.ne.symm]
  refine ⟨z, xz, hza.symm, ?_⟩
  constructor
  · intro dz
    have nz := neighbors_of_one G dz.le xz.symm
    have hu : S = univ := by
      refine closed_univ G hc ?_ ⟨z, mem_insert_self _ _⟩
      intro v hv y hy
      replace hy := (G.mem_neighborFinset _ _).mpr hy
      simp only [S, mem_insert, mem_singleton] at hv ⊢
      rcases hv with rfl | rfl | rfl | rfl | rfl <;>
        simp [h.na, h.nb, h.nc, nx, nz] at hy <;> tauto
    rwa [hu, card_univ] at hs
  · intro hn
    have hu := eq_univ_of_card S (hs.trans hn.symm)
    have hsum := degree_sum_uni G he
    rw [← hu] at hsum
    simp [S, xz.ne.symm, hza, hzb, hzc, h.ax.ne.symm, h.xb, h.xc,
      h.t.1.ne, h.t.2.1.ne, h.t.2.2.ne.symm, h.da, h.db, h.dc, dx, hn] at hsum
    omega

/-! ## Estimates at the three triangle vertices -/

private theorem B_lower : 17 / 5 < B := Real.lt_sqrt_of_sq_lt (by norm_num)
private theorem B_upper : B < 347 / 100 :=
  (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)

omit [DecidableEq V] in
private theorem mixed_lower {a b : V} (da : 3 ≤ G.degree a) (db : 2 ≤ G.degree b)
    {S : Finset V} (hs : S ⊆ G.neighborFinset a) :
    (S.card : ℝ) * Real.sqrt 14 ≤ ∑ y ∈ S, wt G a b y := by
  rw [← nsmul_eq_mul, ← sum_const]
  apply sum_le_sum
  intro y hy
  have dy : 1 ≤ G.degree y := (G.degree_pos_iff_exists_adj y).mpr
    ⟨a, ((G.mem_neighborFinset _ _).mp (hs hy)).symm⟩
  have da' : (3 : ℝ) ≤ G.degree a := by exact_mod_cast da
  have db' : (2 : ℝ) ≤ G.degree b := by exact_mod_cast db
  have dy' : (1 : ℝ) ≤ G.degree y := by exact_mod_cast dy
  apply Real.sqrt_le_sqrt
  nlinarith only [da', db', dy']

/-- Each extra neighbour of a triangle vertex gives two mixed triples. -/
private theorem tri_center {a b c : V} (t : Tri G a b c) :
    wt G a b c + 2 * ((G.degree a : ℝ) - 2) * Real.sqrt 14 ≤ center G a := by
  have da := tri_degree G t
  by_cases ha : G.degree a = 2
  · rw [center_two G ha t.1 t.2.2.symm t.2.1.ne, ha]
    norm_num
  have hb : b ∈ G.neighborFinset a := (G.mem_neighborFinset _ _).mpr t.1
  have hc : c ∈ (G.neighborFinset a).erase b := mem_erase.mpr
    ⟨t.2.1.ne.symm, (G.mem_neighborFinset _ _).mpr t.2.2.symm⟩
  let S := ((G.neighborFinset a).erase b).erase c
  have hS : S ⊆ G.neighborFinset a := (erase_subset _ _).trans (erase_subset _ _)
  have hSc : c ∉ S := notMem_erase _ _
  have hSb : b ∉ insert c S := by simp [S, t.2.1.ne]
  have hN : G.neighborFinset a = insert b (insert c S) := by
    simp only [S, insert_erase hc, insert_erase hb]
  have hcard : (S.card : ℝ) = (G.degree a : ℝ) - 2 := by
    simp [S, card_erase_of_mem hc, card_erase_of_mem hb, Nat.sub_sub,
      Nat.cast_sub da]
  have h0 : 0 ≤ centerS G a S :=
    div_nonneg (sum_nonneg fun _ _ => sum_nonneg fun _ _ => Real.sqrt_nonneg _) (by norm_num)
  have h3 : 3 ≤ G.degree a := by omega
  have hb' := mixed_lower G h3 (tri_degree G ⟨t.2.1, t.2.2, t.1⟩) hS
  have hc' := mixed_lower G h3 (tri_degree G ⟨t.2.2, t.1, t.2.1⟩) hS
  rw [hcard] at hb' hc'
  change _ ≤ centerS G a (G.neighborFinset a)
  rw [hN, centerS_insert G hSb, centerS_insert G hSc, sum_insert hSc]
  linarith only [h0, hb', hc']

/-- Each edge from the triangle to an outside vertex adds at least 7 / 2
to the surplus beyond the triangle's own contribution. -/
private theorem tri_surplus {a b c : V} (t : Tri G a b c) :
    wt G a b c - B + 7 / 2 * ((G.degree a : ℝ) - 2) ≤ surplus G a := by
  have da := tri_degree G t
  have da' : (2 : ℝ) ≤ G.degree a := by exact_mod_cast da
  have he : 0 ≤ eps := by unfold eps; linarith only [B_lower]
  have hc : 7 / 2 ≤ 2 * Real.sqrt 14 - (B + eps) := by
    have hr : 374 / 100 < Real.sqrt 14 := Real.lt_sqrt_of_sq_lt (by norm_num)
    unfold eps
    linarith only [hr, B_upper]
  rw [surplus, ite_eq_right (by omega : G.degree a ≠ 1), base]
  linarith only [tri_center G t, mul_le_mul_of_nonneg_right hc (sub_nonneg.mpr da'),
    mul_nonneg he (Nat.cast_nonneg (α := ℝ) (leafN G a))]

private theorem uni_surplus (he : G.edgeFinset.card = Fintype.card V) :
    ∑ v, surplus G v = raw G - (Fintype.card V : ℝ) * B := by
  rw [surplus_sum, degree_sum_uni G he]
  push_cast
  ring

private theorem score_triangle (hc : G.Connected) (he : G.edgeFinset.card = Fintype.card V)
    {a b c : V} (t : Tri G a b c) :
    score G = (Fintype.card V : ℝ) * B + (∑ v ∈ univ \ {a, b, c}, surplus G v)
      + surplus G a + surplus G b + surplus G c - 2 * wt G a b c := by
  have hs := sum_sdiff (f := surplus G) (subset_univ {a, b, c})
  rw [uni_surplus G he] at hs
  rw [sum_insert (by simp [t.1.ne, t.2.2.ne.symm] : a ∉ ({b, c} : Finset V)),
    sum_insert (by simp [t.2.1.ne] : b ∉ ({c} : Finset V)), sum_singleton] at hs
  rw [score_of_tri G hc he t]
  linarith only [hs]

/-- Two or more outside edges give at least 7 units of surplus.
After the triangle correction, at most 2B is needed to beat the cycle. -/
private theorem many_attached (hc : G.Connected) (he : G.edgeFinset.card = Fintype.card V)
    (hn : 5 ≤ Fintype.card V) {a b c : V} (t : Tri G a b c)
    (dk : 8 ≤ G.degree a + G.degree b + G.degree c) :
    (Fintype.card V : ℝ) * B < score G := by
  have dk' : (8 : ℝ) ≤ (G.degree a : ℝ) + G.degree b + G.degree c := by exact_mod_cast dk
  have da : (2 : ℝ) ≤ G.degree a := by exact_mod_cast tri_degree G t
  have db : (2 : ℝ) ≤ G.degree b := by exact_mod_cast tri_degree G ⟨t.2.1, t.2.2, t.1⟩
  have dc : (2 : ℝ) ≤ G.degree c := by exact_mod_cast tri_degree G ⟨t.2.2, t.1, t.2.1⟩
  have hw : B ≤ wt G a b c := by
    apply Real.sqrt_le_sqrt
    nlinarith only [da, db, dc]
  have sb := tri_surplus G ⟨t.2.1, t.2.2, t.1⟩
  have sc := tri_surplus G ⟨t.2.2, t.1, t.2.1⟩
  rw [show wt G b c a = wt G a b c by unfold wt; congr 1; ring] at sb
  rw [show wt G c a b = wt G a b c by unfold wt; congr 1; ring] at sc
  have h0 : 0 ≤ ∑ v ∈ univ \ {a, b, c}, surplus G v :=
    sum_nonneg fun v _ => surplus_nonneg G hc (by omega) v
  rw [score_triangle G hc he t]
  linarith only [h0, dk', tri_surplus G t, sb, sc, hw, B_upper]

/-- With one attachment, the mixed triples at the junction are known exactly. -/
private theorem score_attachment (hc : G.Connected) (he : G.edgeFinset.card = Fintype.card V)
    {a b c x : V} (h : Attachment G a b c x) :
    score G = (Fintype.card V : ℝ) * B + (∑ v ∈ univ \ {a, b, c}, surplus G v)
      + Real.sqrt 17 + 2 * Real.sqrt (13 + (G.degree x : ℝ)^2) - 4 * B - eps := by
  have hxa : G.degree x ≠ 1 := by have := h.dx; omega
  have ca := center_three G h.da h.t.1 h.t.2.2.symm h.ax h.t.2.1.ne h.xb.symm h.xc.symm
  have cb := center_two G h.db h.t.1.symm h.t.2.1 h.t.2.2.ne.symm
  have cc := center_two G h.dc h.t.2.2 h.t.2.1.symm h.t.1.ne
  rw [score_triangle G hc he h.t]
  rw [surplus, surplus, surplus]
  norm_num only [ca, cb, cc, leafN, h.na, h.nb, h.nc, base, wt, filter_insert,
    filter_singleton, h.da, h.db, h.dc, ite_eq_right hxa, ite_false, card_empty, Nat.cast_zero,
    Nat.cast_ofNat]
  ring

/-- A second branching vertex pays for the loss due to the triangle. -/
private theorem fork_outside (hc : G.Connected) (he : G.edgeFinset.card = Fintype.card V)
    (hn : 5 ≤ Fintype.card V) {a b c x : V} (h : Attachment G a b c x)
    {v : V} (hv : v ≠ a) (dv : 3 ≤ G.degree v) :
    (Fintype.card V : ℝ) * B < score G := by
  have vb : v ≠ b := by rintro rfl; have := h.db; omega
  have vc : v ≠ c := by rintro rfl; have := h.dc; omega
  have hm : v ∈ univ \ ({a, b, c} : Finset V) := by simp [hv, vb, vc]
  have hs := single_le_sum (f := surplus G)
    (fun w _ => surplus_nonneg G hc (by omega) w) hm
  have dx : (2 : ℝ) ≤ G.degree x := by exact_mod_cast h.dx
  have h4 : 4 < Real.sqrt 17 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have he' : 4 < Real.sqrt (13 + (G.degree x : ℝ)^2) :=
    Real.lt_sqrt_of_sq_lt (by nlinarith only [dx])
  rw [score_attachment G hc he h, eps]
  linarith only [hs, surplus_branch G dv, h4, he', B_upper]

/-- On a single tail, the only nonzero surplus outside the triangle
comes from the first vertex. Its next neighbour determines the two cases. -/
private theorem tail_score (hc : G.Connected) (he : G.edgeFinset.card = Fintype.card V)
    (hn : 5 ≤ Fintype.card V) {a b c x : V} (h : Attachment G a b c x)
    (hsmall : ∀ v, v ≠ a → G.degree v ≤ 2) :
    score G = triangleTailScore (Fintype.card V) := by
  have dx := le_antisymm (hsmall x h.ax.ne.symm) h.dx
  have hs : (∑ v ∈ univ \ {a, b, c}, surplus G v) = surplus G x := by
    refine sum_eq_single_of_mem x (by simp [h.ax.ne.symm, h.xb, h.xc]) ?_
    intro v hv hne
    simp only [mem_sdiff, mem_insert, mem_singleton, not_or] at hv
    refine surplus_small G hc (by omega) (hsmall v hv.2.1) ?_
    intro y hy
    apply hsmall
    rintro rfl
    have hm := (G.mem_neighborFinset _ _).mpr hy.symm
    simp [h.na, hne, hv.2.2.1, hv.2.2.2] at hm
  obtain ⟨z, xz, az, dz⟩ := next_on_tail G hc he h dx
  rw [score_attachment G hc he h, hs]
  by_cases hn' : Fintype.card V = 5
  · have nz := neighbors_of_two G dx h.ax.symm xz az
    rw [surplus, center_two G dx h.ax.symm xz az, wt, leafN, nz]
    norm_num [triangleTailScore, hn', dx, h.da, dz.mpr hn', filter_insert,
      filter_singleton, base]
    ring
  · have dz' : G.degree z = 2 := by
      have := hsmall z az.symm
      have := dpos G hc (by omega) z
      omega
    rw [surplus_adj_eq G dx h.ax.symm h.da.ge ⟨z, xz, az, dz'⟩]
    norm_num [triangleTailScore, hn', dx, h.da, delta, eps]
    ring

/-! ## Classification and the two ranks -/

theorem triangleTail_score (hc : G.Connected) (he : G.edgeFinset.card = Fintype.card V)
    (hn : 5 ≤ Fintype.card V) (ht : TriangleTail G) :
    score G = triangleTailScore (Fintype.card V) := by
  obtain ⟨a, b, c, t, da, hsmall⟩ := ht
  have db := le_antisymm (hsmall b t.1.ne.symm) (tri_degree G ⟨t.2.1, t.2.2, t.1⟩)
  have dc := le_antisymm (hsmall c t.2.2.ne) (tri_degree G ⟨t.2.2, t.1, t.2.1⟩)
  obtain ⟨x, h⟩ := attachment_exists G hc hn t da db dc
  exact tail_score G hc he hn h hsmall

theorem triangleTailScore_lt (n : ℕ) :
    triangleTailScore n < (n : ℝ) * B := by
  have h17 : Real.sqrt 17 < 21 / 5 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have h14 : Real.sqrt 14 < 4 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  unfold triangleTailScore
  split
  · subst n
    push_cast
    linarith only [B_lower, h17, h14]
  · linarith only [B_lower, h17]

theorem regular2_score (hc : G.Connected) (he : G.edgeFinset.card = Fintype.card V)
    (hn : 5 ≤ Fintype.card V) (hd : ∀ v, G.degree v = 2) :
    score G = (Fintype.card V : ℝ) * B := by
  have ht : NoTri G := by
    intro a b c t
    have := tri_branch G hc hn t
    simp [hd] at this
  rw [score_of_noTri G ht]
  apply sub_eq_zero.mp
  rw [← uni_surplus G he]
  exact sum_eq_zero fun v _ => surplus_small G hc (by omega) (hd v).le (fun x _ => (hd x).le)

omit [DecidableEq V] in
private theorem exists_branch (he : G.edgeFinset.card = Fintype.card V)
    (hd : ¬ ∀ v, G.degree v = 2) : ∃ v, 3 ≤ G.degree v := by
  by_contra! h
  obtain ⟨v, hv⟩ := not_forall.mp hd
  have hh : ∑ v, G.degree v < ∑ _v : V, (2 : ℕ) := by
    apply sum_lt_sum (fun w _ => Nat.le_of_lt_succ (h w))
    exact ⟨v, mem_univ _, lt_of_le_of_ne (Nat.le_of_lt_succ (h v)) hv⟩
  rw [degree_sum_uni G he, sum_const, card_univ, smul_eq_mul, Nat.mul_comm] at hh
  exact lt_irrefl _ hh

/-- All other shapes score strictly above the cycle. -/
theorem cycle_other_gt (hc : G.Connected) (he : G.edgeFinset.card = Fintype.card V)
    (hn : 5 ≤ Fintype.card V) (htail : ¬ TriangleTail G)
    (hd : ¬ ∀ v, G.degree v = 2) : (Fintype.card V : ℝ) * B < score G := by
  by_cases ht : NoTri G
  · obtain ⟨v, dv⟩ := exists_branch G he hd
    rw [score_of_noTri G ht]
    apply sub_pos.mp
    rw [← uni_surplus G he]
    exact sum_pos' (fun w _ => surplus_nonneg G hc (by omega) w)
      ⟨v, mem_univ _, lt_trans (by norm_num) (surplus_branch G dv)⟩
  unfold NoTri at ht
  push Not at ht
  obtain ⟨a, b, c, t⟩ := ht
  by_cases dk : 8 ≤ G.degree a + G.degree b + G.degree c
  · exact many_attached G hc he hn t dk
  have lone : ∃ r s u, Tri G r s u ∧ G.degree r = 3 ∧ G.degree s = 2 ∧ G.degree u = 2 := by
    have da := tri_degree G t
    have db := tri_degree G ⟨t.2.1, t.2.2, t.1⟩
    have dc := tri_degree G ⟨t.2.2, t.1, t.2.1⟩
    rcases tri_branch G hc hn t with ha | hb | hc'
    · exact ⟨a, b, c, t, by omega, by omega, by omega⟩
    · exact ⟨b, c, a, ⟨t.2.1, t.2.2, t.1⟩, by omega, by omega, by omega⟩
    · exact ⟨c, a, b, ⟨t.2.2, t.1, t.2.1⟩, by omega, by omega, by omega⟩
  obtain ⟨r, s, u, tr, dr, ds, du⟩ := lone
  obtain ⟨x, h⟩ := attachment_exists G hc hn tr dr ds du
  have hfork : ¬ ∀ v, v ≠ r → G.degree v ≤ 2 := fun hs => htail ⟨r, s, u, tr, dr, hs⟩
  push Not at hfork
  obtain ⟨v, hv, dv⟩ := hfork
  exact fork_outside G hc he hn h hv dv

/-- The order of the bottom two scores, with strict separation of all other cases. -/
theorem cycle_rank (hc : G.Connected) (he : G.edgeFinset.card = Fintype.card V)
    (hn : 5 ≤ Fintype.card V) :
    (TriangleTail G ∧ score G = triangleTailScore (Fintype.card V) ∧
      score G < (Fintype.card V : ℝ) * B) ∨
    ((∀ v, G.degree v = 2) ∧ score G = (Fintype.card V : ℝ) * B) ∨
    (Fintype.card V : ℝ) * B < score G := by
  by_cases ht : TriangleTail G
  · have hs := triangleTail_score G hc he hn ht
    exact .inl ⟨ht, hs, hs.trans_lt (triangleTailScore_lt _)⟩
  by_cases hd : ∀ v, G.degree v = 2
  · exact .inr (.inl ⟨hd, regular2_score G hc he hn hd⟩)
  exact .inr (.inr (cycle_other_gt G hc he hn ht hd))

/-- The second smallest score is attained exactly at the cycle. -/
theorem cycle_second (hc : G.Connected) (he : G.edgeFinset.card = Fintype.card V)
    (hn : 5 ≤ Fintype.card V) (ht : ¬ TriangleTail G) :
    (Fintype.card V : ℝ) * B ≤ score G ∧
      (score G = (Fintype.card V : ℝ) * B ↔ ∀ v, G.degree v = 2) := by
  by_cases hd : ∀ v, G.degree v = 2
  · have hs := regular2_score G hc he hn hd
    exact ⟨hs.ge, iff_of_true hs hd⟩
  have hs := cycle_other_gt G hc he hn ht hd
  exact ⟨hs.le, iff_of_false hs.ne' hd⟩

/-- The minimum score is attained exactly at a triangle with one path attached. -/
theorem cycle_min (hc : G.Connected) (he : G.edgeFinset.card = Fintype.card V)
    (hn : 5 ≤ Fintype.card V) :
    triangleTailScore (Fintype.card V) ≤ score G ∧
      (score G = triangleTailScore (Fintype.card V) ↔ TriangleTail G) := by
  by_cases ht : TriangleTail G
  · have hs := triangleTail_score G hc he hn ht
    exact ⟨hs.ge, iff_of_true hs ht⟩
  have hs := (triangleTailScore_lt _).trans_le (cycle_second G hc he hn ht).1
  exact ⟨hs.le, iff_of_false hs.ne' ht⟩

end TSO
