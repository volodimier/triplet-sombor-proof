module

public import Triplet.Structure

@[expose] public section

/-!
# A degree bound separating the unicyclic maximizer

Write k for the number of nonleaves. The excesses e(v) = (d(v) - 2)₊ have
sum n - k. A single bound on the sum of their squares controls both the
number of wedges and the weight of each wedge. When k = 3 we use the
degree cap and subtract the two extra copies of the triangle.
-/

noncomputable section
namespace TSO
open Finset SimpleGraph

/-- The contribution guaranteed by the pairs of neighbours of a universal vertex. -/
def hubBound (n : ℕ) : ℝ :=
  ((n : ℝ) - 1) * (n - 2) / 2 * Real.sqrt (((n : ℝ) - 1)^2 + 2)

namespace Hub
variable {V : Type} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Number of unordered pairs of neighbours, as a real number. -/
def pairs (v : V) : ℝ := (G.degree v : ℝ) * (G.degree v - 1) / 2

theorem const_pairs (v : V) (b : ℝ) :
    (∑ x ∈ G.neighborFinset v, ∑ _y ∈ (G.neighborFinset v).erase x, b) / 2 =
      pairs G v * b := by
  let s := G.neighborFinset v
  have aux : ∀ x ∈ s, (∑ _y ∈ s.erase x, b) = ((G.degree v : ℝ) - 1) * b := by
    intro x hx
    have hd : 1 ≤ G.degree v := by
      rw [← G.card_neighborFinset_eq_degree]
      exact card_pos.mpr ⟨x, hx⟩
    rw [sum_const, nsmul_eq_mul, card_erase_of_mem hx, show #s = G.degree v from
      G.card_neighborFinset_eq_degree v, Nat.cast_sub hd, Nat.cast_one]
  rw [sum_congr rfl aux, sum_const, nsmul_eq_mul, G.card_neighborFinset_eq_degree]
  unfold pairs
  ring

theorem center_nonneg (v : V) : 0 ≤ center G v := by
  unfold center wt
  positivity

theorem center_ge (v : V) (b : ℝ) (hw : ∀ x y, b ≤ wt G v x y) :
    pairs G v * b ≤ center G v := by
  rw [← const_pairs]
  exact div_le_div_of_nonneg_right
    (sum_le_sum fun x _ => sum_le_sum fun y _ => hw x y) (by norm_num)

theorem center_le (v : V) (b : ℝ)
    (hw : ∀ x y, v ≠ x → x ≠ y → v ≠ y → wt G v x y ≤ b) :
    center G v ≤ pairs G v * b := by
  rw [← const_pairs]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  refine sum_le_sum fun x hx => sum_le_sum fun y hy => ?_
  obtain ⟨hne, hy⟩ := mem_erase.mp hy
  exact hw x y ((G.mem_neighborFinset v x).mp hx).ne hne.symm
    ((G.mem_neighborFinset v y).mp hy).ne

omit [Fintype V] in
/-- In a nonnegative double sum, keep just the two orders of one pair. -/
theorem one_pair (s : Finset V) (f : V → V → ℝ)
    (hf : ∀ x ∈ s, ∀ y ∈ s.erase x, 0 ≤ f x y)
    {a b : V} (ha : a ∈ s) (hb : b ∈ s) (hn : a ≠ b) (hs : f b a = f a b) :
    f a b ≤ (∑ x ∈ s, ∑ y ∈ s.erase x, f x y) / 2 := by
  have h := add_le_sum (f := fun x => ∑ y ∈ s.erase x, f x y)
    (fun x hx => sum_nonneg (hf x hx)) ha hb hn
  have h₁ := single_le_sum (hf a ha) (mem_erase.mpr ⟨hn.symm, hb⟩)
  have h₂ := single_le_sum (hf b hb) (mem_erase.mpr ⟨hn, ha⟩)
  linarith

omit [DecidableEq V] in
theorem wt_flip (a b c : V) : wt G a c b = wt G a b c := by
  unfold wt
  congr 1
  ring

omit [DecidableEq V] in
theorem wt_rot (a b c : V) : wt G b c a = wt G a b c := by
  unfold wt
  congr 1
  ring

theorem tri_in_center {a b c : V} (h : Tri G a b c) :
    wt G a b c ≤ center G a :=
  one_pair _ (wt G a) (fun _ _ _ _ => Real.sqrt_nonneg _)
    ((G.mem_neighborFinset a b).mpr h.1) ((G.mem_neighborFinset a c).mpr h.2.2.symm)
    h.2.1.ne (wt_flip G a b c)

/-- If all weights are capped by q, a triangle leaves a deficit at each
    of its centres of at least q minus its own weight. -/
theorem tri_deficit {a b c : V} (h : Tri G a b c)
    (q : ℝ) (hw : ∀ v x y, v ≠ x → x ≠ y → v ≠ y → wt G v x y ≤ q) :
    q - wt G a b c ≤ pairs G a * q - center G a := by
  rw [← const_pairs, center, ← sub_div, ← sum_sub_distrib]
  simp_rw [← sum_sub_distrib]
  apply one_pair _ (fun x y => q - wt G a x y) _
    ((G.mem_neighborFinset a b).mpr h.1) ((G.mem_neighborFinset a c).mpr h.2.2.symm)
    h.2.1.ne (congrArg (fun z => q - z) (wt_flip G a b c))
  intro x hx y hy
  obtain ⟨hne, hy⟩ := mem_erase.mp hy
  exact sub_nonneg.mpr (hw a x y ((G.mem_neighborFinset a x).mp hx).ne hne.symm
    ((G.mem_neighborFinset a y).mp hy).ne)

theorem tri_upper {a b c : V} (h : Tri G a b c)
    (q : ℝ) (hw : ∀ v x y, v ≠ x → x ≠ y → v ≠ y → wt G v x y ≤ q) :
    raw G - 2 * wt G a b c ≤ ((∑ v, pairs G v) - 2) * q := by
  have ha := tri_deficit G h q hw
  have hb := tri_deficit G (show Tri G b c a from ⟨h.2.1, h.2.2, h.1⟩) q hw
  rw [wt_rot G a b c] at hb
  have hsum := add_le_sum (s := univ) (f := fun v => pairs G v * q - center G v)
    (fun v _ => sub_nonneg.mpr (center_le G v q (hw v))) (mem_univ a) (mem_univ b) h.1.ne
  rw [sum_sub_distrib, ← sum_mul] at hsum
  unfold raw
  linarith

theorem raw_upper (q : ℝ) (hw : ∀ v x y, v ≠ x → x ≠ y → v ≠ y → wt G v x y ≤ q) :
    raw G ≤ (∑ v, pairs G v) * q := by
  rw [sum_mul]
  exact sum_le_sum fun v _ => center_le G v q (hw v)

theorem tri_center_le_raw {a b c v : V} (h : Tri G a b c) (hva : v ≠ a) (hvb : v ≠ b) :
    center G v ≤ raw G - 2 * wt G a b c := by
  have ha := tri_in_center G h
  have hb := tri_in_center G (show Tri G b c a from ⟨h.2.1, h.2.2, h.1⟩)
  rw [wt_rot G a b c] at hb
  have hsum := add_le_sum (s := univ.erase v) (f := center G)
    (fun x _ => center_nonneg G x) (mem_erase.mpr ⟨hva.symm, mem_univ a⟩)
    (mem_erase.mpr ⟨hvb.symm, mem_univ b⟩) h.1.ne
  rw [raw, ← add_sum_erase _ _ (mem_univ v)]
  linarith

theorem tri_lower {a b c : V} (h : Tri G a b c) (v : V) :
    center G v ≤ raw G - 2 * wt G a b c := by
  by_cases hva : v = a
  · subst v
    rw [← wt_rot G a b c]
    exact tri_center_le_raw G ⟨h.2.1, h.2.2, h.1⟩ h.1.ne h.2.2.ne.symm
  by_cases hvb : v = b
  · subst v
    rw [← wt_rot G a b c, ← wt_rot G b c a]
    exact tri_center_le_raw G ⟨h.2.2, h.1, h.2.1⟩ h.2.1.ne h.1.ne.symm
  exact tri_center_le_raw G h hva hvb

/-- Number of nonleaves. -/
def k : ℕ := (univ.filter fun v => 2 ≤ G.degree v).card

/-- Degree in excess of two. -/
def excess (v : V) : ℝ := ((G.degree v - 2 : ℕ) : ℝ)

omit [DecidableEq V] in
theorem excess_nonneg (v : V) : 0 ≤ excess G v := by
  unfold excess
  positivity

omit [DecidableEq V] in
theorem excess_sum (hd : ∀ v, 1 ≤ G.degree v)
    (he : G.edgeFinset.card = Fintype.card V) :
    (∑ v, excess G v) = (Fintype.card V : ℝ) - k G := by
  have hp (v : V) : excess G v =
      (G.degree v : ℝ) - 1 - (if 2 ≤ G.degree v then 1 else 0) := by
    unfold excess
    split
    · rename_i h
      rw [Nat.cast_sub h]
      norm_num
      ring
    · rw [show G.degree v = 1 by have := hd v; omega]
      norm_num
  have hs : ∑ v, (G.degree v : ℝ) = 2 * (Fintype.card V : ℝ) := by
    exact_mod_cast (G.sum_degrees_eq_twice_card_edges.trans (by rw [he]))
  simp_rw [hp]
  rw [sum_sub_distrib, sum_sub_distrib, sum_boole, sum_const, nsmul_eq_mul, card_univ, hs]
  unfold k
  ring

omit [DecidableEq V] in
theorem pairs_sum (hd : ∀ v, 1 ≤ G.degree v)
    (he : G.edgeFinset.card = Fintype.card V) :
    2 * (∑ v, pairs G v) =
      (∑ v, excess G v ^ 2) + 3 * (Fintype.card V : ℝ) - k G := by
  have hp (v : V) : 2 * pairs G v =
      excess G v ^ 2 + 3 * excess G v + (if 2 ≤ G.degree v then 2 else 0) := by
    unfold excess pairs
    split
    · rename_i h
      rw [Nat.cast_sub h]
      norm_num
      ring
    · rw [show G.degree v = 1 by have := hd v; omega]
      norm_num
  have hsum : ∑ v, (if 2 ≤ G.degree v then (2 : ℝ) else 0) = 2 * k G := by
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    unfold k
    ring
  rw [mul_sum]
  simp_rw [hp]
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, excess_sum G hd he, hsum]
  ring

omit [DecidableEq V] in
theorem degree_sq (v : V) :
    (G.degree v : ℝ)^2 ≤ excess G v ^ 2 + 4 * excess G v + 4 := by
  have aux : (G.degree v : ℝ) ≤ excess G v + 2 := by
    unfold excess
    exact_mod_cast (show G.degree v ≤ G.degree v - 2 + 2 by omega)
  nlinarith [excess_nonneg G v]

theorem three_terms {a b c : V} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
    (f : V → ℝ) (hf : ∀ x, 0 ≤ f x) :
    f a + f b + f c ≤ ∑ v, f v := by
  rw [← sum_erase_add _ _ (mem_univ c)]
  exact add_le_add_left (add_le_sum (fun x _ => hf x)
    (mem_erase.mpr ⟨hac, mem_univ a⟩) (mem_erase.mpr ⟨hbc, mem_univ b⟩) hab) _

theorem weight_le (hd : ∀ v, 1 ≤ G.degree v)
    (he : G.edgeFinset.card = Fintype.card V)
    (Q : ℝ) (hq : (∑ v, excess G v ^ 2) + 4 * ((Fintype.card V : ℝ) - k G) + 12 ≤ Q)
    (a b c : V) (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) :
    wt G a b c ≤ Real.sqrt Q := by
  apply Real.sqrt_le_sqrt
  have h₁ := three_terms hab hbc hac (excess G) (excess_nonneg G)
  have h₂ := three_terms hab hbc hac (fun v => excess G v ^ 2) (fun v => sq_nonneg _)
  rw [excess_sum G hd he] at h₁
  linarith [degree_sq G a, degree_sq G b, degree_sq G c]

omit [DecidableEq V] in
theorem four_sq_bound (hd : ∀ v, 1 ≤ G.degree v)
    (he : G.edgeFinset.card = Fintype.card V) (hk : 4 ≤ k G) :
    (∑ v, excess G v ^ 2) ≤ ((Fintype.card V : ℝ) - 4)^2 := by
  have h₁ := sum_sq_le_sq_sum_of_nonneg (s := univ) (f := excess G)
    (fun x _ => excess_nonneg G x)
  apply le_trans h₁
  have h₂ : (4 : ℝ) ≤ k G := by exact_mod_cast hk
  have h₃ : 0 ≤ ∑ v, excess G v := sum_nonneg fun x _ => excess_nonneg G x
  rw [excess_sum G hd he] at h₃ ⊢
  gcongr

/-- With three nonleaves and no universal vertex, a positive excess m
    lies between 1 and n-4. The remaining excesses have sum n-3-m. -/
theorem three_sq_bound (hd : ∀ v, 1 ≤ G.degree v)
    (he : G.edgeFinset.card = Fintype.card V) (hn : 5 ≤ Fintype.card V)
    (hk : k G = 3) (hu : ∀ v, G.degree v ≠ Fintype.card V - 1) :
    (∑ v, excess G v ^ 2) ≤ ((Fintype.card V : ℝ) - 4)^2 + 1 := by
  have hn' : (5 : ℝ) ≤ Fintype.card V := by exact_mod_cast hn
  have hs := excess_sum G hd he
  rw [hk, Nat.cast_ofNat] at hs
  obtain ⟨v, hv⟩ : ∃ v, 3 ≤ G.degree v := by
    by_contra! h
    have hz : (∑ v, excess G v) = 0 := by
      exact sum_eq_zero fun x _ => by
        unfold excess
        rw [show G.degree x - 2 = 0 by have := h x; omega, Nat.cast_zero]
    linarith
  have hv₁ : 1 ≤ excess G v := by
    unfold excess
    exact_mod_cast (show 1 ≤ G.degree v - 2 by omega)
  have hv₂ : excess G v ≤ (Fintype.card V : ℝ) - 4 := by
    rw [le_sub_iff_add_le]
    unfold excess
    exact_mod_cast (show G.degree v - 2 + 4 ≤ Fintype.card V by
      have := hu v
      have := G.degree_lt_card_verts v
      omega)
  rw [← sum_erase_add _ _ (mem_univ v)] at hs ⊢
  have hm := sum_sq_le_sq_sum_of_nonneg (s := univ.erase v) (f := excess G)
    (fun x _ => excess_nonneg G x)
  rw [show (∑ x ∈ univ.erase v, excess G x) =
    (Fintype.card V : ℝ) - 3 - excess G v by linarith] at hm
  nlinarith [mul_nonneg (sub_nonneg.mpr hv₁) (sub_nonneg.mpr hv₂)]

theorem compare_triangle (m s : ℝ) (hm : 1 < m) (hs : 2 * (m - 1) < s) :
    (m - 1) * Real.sqrt (s + 4) < m * Real.sqrt s := by
  have ha : 0 < 2 * (m - 1) := by linarith
  have hb : 0 < s := ha.trans hs
  have hc : 2 * (m - 1) < 2 * m - 1 := by linarith
  have h := mul_lt_mul hc hs.le ha (by linarith)
  have hm' : 0 < m := by linarith
  have hp : 0 ≤ m - 1 := by linarith
  apply (sq_lt_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hb.le]
  linarith

/-- At least four nonleaves suffice for a strict bound even before correcting
    for triangles. -/
theorem four_upper (hd : ∀ v, 1 ≤ G.degree v)
    (he : G.edgeFinset.card = Fintype.card V) (hn : 5 ≤ Fintype.card V)
    (hk : 4 ≤ k G) : score G < hubBound (Fintype.card V) := by
  let n : ℝ := Fintype.card V
  have hn' : 5 ≤ n := by unfold n; exact_mod_cast hn
  have hk' : (4 : ℝ) ≤ k G := by exact_mod_cast hk
  let m := (n - 1) * (n - 2) / 2
  have hm : 0 < m := by
    have h₁ : 0 < n - 1 := by linarith
    have h₂ : 0 < n - 2 := by linarith
    unfold m
    positivity
  let Q := (n - 2)^2 + 8
  have hq : Q < (n - 1)^2 + 2 := by unfold Q; linarith
  have hs : (∑ v, excess G v ^ 2) ≤ (n - 4)^2 := four_sq_bound G hd he hk
  have hp : 2 * (∑ v, pairs G v) = (∑ v, excess G v ^ 2) + 3 * n - k G :=
    pairs_sum G hd he
  have hw := weight_le G hd he Q (by
    change (∑ v, excess G v ^ 2) + 4 * (n - k G) + 12 ≤ (n - 2)^2 + 8
    linarith)
  have hwedge : (∑ v, pairs G v) ≤ m := by unfold m; linarith
  have hc : 0 ≤ correction G := by
    unfold correction
    positivity
  calc
    score G ≤ raw G := sub_le_self _ hc
    _ ≤ (∑ v, pairs G v) * Real.sqrt Q := raw_upper G _ hw
    _ ≤ m * Real.sqrt Q := mul_le_mul_of_nonneg_right hwedge (Real.sqrt_nonneg _)
    _ < m * Real.sqrt ((n - 1)^2 + 2) :=
      mul_lt_mul_of_pos_left (Real.sqrt_lt_sqrt (by unfold Q; positivity) hq) hm

theorem three_upper (hc : G.Connected) (hd : ∀ v, 1 ≤ G.degree v)
    (he : G.edgeFinset.card = Fintype.card V) (hn : 5 ≤ Fintype.card V)
    (hk : k G = 3) (hu : ∀ v, G.degree v ≠ Fintype.card V - 1) :
    score G < hubBound (Fintype.card V) := by
  obtain ⟨a, b, c, ht⟩ : ∃ a b c, Tri G a b c := by
    by_contra! h
    have h₄ : 4 ≤ k G := four_nonleaves G hc he h
    omega
  let n : ℝ := Fintype.card V
  have hn' : 5 ≤ n := by unfold n; exact_mod_cast hn
  let m := (n - 1) * (n - 2) / 2
  let s := (n - 1)^2 + 2
  have hm : 1 < m := by unfold m; nlinarith
  have hs : 2 * (m - 1) < s := by unfold m s; linarith
  have hk' : (k G : ℝ) = 3 := by exact_mod_cast hk
  have hsq : (∑ v, excess G v ^ 2) ≤ (n - 4)^2 + 1 := three_sq_bound G hd he hn hk hu
  have hp : 2 * (∑ v, pairs G v) = (∑ v, excess G v ^ 2) + 3 * n - k G :=
    pairs_sum G hd he
  have hw := weight_le G hd he (s + 4) (by
    change (∑ v, excess G v ^ 2) + 4 * (n - k G) + 12 ≤ (n - 1)^2 + 2 + 4
    linarith)
  have hwedge : (∑ v, pairs G v) - 2 ≤ m - 1 := by unfold m; linarith
  rw [score_of_tri G hc he ht]
  calc
    raw G - 2 * wt G a b c ≤ ((∑ v, pairs G v) - 2) * Real.sqrt (s + 4) :=
      tri_upper G ht _ hw
    _ ≤ (m - 1) * Real.sqrt (s + 4) :=
      mul_le_mul_of_nonneg_right hwedge (Real.sqrt_nonneg _)
    _ < m * Real.sqrt s := compare_triangle m s hm hs

end Hub

variable {V : Type} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Every unicyclic graph with no universal vertex is below the hub bound. -/
theorem nonhub_upper (hc : G.Connected) (he : G.edgeFinset.card = Fintype.card V)
    (hn : 5 ≤ Fintype.card V) (hu : ∀ v, G.degree v ≠ Fintype.card V - 1) :
    score G < hubBound (Fintype.card V) := by
  have hd := dpos G hc (by omega)
  have hk : 3 ≤ Hub.k G := three_nonleaves G hc he
  rcases hk.eq_or_lt with h | h
  · exact Hub.three_upper G hc hd he hn h.symm hu
  · exact Hub.four_upper G hd he hn h

/-- Pairs of neighbours of a universal vertex already give the hub bound.
    The triangle correction can be charged to the other two vertices. -/
theorem hub_lower (hc : G.Connected) (he : G.edgeFinset.card = Fintype.card V)
    (hn : 5 ≤ Fintype.card V) {v : V} (hv : G.degree v = Fintype.card V - 1) :
    hubBound (Fintype.card V) ≤ score G := by
  have hd (x : V) : (1 : ℝ) ≤ G.degree x := by exact_mod_cast dpos G hc (by omega) x
  have hv' : (G.degree v : ℝ) = (Fintype.card V : ℝ) - 1 := by
    rw [hv, Nat.cast_sub (by omega), Nat.cast_one]
  have hw (x y : V) :
      Real.sqrt (((Fintype.card V : ℝ) - 1)^2 + 2) ≤ wt G v x y := by
    apply Real.sqrt_le_sqrt
    rw [hv']
    nlinarith [hd x, hd y]
  have hp : Hub.pairs G v = ((Fintype.card V : ℝ) - 1) * (Fintype.card V - 2) / 2 := by
    unfold Hub.pairs
    rw [hv']
    ring
  unfold hubBound
  rw [← hp]
  apply le_trans (Hub.center_ge G v _ hw)
  by_cases ht : ∃ a b c, Tri G a b c
  · obtain ⟨a, b, c, ht⟩ := ht
    rw [score_of_tri G hc he ht]
    exact Hub.tri_lower G ht v
  · push Not at ht
    rw [score_of_noTri G ht]
    exact single_le_sum (f := center G) (fun x _ => Hub.center_nonneg G x) (mem_univ v)

/-- A graph with a hub strictly outscores any graph of the same order
    without one, within the connected unicyclic class. -/
theorem hub_gt {W : Type} [Fintype W] [DecidableEq W] (H : SimpleGraph W)
    [DecidableRel H.Adj] (hc : G.Connected) (he : G.edgeFinset.card = Fintype.card V)
    (hc' : H.Connected) (he' : H.edgeFinset.card = Fintype.card W)
    (hn : 5 ≤ Fintype.card V) (hs : Fintype.card V = Fintype.card W)
    {v : V} (hv : G.degree v = Fintype.card V - 1)
    (hu : ∀ w, H.degree w ≠ Fintype.card W - 1) : score H < score G := by
  have h := hub_lower G hc he hn hv
  rw [hs] at h hn
  exact (nonhub_upper H hc' he' hn hu).trans_le h

end TSO
