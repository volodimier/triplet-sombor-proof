module

public import Triplet.Imports

@[expose] public section

/-!
# Maximizing the two-degree bound

The comparison uses only algebra. At fixed sum, we compare the scores by comparing
the products of the two degrees. This avoids differentiation and treats odd and
even numbers of vertices together.
-/

namespace TSO

noncomputable section

def f (n x : ℝ) : ℝ := (x - 1) * Real.sqrt (x ^ 2 + 2 * (n - x) ^ 2)

def H (n x y : ℝ) : ℝ := x * y / (x + y) * (f n x + f n y)

theorem f_nonneg {n x : ℝ} (hx : 1 ≤ x) : 0 ≤ f n x :=
  mul_nonneg (sub_nonneg.mpr hx) (Real.sqrt_nonneg _)

/-- The difference of the squared values is a positive increment times
a sum of nonnegative terms with a positive constant term. -/
private theorem f_lt {n x a : ℝ} (hx : 1 ≤ x) (h : x < a) (ha : a ≤ n) :
    f n x < f n a := by
  apply (sq_lt_sq₀ (f_nonneg hx) (f_nonneg (hx.trans h.le))).mp
  unfold f
  rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
  let u := x - 1
  let d := a - x
  let z := n - a
  have hu : 0 ≤ u := sub_nonneg.mpr hx
  have hd : 0 < d := sub_pos.mpr h
  have hz : 0 ≤ z := sub_nonneg.mpr ha
  apply sub_pos.mp
  rw [show (a - 1) ^ 2 * (a ^ 2 + 2 * (n - a) ^ 2) -
           (x - 1) ^ 2 * (x ^ 2 + 2 * (n - x) ^ 2) =
      d * (2 * u * ((u - z) ^ 2 + u ^ 2 + z ^ 2) + 4 * u ^ 2 * d +
        6 * u ^ 2 + 4 * u * d ^ 2 + 6 * u * d + 2 * u +
        d ^ 3 + 2 * d ^ 2 + 2 * d * z ^ 2 + d) by
    dsimp [u, d, z]
    ring]
  positivity

private theorem H_lt_left {n x y a : ℝ} (hx : 1 ≤ x) (hy : 1 ≤ y)
    (h : x < a) (ha : a ≤ n) : H n x y < H n a y := by
  have hx0 : 0 < x := by linarith
  have hy0 : 0 < y := by linarith
  have ha0 := hx0.trans h
  have hdiv : x * y / (x + y) ≤ a * y / (a + y) := by
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    linarith only [mul_nonneg (sub_nonneg.mpr h.le) (sq_nonneg y)]
  exact (mul_le_mul_of_nonneg_right hdiv
    (add_nonneg (f_nonneg (n := n) hx) (f_nonneg hy))).trans_lt
    (mul_lt_mul_of_pos_left (add_lt_add_left (f_lt hx h ha) _) (by positivity))

/-! ## Fixed sum -/

/-- The sum of the two radicals when the degrees add up to the order. -/
private def radicalSum (x y : ℝ) : ℝ :=
  Real.sqrt (x ^ 2 + 2 * y ^ 2) + Real.sqrt (y ^ 2 + 2 * x ^ 2)

private theorem radicalSum_pos {x y : ℝ} (hx : 0 < x) : 0 < radicalSum x y := by
  unfold radicalSum
  positivity

/-- Write a multiple of the squared radical sum in terms of just two
quantities, the scaled sum of squares and the scaled product. -/
private theorem scaled_sq (x y c : ℝ) (hc : 0 ≤ c) :
    c * radicalSum x y ^ 2 =
    3 * (c * (x ^ 2 + y ^ 2)) +
      2 * Real.sqrt (2 * (c * (x ^ 2 + y ^ 2)) ^ 2 + (c * (x * y)) ^ 2) := by
  have hr : 2 * (c * (x ^ 2 + y ^ 2)) ^ 2 + (c * (x * y)) ^ 2 =
      (c * (Real.sqrt (x ^ 2 + 2 * y ^ 2) * Real.sqrt (y ^ 2 + 2 * x ^ 2))) ^ 2 := by
    conv_rhs => rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    ring
  unfold radicalSum
  rw [hr, Real.sqrt_sq (by positivity), add_sq,
    Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
  ring

private theorem scaled_lt {x y a b c e : ℝ} (hc : 0 ≤ c) (he : 0 ≤ e)
    (hxy : 0 ≤ x * y)
    (hm : c * (x ^ 2 + y ^ 2) < e * (a ^ 2 + b ^ 2))
    (hk : c * (x * y) ≤ e * (a * b)) :
    c * radicalSum x y ^ 2 < e * radicalSum a b ^ 2 := by
  rw [scaled_sq x y c hc, scaled_sq a b e he]
  have hk₀ := mul_nonneg hc hxy
  have hr : 2 * (c * (x ^ 2 + y ^ 2)) ^ 2 + (c * (x * y)) ^ 2 ≤
            2 * (e * (a ^ 2 + b ^ 2)) ^ 2 + (e * (a * b)) ^ 2 := by
    gcongr
  linarith only [hm, Real.sqrt_le_sqrt hr]

/-- The factor containing the product and the radical sum increases as
the product increases. -/
private theorem product_R_lt {x y a b : ℝ} (hx : 0 < x) (hy : 0 < y)
    (ha : 0 < a) (hb : 0 < b) (hs : x + y = a + b) (hk : x * y < a * b) :
    x * y * radicalSum x y < a * b * radicalSum a b := by
  have hp := mul_pos hx hy
  have hq := mul_pos ha hb
  have hm : x * y * (x ^ 2 + y ^ 2) ≤ a * b * (a ^ 2 + b ^ 2) := by
    have hc : 0 ≤ (x + y) ^ 2 - 2 * (x * y + a * b) := by
      linarith only [sq_nonneg (x - y), sq_nonneg (a - b), congrArg (· ^ 2) hs]
    rw [show x ^ 2 + y ^ 2 = (x + y) ^ 2 - 2 * (x * y) by ring,
        show a ^ 2 + b ^ 2 = (x + y) ^ 2 - 2 * (a * b) by rw [hs]; ring]
    linarith only [mul_nonneg (sub_nonneg.mpr hk.le) hc]
  apply (sq_lt_sq₀ (mul_nonneg hp.le (radicalSum_pos hx).le) (mul_nonneg hq.le (radicalSum_pos ha).le)).mp
  rw [mul_pow, mul_pow (a * b)]
  apply scaled_lt (sq_nonneg _) (sq_nonneg _) hp.le
  · rw [sq (x * y), sq (a * b), mul_assoc, mul_assoc (a * b)]
    exact (mul_lt_mul_of_pos_right hk (by positivity)).trans_le
      (mul_le_mul_of_nonneg_left hm hq.le)
  · gcongr

/-- After dividing by the radical sum, the squared degree difference
decreases as the product increases. -/
private theorem ratio_lt {x y a b : ℝ} (hx : 0 < x) (hy : 0 < y)
    (ha : 0 < a) (hs : x + y = a + b) (hk : x * y < a * b) :
    (a - b) ^ 2 / radicalSum a b ^ 2 < (x - y) ^ 2 / radicalSum x y ^ 2 := by
  apply (div_lt_div_iff₀ (pow_pos (radicalSum_pos ha) 2) (pow_pos (radicalSum_pos hx) 2)).mpr
  apply scaled_lt (sq_nonneg _) (sq_nonneg _) (mul_pos hx hy).le
  · rw [show (a - b) ^ 2 = (x + y) ^ 2 - 4 * (a * b) by rw [hs]; ring,
        show a ^ 2 + b ^ 2 = (x + y) ^ 2 - 2 * (a * b) by rw [hs]; ring]
    linarith only [mul_pos (sub_pos.mpr hk) (pow_pos (add_pos hx hy) 2)]
  · have hd : (a - b) ^ 2 ≤ (x - y) ^ 2 := by
      linarith only [hk, congrArg (· ^ 2) hs]
    exact mul_le_mul hd hk.le (mul_pos hx hy).le (sq_nonneg _)

private theorem quotient_eq {n x y : ℝ} (hx : 0 < x) (hs : x + y = n) :
    (f n x + f n y) / radicalSum x y =
      (n - 2 - n * ((x - y) ^ 2 / radicalSum x y ^ 2)) / 2 := by
  have hr : 0 < radicalSum x y := radicalSum_pos hx
  rw [← hs]
  field_simp
  unfold f radicalSum
  rw [add_sub_cancel_left, add_sub_cancel_right]
  have hd : Real.sqrt (x ^ 2 + 2 * y ^ 2) ^ 2 -
      Real.sqrt (y ^ 2 + 2 * x ^ 2) ^ 2 = -(x + y) * (x - y) := by
    rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    ring
  linear_combination (x - y) * hd

private theorem H_fact {n x y : ℝ} (hx : 0 < x) (hy : 0 < y) (hs : x + y = n) :
    H n x y = x * y * radicalSum x y / n * ((f n x + f n y) / radicalSum x y) := by
  have hr : 0 < radicalSum x y := radicalSum_pos hx
  unfold H
  rw [← hs]
  field_simp

/-- Among pairs of the same sum, a larger product gives a strictly larger score. -/
private theorem H_lt_product {n x y a b : ℝ} (hx : 1 ≤ x) (hy : 1 ≤ y)
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hs : x + y = n) (ht : a + b = n)
    (hk : x * y < a * b) : H n x y < H n a b := by
  have hx0 : 0 < x := by linarith
  have hy0 : 0 < y := by linarith
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := by linarith
  have hn : 0 < n := by linarith
  have hs' := hs.trans ht.symm
  have hp := product_R_lt hx0 hy0 ha0 hb0 hs' hk
  have hq : (f n x + f n y) / radicalSum x y < (f n a + f n b) / radicalSum a b := by
    rw [quotient_eq hx0 hs, quotient_eq ha0 ht]
    linarith only [mul_lt_mul_of_pos_left (ratio_lt hx0 hy0 ha0 hs' hk) hn]
  rw [H_fact hx0 hy0 hs, H_fact ha0 hb0 ht]
  have h₀ : 0 ≤ (f n x + f n y) / radicalSum x y :=
    div_nonneg (add_nonneg (f_nonneg hx) (f_nonneg hy)) (radicalSum_pos hx0).le
  exact (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hp.le hn.le) h₀).trans_lt
    (mul_lt_mul_of_pos_left hq (div_pos (mul_pos (mul_pos ha0 hb0) (radicalSum_pos ha0)) hn))

/-! ## The integer optimization -/

private theorem product_lt {x y a b : ℕ} (hs : x + y = a + b) (hx : x < a) (hab : a ≤ b) :
    (x : ℝ) * y < (a : ℝ) * b := by
  have h : (x : ℝ) + y = (a : ℝ) + b := by exact_mod_cast hs
  have hx' : (x : ℝ) < a := by exact_mod_cast hx
  have hb' : (x : ℝ) < b := by exact_mod_cast hx.trans_le hab
  linarith only [mul_pos (sub_pos.mpr hx') (sub_pos.mpr hb'), congrArg ((x : ℝ) * ·) h]

private theorem balance_line (n x y : ℕ) (hn : 4 ≤ n) (hx : 1 ≤ x) (hy : 1 ≤ y)
    (hs : x + y = n) :
    (H n x y = H n (↑(n / 2 : ℕ)) (↑(n - n / 2 : ℕ)) ∧ (x = n / 2 ∨ y = n / 2)) ∨
      H n x y < H n (↑(n / 2 : ℕ)) (↑(n - n / 2 : ℕ)) := by
  by_cases h : x = n / 2 ∨ y = n / 2
  · left
    refine ⟨?_, h⟩
    rcases h with hx' | hy'
    · rw [hx', show y = n - n / 2 by omega]
    · rw [hy', show x = n - n / 2 by omega]
      unfold H
      rw [mul_comm (↑(n - n / 2 : ℕ) : ℝ), add_comm (↑(n - n / 2 : ℕ) : ℝ),
        add_comm (f n (↑(n - n / 2 : ℕ)))]
  right
  have ht : n / 2 + (n - n / 2) = n := by omega
  have ha : 1 ≤ n / 2 := by omega
  have hb : 1 ≤ n - n / 2 := by omega
  apply H_lt_product (by exact_mod_cast hx) (by exact_mod_cast hy)
    (by exact_mod_cast ha) (by exact_mod_cast hb) (by exact_mod_cast hs) (by exact_mod_cast ht)
  rcases (show x < n / 2 ∨ y < n / 2 by omega) with hxl | hyl
  · exact product_lt (hs.trans ht.symm) hxl (by omega)
  · rw [mul_comm (x : ℝ)]
    exact product_lt (by omega) hyl (by omega)

private theorem balance_cases (n x y : ℕ) (hn : 4 ≤ n) (hx : 1 ≤ x) (hy : 1 ≤ y)
    (hs : x + y ≤ n) :
    (H n x y = H n (↑(n / 2 : ℕ)) (↑(n - n / 2 : ℕ)) ∧
      x + y = n ∧ (x = n / 2 ∨ y = n / 2)) ∨
      H n x y < H n (↑(n / 2 : ℕ)) (↑(n - n / 2 : ℕ)) := by
  rcases hs.eq_or_lt with he | hl
  · rcases balance_line n x y hn hx hy he with ⟨h, hd⟩ | h
    · exact .inl ⟨h, he, hd⟩
    · exact .inr h
  right
  have hxa : x < n - y := by omega
  have han : n - y ≤ n := Nat.sub_le _ _
  have hstep : H n x y < H n (↑(n - y : ℕ)) y :=
    H_lt_left (by exact_mod_cast hx) (by exact_mod_cast hy)
      (by exact_mod_cast hxa) (by exact_mod_cast han)
  rcases balance_line n (n - y) y hn (by omega) hy (by omega) with ⟨h, _⟩ | h
  · exact hstep.trans_eq h
  · exact hstep.trans h

/-- The maximum is attained by the two closest integers adding to `n`. -/
theorem balance (n x y : ℕ) (hn : 4 ≤ n) (hx : 1 ≤ x) (hy : 1 ≤ y)
    (hs : x + y ≤ n) :
    H n x y ≤ H n (↑(n / 2 : ℕ)) (↑(n - n / 2 : ℕ)) := by
  rcases balance_cases n x y hn hx hy hs with ⟨h, _⟩ | h
  · exact h.le
  · exact h.le

/-- Only the two balanced orderings can attain the maximum. -/
theorem balance_eq (n x y : ℕ) (hn : 4 ≤ n) (hx : 1 ≤ x) (hy : 1 ≤ y)
    (hs : x + y ≤ n) (h : H n x y = H n (↑(n / 2 : ℕ)) (↑(n - n / 2 : ℕ))) :
    x + y = n ∧ (x = n / 2 ∨ y = n / 2) := by
  rcases balance_cases n x y hn hx hy hs with ⟨_, he⟩ | hl
  · exact he
  · exact (hl.ne h).elim

end

end TSO
