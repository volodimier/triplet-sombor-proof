module

public import Triplet.Structure
public import Triplet.Split

@[expose] public section

/-!
# Local estimates after transferring a constant from each leaf

A leaf gives its unique neighbour a credit of epsilon. The total is
unchanged and the new local surplus is zero at leaves and non-branching
vertices away from a branch.
-/

noncomputable section
namespace TSO
open Finset SimpleGraph
variable {V : Type} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

theorem surplus_sum : ∑ v, surplus G v = raw G - (Fintype.card V : ℝ)*B -
    (B+eps)*((↑(∑ v, G.degree v) : ℝ) - 2*(Fintype.card V : ℝ)) := by
  have hleaf : ∑ v, eps*(leafN G v :ℝ) = ∑ v, if G.degree v=1 then eps else 0 := by
    calc
      _ = ∑ v, ∑ x ∈ G.neighborFinset v, if G.degree x=1 then eps else (0:ℝ) := by
        apply sum_congr rfl
        intro v _
        rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
        rfl
      _ = _ := by
        simp_rw [neighborFinset_eq_filter, sum_filter]
        rw [sum_comm]
        apply sum_congr rfl
        intro x _
        by_cases hx : G.degree x = 1
        · simp only [hx, ite_true]
          have he : univ.filter (fun v => G.Adj v x) = G.neighborFinset x := by
            ext v
            simp [adj_comm]
          rw [← sum_filter, he, sum_const, card_neighborFinset_eq_degree, hx, one_smul]
        · simp [hx]
  simp only [surplus,base,sum_sub_distrib,sum_add_distrib,hleaf, ← mul_sum,sum_const,
    card_univ,nsmul_eq_mul,Nat.cast_sum,raw]
  ring

omit [DecidableEq V] in
theorem leaf_inner (v : V) : leafN G v + (innerN G v).card = G.degree v := by
  unfold leafN innerN
  have hb (p : V → Prop) [DecidablePred p] : ((G.neighborFinset v).filter p).card =
      ∑ x ∈ G.neighborFinset v, (if p x then 1 else 0 : ℕ) := (sum_boole p _).symm
  rw [hb, hb, ← sum_add_distrib]
  calc
    _ = ∑ _x ∈ G.neighborFinset v, (1 : ℕ) := by
      apply sum_congr rfl
      intro x hx
      have hp := (G.degree_pos_iff_exists_adj x).mpr ⟨v, ((G.mem_neighborFinset v x).mp hx).symm⟩
      split_ifs <;> omega
    _ = _ := by simp

private theorem pair_nb {v x y : V} (hd : G.degree v = 2) (hx : G.Adj v x)
    (hy : G.Adj v y) (hne : x ≠ y) : G.neighborFinset v = {x,y} := by
  symm
  apply eq_of_subset_of_card_le
  · simp [insert_subset_iff, hx, hy]
  · simp [hd, hne]

theorem center_two {v x y : V} (hd : G.degree v = 2) (hx : G.Adj v x)
    (hy : G.Adj v y) (hne : x ≠ y) : center G v = wt G v x y := by
  change centerS G v (G.neighborFinset v) = _
  rw [pair_nb G hd hx hy hne, centerS_insert G (by simp [hne])]
  simp [centerS]

theorem center_three {v x y z : V} (hd : G.degree v = 3) (hx : G.Adj v x)
    (hy : G.Adj v y) (hz : G.Adj v z) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    center G v = wt G v x y + wt G v x z + wt G v y z := by
  have he : ({x,y,z} : Finset V) = G.neighborFinset v := by
    apply eq_of_subset_of_card_le
    · simp [insert_subset_iff, hx, hy, hz]
    · simp [hd,hxy,hxz,hyz]
  change centerS G v (G.neighborFinset v) = _
  rw [← he, centerS_insert G (by simp [hxy,hxz]), centerS_insert G (by simp [hyz])]
  simp [centerS,hyz]
  ring

theorem center_lo (v : V) :
    (G.degree v : ℝ)*((G.degree v : ℝ)-1)/2 * Real.sqrt ((G.degree v : ℝ)^2 + 2) ≤ center G v := by
  let c := Real.sqrt ((G.degree v : ℝ)^2 + 2)
  have he : ∀ x ∈ G.neighborFinset v, (∑ _y ∈ (G.neighborFinset v).erase x, c) =
      ((G.degree v : ℝ)-1)*c := by
    intro x hx
    have hd : 1 ≤ G.degree v := card_pos.mpr ⟨x, hx⟩
    simp [card_erase_of_mem hx, Nat.cast_sub hd]
  have hp : ∀ x ∈ G.neighborFinset v, (1:ℝ) ≤ G.degree x := by
    intro x hx
    have hn : 1 ≤ G.degree x := (G.degree_pos_iff_exists_adj x).mpr
      ⟨v, ((G.mem_neighborFinset v x).mp hx).symm⟩
    exact_mod_cast hn
  calc
    _ = (∑ x ∈ G.neighborFinset v, ∑ _y ∈ (G.neighborFinset v).erase x, c)/2 := by
      rw [sum_congr rfl he, sum_const, nsmul_eq_mul, card_neighborFinset_eq_degree]
      unfold c
      ring
    _ ≤ _ := by
      apply div_le_div_of_nonneg_right _ (by norm_num)
      refine sum_le_sum fun x hx => sum_le_sum fun y hy => ?_
      apply Real.sqrt_le_sqrt
      nlinarith [hp x hx, hp y (mem_of_mem_erase hy)]

theorem surplus_leaf {v : V} (hc : G.Connected) (hn : 4 ≤ Fintype.card V)
    (hd : G.degree v = 1) : surplus G v = 0 := by
  obtain ⟨x,hx,h2⟩ := inner_nb G hc v (by omega)
  have he : ({x} : Finset V) = G.neighborFinset v :=
    eq_of_subset_of_card_le (singleton_subset_iff.mpr hx) (by simp [hd])
  simp [surplus, center, leafN, filter_singleton, ← he, show G.degree x ≠ 1 by omega, hd, base]
  ring

private theorem two_other {v x : V} (hd : G.degree v = 2) (hx : G.Adj v x) :
    ∃ y, G.Adj v y ∧ x ≠ y := by
  have hc : ((G.neighborFinset v).erase x).card = 1 := by
    rw [card_erase_of_mem ((mem_neighborFinset G v x).mpr hx),card_neighborFinset_eq_degree,hd]
  obtain ⟨y,hy⟩ := card_pos.mp (by omega : 0 < ((G.neighborFinset v).erase x).card)
  exact ⟨y, (mem_neighborFinset G v y).mp (mem_of_mem_erase hy), (mem_erase.mp hy).1.symm⟩

private theorem two_surplus {v x y : V} (hd : G.degree v = 2) (hx : G.Adj v x)
    (hy : G.Adj v y) (hne : x ≠ y) (hx2 : 2 ≤ G.degree x) :
    surplus G v = Real.sqrt (4+(G.degree x:ℝ)^2+(G.degree y:ℝ)^2) +
      (if G.degree y=1 then eps else 0) - B := by
  unfold surplus
  rw [center_two G hd hx hy hne]
  by_cases h : G.degree y = 1 <;>
    norm_num [leafN, pair_nb G hd hx hy hne, filter_insert, filter_singleton,
      show G.degree x ≠ 1 by omega, h, wt, hd, base]

private theorem eps_pos : 0 < eps := by
  have h : (34:ℝ)/10 ≤ B := Real.le_sqrt_of_sq_le (by norm_num)
  unfold eps
  linarith

private theorem B_ub : B < 347/100 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)

private theorem two_delta {v x : V} (hd : G.degree v = 2) (hx : G.Adj v x)
    (hx2 : 2 ≤ G.degree x) : delta (G.degree x) ≤ surplus G v := by
  obtain ⟨y,hy,hne⟩ := two_other G hd hx
  rw [two_surplus G hd hx hy hne hx2]
  unfold delta
  refine sub_le_sub ?_ le_rfl
  by_cases h : G.degree y = 1
  · rw [ite_eq_left h, h]
    push_cast
    have hx' : (2:ℝ) ≤ G.degree x := by exact_mod_cast hx2
    have hq : (3:ℝ) ≤ Real.sqrt (4+(G.degree x:ℝ)^2+1^2) :=
      Real.le_sqrt_of_sq_le (by nlinarith)
    have hE : eps^2 + 6*eps = 3 := by
      unfold eps B
      nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 12)]
    apply Real.sqrt_le_iff.mpr
    constructor
    · linarith [eps_pos]
    · nlinarith [mul_le_mul_of_nonneg_right hq eps_pos.le,
        Real.sq_sqrt (by positivity : 0 ≤ 4+(G.degree x:ℝ)^2+1^2)]
  · rw [ite_eq_right h, add_zero]
    have hp := (G.degree_pos_iff_exists_adj y).mpr ⟨v,hy.symm⟩
    have hy' : (2:ℝ) ≤ G.degree y := by exact_mod_cast (by omega : 2 ≤ G.degree y)
    apply Real.sqrt_le_sqrt
    nlinarith

theorem surplus_small {v : V} (hc : G.Connected) (hn : 4 ≤ Fintype.card V)
    (hd : G.degree v ≤ 2) (h : ∀ x, G.Adj v x → G.degree x ≤ 2) : surplus G v = 0 := by
  have hp := dpos G hc (by omega) v
  by_cases hv : G.degree v = 1
  · exact surplus_leaf G hc hn hv
  have hd2 : G.degree v = 2 := by omega
  obtain ⟨x,hx,hx2⟩ := inner_nb G hc v (by omega)
  have hxa := (G.mem_neighborFinset v x).mp hx
  obtain ⟨y,hy,hyne⟩ := two_other G hd2 hxa
  rw [two_surplus G hd2 hxa hy hyne hx2, le_antisymm (h x hxa) hx2]
  have hy2 := h y hy
  have hyp := dpos G hc (by omega) y
  rcases (by omega : G.degree y = 1 ∨ G.degree y = 2) with e | e <;>
    norm_num [e, eps, B]

theorem surplus_branch {v : V} (hv : 3 ≤ G.degree v) : (5:ℝ)/2 < surplus G v := by
  have hd : (3:ℝ) ≤ G.degree v := by exact_mod_cast hv
  have hs : (331:ℝ)/100 ≤ Real.sqrt ((G.degree v:ℝ)^2 + 2) :=
    Real.le_sqrt_of_sq_le (by nlinarith)
  have hC := (mul_le_mul_of_nonneg_left hs
    (by have : (0:ℝ) ≤ (G.degree v:ℝ)-1 := by linarith
        positivity : 0 ≤ (G.degree v:ℝ)*((G.degree v:ℝ)-1)/2)).trans (center_lo G v)
  have hE := mul_nonneg eps_pos.le (Nat.cast_nonneg (α := ℝ) (leafN G v))
  unfold surplus base
  rw [ite_eq_right (by omega : G.degree v ≠ 1)]
  have he : B+eps ≤ 394/100 := by unfold eps; linarith [B_ub]
  nlinarith only [hE, hC, B_ub, hd, sq_nonneg ((G.degree v:ℝ)-3),
    mul_le_mul_of_nonneg_right he (by linarith : 0 ≤ (G.degree v:ℝ)-2)]

theorem surplus_nonneg (hc : G.Connected) (hn : 4 ≤ Fintype.card V) (v : V) :
    0 ≤ surplus G v := by
  have hp := dpos G hc (by omega) v
  by_cases hv : 3 ≤ G.degree v
  · linarith [surplus_branch G hv]
  by_cases h : G.degree v = 1
  · rw [surplus_leaf G hc hn h]
  obtain ⟨x,hx,h2⟩ := inner_nb G hc v (by omega)
  have hx2 : (2:ℝ) ≤ G.degree x := by exact_mod_cast h2
  apply le_trans _ (two_delta G (by omega : G.degree v = 2) ((G.mem_neighborFinset v x).mp hx) h2)
  exact sub_nonneg.mpr (Real.sqrt_le_sqrt (by nlinarith))

theorem surplus_adj_strict {v r : V} (hv : 3 ≤ G.degree v) (hr : 3 ≤ G.degree r)
    (ha : G.Adj v r) : delta (G.degree r) < surplus G v := by
  let A := Real.sqrt ((G.degree r:ℝ)^2 + 8)
  have hd : (3:ℝ) ≤ G.degree v := by exact_mod_cast hv
  have hr' : (3:ℝ) ≤ G.degree r := by exact_mod_cast hr
  have hA : 4 ≤ A := Real.le_sqrt_of_sq_le (by nlinarith)
  have hC : ((G.degree v:ℝ)-1)*A ≤ center G v := by
    rw [center_split G ha]
    calc
      _ = ∑ _y ∈ (G.neighborFinset v).erase r, A := by
        simp [card_erase_of_mem ((mem_neighborFinset G v r).mpr ha),
          Nat.cast_sub (show 1 ≤ G.degree v by omega)]
      _ ≤ ∑ y ∈ (G.neighborFinset v).erase r, wt G v r y := by
        apply sum_le_sum
        intro y _
        apply Real.sqrt_le_sqrt
        nlinarith [sq_nonneg (G.degree y:ℝ)]
      _ ≤ _ := le_add_of_nonneg_right (div_nonneg
        (sum_nonneg fun _ _ => sum_nonneg fun _ _ => Real.sqrt_nonneg _) (by norm_num))
  have hE := mul_nonneg eps_pos.le (Nat.cast_nonneg (α := ℝ) (leafN G v))
  unfold surplus base
  rw [ite_eq_right (by omega : G.degree v ≠ 1)]
  have he : B+eps < A := by unfold eps; linarith [B_ub]
  change A - B < _
  nlinarith only [hE, hC, mul_lt_mul_of_pos_right he (by linarith : 0 < (G.degree v:ℝ)-2)]

theorem surplus_adj {v r : V} (hv : 2 ≤ G.degree v) (hr : 3 ≤ G.degree r)
    (ha : G.Adj v r) : delta (G.degree r) ≤ surplus G v := by
  by_cases h : G.degree v = 2
  · exact two_delta G h ha (by omega)
  exact (surplus_adj_strict G (by omega) hr ha).le

theorem surplus_adj_eq {v r : V} (hv : G.degree v = 2) (ha : G.Adj v r)
    (hr : 3 ≤ G.degree r) (h : ∃ w, G.Adj v w ∧ r ≠ w ∧ G.degree w = 2) :
    surplus G v = delta (G.degree r) := by
  obtain ⟨w,hw,hne,h2⟩ := h
  rw [two_surplus G hv ha hw hne (by omega),h2]
  norm_num [delta]
  ring_nf

end TSO
