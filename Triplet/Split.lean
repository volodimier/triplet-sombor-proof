module

public import Triplet.Defs

@[expose] public section

/-!
# Centred triples and a distinguished neighbour

Separate the pairs meeting a chosen neighbour from all pairs avoiding it.
The two groups admit sharp lower bounds of different sizes.
-/

noncomputable section
namespace TSO
open Finset SimpleGraph
variable {V : Type} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

def centerS (v : V) (S : Finset V) : ℝ :=
  (∑ y ∈ S, ∑ z ∈ S.erase y, wt G v y z) / 2

theorem centerS_insert {v a : V} {S : Finset V} (ha : a ∉ S) :
    centerS G v (insert a S) = centerS G v S + ∑ b ∈ S, wt G v a b := by
  have hh : ∀ b ∈ S, (∑ z ∈ (insert a S).erase b, wt G v b z) =
      wt G v a b + ∑ z ∈ S.erase b, wt G v b z := by
    intro b hb
    have hab : a ≠ b := by rintro rfl; contradiction
    rw [← add_sum_erase _ _ (mem_erase.mpr ⟨hab, mem_insert_self _ _⟩),
        erase_right_comm, erase_insert ha]
    congr 1
    unfold wt
    rw [add_right_comm]
  unfold centerS
  rw [sum_insert ha, erase_insert ha, sum_congr rfl hh, sum_add_distrib]
  ring

theorem center_split {v x : V} (hx : G.Adj v x) :
    center G v = (∑ y ∈ (G.neighborFinset v).erase x, wt G v x y) +
      (∑ y ∈ (G.neighborFinset v).erase x,
       ∑ z ∈ ((G.neighborFinset v).erase x).erase y, wt G v y z) / 2 := by
  have e := centerS_insert G (v := v) (notMem_erase x (G.neighborFinset v))
  rw [insert_erase ((G.mem_neighborFinset v x).mpr hx), add_comm] at e
  exact e

private theorem R_expand {v x : V} (hx : x ∈ G.neighborFinset v) :
    R (G.degree v) =
      (∑ _y ∈ (G.neighborFinset v).erase x, Real.sqrt ((G.degree v : ℝ)^2 + 5)) +
      (∑ y ∈ (G.neighborFinset v).erase x,
       ∑ _z ∈ ((G.neighborFinset v).erase x).erase y, Real.sqrt ((G.degree v : ℝ)^2 + 2)) / 2 := by
  let S := (G.neighborFinset v).erase x
  have hd : 1 ≤ G.degree v := card_pos.mpr ⟨x, hx⟩
  have hs : (#S : ℝ) = (G.degree v : ℝ) - 1 := by
    simp [S, card_erase_of_mem hx, Nat.cast_sub hd]
  have hh : ∀ y ∈ S, (∑ _z ∈ S.erase y, Real.sqrt ((G.degree v : ℝ)^2 + 2)) =
      ((G.degree v : ℝ) - 2) * Real.sqrt ((G.degree v : ℝ)^2 + 2) := by
    intro y hy
    have hc : 1 ≤ #S := card_pos.mpr ⟨y, hy⟩
    rw [sum_const, nsmul_eq_mul, card_erase_of_mem hy, Nat.cast_sub hc, hs, Nat.cast_one]
    ring
  rw [sum_congr rfl hh, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul, hs]
  unfold R
  ring

theorem center_R {v : V} (h : (innerN G v).Nonempty) : R (G.degree v) ≤ center G v := by
  obtain ⟨x, hx⟩ := h
  obtain ⟨hxm, hxd⟩ := mem_filter.mp hx
  have hp : ∀ a ∈ (G.neighborFinset v).erase x, (1 : ℝ) ≤ G.degree a := by
    intro a ha
    have hn : 1 ≤ G.degree a := (G.degree_pos_iff_exists_adj a).mpr
      ⟨v, ((G.mem_neighborFinset _ _).mp (mem_erase.mp ha).2).symm⟩
    exact_mod_cast hn
  have hxd' : (2 : ℝ) ≤ G.degree x := by exact_mod_cast hxd
  rw [R_expand G hxm, center_split G ((G.mem_neighborFinset _ _).mp hxm)]
  refine add_le_add (sum_le_sum ?_) (div_le_div_of_nonneg_right (sum_le_sum ?_) (by norm_num))
  · intro y hy
    apply Real.sqrt_le_sqrt
    nlinarith only [hp y hy, hxd']
  · intro y hy
    apply sum_le_sum
    intro z hz
    apply Real.sqrt_le_sqrt
    nlinarith only [hp y hy, hp z (mem_erase.mp hz).2]

theorem center_R_eq {v x : V} (h : innerN G v = {x}) (hx : G.degree x = 2) :
    center G v = R (G.degree v) := by
  have hxm : x ∈ G.neighborFinset v := (mem_filter.mp
    (show x ∈ innerN G v by simp [h])).1
  have hp : ∀ a ∈ (G.neighborFinset v).erase x, G.degree a = 1 := by
    intro a ha
    obtain ⟨hne, ha⟩ := mem_erase.mp ha
    have hpos : 1 ≤ G.degree a := (G.degree_pos_iff_exists_adj a).mpr
      ⟨v, ((G.mem_neighborFinset _ _).mp ha).symm⟩
    have hlt : ¬2 ≤ G.degree a := by
      intro hd
      have hm : a ∈ innerN G v := mem_filter.mpr ⟨ha, hd⟩
      rw [h] at hm
      exact hne (mem_singleton.mp hm)
    omega
  rw [R_expand G hxm, center_split G ((G.mem_neighborFinset _ _).mp hxm)]
  refine congrArg₂ (· + ·) (sum_congr rfl ?_) (congrArg (· / 2) (sum_congr rfl ?_))
  · intro y hy
    unfold wt
    rw [hx, hp y hy]
    congr 1
    push_cast
    ring
  · intro y hy
    apply sum_congr rfl
    intro z hz
    unfold wt
    rw [hp y hy, hp z (mem_erase.mp hz).2]
    congr 1
    push_cast
    ring

/-- A root with all but one arm of length one and no further branching. -/
def BroomAt (r : V) : Prop :=
  (innerN G r).card = 1 ∧ ∀ v, v ≠ r → G.degree v ≤ 2

end TSO
