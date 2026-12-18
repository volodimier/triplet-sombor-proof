module

public import Triplet.Basic
public import Triplet.Balance

@[expose] public section

/-!
# Conjecture 2. Maximization on connected triangle-free graphs

Sum over both orientations of each edge. The weight assigned to the end of
an edge at a vertex of degree d is 1/d, so every vertex has total weight one.
Equality forces adjacent neighbourhoods to be complementary.
-/

noncomputable section
namespace TSO
open Finset SimpleGraph

variable {V : Type} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

local notation "orderV" => Fintype.card V

/-- A partition into the two indicated sizes, with every vertex adjacent
exactly to the vertices of the opposite part. -/
def BalancedCompleteBipartite : Prop :=
  ∃ A B : Finset V, Disjoint A B ∧ A ∪ B = univ ∧
    A.card = orderV / 2 ∧ B.card = orderV - orderV / 2 ∧
    (∀ x ∈ A, G.neighborFinset x = B) ∧ (∀ x ∈ B, G.neighborFinset x = A)

private def balancedEnds : Prop :=
  ∀ x y, G.Adj x y →
    G.degree x + G.degree y = orderV ∧ (G.degree x = orderV / 2 ∨ G.degree y = orderV / 2)

omit [DecidableEq V] in
private lemma neigh_disjoint (ht : NoTri G) {u v : V} (h : G.Adj u v) :
    Disjoint (G.neighborFinset u) (G.neighborFinset v) := by
  apply Finset.disjoint_left.mpr
  intro w hu hv
  exact ht u v w ⟨h, (G.mem_neighborFinset v w).mp hv, ((G.mem_neighborFinset u w).mp hu).symm⟩

private lemma degree_add_le (ht : NoTri G) {u v : V} (h : G.Adj u v) :
    G.degree u + G.degree v ≤ orderV := by
  have hc := Finset.card_le_univ (G.neighborFinset u ∪ G.neighborFinset v)
  rwa [Finset.card_union_of_disjoint (neigh_disjoint G ht h),
    G.card_neighborFinset_eq_degree, G.card_neighborFinset_eq_degree] at hc

private lemma partition_of_balancedEnds (ht : NoTri G) (hc : G.Connected)
    (hd : ∀ x, 0 < G.degree x) (hb : balancedEnds G) :
    BalancedCompleteBipartite G := by
  have compl : ∀ u v, G.Adj u v → G.neighborFinset v = (G.neighborFinset u)ᶜ := by
    intro u v huv
    apply Finset.eq_of_subset_of_card_le
    · intro w hw
      exact Finset.mem_compl.mpr (fun hw' =>
        Finset.disjoint_left.mp (neigh_disjoint G ht huv) hw' hw)
    · rw [Finset.card_compl, G.card_neighborFinset_eq_degree, G.card_neighborFinset_eq_degree]
      have := (hb u v huv).1
      omega
  obtain ⟨a⟩ := hc.nonempty
  obtain ⟨b, hab⟩ := (G.degree_pos_iff_exists_adj a).mp (hd a)
  obtain ⟨u, v, huv, hu⟩ : ∃ u v, G.Adj u v ∧ G.degree u = orderV / 2 := by
    rcases (hb a b hab).2 with h | h
    · exact ⟨a, b, hab, h⟩
    · exact ⟨b, a, hab.symm, h⟩
  refine ⟨_, _, neigh_disjoint G ht huv, ?_, hu, ?_, ?_, ?_⟩
  · rw [compl u v huv, Finset.union_compl]
  · rw [compl u v huv, Finset.card_compl, G.card_neighborFinset_eq_degree, hu]
  · intro x hx
    exact (compl u x ((G.mem_neighborFinset u x).mp hx)).trans (compl u v huv).symm
  · intro x hx
    exact (compl v x ((G.mem_neighborFinset v x).mp hx)).trans (compl v u huv.symm).symm

private lemma balancedEnds_of_partition (hp : BalancedCompleteBipartite G) :
    balancedEnds G := by
  obtain ⟨A, B, _, hu, hA, hB, hAB, hBA⟩ := hp
  intro x y hxy
  have hy := (G.mem_neighborFinset x y).mpr hxy
  have hx : x ∈ A ∪ B := hu.symm ▸ Finset.mem_univ x
  rcases Finset.mem_union.mp hx with hx | hx
  · rw [hAB x hx] at hy
    rw [← G.card_neighborFinset_eq_degree x, ← G.card_neighborFinset_eq_degree y,
      hAB x hx, hBA y hy, hA, hB]
    omega
  · rw [hBA x hx] at hy
    rw [← G.card_neighborFinset_eq_degree x, ← G.card_neighborFinset_eq_degree y,
      hBA x hx, hAB y hy, hA, hB]
    omega

/-! ## The bound at one centre -/

private def cap (v : V) : ℝ :=
  Real.sqrt ((G.degree v : ℝ)^2 + 2 * ((orderV : ℝ) - G.degree v)^2)

private lemma cap_sum (v : V) (hd : 0 < G.degree v) :
    (∑ x ∈ G.neighborFinset v, ∑ _y ∈ (G.neighborFinset v).erase x, cap G v) =
      (G.degree v : ℝ) * f orderV (G.degree v) := by
  calc
    _ = ∑ _x ∈ G.neighborFinset v, ((G.degree v : ℝ) - 1) * cap G v := by
      refine Finset.sum_congr rfl fun x hx => ?_
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem hx,
        G.card_neighborFinset_eq_degree, Nat.cast_sub hd, Nat.cast_one]
    _ = _ := by
      rw [Finset.sum_const, nsmul_eq_mul, G.card_neighborFinset_eq_degree]
      rfl

private lemma center_le_cap (ht : NoTri G) (v : V) (hd : 0 < G.degree v) :
    center G v ≤ (G.degree v : ℝ) * f orderV (G.degree v) / 2 := by
  have aux (w : V) (hw : w ∈ G.neighborFinset v) :
      (G.degree w : ℝ) ≤ (orderV : ℝ) - G.degree v := by
    have := degree_add_le G ht ((G.mem_neighborFinset v w).mp hw).symm
    rw [le_sub_iff_add_le]
    exact_mod_cast this
  rw [center, ← cap_sum G v hd]
  refine div_le_div_of_nonneg_right ?_ (by norm_num)
  refine Finset.sum_le_sum fun x hx => Finset.sum_le_sum fun y hy => ?_
  have h₁ := aux x hx
  have h₂ := aux y (Finset.mem_of_mem_erase hy)
  apply Real.sqrt_le_sqrt
  rw [two_mul, ← add_assoc]
  gcongr

private lemma center_eq_cap (hb : balancedEnds G) (v : V) (hd : 0 < G.degree v) :
    center G v = (G.degree v : ℝ) * f orderV (G.degree v) / 2 := by
  have aux (w : V) (hw : w ∈ G.neighborFinset v) :
      (G.degree w : ℝ) = (orderV : ℝ) - G.degree v := by
    have := (hb w v ((G.mem_neighborFinset v w).mp hw).symm).1
    rw [eq_sub_iff_add_eq]
    exact_mod_cast this
  rw [center, ← cap_sum G v hd]
  congr 1
  refine Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun y hy => ?_
  rw [wt, cap, aux x hx, aux y (Finset.mem_of_mem_erase hy), two_mul, add_assoc]

/-! ## Summing the endpoint estimates -/

omit [DecidableEq V] in
private lemma sum_ends (g : V → ℝ) :
    (∑ x, ∑ y ∈ G.neighborFinset x, (g x + g y)) =
      2 * ∑ x, (G.degree x : ℝ) * g x := by
  have hswap : (∑ x, ∑ y ∈ G.neighborFinset x, g y) =
      ∑ x, ∑ _y ∈ G.neighborFinset x, g x := by
    simp_rw [G.neighborFinset_eq_filter, Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    by_cases h : G.Adj x y
    · simp [h, h.symm]
    · simp [h, mt (G.adj_comm y x).mp h]
  simp_rw [Finset.sum_add_distrib]
  rw [hswap, ← two_mul]
  simp_rw [Finset.sum_const, nsmul_eq_mul, G.card_neighborFinset_eq_degree]

omit [DecidableEq V] in
private lemma sum_ends_le_eq (g k : V → ℝ)
    (hle : ∀ x y, G.Adj x y → g x + g y ≤ k x + k y) :
    (∑ x, (G.degree x : ℝ) * g x) ≤ (∑ x, (G.degree x : ℝ) * k x) ∧
    ((∑ x, (G.degree x : ℝ) * g x) = (∑ x, (G.degree x : ℝ) * k x) ↔
      ∀ x y, G.Adj x y → g x + g y = k x + k y) := by
  have hxy (x : V) : ∀ y ∈ G.neighborFinset x, g x + g y ≤ k x + k y :=
    fun y hy => hle x y ((G.mem_neighborFinset x y).mp hy)
  have hx : ∀ x ∈ (univ : Finset V), (∑ y ∈ G.neighborFinset x, (g x + g y)) ≤
      ∑ y ∈ G.neighborFinset x, (k x + k y) := fun x _ => Finset.sum_le_sum (hxy x)
  rw [← mul_le_mul_iff_right₀ (show (0 : ℝ) < 2 by norm_num),
    ← mul_right_inj' (show (2 : ℝ) ≠ 0 by norm_num), ← sum_ends, ← sum_ends]
  refine ⟨Finset.sum_le_sum hx, ?_⟩
  rw [Finset.sum_eq_sum_iff_of_le hx]
  simp only [Finset.mem_univ, forall_true_left]
  exact forall_congr' fun x =>
    (Finset.sum_eq_sum_iff_of_le (hxy x)).trans (by simp only [G.mem_neighborFinset])

private def maxPair (n : ℕ) : ℝ := H n (↑(n / 2 : ℕ)) (↑(n - n / 2 : ℕ))

private lemma edge_balance (n x y : ℕ) (hn : 4 ≤ n) (hx : 0 < x)
    (hy : 0 < y) (hs : x + y ≤ n) :
    f n x + f n y ≤ maxPair n / x + maxPair n / y ∧
    (f n x + f n y = maxPair n / x + maxPair n / y ↔
      x + y = n ∧ (x = n / 2 ∨ y = n / 2)) := by
  let c : ℝ := (x : ℝ) * y / (x + (y : ℝ))
  have hc : 0 < c := by unfold c; positivity
  have he : c * (maxPair n / x + maxPair n / y) = maxPair n := by
    unfold c
    field_simp
    ring
  rw [← mul_le_mul_iff_right₀ hc, ← mul_right_inj' hc.ne', he]
  refine ⟨balance n x y hn hx hy hs, balance_eq n x y hn hx hy hs, ?_⟩
  change _ → H n x y = maxPair n
  rintro ⟨hsum, hhalf | hhalf⟩
  · have hy' : y = n - n / 2 := by omega
    rw [hhalf, hy']
    rfl
  · have hx' : x = n - n / 2 := by omega
    rw [hhalf, hx', maxPair, H, H]
    ring

private lemma total_estimate (ht : NoTri G) (hn : 4 ≤ orderV) (hd : ∀ x, 0 < G.degree x) :
    (∑ x, (G.degree x : ℝ) * f orderV (G.degree x)) ≤ (orderV : ℝ) * maxPair orderV ∧
    ((∑ x, (G.degree x : ℝ) * f orderV (G.degree x)) = (orderV : ℝ) * maxPair orderV ↔
      balancedEnds G) := by
  have he := fun x y (h : G.Adj x y) =>
    edge_balance orderV (G.degree x) (G.degree y) hn (hd x) (hd y) (degree_add_le G ht h)
  have hs := sum_ends_le_eq G (fun x => f orderV (G.degree x)) (fun x => maxPair orderV / G.degree x)
    (fun x y h => (he x y h).1)
  have hc (x : V) : (G.degree x : ℝ) * (maxPair orderV / G.degree x) = maxPair orderV :=
    mul_div_cancel₀ _ (by exact_mod_cast (hd x).ne')
  simp only [hc, Finset.sum_const, nsmul_eq_mul, Finset.card_univ] at hs
  refine ⟨hs.1, hs.2.trans ?_⟩
  exact forall_congr' fun x => forall_congr' fun y => forall_congr' fun h => (he x y h).2

private lemma triangleFree_result (hc : G.Connected) (ht : NoTri G) (hn : 4 ≤ orderV) :
    score G ≤ (orderV : ℝ) / 2 * maxPair orderV ∧
    (score G = (orderV : ℝ) / 2 * maxPair orderV ↔ BalancedCompleteBipartite G) := by
  let : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hd : ∀ x, 0 < G.degree x := fun x => hc.preconnected.degree_pos_of_nontrivial x
  have hw : score G ≤ (∑ x, (G.degree x : ℝ) * f orderV (G.degree x)) / 2 := by
    rw [score_of_noTri G ht, raw, div_eq_mul_inv, Finset.sum_mul]
    exact Finset.sum_le_sum fun x _ => by simpa only [div_eq_mul_inv] using center_le_cap G ht x (hd x)
  obtain ⟨hl, he⟩ := total_estimate G ht hn hd
  refine ⟨by linarith, fun hs => partition_of_balancedEnds G ht hc hd (he.mp (by linarith)), ?_⟩
  intro hp
  have hb := balancedEnds_of_partition G hp
  have hw' : score G = (∑ x, (G.degree x : ℝ) * f orderV (G.degree x)) / 2 := by
    rw [score_of_noTri G ht, raw, div_eq_mul_inv, Finset.sum_mul]
    exact Finset.sum_congr rfl fun x _ => by simpa only [div_eq_mul_inv] using center_eq_cap G hb x (hd x)
  rw [hw', he.mpr hb]
  ring

/-- Sharp upper bound on the triplet Sombor index in the triangle-free case. -/
theorem triangleFree_max (hc : G.Connected) (ht : NoTri G) (hn : 4 ≤ orderV) :
    score G ≤ (orderV : ℝ) / 2 * H orderV (↑(orderV / 2 : ℕ)) (↑(orderV - orderV / 2 : ℕ)) :=
  (triangleFree_result G hc ht hn).1

/-- The bound is attained exactly at a complete bipartite graph with
part sizes floor(n/2) and ceil(n/2). -/
theorem triangleFree_max_eq_iff (hc : G.Connected) (ht : NoTri G) (hn : 4 ≤ orderV) :
    score G = (orderV : ℝ) / 2 * H orderV (↑(orderV / 2 : ℕ)) (↑(orderV - orderV / 2 : ℕ)) ↔
      BalancedCompleteBipartite G :=
  (triangleFree_result G hc ht hn).2

/-- Every graph at the bound is isomorphic to the same complete bipartite graph. -/
theorem triangleFree_max_iso (hc : G.Connected) (ht : NoTri G) (hn : 4 ≤ orderV)
    (hs : score G = (orderV : ℝ) / 2 * H orderV (↑(orderV / 2 : ℕ)) (↑(orderV - orderV / 2 : ℕ))) :
    Nonempty (G ≃g completeBipartiteGraph (Fin (orderV / 2)) (Fin (orderV - orderV / 2))) := by
  obtain ⟨A, B, hd, hu, hA, _, hAB, hBA⟩ := (triangleFree_max_eq_iff G hc ht hn).mp hs
  have hB (x : V) : x ∈ B ↔ x ∉ A := by
    have hx : x ∈ A ∪ B := hu.symm ▸ Finset.mem_univ x
    exact ⟨fun hb ha => Finset.disjoint_left.mp hd ha hb, (Finset.mem_union.mp hx).resolve_left⟩
  have hG (x y : V) : G.Adj x y ↔ (x ∈ A ∧ y ∉ A) ∨ (x ∉ A ∧ y ∈ A) := by
    rw [← G.mem_neighborFinset x y]
    by_cases hx : x ∈ A
    · simp [hAB x hx, hx, hB y]
    · simp [hBA x ((hB x).mpr hx), hx]
  let a : {x // x ∈ A} ≃ Fin (orderV / 2) :=
    Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hA])
  let b : {x // x ∉ A} ≃ Fin (orderV - orderV / 2) :=
    Fintype.equivFinOfCardEq (by rw [Fintype.card_subtype_compl, Fintype.card_coe, hA])
  let e := (Equiv.sumCompl (fun x => x ∈ A)).symm.trans (Equiv.sumCongr a b)
  refine ⟨⟨e, ?_⟩⟩
  intro x y
  rw [hG x y]
  by_cases hx : x ∈ A <;> by_cases hy : y ∈ A <;>
    simp [e, completeBipartiteGraph, hx, hy, Equiv.sumCompl_symm_apply_of_pos,
      Equiv.sumCompl_symm_apply_of_neg]

/-- The maximum is achieved on every finite vertex type of the given order. -/
theorem triangleFree_max_exists (hn : 4 ≤ orderV) :
    ∃ G : SimpleGraph V, ∃ _ : DecidableRel G.Adj, G.Connected ∧ NoTri G ∧
      score G = (orderV : ℝ) / 2 * H orderV (↑(orderV / 2 : ℕ)) (↑(orderV - orderV / 2 : ℕ)) := by
  obtain ⟨A, _, hA⟩ := Finset.exists_subset_card_eq
    (show orderV / 2 ≤ (univ : Finset V).card by rw [Finset.card_univ]; omega)
  have hB : Aᶜ.card = orderV - orderV / 2 := by rw [Finset.card_compl, hA]
  obtain ⟨a, ha⟩ := Finset.card_pos.mp (show 0 < A.card by omega)
  obtain ⟨b, hb'⟩ := Finset.card_pos.mp (show 0 < Aᶜ.card by omega)
  have hb := Finset.mem_compl.mp hb'
  let G : SimpleGraph V := {
    Adj := fun x y => (x ∈ A ∧ y ∉ A) ∨ (x ∉ A ∧ y ∈ A)
    symm := by
      constructor
      intro x y h
      exact h.elim (fun h => Or.inr h.symm) (fun h => Or.inl h.symm)
    loopless := by constructor; intro x; simp }
  let : DecidableRel G.Adj := fun x y =>
    inferInstanceAs (Decidable ((x ∈ A ∧ y ∉ A) ∨ (x ∉ A ∧ y ∈ A)))
  have hc : G.Connected := by
    let : Nonempty V := ⟨a⟩
    constructor
    intro x y
    by_cases hx : x ∈ A <;> by_cases hy : y ∈ A
    · exact (show G.Adj x b from Or.inl ⟨hx, hb⟩).reachable.trans
        (show G.Adj b y from Or.inr ⟨hb, hy⟩).reachable
    · exact (show G.Adj x y from Or.inl ⟨hx, hy⟩).reachable
    · exact (show G.Adj x y from Or.inr ⟨hx, hy⟩).reachable
    · exact (show G.Adj x a from Or.inr ⟨hx, ha⟩).reachable.trans
        (show G.Adj a y from Or.inl ⟨ha, hy⟩).reachable
  have ht : NoTri G := by
    intro x y z h
    rcases h with ⟨⟨hx, hy⟩ | ⟨hx, hy⟩, ⟨hy', hz⟩ | ⟨hy', hz⟩,
      ⟨hz', hx'⟩ | ⟨hz', hx'⟩⟩ <;> contradiction
  refine ⟨G, inferInstance, hc, ht, (triangleFree_max_eq_iff G hc ht hn).mpr ?_⟩
  refine ⟨A, Aᶜ, disjoint_compl_right, Finset.union_compl A, hA, hB, ?_, ?_⟩
  · intro x hx
    ext y
    simp [G, hx]
  · intro x hx
    ext y
    simp [G, Finset.mem_compl.mp hx]

/-- Equivalently, equality holds precisely up to relabelling of the
canonical graph with the two balanced parts. -/
theorem triangleFree_max_iso_iff (hc : G.Connected) (ht : NoTri G) (hn : 4 ≤ orderV) :
    score G = (orderV : ℝ) / 2 * H orderV (↑(orderV / 2 : ℕ)) (↑(orderV - orderV / 2 : ℕ)) ↔
      Nonempty (G ≃g completeBipartiteGraph (Fin (orderV / 2)) (Fin (orderV - orderV / 2))) := by
  refine ⟨triangleFree_max_iso G hc ht hn, ?_⟩
  rintro ⟨e⟩
  let A : Finset V := univ.filter (fun x => (e x).isLeft)
  have hA : A.card = orderV / 2 := by
    let C : Finset (Fin (orderV / 2) ⊕ Fin (orderV - orderV / 2)) := univ.map Function.Embedding.inl
    have he : A = C.map e.symm.toEquiv.toEmbedding := by
      ext x
      rw [Finset.mem_map_equiv]
      change x ∈ A ↔ e x ∈ C
      cases hx : e x <;> simp [A, C, hx, Finset.mem_map]
    rw [he, Finset.card_map]
    simp [C]
  apply (triangleFree_max_eq_iff G hc ht hn).mpr
  refine ⟨A, Aᶜ, disjoint_compl_right, Finset.union_compl A, hA, ?_, ?_, ?_⟩
  · rw [Finset.card_compl, hA]
  · intro x hx
    ext y
    rw [G.mem_neighborFinset, ← e.map_rel_iff]
    simp [A, completeBipartiteGraph] at hx ⊢
    revert hx
    cases e x <;> cases e y <;> simp
  · intro x hx
    ext y
    rw [G.mem_neighborFinset, ← e.map_rel_iff]
    simp [A, completeBipartiteGraph] at hx ⊢
    revert hx
    cases e x <;> cases e y <;> simp

end TSO
