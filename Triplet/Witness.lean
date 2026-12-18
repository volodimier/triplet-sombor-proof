module

public import Triplet.Split
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph

@[expose] public section

/-!
# Extremal graphs exist at every admissible order

Label the centre 0, join it to 1 through d, then continue the path from d
through the remaining vertices in order. With d = 3, joining 1 and 2
creates the triangle with one path attached.
-/

noncomputable section
namespace TSO
open Finset SimpleGraph
namespace Witness

/-- A star on 0 through d, with the arm through d extended to n - 1. -/
def broom (n d : ℕ) : SimpleGraph (Fin n) where
  Adj i j := (i.val = 0 ∧ 0 < j.val ∧ j.val ≤ d) ∨ (d ≤ i.val ∧ j.val = i.val + 1) ∨
    (j.val = 0 ∧ 0 < i.val ∧ i.val ≤ d) ∨ (d ≤ j.val ∧ i.val = j.val + 1)
  symm := by constructor; intro i j h; omega
  loopless := by constructor; intro i; omega

instance (n d : ℕ) : DecidableRel (broom n d).Adj := by
  intro i j
  unfold broom
  dsimp
  infer_instance

/-- Joining two of the short arms makes the triangle, leaving one long arm. -/
def tail (n : ℕ) (hn : 5 ≤ n) : SimpleGraph (Fin n) :=
  broom n 3 ⊔ fromEdgeSet {s((⟨1, by omega⟩ : Fin n), ⟨2, by omega⟩)}

instance (n : ℕ) (hn : 5 ≤ n) : DecidableRel (tail n hn).Adj := by
  unfold tail
  infer_instance

variable {n d : ℕ} [NeZero n]

private theorem broom_connected (hd : 2 ≤ d) : (broom n d).Connected := by
  refine (connected_iff_exists_forall_reachable _).mpr ⟨0, ?_⟩
  rintro ⟨i, hi⟩
  induction i with
  | zero => exact Reachable.rfl
  | succ i ih =>
    by_cases h : i < d
    · exact Adj.reachable (by simp only [broom, Fin.val_zero, true_and]; omega)
    · apply (ih (by omega)).trans
      exact Adj.reachable (by simp only [broom, and_true]; omega)

private theorem broom_tree (hd : 2 ≤ d) : (broom n d).IsTree := by
  refine isTree_iff_connected_and_card.mpr ⟨broom_connected hd, ?_⟩
  rw [Nat.card_eq_fintype_card, ← edgeFinset_card, Nat.card_eq_fintype_card, Fintype.card_fin]
  have hn : 0 < n := NeZero.pos _
  have hedge : (broom n d).edgeFinset.card = n - 1 := by
    refine card_eq_of_bijective
      (fun i hi => s((⟨if i < d then 0 else i, by split <;> omega⟩ : Fin n), ⟨i+1, by omega⟩))
      ?_ ?_ ?_
    · intro e
      induction e using Sym2.ind with
      | _ x y =>
        rw [mem_edgeFinset, mem_edgeSet]
        simp only [broom]
        intro h
        rcases h with h | h | h | h
        · exact ⟨y.val - 1, by omega, Sym2.eq_iff.mpr (Or.inl (by
            simp only [Fin.ext_iff]; split <;> omega))⟩
        · exact ⟨x.val, by omega, Sym2.eq_iff.mpr (Or.inl (by
            simp only [Fin.ext_iff]; split <;> omega))⟩
        · exact ⟨x.val - 1, by omega, Sym2.eq_iff.mpr (Or.inr (by
            simp only [Fin.ext_iff]; split <;> omega))⟩
        · exact ⟨y.val, by omega, Sym2.eq_iff.mpr (Or.inr (by
            simp only [Fin.ext_iff]; split <;> omega))⟩
    · intro i hi
      rw [mem_edgeFinset, mem_edgeSet]
      simp only [broom]
      split <;> omega
    · intro i j hi hj he
      simp only [Sym2.eq_iff, Fin.ext_iff] at he
      split_ifs at he <;> simp at he <;> omega
  omega

private theorem broom_degree (hd : 2 ≤ d) (hn : d < n) :
    (broom n d).degree 0 = d := by
  refine card_eq_of_bijective (fun i hi => (⟨i+1, by omega⟩ : Fin n)) ?_ ?_ ?_
  · intro j hj
    rw [mem_neighborFinset] at hj
    simp only [broom, Fin.val_zero] at hj
    exact ⟨j.val - 1, by omega, Fin.ext (by dsimp; omega)⟩
  · intro i hi
    rw [mem_neighborFinset]
    exact Or.inl ⟨rfl, Nat.zero_lt_succ _, hi⟩
  · intro i j _ _ he
    simpa using congrArg Fin.val he

private theorem broom_other (hd : 2 ≤ d) {x : Fin n} (hx : x ≠ 0) :
    (broom n d).degree x ≤ 2 := by
  by_contra! h
  obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := two_lt_card.mp h
  rw [mem_neighborFinset] at ha hb hc
  simp only [broom] at ha hb hc
  simp only [ne_eq, Fin.ext_iff, Fin.val_zero] at hx
  omega

private theorem broom_leaf {x : Fin n} (hx : 0 < x.val) (hxd : x.val < d) :
    (broom n d).degree x = 1 := by
  refine card_eq_one.mpr ⟨0, ?_⟩
  ext y
  rw [mem_neighborFinset, mem_singleton]
  simp only [broom, Fin.ext_iff, Fin.val_zero]
  omega

private theorem broom_inner (hd : 2 ≤ d) (hn : d + 2 ≤ n) :
    (innerN (broom n d) 0).card = 1 := by
  let r : Fin n := ⟨d, by omega⟩
  let z : Fin n := ⟨d+1, by omega⟩
  refine card_eq_one.mpr ⟨r, ?_⟩
  ext x
  rw [innerN, mem_filter, mem_singleton]
  constructor
  · rintro ⟨hx, hx'⟩
    rw [mem_neighborFinset] at hx
    simp only [broom, Fin.val_zero] at hx
    by_contra hne
    have := broom_leaf (x := x) (d := d) (by omega) (by simp only [Fin.ext_iff, r] at hne; omega)
    omega
  · rintro rfl
    refine ⟨?_, one_lt_card.mpr ⟨0, ?_, z, ?_, ?_⟩⟩
    · rw [mem_neighborFinset]
      exact Or.inl ⟨rfl, show 0 < d by omega, le_rfl⟩
    · rw [mem_neighborFinset]
      exact Or.inr (Or.inr (Or.inl ⟨rfl, show 0 < d by omega, le_rfl⟩))
    · rw [mem_neighborFinset]
      exact Or.inr (Or.inl ⟨le_rfl, rfl⟩)
    · simp [z, Fin.ext_iff]

end Witness

open Witness

theorem broom_spec (n d : ℕ) (hd : 3 ≤ d) (hn : d + 3 ≤ n) :
    (broom n d).IsTree ∧ (broom n d).maxDegree = d ∧
      ∃ r, (broom n d).degree r = d ∧ BroomAt (broom n d) r := by
  let : NeZero n := ⟨by omega⟩
  have hr : (broom n d).degree 0 = d := broom_degree (by omega) (by omega)
  refine ⟨broom_tree (by omega), ?_, 0, hr,
    broom_inner (by omega) (by omega), fun _ h => broom_other (by omega) h⟩
  apply le_antisymm _ (hr.ge.trans ((broom n d).degree_le_maxDegree 0))
  apply (broom n d).maxDegree_le_of_forall_degree_le
  intro v
  by_cases hv : v = 0
  · exact (hv ▸ hr).le
  · exact (broom_other (d := d) (by omega) hv).trans (by omega)

theorem tail_spec (n : ℕ) (hn : 5 ≤ n) :
    (tail n hn).Connected ∧ (tail n hn).edgeFinset.card = Fintype.card (Fin n) ∧
      ∃ a b c, Tri (tail n hn) a b c ∧ (tail n hn).degree a = 3 ∧
        ∀ x, x ≠ a → (tail n hn).degree x ≤ 2 := by
  let : NeZero n := ⟨by omega⟩
  let b : Fin n := ⟨1, by omega⟩
  let c : Fin n := ⟨2, by omega⟩
  have hb : (0 : Fin n) ≠ b := by simp [b, Fin.ext_iff]
  have hc : (0 : Fin n) ≠ c := by simp [c, Fin.ext_iff]
  have hbc : b ≠ c := by simp [b, c, Fin.ext_iff]
  let T := broom n 3
  let G := T ⊔ fromEdgeSet {s(b,c)}
  have hm : T ≤ G := le_sup_left
  have ht : T.IsTree := broom_tree (by norm_num)
  have he : ¬T.Adj b c := by simp [T, broom, b, c]
  have hd (x : Fin n) (hxb : x ≠ b) (hxc : x ≠ c) : G.degree x = T.degree x := by
    have hu : G.neighborFinset x = T.neighborFinset x := by
      ext y
      simp [G, hxb, hxc]
    rw [degree, hu, degree]
  refine ⟨ht.connected.mono hm, ?_, 0, b, c,
    ⟨hm ?_, ?_, hm ?_⟩, ?_, ?_⟩
  · have hs : G.edgeFinset = insert s(b,c) T.edgeFinset := by
      ext e
      induction e using Sym2.ind with
      | _ x y =>
        by_cases h : x = y
        · subst y
          simp
          exact ⟨fun h k => hbc (h.symm.trans k), fun h k => hbc (k.symm.trans h)⟩
        · simp [G, h, or_comm]
    have heq := congrArg Finset.card hs
    rw [card_insert_of_notMem (by simpa using he), ht.card_edgeFinset] at heq
    convert heq using 2
    ext e
    simp
    rfl
  · exact Or.inl ⟨rfl, by norm_num [b], by norm_num [b]⟩
  · change G.Adj b c
    simp [G, hbc]
  · exact Or.inr (Or.inr (Or.inl ⟨rfl, by norm_num [c], by norm_num [c]⟩))

  · erw [hd _ hb hc]
    exact broom_degree (by norm_num) (by omega)
  · intro x hx
    by_cases hxb : x = b
    · subst x
      have hs : G.neighborFinset b ⊆ insert c (T.neighborFinset b) := by
        intro y hy
        simp [G, hbc, or_comm] at hy ⊢
        exact hy.imp_left And.left
      exact (card_le_card hs).trans ((card_insert_le _ _).trans (by
        rw [card_neighborFinset_eq_degree, show T.degree b = 1 from
          broom_leaf (by simp [b]) (by simp [b])]))
    by_cases hxc : x = c
    · subst x
      have hs : G.neighborFinset c ⊆ insert b (T.neighborFinset c) := by
        intro y hy
        simp [G, hbc.symm, or_comm] at hy ⊢
        exact hy.imp_left And.left
      exact (card_le_card hs).trans ((card_insert_le _ _).trans (by
        rw [card_neighborFinset_eq_degree, show T.degree c = 1 from
          broom_leaf (by simp [c]) (by simp [c])]))
    erw [hd _ hxb hxc]
    exact broom_other (by norm_num) hx

theorem ring_spec (n : ℕ) (hn : 5 ≤ n) :
    (cycleGraph n).Connected ∧ (cycleGraph n).edgeFinset.card = Fintype.card (Fin n) ∧
      ∀ v, (cycleGraph n).degree v = 2 := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
  let G := cycleGraph (k + 3)
  have hd : ∀ v, G.degree v = 2 := fun _ => cycleGraph_degree_three_le
  refine ⟨connected_cycleGraph_add_one, ?_, hd⟩
  have hs := G.sum_degrees_eq_twice_card_edges
  simp only [hd, sum_const, card_univ, smul_eq_mul] at hs
  unfold G at hs
  omega

theorem exists_broom (n d : ℕ) (hd : 3 ≤ d) (hn : d + 3 ≤ n) :
    ∃ (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj), G.IsTree ∧
      G.maxDegree = d ∧ ∃ r, G.degree r = d ∧ BroomAt G r :=
  ⟨broom n d, inferInstance, broom_spec n d hd hn⟩

theorem exists_triangleTail (n : ℕ) (hn : 5 ≤ n) :
    ∃ (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj), G.Connected ∧
      G.edgeFinset.card = Fintype.card (Fin n) ∧
      ∃ a b c, Tri G a b c ∧ G.degree a = 3 ∧ ∀ x, x ≠ a → G.degree x ≤ 2 :=
  ⟨tail n hn, inferInstance, tail_spec n hn⟩

theorem exists_ring (n : ℕ) (hn : 5 ≤ n) :
    ∃ (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj), G.Connected ∧
      G.edgeFinset.card = Fintype.card (Fin n) ∧ ∀ v, G.degree v = 2 :=
  ⟨cycleGraph n, inferInstance, ring_spec n hn⟩

end TSO
