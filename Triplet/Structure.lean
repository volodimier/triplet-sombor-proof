module

public import Triplet.Basic

@[expose] public section

/-!
# Structural facts for trees and unicyclic graphs

A triangle edge is never a bridge. In a connected graph with as many edges
as vertices, removing such an edge leaves a tree. Thus every triangle must
use every edge of any given triangle, so the correction has just one term.
-/

noncomputable section
namespace TSO
open Finset SimpleGraph
variable {V : Type} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

omit [DecidableEq V] in
theorem dpos (hc : G.Connected) (hn : 3 ≤ Fintype.card V) (x : V) : 1 ≤ G.degree x := by
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  exact hc.preconnected.degree_pos_of_nontrivial x

/-- If x misses some other vertex, its path to that vertex begins
with a neighbour of degree at least two. -/
theorem inner_nb (hc : G.Connected) (x : V) (h : G.degree x + 1 < Fintype.card V) :
    ∃ y ∈ G.neighborFinset x, 2 ≤ G.degree y := by
  have hs : (insert x (G.neighborFinset x)).card < (univ : Finset V).card := by
    rwa [card_insert_of_notMem (G.notMem_neighborFinset_self _),
      G.card_neighborFinset_eq_degree, card_univ]
  obtain ⟨z, _, hz⟩ := exists_mem_notMem_of_card_lt_card hs
  obtain ⟨p, hp⟩ := hc.exists_isPath x z
  cases p with
  | nil => exact (hz (mem_insert_self _ _)).elim
  | @cons _ y _ hxy p =>
    cases p with
    | nil => exact (hz (mem_insert_of_mem ((G.mem_neighborFinset _ _).mpr hxy))).elim
    | @cons _ w _ hyw p =>
      have hxw : x ≠ w := by
        intro heq
        have hmem := (Walk.cons_isPath_iff _ _).mp hp |>.2
        exact hmem (by simp [heq])
      refine ⟨y, (G.mem_neighborFinset _ _).mpr hxy, ?_⟩
      exact one_lt_card.mpr ⟨x, (G.mem_neighborFinset _ _).mpr hxy.symm,
        w, (G.mem_neighborFinset _ _).mpr hyw, hxw⟩

omit [DecidableEq V] in
theorem degree_sum_uni (he : G.edgeFinset.card = Fintype.card V) :
    ∑ v, G.degree v = 2 * Fintype.card V := by
  rw [G.sum_degrees_eq_twice_card_edges, he]

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
private theorem tri_not_bridge {a b c : V} (h : Tri G a b c) : ¬ G.IsBridge s(a, b) := by
  intro hb
  have hw := isBridge_iff_forall_walk_mem_edges.mp hb
    (.cons h.2.2.symm (.cons h.2.1.symm .nil))
  simp [h.1.ne, h.2.1.ne, h.2.2.ne.symm] at hw

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem tree_noTri (h : G.IsTree) : NoTri G := by
  intro a b c ht
  exact tri_not_bridge G ht (isAcyclic_iff_forall_adj_isBridge.mp h.isAcyclic ht.1)

private theorem tri_delete_tree (hc : G.Connected) (he : G.edgeFinset.card = Fintype.card V)
    {a b c : V} (h : Tri G a b c) : (G.deleteEdges {s(a, b)}).IsTree := by
  refine isTree_iff_connected_and_card.mpr
    ⟨hc.preconnected.connected_deleteEdges_of_not_isBridge (tri_not_bridge G h), ?_⟩
  have hm : s(a, b) ∈ G.edgeFinset := by simpa using h.1
  have hd : (G.deleteEdges {s(a, b)}).edgeFinset = G.edgeFinset.erase s(a, b) := by
    ext e
    simp [edgeSet_deleteEdges, and_comm]
  rw [Nat.card_eq_fintype_card, ← edgeFinset_card, hd, card_erase_add_one hm,
    Nat.card_eq_fintype_card, he]

private theorem tri_subset (hc : G.Connected) (he : G.edgeFinset.card = Fintype.card V)
    {a b c x y z : V} (h : Tri G a b c) (k : Tri G x y z) :
    ({a, b, c} : Finset V) ⊆ {x, y, z} := by
  have hmem : ∀ {u v w}, Tri G u v w → u ∈ ({x, y, z} : Finset V) := by
    intro u v w t
    by_contra hn
    simp only [mem_insert, mem_singleton, not_or] at hn
    apply tree_noTri _ (tri_delete_tree G hc he t) x y z
    simp [Tri, k.1, k.2.1, k.2.2, Ne.symm hn.1, Ne.symm hn.2.1, Ne.symm hn.2.2]
  exact insert_subset (hmem h) (insert_subset (hmem ⟨h.2.1, h.2.2, h.1⟩)
    (singleton_subset_iff.mpr (hmem ⟨h.2.2, h.1, h.2.1⟩)))

theorem score_of_tri (hc : G.Connected) (he : G.edgeFinset.card = Fintype.card V)
    {a b c : V} (h : Tri G a b c) : score G = raw G - 2 * wt G a b c := by
  have ht : triangles G = {{a, b, c}} := by
    ext s
    simp only [triangles, mem_filter, mem_univ, true_and, mem_singleton]
    constructor
    · rintro ⟨x, y, z, k, rfl⟩
      exact Subset.antisymm (tri_subset G hc he k h) (tri_subset G hc he h k)
    · exact fun hs => ⟨a, b, c, h, hs⟩
  simp [score, correction, ht, wt, h.1.ne, h.2.1.ne, h.2.2.ne.symm, add_assoc]

omit [DecidableEq V] [DecidableRel G.Adj] in
theorem closed_univ (hc : G.Connected) {S : Finset V}
    (hs : ∀ v ∈ S, ∀ x, G.Adj v x → x ∈ S) (hne : S.Nonempty) : S = univ := by
  obtain ⟨x, hx⟩ := hne
  apply eq_univ_of_forall
  intro y
  obtain ⟨p⟩ := hc x y
  induction p with
  | nil => exact hx
  | cons h _ ih => exact ih (hs _ hx _ h)

omit [DecidableEq V] in
private theorem uni_cycle (hc : G.Connected) (he : G.edgeFinset.card = Fintype.card V) :
    ∃ x, ∃ p : G.Walk x x, p.IsCycle := by
  by_contra hn
  have ht : G.IsTree := ⟨hc, fun x p hp => hn ⟨x, p, hp⟩⟩
  have := ht.card_edgeFinset
  omega

/-- Each vertex on a cycle has two distinct neighbours there. -/
private theorem length_le_nonleaves {x : V} {p : G.Walk x x} (hp : p.IsCycle) :
    p.length ≤ (univ.filter fun v => 2 ≤ G.degree v).card := by
  have hs : p.support.tail.toFinset ⊆ univ.filter fun v => 2 ≤ G.degree v := by
    intro v hv
    have hm : v ∈ p.support := List.mem_of_mem_tail (List.mem_toFinset.mp hv)
    have hq := hp.rotate hm
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    exact one_lt_card.mpr
      ⟨_, (G.mem_neighborFinset _ _).mpr (Walk.adj_snd hq.not_nil),
       _, (G.mem_neighborFinset _ _).mpr (Walk.adj_penultimate hq.not_nil).symm,
       hq.snd_ne_penultimate⟩
  simpa only [List.toFinset_card_of_nodup hp.support_nodup, List.length_tail,
    Walk.length_support, Nat.add_sub_cancel] using card_le_card hs

omit [DecidableEq V] in
theorem three_nonleaves (hc : G.Connected) (he : G.edgeFinset.card = Fintype.card V) :
    3 ≤ (univ.filter fun v => 2 ≤ G.degree v).card := by
  classical
  obtain ⟨_, _, hp⟩ := uni_cycle G hc he
  exact hp.three_le_length.trans (length_le_nonleaves G hp)

omit [DecidableEq V] in
theorem four_nonleaves (hc : G.Connected) (he : G.edgeFinset.card = Fintype.card V)
    (ht : NoTri G) : 4 ≤ (univ.filter fun v => 2 ≤ G.degree v).card := by
  classical
  obtain ⟨x, p, hp⟩ := uni_cycle G hc he
  have hl := hp.three_le_length
  have hn : p.length ≠ 3 := by
    intro heq
    refine ht x p.snd p.penultimate
      ⟨Walk.adj_snd hp.not_nil, ?_, Walk.adj_penultimate hp.not_nil⟩
    rw [Walk.penultimate, heq]
    exact p.adj_getVert_succ (i := 1) (by omega)
  exact le_trans (by omega : 4 ≤ p.length) (length_le_nonleaves G hp)

end TSO
