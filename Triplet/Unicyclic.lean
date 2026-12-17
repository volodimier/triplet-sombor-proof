import Triplet.Basic

/-!
# Unicyclic graphs

A cycle is recorded by its finite set of undirected edges. This identifies
the two orientations and all choices of starting vertex. Deleting any one
cycle edge preserves connectivity and removes exactly one edge.
-/

namespace TSO
open Finset SimpleGraph

variable {V : Type} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

private theorem delete_cycle_edge_iff (hc : G.Connected)
    {x : V} {p : G.Walk x x} (hp : p.IsCycle) {e : Sym2 V} (he : e ∈ p.edges) :
    (G.deleteEdges {e}).IsAcyclic ↔ G.edgeFinset.card = Fintype.card V := by
  have hn : ¬ G.IsBridge e :=
    fun h => (isBridge_iff_mem_and_forall_cycle_notMem.mp h).2 p hp he
  have hc' : (G.deleteEdges {e}).Connected := by
    induction e using Sym2.ind with
    | _ a b => exact hc.connected_delete_edge_of_not_isBridge hn
  have hm : e ∈ G.edgeFinset := mem_edgeFinset.mpr (p.edges_subset_edgeSet he)
  have hd : (G.deleteEdges {e}).edgeFinset = G.edgeFinset.erase e := by
    ext d
    simp [edgeSet_deleteEdges, and_comm]
  have hiff : (G.deleteEdges {e}).IsTree ↔ (G.deleteEdges {e}).IsAcyclic := by
    rw [isTree_iff, and_iff_right hc']
  rw [← hiff, isTree_iff_connected_and_card,
    and_iff_right hc', Nat.card_eq_fintype_card, ← edgeFinset_card,
    hd, card_erase_add_one hm, Nat.card_eq_fintype_card]

/-- At equal vertex and edge counts, every cycle must use every edge
of any given cycle, since deleting that edge leaves a tree. -/
private theorem cycle_edge_mem (hc : G.Connected) (hn : G.edgeFinset.card = Fintype.card V)
    {x y : V} {p : G.Walk x x} {q : G.Walk y y} (hp : p.IsCycle) (hq : q.IsCycle)
    {e : Sym2 V} (he : e ∈ p.edges) : e ∈ q.edges := by
  by_contra h
  have ha := (delete_cycle_edge_iff G hc hp he).mpr hn
  have hm : ∀ d ∈ q.edges, d ∉ ({e} : Set (Sym2 V)) := by
    intro d hd hde
    exact h ((Set.mem_singleton_iff.mp hde) ▸ hd)
  exact ha _ (hq.toDeleteEdges G {e} hm)

/-- In a finite connected simple graph, equality of the edge and vertex
counts is equivalent to having exactly one cycle as an edge set. -/
theorem unicyclic_iff (hc : G.Connected) :
    G.edgeFinset.card = Fintype.card V ↔
      ∃! s : Finset (Sym2 V), ∃ (x : V) (w : G.Walk x x),
        w.IsCycle ∧ w.edges.toFinset = s := by
  constructor
  · intro hn
    obtain ⟨x, p, hp⟩ : ∃ (x : V) (p : G.Walk x x), p.IsCycle := by
      by_contra! h
      have ht : G.IsTree := ⟨hc, fun x p => h x p⟩
      have hbad := ht.card_edgeFinset
      omega
    refine ⟨p.edges.toFinset, ⟨x, p, hp, rfl⟩, ?_⟩
    rintro _ ⟨y, q, hq, rfl⟩
    ext e
    rw [List.mem_toFinset, List.mem_toFinset]
    exact ⟨cycle_edge_mem G hc hn hq hp, cycle_edge_mem G hc hn hp hq⟩
  · rintro ⟨_, ⟨x, p, hp, rfl⟩, hu⟩
    obtain ⟨e, he⟩ : ∃ e, e ∈ p.edges := by
      cases p with
      | nil => exact hp.not_of_nil.elim
      | cons h q => exact ⟨_, List.mem_cons_self⟩
    apply (delete_cycle_edge_iff G hc hp he).mp
    intro y q hq
    have hm : ∀ d ∈ q.edges, d ∈ G.edgeSet := by
      intro d hd
      have h := q.edges_subset_edgeSet hd
      rw [edgeSet_deleteEdges] at h
      exact h.1
    have hset : q.edges.toFinset = p.edges.toFinset :=
      hu q.edges.toFinset ⟨y, q.transfer G hm, hq.transfer hm, by rw [Walk.edges_transfer]⟩
    have hmem : e ∈ q.edges := by
      rw [← List.mem_toFinset, hset, List.mem_toFinset]
      exact he
    have hbad := q.edges_subset_edgeSet hmem
    simp [edgeSet_deleteEdges] at hbad

end TSO
