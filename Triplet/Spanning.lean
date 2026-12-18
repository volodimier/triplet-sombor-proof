module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic

@[expose] public section

/-!
# Spanning trees retaining a full star

Choose a minimal connected spanning subgraph that retains all edges at a
specified vertex. Every cycle contains an edge away from that vertex, so
deleting it would contradict minimality.
-/

namespace TSO
open SimpleGraph
open scoped Classical

variable {V : Type} (G : SimpleGraph V)

/-- Every cycle supplies a non-bridge whose endpoints both avoid the root. -/
private theorem nonbridge_away (r : V) {x : V} {p : G.Walk x x} (hp : p.IsCycle) :
    ∃ a b, G.Adj a b ∧ a ≠ r ∧ b ≠ r ∧ ¬G.IsBridge s(a,b) := by
  by_cases hr : r ∈ p.support
  · -- Starting at the root, the second edge cannot return immediately.
    have hq := hp.rotate hr
    generalize p.rotate r hr = q at hq
    cases q with
    | nil => exact (Walk.not_isCycle_nil hq).elim
    | cons h q =>
      cases q with
      | nil => exact h.ne rfl |>.elim
      | cons h' q =>
        refine ⟨_, _, h', h.ne.symm, ?_, ?_⟩
        · intro e
          have hm := ((Walk.cons_isCycle_iff _ _).mp hq).2
          apply hm
          exact List.mem_cons.mpr (.inl (Sym2.eq_iff.mpr (.inr ⟨e.symm, rfl⟩)))
        · intro hb
          exact hb.notMem_edges_of_isCycle hq
            (List.mem_cons.mpr (.inr List.mem_cons_self))
  · -- Otherwise even the first edge avoids the root.
    cases p with
    | nil => exact (Walk.not_isCycle_nil hp).elim
    | cons h p =>
      refine ⟨_, _, h, ?_, ?_, ?_⟩
      · intro e
        exact hr (e ▸ List.mem_cons_self)
      · intro e
        exact hr (List.mem_cons.mpr (.inr (e ▸ p.start_mem_support)))
      · intro hb
        exact hb.notMem_edges_of_isCycle hp List.mem_cons_self

variable [Fintype V]

/-- Every connected finite graph admits a spanning tree with exactly the
same neighbours as the original graph at any one specified vertex. -/
theorem spanning_star (hc : G.Connected) (r : V) :
    ∃ T : SimpleGraph V, T ≤ G ∧ T.IsTree ∧ ∀ x, T.Adj r x ↔ G.Adj r x := by
  let S := {H : SimpleGraph V | H.Connected ∧ ∀ x, G.Adj r x → H.Adj r x}
  have hg : G ∈ S := ⟨hc, fun _ => id⟩
  obtain ⟨T, ht, hm⟩ := S.toFinite.exists_le_minimal hg
  obtain ⟨hc', hstar⟩ := hm.prop
  refine ⟨T, ht, ⟨hc', ?_⟩, fun x => ⟨fun h => ht h, hstar x⟩⟩
  intro x p hp
  obtain ⟨a, b, hab, ha, hb, hbr⟩ := nonbridge_away T r hp
  have hlt : T.deleteEdges {s(a,b)} < T := by
    refine lt_of_le_not_ge (deleteEdges_le _) ?_
    intro h
    have := h hab
    simp at this
  refine hm.not_prop_of_lt hlt ⟨hc'.preconnected.connected_deleteEdges_of_not_isBridge hbr, ?_⟩
  intro v hv
  exact deleteEdges_adj.mpr ⟨hstar _ hv, by simp [ha.symm, hb.symm]⟩

/-- At a vertex of maximum degree, retaining its star preserves the maximum
degree of the graph. -/
theorem spanning_maxDegree (hc : G.Connected) :
    ∃ T : SimpleGraph V, T ≤ G ∧ T.IsTree ∧ T.maxDegree = G.maxDegree := by
  have : Nonempty V := hc.nonempty
  obtain ⟨r, hr⟩ := G.exists_maximal_degree_vertex
  obtain ⟨T, ht, htree, hstar⟩ := spanning_star G hc r
  refine ⟨T, ht, htree, le_antisymm ?_ ?_⟩
  · apply T.maxDegree_le_of_forall_degree_le
    intro v
    apply le_trans _ (G.degree_le_maxDegree v)
    apply Finset.card_le_card
    intro x hx
    exact (G.mem_neighborFinset v x).mpr (ht ((T.mem_neighborFinset v x).mp hx))
  · have he : T.neighborFinset r = G.neighborFinset r := by
      ext x
      simp [hstar x]
    rw [hr, ← G.card_neighborFinset_eq_degree, ← he]
    exact T.degree_le_maxDegree r

end TSO
