module

public import Triplet.BroomIso
public import Triplet.Triples
public import Triplet.TriangleFree
public import Triplet.Unicyclic
public import Triplet.TailIso
public import Triplet.RingIso
public import Triplet.HubIso
public import Triplet.Witness
public import Triplet.Trees

@[expose] public section

/-!
# The three triplet Sombor conjectures

The public statements compare the original sum over connected induced
three-element sets with that same sum on explicitly constructed graphs.
All equalities of graph shapes are up to graph isomorphism.
-/

noncomputable section
namespace TSO
open Finset SimpleGraph Witness
open scoped Classical

variable {V : Type} [Fintype V] (G : SimpleGraph V)
local notation "N" => Fintype.card V

/-- Count each connected three-element vertex set once, using full-graph degrees. -/
def tripletIndex : ℝ :=
  ∑ s ∈ (univ.powersetCard 3).filter (fun s : Finset V => (G.induce (↑s : Set V)).Connected),
    Real.sqrt (∑ x ∈ s, (G.degree x : ℝ)^2)

theorem index_eq_score [DecidableEq V] [DecidableRel G.Adj] : tripletIndex G = score G := by
  rw [score_eq_induced_sum]
  unfold tripletIndex
  congr! 9

/-- Cycles are identified by their undirected edge sets. -/
def OneCycle [DecidableEq V] : Prop :=
  ∃! s : Finset (Sym2 V), ∃ (x : V) (w : G.Walk x x), w.IsCycle ∧ w.edges.toFinset = s

theorem cycle_value (n : ℕ) (hn : 5 ≤ n) :
    tripletIndex (cycleGraph n) = 2 * Real.sqrt 3 * n := by
  obtain ⟨hc,he,hd⟩ := ring_spec n hn
  rw [index_eq_score, regular2_score _ hc he (by simpa using hn) hd, Fintype.card_fin]
  have hb : B = 2 * Real.sqrt 3 := by
    unfold B
    rw [show (12:ℝ) = 4*3 by norm_num, Real.sqrt_mul (by norm_num)]
    norm_num
  rw [hb, mul_comm]

/-- Conjecture 1. The minimum, the next distinct value, and the maximum. -/
theorem conjecture1 (hc : G.Connected) (hu : OneCycle G) (hn : 5 ≤ N) :
    tripletIndex (tail N hn) < tripletIndex (cycleGraph N) ∧
    tripletIndex (cycleGraph N) = 2 * Real.sqrt 3 * N ∧
    tripletIndex (tail N hn) ≤ tripletIndex G ∧
    (tripletIndex G = tripletIndex (tail N hn) ↔ Nonempty (G ≃g tail N hn)) ∧
    (¬ Nonempty (G ≃g tail N hn) →
      tripletIndex (cycleGraph N) ≤ tripletIndex G ∧
      (tripletIndex G = tripletIndex (cycleGraph N) ↔ Nonempty (G ≃g cycleGraph N))) ∧
    tripletIndex G ≤ tripletIndex (starPlus N hn) ∧
    (tripletIndex G = tripletIndex (starPlus N hn) ↔ Nonempty (G ≃g starPlus N hn)) := by
  have he := (unicyclic_iff G hc).mpr hu
  have card : N = Fintype.card (Fin N) := (Fintype.card_fin N).symm
  obtain ⟨tc,te,tt⟩ := tail_spec N hn
  obtain ⟨rc,re,rd⟩ := ring_spec N hn
  obtain ⟨sc,se,r,sr⟩ := starPlus_spec N hn
  have hv := hn.trans_eq card
  have tv := triangleTail_score _ tc te hv tt
  have rv := regular2_score _ rc re hv rd
  have sr' : (starPlus N hn).degree r = Fintype.card (Fin N) - 1 := sr.trans (by simp)
  have sv := score_hub _ sc (se.trans card) hv r sr'
  rw [Fintype.card_fin] at tv rv sv
  obtain ⟨lb,lt⟩ := cycle_min G hc he hn
  obtain ⟨ub,ut⟩ := hub_max G hc he hn
  have ti := fun (t : TriangleTail G) => triangleTail_iso G _ hc t tc tt card
  refine ⟨?_, cycle_value N hn, ?_, ?_, ?_, ?_, ?_⟩
  · rw [index_eq_score, index_eq_score, tv, rv]
    exact triangleTailScore_lt _
  · rw [index_eq_score, index_eq_score, tv]
    exact lb
  · rw [index_eq_score, index_eq_score]
    exact ⟨fun h => ti (lt.mp (h.trans tv)), fun ⟨e⟩ => score_iso _ _ e⟩
  · intro h
    obtain ⟨hs,hi⟩ := cycle_second G hc he hn (fun t => h (ti t))
    simp only [index_eq_score]
    exact ⟨rv.trans_le hs, fun hh => ring_iso G _ hc (hi.mp (hh.trans rv)) rc rd card,
      fun ⟨e⟩ => score_iso _ _ e⟩
  · rw [index_eq_score, index_eq_score, sv]
    exact ub
  · rw [index_eq_score, index_eq_score]
    refine ⟨?_, fun ⟨e⟩ => score_iso _ _ e⟩
    intro h
    obtain ⟨x,hx⟩ := ut.mp (h.trans sv)
    exact hub_iso G _ he (se.trans card) hn card hx sr'

/-- The two part sizes are the floor and ceiling of half the order. -/
abbrev balanced (n : ℕ) := completeBipartiteGraph (Fin (n / 2)) (Fin (n - n / 2))

/-- Conjecture 2. Equality holds precisely for the balanced complete bipartite graph. -/
theorem conjecture2 (hc : G.Connected) (ht : NoTri G) (hn : 4 ≤ N) :
    tripletIndex G ≤ tripletIndex (balanced N) ∧
    (tripletIndex G = tripletIndex (balanced N) ↔ Nonempty (G ≃g balanced N)) := by
  obtain ⟨K, inst, hK, hF, hs⟩ := triangleFree_max_exists hn
  let := inst
  obtain ⟨e⟩ := triangleFree_max_iso K hK hF hn hs
  have he := (score_iso K (balanced N) e).symm.trans hs
  rw [index_eq_score, index_eq_score, he]
  exact ⟨triangleFree_max G hc ht hn, triangleFree_max_iso_iff G hc ht hn⟩

private theorem compare_broom (ht : G.IsTree) {d : ℕ} (hd : 3 ≤ d) (hu : d + 3 ≤ N)
    (h : treeMin N d ≤ score G ∧ (score G = treeMin N d ↔ ∃ r, G.degree r = d ∧ BroomAt G r)) :
    tripletIndex (broom N d) ≤ tripletIndex G ∧
    (tripletIndex G = tripletIndex (broom N d) ↔ Nonempty (G ≃g broom N d)) := by
  obtain ⟨hb,hm,s,hs,hh⟩ := broom_spec N d hd hu
  have hc : N = Fintype.card (Fin N) := (Fintype.card_fin N).symm
  have hv := (tree_fixed _ hb (by omega) hd (hu.trans_eq hc) hm).2.mpr ⟨s,hs,hh⟩
  rw [Fintype.card_fin] at hv
  rw [index_eq_score, index_eq_score]
  refine ⟨hv.trans_le h.1, ?_, fun ⟨e⟩ => score_iso _ _ e⟩
  intro he
  obtain ⟨r,hr,hg⟩ := h.2.mp (he.trans hv)
  exact broom_iso G _ ht hb hc hg hh (hr.trans hs.symm)

/-- Conjecture 3, first part. The hypothesis excludes exactly the path graph. -/
theorem conjecture3 (ht : G.IsTree) (hn : 6 ≤ N) (hp : ¬Nonempty (G ≃g pathGraph N)) :
    tripletIndex (broom N 3) ≤ tripletIndex G ∧
    (tripletIndex G = tripletIndex (broom N 3) ↔ Nonempty (G ≃g broom N 3)) := by
  have h := (not_path_iff G ht hn).mp hp
  exact compare_broom G ht (by decide) hn (tree_nonpath G ht hn h)

/-- Conjecture 3, fixed maximum degree, including uniqueness. -/
theorem conjecture3_fixed (ht : G.IsTree) {d : ℕ} (hd : 3 ≤ d) (hu : d + 3 ≤ N)
    (hm : G.maxDegree = d) :
    tripletIndex (broom N d) ≤ tripletIndex G ∧
    (tripletIndex G = tripletIndex (broom N d) ↔ Nonempty (G ≃g broom N d)) :=
  compare_broom G ht hd hu (tree_fixed G ht (by omega) hd hu hm)

end TSO
