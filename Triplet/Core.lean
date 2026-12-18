module

public import Triplet.Split
public import Triplet.Structure

@[expose] public section

/-!
# A single path attached to a prescribed core

The core has a distinguished vertex joined to a set of neighbours. The
neighbours form either a clique or an independent set. No other vertices
meet these neighbours, and exactly one edge leaves the core.
-/

namespace TSO
open Finset SimpleGraph
variable {V : Type} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

def CoreAt (r : V) (S : Finset V) (flag : Bool) : Prop :=
  r ∉ S ∧ (∀ v ∈ S, G.Adj r v) ∧
  (∀ v ∈ S, ∀ w ∈ S, v ≠ w → (G.Adj v w ↔ flag = true)) ∧
  (∀ v ∈ S, ∀ w, G.Adj v w → w ∈ insert r S) ∧
  G.degree r = #S + 1 ∧ (∀ v, v ≠ r → G.degree v ≤ 2)

end TSO
