module

public import Triplet.Basic

@[expose] public section

noncomputable section
namespace TSO
open Finset SimpleGraph
def B : ℝ := Real.sqrt 12
def eps : ℝ := B - 3
def delta (d : ℕ) : ℝ := Real.sqrt ((d : ℝ)^2 + 8) - B
def base (d : ℕ) : ℝ := B + (B+eps) * ((d : ℝ)-2)
def R (d : ℕ) : ℝ := ((d : ℝ)-1)*((d : ℝ)-2)/2*Real.sqrt ((d : ℝ)^2+2) +
                       ((d : ℝ)-1)*Real.sqrt ((d : ℝ)^2+5)
variable {V : Type} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]
def leafN (v : V) := ((G.neighborFinset v).filter (fun x => G.degree x = 1)).card
def innerN (v : V) := (G.neighborFinset v).filter (fun x => 2 ≤ G.degree x)
def surplus (v : V) : ℝ := center G v + eps * (leafN G v : ℝ) -
    (if G.degree v = 1 then eps else 0) - base (G.degree v)
end TSO
