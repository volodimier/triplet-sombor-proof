module

public import Triplet.Imports

@[expose] public section

noncomputable section
namespace TSO
open Finset SimpleGraph
variable {V : Type} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

def Tri (a b c : V) : Prop := G.Adj a b ∧ G.Adj b c ∧ G.Adj c a
def NoTri : Prop := ∀ a b c : V, ¬ Tri G a b c

def wt (a b c : V) : ℝ :=
  Real.sqrt ((G.degree a : ℝ)^2 + (G.degree b : ℝ)^2 + (G.degree c : ℝ)^2)

def center (v : V) : ℝ :=
  (∑ x ∈ G.neighborFinset v, ∑ y ∈ (G.neighborFinset v).erase x, wt G v x y) / 2

def raw : ℝ := ∑ v : V, center G v

def triangles : Finset (Finset V) := by
  classical
  exact univ.filter (fun s => ∃ a b c, Tri G a b c ∧ s = {a,b,c})

def correction : ℝ := ∑ s ∈ triangles G, 2 * Real.sqrt (∑ x ∈ s, (G.degree x : ℝ)^2)

/-- Each open two-edge path occurs at its single centre, and each triangle
    occurs at all three centres. Remove two copies of each triangle. -/
def score : ℝ := raw G - correction G

theorem score_of_noTri (h : NoTri G) : score G = raw G := by
  classical
  have he : triangles G = ∅ := by
    ext s
    simp [triangles, show ∀ a b c, ¬Tri G a b c from h]
  simp [score, correction, he]
end TSO
