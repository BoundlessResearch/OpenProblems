import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
/-! CS-H-CI-0015. Exact recovery of independently rotated causal factors.
Bin Huang (@benny108), assisted by OpenAI Codex. -/
noncomputable section
namespace Boundless.Curated.CS_H_CI_0015
open Finset
variable {I R : Type} [Fintype I] [DecidableEq I] [Fintype R] [DecidableEq R]

abbrev Noise (R : Type) := R × Bool → Option Bool
abbrev Block (R : Type) := R → ℝ × ℝ

def val : Option Bool → ℝ
  | none => 0
  | some false => -1
  | some true => 1

def mass (p : ℝ) : Option Bool → ℝ
  | none => 1-p
  | some _ => p/2

def law (p : R × Bool → ℝ) (x : Noise R) := ∏ j, mass (p j) (x j)

def rotate (b : Bool) (u v : ℝ) : ℝ × ℝ :=
  if b then ((3*u-4*v)/5,(4*u+3*v)/5) else (u,v)

def see (b : Bool) (x : Noise R) : Block R :=
  fun r => rotate b (val (x (r,false))) (val (x (r,true)))

def data (θ : I → Bool) (x : I → Noise R) (i : I) := see (θ i) (x i)

def limit (p : I → R × Bool → ℝ) := ∏ i, (1 - (∏ j, (1-p i j))/2)

abbrev Mat (I : Type) := I × Bool → I × Bool → ℝ

def mixing (θ : I → Bool) (i j : I × Bool) : ℝ :=
  if i.1 = j.1 then
    let z := rotate (θ i.1) (if j.2 then 0 else 1) (if j.2 then 1 else 0)
    if i.2 then z.2 else z.1
  else 0

def near (M : Mat I) (θ : I → Bool) :=
  ∃ (σ : Equiv.Perm (I × Bool)) (s : I × Bool → ℝ), (∀ j, |s j| = 1) ∧
    ∀ i j, |M i j - s j * mixing θ i (σ j)| ≤ 1/12

variable {K : Type} [Fintype K]
open scoped Classical in
def accuracy (p : I → R × Bool → ℝ) (w : (I → Block R) → K → ℝ)
    (out : (I → Block R) → K → Mat I) (θ : I → Bool) :=
  ∑ x : I → Noise R, (∏ i, law (p i) (x i)) *
    ∑ k, if near (out (data θ x) k) θ then w (data θ x) k else 0

def possible (p : I → R × Bool → ℝ) (a : ℝ) :=
  ∃ (K : Type) (_inst : Fintype K) (w : (I → Block R) → K → ℝ)
      (out : (I → Block R) → K → Mat I),
    (∀ y k, 0 ≤ w y k) ∧ (∀ y, ∑ k, w y k = 1) ∧ ∀ θ, a ≤ accuracy p w out θ

/-- Exact sample-design threshold for recovering a linear causal mixing
matrix within entrywise error 1/12 after signed column permutation.
Each block contains two independent ternary roots. A zero activation
probability sets that factor to zero in the given sample. -/
def OpenProblem : Prop :=
  ∀ (I R : Type) [Fintype I] [DecidableEq I] [Fintype R] [DecidableEq R]
    (p : I → R × Bool → ℝ), (∀ i j, 0 ≤ p i j ∧ p i j ≤ 1) →
    ∀ a : ℝ, possible p a ↔ a ≤ limit p

end Boundless.Curated.CS_H_CI_0015
