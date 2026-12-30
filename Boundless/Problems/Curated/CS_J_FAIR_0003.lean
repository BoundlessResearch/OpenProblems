import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
/-! Fair OP-A8. Finite identification tests for causal fairness.
Bin Huang (@benny108), assisted by OpenAI Codex. -/
noncomputable section
namespace Boundless.Curated.CS_J_FAIR_0003
open Finset Polynomial
variable {V : Type} [AddCommGroup V] [Module ℝ V]

def degreeAtMost (f : V → ℝ) (d : ℕ) :=
  ∀ x v : V, ∃ p : Polynomial ℝ, p.natDegree ≤ d ∧ ∀ t : ℝ, f (x+t • v) = p.eval t

def point (b : V) (F : Finset V) (c : F → ℝ) := b + ∑ i : F, c i • i.val
def node (k d : ℕ) (i : Fin (d+1)) : ℝ := (i.val : ℝ)/((k:ℝ)*d+1)
def sample (b : V) (F : Finset V) (d : ℕ) (c : F → Fin (d+1)) :=
  point b F (fun i => node F.card d (c i))

def frame (S : Set V) (b : V) (F : Finset V) :=
  b ∈ S ∧ (∀ v ∈ F, b+v ∈ S) ∧ ∀ x ∈ S, x-b ∈ Submodule.span ℝ (F : Set V)

variable {T O : Type} [Fintype T]
abbrev Dist (T : Type) := T → ℝ
abbrev Pair (T : Type) := Bool → Dist T
def law (p : Dist T) := (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1
def obs (M : O → T → ℝ) (p : Dist T) (o : O) := ∑ i, p i*M o i
def pairs (K : Set (Dist T)) (M : O → T → ℝ) : Set (Pair T) :=
  {x | x false ∈ K ∧ x true ∈ K ∧ obs M (x false) = obs M (x true)}
def identified (K : Set (Dist T)) (M : O → T → ℝ) (Q : Dist T → ℝ) :=
  ∀ p ∈ K, ∀ q ∈ K, obs M p = obs M q → Q p = Q q

def check (N D : Dist T → ℝ) (b : Pair T) (F : Finset (Pair T)) (d : ℕ) :=
  ∀ c : F → Fin (d+1),
    let x := sample b F d c
    N (x false)*D (x true) = N (x true)*D (x false)

def expected (g : T → ℝ) (p : Dist T) := ∑ i, p i*g i

namespace Binary
abbrev Kind := Bool × Bool
def types (A : Set Kind) : Set (Dist Kind) :=
  {p | law p ∧ ∀ i ∉ A, p i = 0}

def readout (a : Bool) (i : Kind) : ℝ :=
  if (if a then i.2 else i.1) then 1 else 0

def alternating (g : Kind → ℝ) :=
  g (false,false)+g (true,true)-g (false,true)-g (true,false)

def flip (i : Kind) : ℝ := if i.1 = i.2 then 0 else 1

end Binary

variable {I : Type} [Fintype I]
def feature (φ : I → Dist T → ℝ) (c : I → ℝ) (p : Dist T) := ∑ i, c i*φ i p
def wedge (φ : I → Dist T → ℝ) (x : Pair T) (j : I × I) :=
  φ j.1 (x false)*φ j.2 (x true)-φ j.1 (x true)*φ j.2 (x false)

def certificate (K : Set (Dist T)) (M : O → T → ℝ) (φ : I → Dist T → ℝ)
    (Z : Finset (I × I → ℝ)) :=
  (Z : Set (I × I → ℝ)) ⊆ wedge φ '' pairs K M ∧
  Submodule.span ℝ (Z : Set (I × I → ℝ)) = Submodule.span ℝ (wedge φ '' pairs K M)

def passes (Z : Finset (I × I → ℝ)) (c d : I → ℝ) :=
  ∀ z ∈ Z, ∑ j : I × I, c j.1*d j.2*z j = 0

namespace Mediation
variable {H : Type} [Fintype H] [DecidableEq H]
abbrev Response (H : Type) := Bool × H → Bool
def success (q : Dist (Response H)) (a : Bool) (m : H) :=
  ∑ r, q r * (if r (a,m) then (1:ℝ) else 0)

def nested (p : Bool → Dist H) (q : Dist (Response H)) (a b : Bool) :=
  ∑ m, p b m * success q a m

def data (p : Bool → Dist H) (q : Dist (Response H)) (a : Bool) (m : H) :=
  p a m * success q a m

def known (p : Bool → Dist H) (a b : Bool) :=
  ∀ q q' : Dist (Response H), law q → law q' → data p q = data p q' →
    nested p q a b = nested p q' a b

end Mediation

/-- Classify numerical identification from observational moments.
K is the family of response-type laws permitted by the structural
assumptions. The first test permits nonconvex families. The second
uses interpolation for convex families. The last clauses classify
binary responses and nested means under independent disturbances. -/
def OpenProblem : Prop :=
  (∀ (T O I : Type) [Fintype T] [Fintype I] (K : Set (Dist T)) (M : O → T → ℝ)
    (φ : I → Dist T → ℝ), (∀ p ∈ K, law p) →
    (∃ Z, certificate K M φ Z ∧ Z.card ≤ Fintype.card I ^ 2) ∧
    ∀ Z, certificate K M φ Z → ∀ c d, (∀ p ∈ K, feature φ d p ≠ 0) →
      (identified K M (fun p => feature φ c p / feature φ d p) ↔ passes Z c d)) ∧
  (∀ (T O : Type) [Fintype T] (K : Set (Dist T)) (M : O → T → ℝ),
    (∀ p ∈ K, law p) → Convex ℝ K →
    (∀ b ∈ pairs K M, ∃ F, frame (pairs K M) b F ∧ F.card ≤ Module.finrank ℝ (Pair T)) ∧
    (∀ b F, frame (pairs K M) b F → ∀ N D a d, degreeAtMost N a → degreeAtMost D d →
      (∀ p ∈ K, D p ≠ 0) →
      (identified K M (fun p => N p / D p) ↔ check N D b F (a+d))) ∧
    (∀ g : T → ℝ, degreeAtMost (expected g) 1)) ∧
  (∀ A : Set Binary.Kind,
    (∀ g, identified (Binary.types A) Binary.readout (expected g) ↔
      (∃ i, i ∉ A) ∨ Binary.alternating g = 0) ∧
    (identified (Binary.types A) Binary.readout (expected Binary.flip) ↔ ∃ i, i ∉ A)) ∧
  (∀ (H : Type) [Fintype H] [DecidableEq H] (p : Bool → Dist H), (∀ a, law (p a)) →
    ∀ a b, Mediation.known p a b ↔ ∀ m, p a m = 0 → p b m = 0)

end Boundless.Curated.CS_J_FAIR_0003
