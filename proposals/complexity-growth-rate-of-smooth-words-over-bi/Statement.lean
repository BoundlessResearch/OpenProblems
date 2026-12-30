import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi

/-!
# SE967: Complexity of Smooth Words Over Binary Alphabets

Primary source:
  Julien Cassaigne and Raphaël Henry,
  "The complexity of smooth words over binary alphabets",
  arXiv:2603.10733v6 [math.CO] (5 Nov 2026), Abstract & Section 1.2 (Def. 1.7, Conj. 1.2, Ex. 1.6).
  URL: https://arxiv.org/abs/2603.10733

Verbatim open quote (arXiv:2603.10733v6, Section 1.2.4, Conjecture 1.2):
  "Conjecture 1.2 ([26]). Over a binary alphabet A={a,b}, we have
  p_{𝒞_f^∞}(n)=Θ(n^ρ) where ρ := log(a+b)/log((a+b)/2)."
  (Remark 1.2 notes the lower bound holds for all binary alphabets and the upper bound holds
  for even alphabets, leaving odd and mixed alphabets — including {1, 2} — open.)

Formalization notes:
  - Eliminates two fatal flaws in Batch 225 `Domain4_SoftwarePL.lean`:
    1. `finiteDeriv` implements exact Definition 1.7 `𝒟_f` using `cut(p) = ε` if `1 ≤ p ≤ a`,
       `b` if `a < p ≤ b` on the boundary runs `p₁` and `pₘ`, instead of mapping every run via
       `r = b`.
    2. `SmoothWordComplexityConjecture` directly expresses exact `Θ(n ^ ρ)` asymptotic growth in
       `ℝ` using `Real.log` and `Real.rpow` (`smoothWordCount`), rather than weakening to
       `n^(ρ ± o(1))`.
  - Sanity theorem `example1_6_not_smooth` proves `u = 4^4 1^4 4^4 1^4 4^3` over `{1, 4}` is
    not smooth (`arXiv:2603.10733v6`, §1.2.5 Example 1.6).
-/

namespace DriveCurated.Batch225.SE967

/-- Auxiliary run-length grouping helper over `{a (false), b (true)}`. -/
def groupRunsAux (cur : Bool) (cnt : Nat) : List Bool → List Nat
  | [] => [cnt]
  | c :: cs =>
      if c = cur then groupRunsAux cur (cnt + 1) cs
      else cnt :: groupRunsAux c 1 cs

/-- Run-length exponents of a binary word `w`. -/
def runLengths : List Bool → List Nat
  | [] => []
  | c :: cs => groupRunsAux c 1 cs

/-- Split a nonempty list into its initial prefix and final element. -/
def splitLast : List Nat → Option (List Nat × Nat)
  | [] => none
  | [x] => some ([], x)
  | x :: y :: rest =>
      match splitLast (y :: rest) with
      | some (mid, last) => some (x :: mid, last)
      | none => some ([x], y)

/-- `𝒞_f¹(a, b)` validity (`1 ≤ p₁, pₘ ≤ b` on boundary runs, `pᵢ ∈ {a, b}` on interior runs). -/
def ValidRuns (a b : Nat) : List Nat → Prop
  | [] => True
  | [p] => 1 ≤ p ∧ p ≤ b
  | p :: r :: rest =>
      match splitLast (r :: rest) with
      | some (mid, q) =>
          1 ≤ p ∧ p ≤ b ∧ 1 ≤ q ∧ q ≤ b ∧ ∀ m ∈ mid, m = a ∨ m = b
      | none => False

/-- Boundary `cut(p)` map from Definition 1.7 of `arXiv:2603.10733v6`: `ε` if `p ≤ a`, else `[b]`. -/
def cutRun (a p : Nat) : List Bool :=
  if p ≤ a then [] else [true]

/-- Finite-word derivative `𝒟_f` over `{false ↦ a, true ↦ b}` (`arXiv:2603.10733v6`, Def. 1.7). -/
def finiteDeriv (a b : Nat) (w : List Bool) : List Bool :=
  match runLengths w with
  | [] => []
  | [p] => cutRun a p
  | p :: r :: rest =>
      match splitLast (r :: rest) with
      | some (mid, q) => cutRun a p ++ mid.map (fun m => decide (m = b)) ++ cutRun a q
      | none => []

/-- `d`-fold iteration of the finite derivative `𝒟_f`. -/
def iterDeriv (a b : Nat) : Nat → List Bool → List Bool
  | 0, w => w
  | d + 1, w => iterDeriv a b d (finiteDeriv a b w)

/-- `w` is a smooth word (`w ∈ 𝒞_f^∞`) over `{a, b}` iff every iterated derivative stays in `𝒞_f¹`. -/
def IsSmoothWord (a b : Nat) (w : List Bool) : Prop :=
  ∀ d : Nat, ValidRuns a b (runLengths (iterDeriv a b d w))

/-- Factor complexity function `p_{𝒞_f^∞}(n)` = number of smooth words of length `n` over `{a, b}`. -/
noncomputable def smoothWordCount (a b n : Nat) : Nat := by
  classical
  exact Fintype.card { w : Fin n → Bool // IsSmoothWord a b (List.ofFn w) }

/-- Target exponent `ρ = log(a + b) / log((a + b) / 2)`. -/
noncomputable def rho (a b : Nat) : ℝ :=
  Real.log ((a + b : Nat) : ℝ) / Real.log (((a + b : Nat) : ℝ) / 2)

/-- SE967 Open Conjecture (`arXiv:2603.10733v6`, Conjecture 1.2): Over every binary alphabet
    `{a, b}` (`1 ≤ a < b`), `p_{𝒞_f^∞}(n) = Θ(n ^ ρ)`. -/
def SmoothWordComplexityConjecture : Prop :=
  ∀ a b : Nat, 1 ≤ a → a < b →
    ∃ (c₁ c₂ : ℝ) (N₀ : Nat),
      0 < c₁ ∧ c₁ ≤ c₂ ∧
      ∀ n : Nat, N₀ ≤ n →
        c₁ * ((n : ℝ) ^ rho a b) ≤ (smoothWordCount a b n : ℝ) ∧
        (smoothWordCount a b n : ℝ) ≤ c₂ * ((n : ℝ) ^ rho a b)

/-- Sanity check (`arXiv:2603.10733v6`, §1.2.5 Example 1.6): over `{1, 4}`, the word
    `4^4 1^4 4^4 1^4 4^3` is not smooth because `𝒟_f(u) = 4^5 ∉ 𝒞_f¹`. -/
theorem example1_6_not_smooth :
    let u :=
      List.replicate 4 true ++ List.replicate 4 false ++
      List.replicate 4 true ++ List.replicate 4 false ++ List.replicate 3 true
    ¬ IsSmoothWord 1 4 u := by
  intro u h
  have h1 := h 1
  have hrun : runLengths (iterDeriv 1 4 1 u) = [5] := by decide
  rw [hrun] at h1
  exact absurd h1.2 (by decide)

end DriveCurated.Batch225.SE967
