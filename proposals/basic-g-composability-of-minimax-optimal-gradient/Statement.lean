import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Fin.Basic
import Mathlib.Data.List.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# DB1011 — Basic `g`-Composability of Minimax-Optimal Gradient-Norm Stepsize Schedules

Source: Benjamin Grimmer, Kevin Shu, and Alex L. Wang (2025),
"Composing Optimized Stepsize Schedules for Gradient Descent" (`arXiv:2410.16249v2`),
Section 4, Conjecture 2 (`conj:strong-g-minimax-descripiton`).

Verbatim quote (`flat.tex`, Section 4, Conjecture 2):
  "For each $n$, every minimax optimal stepsize schedule solving
  $\min_{h \in \mathbb{R}^n} \max_{(f,x_0)\in \mathfrak{F}_{1,\delta}} \frac{1}{2}\|\nabla f(x_n)\|^2$,
  is basic and g-composable, where $\mathfrak{F}_{1,\delta}$ is the set of all problem instances
  $(f,x_0)$ defined by a $1$-smooth convex $f$ and initialization $x_0$ having suboptimality
  $f(x_0)-f(x_\star)$ at most $\delta$."

Formalization notes:
  - Uses standard Mathlib `ℝ` (`Fin d → ℝ`, `Real.sqrt`) directly, removing the unconstrained
    `OrderedFieldModel` and free `ComposableAlgebra` parameters from Batch 240
    `Domain5_DatabasesDMIR.lean`.
  - Encodes the exact closed-form `s`-join and `g`-join step and rate recurrences from
    Definitions 2 and 3 of `arXiv:2410.16249v2`:
    `sJoinStep α β = 1 + (√(α² + 6αβ + β²) - (α + β)) / (2αβ)`,
    `sJoinRate α β = (2αβ) / (α + β + √(α² + 6αβ + β²))`,
    `gJoinStep β α = 1 + (√(α² + 8αβ) - α) / (4αβ)`,
    `gJoinRate β α = (2αβ) / (α + 4β + √(α² + 8αβ))`.
  - Uses the standard Baillon–Haddad cocoercivity characterization of `1`-smooth convex
    functions on `ℝ^d` with minimizer `xStar` (`grad xStar = 0`, `val x0 - val xStar ≤ δ`).
  - Sanity witness `db1011_sanity_witness` proves `BasicGComposable [] 1`, evaluates the
    1-step basic `g`-join `[3 / 2]` (`BasicGComposable [3 / 2] (1 / 4)`), and verifies its
    exact worst-case rate `1 / 4` on `f(x) = (1/2) x₀²` with `δ = 1 / 2`.
-/

namespace DriveCurated.Batch240.DB1011

/-- Euclidean inner product on `ℝ^d`. -/
def dotR : (d : Nat) → (Fin d → ℝ) → (Fin d → ℝ) → ℝ
  | 0, _, _ => 0
  | _ + 1, x, y => x 0 * y 0 + dotR _ (fun i => x i.succ) (fun i => y i.succ)

private lemma dotR_one (x y : Fin 1 → ℝ) : dotR 1 x y = x 0 * y 0 := by
  change x 0 * y 0 + 0 = x 0 * y 0
  ring

/-- Squared Euclidean norm `‖x‖²` on `ℝ^d`. -/
def normSqR (d : Nat) (x : Fin d → ℝ) : ℝ :=
  dotR d x x

/-- Vector difference `x - y` on `ℝ^d`. -/
def vecSubR {d : Nat} (x y : Fin d → ℝ) : Fin d → ℝ :=
  fun i => x i - y i

/-- Scalar multiplication `c • x` on `ℝ^d`. -/
def vecScaleR {d : Nat} (c : ℝ) (x : Fin d → ℝ) : Fin d → ℝ :=
  fun i => c * x i

/-- A `1`-smooth convex function `f : ℝ^d → ℝ` with minimizer `xStar` (`∇f(xStar) = 0`) and
initialization `x0` satisfying `f(x0) - f(xStar) ≤ delta`, characterized via Baillon–Haddad
cocoercivity. -/
structure SmoothConvexInstance (d : Nat) (delta : ℝ) where
  val : (Fin d → ℝ) → ℝ
  grad : (Fin d → ℝ) → (Fin d → ℝ)
  x0 : Fin d → ℝ
  xStar : Fin d → ℝ
  opt_grad : grad xStar = fun _ => 0
  init_gap : val x0 - val xStar ≤ delta
  cocoercive : ∀ x y,
    dotR d (grad y) (vecSubR x y) + normSqR d (vecSubR (grad x) (grad y)) / 2 ≤ val x - val y

/-- Executes gradient descent `x_{k+1} = x_k - h_k ∇f(x_k)` along stepsize schedule `h`. -/
noncomputable def runGD {d : Nat} (grad : (Fin d → ℝ) → (Fin d → ℝ)) :
    List ℝ → (Fin d → ℝ) → (Fin d → ℝ)
  | [], x => x
  | step :: rest, x => runGD grad rest (vecSubR x (vecScaleR step (grad x)))

/-- Exact `s`-join middle stepsize `μ = 1 + (√(α² + 6αβ + β²) - (α + β)) / (2αβ)`
(Definition 3 of `arXiv:2410.16249v2`). -/
noncomputable def sJoinStep (α β : ℝ) : ℝ :=
  1 + (Real.sqrt (α ^ 2 + 6 * α * β + β ^ 2) - (α + β)) / (2 * α * β)

/-- Exact `s`-join combined rate `(2αβ) / (α + β + √(α² + 6αβ + β²))`. -/
noncomputable def sJoinRate (α β : ℝ) : ℝ :=
  (2 * α * β) / (α + β + Real.sqrt (α ^ 2 + 6 * α * β + β ^ 2))

/-- Exact `g`-join middle stepsize `μ = 1 + (√(α² + 8αβ) - α) / (4αβ)` for `b ◁ a`
(Definition 2 of `arXiv:2410.16249v2`). -/
noncomputable def gJoinStep (β α : ℝ) : ℝ :=
  1 + (Real.sqrt (α ^ 2 + 8 * α * β) - α) / (4 * α * β)

/-- Exact `g`-join combined rate `β ◁ α = (2αβ) / (α + 4β + √(α² + 8αβ))`. -/
noncomputable def gJoinRate (β α : ℝ) : ℝ :=
  (2 * α * β) / (α + 4 * β + Real.sqrt (α ^ 2 + 8 * α * β))

/-- Inductive family of basic `s`-composable schedules generated from the empty schedule `[]`
(rate `1`) via `a ⋈ b = a ++ [sJoinStep α β] ++ b`. -/
inductive BasicSComposable : List ℝ → ℝ → Prop where
  | empty : BasicSComposable [] 1
  | join (a b : List ℝ) (α β : ℝ) :
      BasicSComposable a α →
      BasicSComposable b β →
      BasicSComposable (a ++ [sJoinStep α β] ++ b) (sJoinRate α β)

/-- Inductive family of basic `g`-composable schedules generated from `[]` (rate `1`) via
`b ◁ a = b ++ [gJoinStep β α] ++ a`. -/
inductive BasicGComposable : List ℝ → ℝ → Prop where
  | empty : BasicGComposable [] 1
  | join (b a : List ℝ) (β α : ℝ) :
      BasicGComposable b β →
      BasicSComposable a α →
      BasicGComposable (b ++ [gJoinStep β α] ++ a) (gJoinRate β α)

/-- `h ∈ ℝ^n` is minimax optimal for minimizing worst-case `1/2 ‖∇f(x_n)‖²` over all
`1`-smooth convex instances `(f, x_0) ∈ F_{1, δ}` across all dimensions `d ≥ 1`. -/
def IsMinimaxOptimalGradNorm (n : Nat) (delta : ℝ) (h : List ℝ) : Prop :=
  h.length = n ∧
  ∀ (h' : List ℝ) (M : ℝ), h'.length = n →
    (∀ (d : Nat), 1 ≤ d → ∀ (inst : SmoothConvexInstance d delta),
      normSqR d (inst.grad (runGD inst.grad h' inst.x0)) / 2 ≤ M) →
    (∀ (d : Nat), 1 ≤ d → ∀ (inst : SmoothConvexInstance d delta),
      normSqR d (inst.grad (runGD inst.grad h inst.x0)) / 2 ≤ M)

/--
**Open Problem (`arXiv:2410.16249v2`, Section 4, Conjecture 2):**
For every step horizon `n` and initial suboptimality bound `δ > 0`, every minimax-optimal
stepsize schedule `h ∈ ℝ^n` minimizing `max_{(f, x_0) ∈ F_{1, δ}} (1/2) ‖∇f(x_n)‖²` is
basic and `g`-composable.
-/
def MinimaxGradNormBasicGComposable : Prop :=
  ∀ (n : Nat) (delta : ℝ) (h : List ℝ),
    0 < delta →
    IsMinimaxOptimalGradNorm n delta h →
    ∃ η : ℝ, BasicGComposable h η

private noncomputable def quadInst : SmoothConvexInstance 1 (1 / 2) where
  val x := (x 0) ^ 2 / 2
  grad x := x
  x0 := fun _ => 1
  xStar := fun _ => 0
  opt_grad := rfl
  init_gap := by norm_num
  cocoercive := by
    intro x y
    simp only [dotR_one, normSqR, vecSubR]
    linarith [show y 0 * (x 0 - y 0) + (x 0 - y 0) * (x 0 - y 0) / 2 = x 0 ^ 2 / 2 - y 0 ^ 2 / 2 by ring]

/-- Sanity witness for DB1011: `[]` is basic `g`-composable with rate `1`, the 1-step `g`-join
`[] ◁ []` evaluates exactly to `[3 / 2]` with rate `1 / 4`, and running `GD` on `[3 / 2]`
attains `(1/2) ‖∇f(x₁)‖² = (1/4) δ` on the 1D quadratic instance `f(x) = x²/2`. -/
theorem db1011_sanity_witness :
    BasicGComposable [] 1 ∧
    BasicGComposable [3 / 2] (1 / 4) ∧
    normSqR 1 (quadInst.grad (runGD quadInst.grad [3 / 2] quadInst.x0)) / 2 = (1 / 4) * (1 / 2) := by
  have hsqrt9 : Real.sqrt ((1 : ℝ) ^ 2 + 8 * 1 * 1) = 3 := by
    rw [show (1 : ℝ) ^ 2 + 8 * 1 * 1 = 3 ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  have hstep : gJoinStep 1 1 = 3 / 2 := by
    dsimp [gJoinStep]
    rw [hsqrt9]
    norm_num
  have hrate : gJoinRate 1 1 = 1 / 4 := by
    dsimp [gJoinRate]
    rw [hsqrt9]
    norm_num
  have hjoin : BasicGComposable ([] ++ [gJoinStep 1 1] ++ []) (gJoinRate 1 1) :=
    BasicGComposable.join [] [] 1 1 BasicGComposable.empty BasicSComposable.empty
  rw [hstep, hrate] at hjoin
  have hjoin' : BasicGComposable [3 / 2] (1 / 4) := hjoin
  refine ⟨BasicGComposable.empty, hjoin', ?_⟩
  simp only [runGD, quadInst, vecSubR, vecScaleR, normSqR, dotR_one]
  norm_num

end DriveCurated.Batch240.DB1011
