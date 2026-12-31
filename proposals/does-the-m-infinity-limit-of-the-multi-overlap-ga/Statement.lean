import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Basic.NNReal.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Analysis.Real.Sqrt
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.MeasurableSpace.Instances
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Order.LiminfLimsup
import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.ProductMeasure
import Mathlib.Tactic.NormNum

/-!
# DB979: Multi-Overlap Gap Property Threshold as the Algorithmic Threshold for the Symmetric Binary Perceptron

Source: David Gamarnik, Eren C. Kızıldağ, Will Perkins, and Changji Xu,
"Algorithms and Barriers in the Symmetric Binary Perceptron Model",
FOCS 2022, arXiv:2203.15667v1 [cs.CC] (29 Mar 2022), Abstract, Conjecture 1.6, and Conjecture 3.7.

In the Gaussian Symmetric Binary Perceptron (SBP) at density `α > 0` and margin `κ > 0`,
one draws `M = ⌊α n⌋` i.i.d. disorder vectors `X_1, ..., X_M ~ N(0, I_n)` and seeks a spin
configuration `σ ∈ {-1, +1}^n` satisfying `|⟨X_i, σ⟩| ≤ κ √n` for every `i ∈ {1, ..., M}`.
The satisfiability threshold is `α_c(κ) = -1 / log_2 P(|Z| ≤ κ)` (`Z ~ N(0, 1)`).

For `m ≥ 2`, the `m`-Overlap Gap Property (`m`-OGP) threshold `α_m^*(κ)` is the infimum of
densities `α ∈ [0, α_c(κ)]` for which there exist `0 < η < β < 1` such that with probability
tending to `1`, no `m`-tuple of SBP solutions has all pairwise normalized overlaps in `[β - η, β]`.
Setting `α_∞^*(κ) = lim_{m → ∞} α_m^*(κ) = inf_{m ≥ 2} α_m^*(κ)`, Conjecture 3.7 states that
for every `ε > 0` and sufficiently small `κ > 0`, `α_∞^*(κ)` sharply marks the polynomial-time
algorithmic threshold: no probabilistic polynomial-time search algorithm succeeds w.h.p. for
`α ∈ ((1 + ε) α_∞^*(κ), α_c(κ))`, whereas one exists for all `α ∈ (0, (1 - ε) α_∞^*(κ))`.
-/

namespace DriveCurated.Batch229.DB979

open scoped NNReal ENNReal

/-! ### Prefix-Free Natural Number Encoding for Binary Bit-Oracle Queries -/

/-- Self-delimiting binary encoding of a natural number:
    `0 ↦ [true]`, `n + 1 ↦ [false, bit] ++ enc((n+1)/2)`. -/
def encodeNatPF : ℕ → List Bool
  | 0 => [true]
  | n + 1 => false :: ((n + 1) % 2 == 1) :: encodeNatPF ((n + 1) / 2)
decreasing_by omega

/-- Decode a self-delimiting natural number from the front of a bit list. -/
def decodeNatPF : List Bool → Option (ℕ × List Bool)
  | true :: rest => some (0, rest)
  | false :: b :: rest =>
      match decodeNatPF rest with
      | some (q, tail) => some (2 * q + (if b then 1 else 0), tail)
      | none => none
  | _ => none

/-! ### Symmetric Binary Perceptron Model and `m`-OGP Threshold -/

/-- Spin embedding `{false, true} → {-1, 1}`. -/
def spin (b : Bool) : ℝ :=
  if b then 1 else -1

/-- Set of SBP solutions `σ ∈ {-1, +1}^n` for disorder matrix `X : Fin M → Fin n → ℝ`
    and margin `κ`: `|⟨X_i, σ⟩| ≤ κ √n` for every row `i`. -/
def SBPSolutions {M n : ℕ} (X : Fin M → Fin n → ℝ) (κ : ℝ) : Set (Fin n → Bool) :=
  { σ | ∀ i : Fin M, |∑ j : Fin n, X i j * spin (σ j)| ≤ κ * Real.sqrt (n : ℝ) }

/-- Normalized pairwise spin overlap `n⁻¹ ⟨σ, τ⟩`. -/
noncomputable def overlap {n : ℕ} (σ τ : Fin n → Bool) : ℝ :=
  (∑ j : Fin n, spin (σ j) * spin (τ j)) / (n : ℝ)

/-- Set `S_κ(β, η, m, α, {0})` of `m`-tuples of SBP solutions whose pairwise overlaps all lie
    in `[β - η, β]`. -/
def mOGPSet {M n : ℕ} (X : Fin M → Fin n → ℝ) (κ β η : ℝ) (m : ℕ) :
    Set (Fin m → Fin n → Bool) :=
  { tup |
    (∀ a : Fin m, tup a ∈ SBPSolutions X κ) ∧
    (∀ a b : Fin m, a ≠ b →
      β - η ≤ overlap (tup a) (tup b) ∧ overlap (tup a) (tup b) ≤ β) }

/-- Standard Gaussian `N(0, 1)` measure on `ℝ`. -/
noncomputable def stdGaussian : MeasureTheory.Measure ℝ :=
  ProbabilityTheory.gaussianReal 0 1

instance isProbabilityMeasure_stdGaussian :
    MeasureTheory.IsProbabilityMeasure stdGaussian :=
  ProbabilityTheory.instIsProbabilityMeasureGaussianReal 0 1

/-- Product measure on `M × n` disorder matrices with i.i.d. `N(0, 1)` entries. -/
noncomputable def disorderMeasure (M n : ℕ) :
    MeasureTheory.Measure (Fin M → Fin n → ℝ) :=
  MeasureTheory.Measure.pi (fun _ : Fin M =>
    MeasureTheory.Measure.pi (fun _ : Fin n => stdGaussian))

instance isProbabilityMeasure_disorderMeasure (M n : ℕ) :
    MeasureTheory.IsProbabilityMeasure (disorderMeasure M n) := by
  unfold disorderMeasure
  infer_instance

/-- Exact SBP satisfiability threshold `α_c(κ) = -1 / log_2 P(|Z| ≤ κ)` for `Z ~ N(0, 1)`. -/
noncomputable def alphaC (κ : ℝ) : ℝ :=
  -1 / Real.logb 2 (stdGaussian (Set.Icc (-κ) κ)).toReal

/-- `m`-OGP threshold `α_m^*(κ)` (eq. (8) of `arXiv:2203.15667v1`): infimum of densities
    `α ∈ [0, α_c(κ)]` where some band `[β - η, β]` (`0 < η < β < 1`) has empty `m`-OGP set
    with probability tending to `1`. -/
noncomputable def alphaMStar (κ : ℝ) (m : ℕ) : ℝ :=
  sInf { α : ℝ |
    0 ≤ α ∧ α ≤ alphaC κ ∧
    ∃ β η : ℝ, 0 < η ∧ η < β ∧ β < 1 ∧
      Filter.liminf
        (fun n : ℕ =>
          disorderMeasure (Nat.floor (α * (n : ℝ))) n
            { X | mOGPSet X κ β η m = ∅ })
        Filter.atTop = 1 }

/-- Asymptotic `m → ∞` limit `α_∞^*(κ) = inf_{m ≥ 2} α_m^*(κ)` (eq. (9) of `arXiv:2203.15667v1`). -/
noncomputable def alphaInfStar (κ : ℝ) : ℝ :=
  sInf (Set.range fun m : ℕ => alphaMStar κ (m + 2))

/-! ### Bit-Oracle Randomized Polynomial-Time Search Algorithms -/

section BitOracle

open Classical

/-- Bit-oracle access to real numbers: sign bit, integer binary bit, or fractional binary bit
    (`2^{-(bitIdx + 1)}` place). -/
noncomputable def realBit (r : ℝ) (isSign isFrac : Bool) (bitIdx : ℕ) : Bool :=
  if isSign then
    if r < 0 then true else false
  else
    let mag : ℝ := |r|
    if !isFrac then
      (Nat.floor mag / 2 ^ bitIdx) % 2 == 1
    else
      let frac : ℝ := mag - (Nat.floor mag : ℝ)
      (Nat.floor (frac * (2 : ℝ) ^ (bitIdx + 1))) % 2 == 1

/-- Canonical bit-oracle exposing binary bits of the disorder matrix `X : Fin M → Fin n → ℝ`. -/
noncomputable def matrixOracle {M n : ℕ} (X : Fin M → Fin n → ℝ) (q : List Bool) : Bool :=
  match q with
  | isSign :: isFrac :: rest =>
      match decodeNatPF rest with
      | some (i, rest1) =>
          match decodeNatPF rest1 with
          | some (j, rest2) =>
              match decodeNatPF rest2 with
              | some (bitIdx, _) =>
                  if hi : i < M then
                    if hj : j < n then
                      realBit (X ⟨i, hi⟩ ⟨j, hj⟩) isSign isFrac bitIdx
                    else false
                  else false
              | none => false
          | none => false
      | none => false
  | _ => false

end BitOracle

/-- Tape cell alphabet (`none` represents blank). -/
abbrev Cell := Option Bool

/-- Two-way infinite tape represented by cells left of the head (nearest first) and from the
    head rightward. -/
structure Tape where
  left : List Cell
  right : List Cell

/-- Read the symbol currently under the tape head. -/
def readHead (t : Tape) : Cell :=
  match t.right with
  | [] => none
  | c :: _ => c

/-- Write `write` under the head and move one cell left or right. -/
def moveTape (t : Tape) (write : Cell) (goRight : Bool) : Tape :=
  if goRight then ⟨write :: t.left, t.right.tail⟩
  else
    let c := match t.left with
      | [] => none
      | a :: _ => a
    ⟨t.left.tail, c :: write :: t.right.tail⟩

/-- Initial work tape holding input `x` with head on its first symbol. -/
def initTape (x : List Bool) : Tape :=
  ⟨[], x.map some⟩

/-- Extract the written query string from the query tape. -/
def extractQuery (t : Tape) : List Bool :=
  (t.left.reverse ++ t.right).filterMap id

/-- Instruction of a two-tape randomized oracle Turing machine with `q + 1` control states. -/
inductive SearchInstr (q : ℕ) where
  | halt
  | step (next : Fin (q + 1)) (workWrite : Cell) (workRight : Bool)
      (queryWrite : Cell) (queryRight : Bool)
  | askOracle (ifTrue ifFalse : Fin (q + 1))

/-- Finite transition table receiving control state, work cell, query cell, and fresh coin bit. -/
abbrev SearchTable (q : ℕ) :=
  Fin (q + 1) → Cell → Cell → Bool → SearchInstr q

/-- Read bit `idx` rightward from the output tape (defaulting blank cells to `false`). -/
def readTapeBit (cs : List Cell) (idx : ℕ) : Bool :=
  match cs[idx]? with
  | some (some b) => b
  | _ => false

/-- Extract an `n`-bit spin vector `σ : Fin n → Bool` from the work tape. -/
def extractSpinVec (n : ℕ) (work : Tape) : Fin n → Bool :=
  fun j => readTapeBit work.right j.val

/-- Execute a bit-oracle randomized TM for up to `fuel` steps, returning `none` if `fuel`
    expires before `.halt`. -/
def runSearchTM {q : ℕ} (T : SearchTable q) (oracle : List Bool → Bool) (coins : ℕ → Bool)
    (n : ℕ) : ℕ → Fin (q + 1) → Tape → Tape → Option (Fin n → Bool)
  | 0, _, _, _ => none
  | fuel + 1, st, work, query =>
      match T st (readHead work) (readHead query) (coins fuel) with
      | .halt => some (extractSpinVec n work)
      | .step next ww wr qw qr =>
          runSearchTM T oracle coins n fuel next (moveTape work ww wr) (moveTape query qw qr)
      | .askOracle ifTrue ifFalse =>
          let next := if oracle (extractQuery query) then ifTrue else ifFalse
          runSearchTM T oracle coins n fuel next work ⟨[], []⟩

/-- Standard polynomial step bound `c * (n + 1) ^ p`. -/
def polyBound (c p n : ℕ) : ℕ :=
  c * (n + 1) ^ p

/-- A uniform probabilistic polynomial-time bit-oracle search algorithm for SBP. -/
structure SBPSearchAlg where
  states : ℕ
  coeff : ℕ
  deg : ℕ
  table : SearchTable states

/-- Execute `alg` on input `(n, M)` with bit-oracle access to `X` and coin stream `coins`. -/
noncomputable def runSBPAlg {M n : ℕ} (alg : SBPSearchAlg)
    (X : Fin M → Fin n → ℝ) (coins : ℕ → Bool) : Option (Fin n → Bool) :=
  runSearchTM alg.table (matrixOracle X) coins n
    (polyBound alg.coeff alg.deg n) 0
    (initTape (encodeNatPF n ++ encodeNatPF M)) ⟨[], []⟩

/-- Fair Bernoulli coin measure on `Bool`. -/
noncomputable def coinMeasure : MeasureTheory.Measure Bool :=
  ProbabilityTheory.bernoulliMeasure true false ⟨1 / 2, by norm_num, by norm_num⟩

instance isProbabilityMeasure_coinMeasure :
    MeasureTheory.IsProbabilityMeasure coinMeasure := by
  unfold coinMeasure
  infer_instance

/-- Infinite fair-coin product measure on `ℕ → Bool`. -/
noncomputable def coinStreamMeasure : MeasureTheory.Measure (ℕ → Bool) :=
  MeasureTheory.Measure.infinitePi (fun _ : ℕ => coinMeasure)

instance isProbabilityMeasure_coinStreamMeasure :
    MeasureTheory.IsProbabilityMeasure coinStreamMeasure := by
  unfold coinStreamMeasure
  infer_instance

/-- Joint probability measure over `(X, coins)` at dimensions `(M, n)`. -/
noncomputable def sbpInstanceMeasure (M n : ℕ) :
    MeasureTheory.Measure ((Fin M → Fin n → ℝ) × (ℕ → Bool)) :=
  (disorderMeasure M n).prod coinStreamMeasure

instance isProbabilityMeasure_sbpInstanceMeasure (M n : ℕ) :
    MeasureTheory.IsProbabilityMeasure (sbpInstanceMeasure M n) := by
  unfold sbpInstanceMeasure
  infer_instance

/-- Probability that `alg` outputs a valid SBP solution at dimension `n`, density `α`,
    and margin `κ`. -/
noncomputable def searchSuccessProb (alg : SBPSearchAlg) (α κ : ℝ) (n : ℕ) : ℝ≥0∞ :=
  let M := Nat.floor (α * (n : ℝ))
  sbpInstanceMeasure M n
    { ω | ∃ σ : Fin n → Bool,
        runSBPAlg alg ω.1 ω.2 = some σ ∧ σ ∈ SBPSolutions ω.1 κ }

/-- Algorithm `alg` succeeds with high probability (`→ 1` as `n → ∞`) at `(α, κ)`. -/
def SucceedsWHP (alg : SBPSearchAlg) (α κ : ℝ) : Prop :=
  Filter.Tendsto (searchSuccessProb alg α κ) Filter.atTop (nhds 1)

/-- **Open Problem DB979** (Gamarnik, Kızıldağ, Perkins & Xu, FOCS 2022, `arXiv:2203.15667v1`,
    Abstract & Conjecture 3.7):
    For every `ε > 0`, there exists `κ^* > 0` such that for every `κ ∈ (0, κ^*]`:
    (1) for every `α ∈ ((1 + ε) α_∞^*(κ), α_c(κ))`, no polynomial-time search algorithm
        finds an SBP solution w.h.p.; and
    (2) for every `α ∈ (0, (1 - ε) α_∞^*(κ))`, there exists a polynomial-time search
        algorithm finding an SBP solution w.h.p. -/
def SBPOGPAlgorithmicThreshold : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∃ κStar : ℝ, 0 < κStar ∧
      ∀ κ : ℝ, 0 < κ → κ ≤ κStar →
        (∀ α : ℝ, (1 + ε) * alphaInfStar κ < α → α < alphaC κ →
          ¬ ∃ alg : SBPSearchAlg, SucceedsWHP alg α κ) ∧
        (∀ α : ℝ, 0 < α → α < (1 - ε) * alphaInfStar κ →
          ∃ alg : SBPSearchAlg, SucceedsWHP alg α κ)

/-! ### Sanity Theorems -/

/-- Sanity check 1: Normalized self-overlap of any spin vector in dimension `n ≥ 1` equals `1`. -/
theorem sanity_overlap_self {n : ℕ} (hn : 1 ≤ n) (σ : Fin n → Bool) :
    overlap σ σ = 1 := by
  unfold overlap
  have hsum : ∑ j : Fin n, spin (σ j) * spin (σ j) = (n : ℝ) := by
    have h1 : ∀ j ∈ (Finset.univ : Finset (Fin n)), spin (σ j) * spin (σ j) = (1 : ℝ) := by
      intro j _
      cases σ j <;> norm_num [spin]
    rw [Finset.sum_eq_card_nsmul h1, Finset.card_fin, nsmul_eq_mul, mul_one]
  rw [hsum]
  have hne : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  exact div_self hne

/-- Sanity check 2: Search success probability is always bounded above by `1`. -/
theorem sanity_searchSuccessProb_le_one (alg : SBPSearchAlg) (α κ : ℝ) (n : ℕ) :
    searchSuccessProb alg α κ n ≤ 1 := by
  unfold searchSuccessProb
  exact MeasureTheory.prob_le_one

/-- Concrete zero-fuel algorithm (`coeff = 0`) used as a baseline. -/
def zeroFuelAlg : SBPSearchAlg where
  states := 0
  coeff := 0
  deg := 0
  table _ _ _ _ := .halt

/-- Sanity check 3: The zero-fuel algorithm has success probability `0`. -/
theorem sanity_zeroFuelAlg_prob_zero (α κ : ℝ) (n : ℕ) :
    searchSuccessProb zeroFuelAlg α κ n = 0 := by
  have hnone : ∀ (M : ℕ) (X : Fin M → Fin n → ℝ) (coins : ℕ → Bool),
      runSBPAlg zeroFuelAlg X coins = none := by
    intro M X coins
    unfold runSBPAlg polyBound zeroFuelAlg
    simp [runSearchTM]
  unfold searchSuccessProb
  dsimp only
  have hempty :
      { ω : (Fin (Nat.floor (α * (n : ℝ))) → Fin n → ℝ) × (ℕ → Bool) |
          ∃ σ : Fin n → Bool,
            runSBPAlg zeroFuelAlg ω.1 ω.2 = some σ ∧ σ ∈ SBPSolutions ω.1 κ } = ∅ := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
    intro σ h _
    rw [hnone] at h
    cases h
  rw [hempty, MeasureTheory.measure_empty]

end DriveCurated.Batch229.DB979
