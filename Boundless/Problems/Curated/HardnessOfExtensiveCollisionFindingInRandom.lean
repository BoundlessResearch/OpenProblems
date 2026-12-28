import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Algebra.Ring.Parity
import Mathlib.Basic.NNReal.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.MeasurableSpace.Instances
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Probability.ConditionalProbability
import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.ProductMeasure
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# TC1122: Hardness of Extensive Collision Finding in Randomized Oscillating Single-Layer Neural Nets

Primary source:
  Marco Benedetti, Andrej Bogdanov, Enrico M. Malatesta, Marc Mézard, Gianmarco Perrupato,
  Alon Rosen, Nikolaj I. Schwartzbach, and Riccardo Zecchina,
  "Collision Resistance of Single-Layer Neural Nets",
  arXiv:2606.03807v1 [cs.CR] (2 Jun 2026); concurrently IACR ePrint 2026/1143.
  URL: https://arxiv.org/abs/2606.03807

Verbatim open quote (Section 1.2, Conjecture 1.4):
  "For fixed constants K ∈ ℕ, κ > 0, and δ > 0, there exists a threshold α_⋆ < 1 such that
  for all α ≥ α_⋆, no polynomial-time algorithm can find a δ-extensive collision with
  non-negligible probability. We leave confirming this conjecture, or finding algorithmic
  counterexamples, as an open direction for future work."

Formalization notes:
  - Matrix `A : Fin m → Fin n → ℝ` has i.i.d. entries distributed as `gaussianReal 0 (1 / n)`
    under `gaussianMatrixMeasure m n`.
  - Thresholds `t : Fin m → Fin K → ℝ` (for odd `K ≥ 1`) have i.i.d. entries distributed
    uniformly on `[-κ, κ]` (`ProbabilityTheory.cond MeasureTheory.volume (Set.Icc (-κ) κ)`)
    under `thresholdMatrixMeasure m K κ`.
  - Random coins `coins : ℕ → Bool` are distributed under `MeasureTheory.Measure.infinitePi` of
    fair Bernoulli coins.
  - Row activation is `oscAct t i u = ∏ j : Fin K, signReal (u - t i j)` with `sign(0) = 1`,
    and `IsDeltaExtensiveCollision A t δ x y` captures `φ(Ax) = φ(Ay)` together with
    `|x^T y| ≤ (1 - δ) * n` over `spin b ∈ {-1, 1}`.
  - Randomized PPT adversaries (`CollisionAdversary`) run a finite-state two-tape bit-oracle
    Turing machine (`runAdvTM`) within `polyBound coeff deg n` steps, accessing binary bits of
    `(A, t)` via prefix-free oracle queries (`realOracle` / `encodeNatPF`) and outputting
    `(x, y) : (Fin n → Bool) × (Fin n → Bool)`.
-/

namespace DriveCurated.Batch216.TC1122

open scoped NNReal ENNReal

/-! ### Prefix-Free Natural Number Encoding for Binary Bit-Oracle Queries -/

/-- Self-delimiting binary encoding of a natural number: `0 ↦ [true]`, `n + 1 ↦ [false, bit] ++ enc((n+1)/2)`. -/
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

theorem decodeNatPF_encodeNatPF (k : ℕ) (rest : List Bool) :
    decodeNatPF (encodeNatPF k ++ rest) = some (k, rest) := by
  refine Nat.strong_induction_on k fun k ih => ?_
  cases k with
  | zero =>
      simp [encodeNatPF, decodeNatPF]
  | succ n =>
      have ihm := ih ((n + 1) / 2) (by omega)
      have heq : encodeNatPF (n + 1) ++ rest =
          false :: ((n + 1) % 2 == 1) :: (encodeNatPF ((n + 1) / 2) ++ rest) := by
        rw [encodeNatPF]
        rfl
      rw [heq, decodeNatPF, ihm]
      dsimp only
      by_cases hmod : (n + 1) % 2 = 1
      · simp [hmod]
        omega
      · have hmod0 : (n + 1) % 2 = 0 := by omega
        simp [hmod0]
        omega

/-! ### Oscillating Single-Layer Neural Network and Extensive Collisions -/

section NetworkModel

open Classical

/-- Sign function matching Section 3 convention `sign(0) = 1`. -/
noncomputable def signReal (z : ℝ) : ℝ :=
  if 0 ≤ z then 1 else -1

/-- Spin embedding `{false, true} → {-1, 1}`. -/
def spin (b : Bool) : ℝ :=
  if b then 1 else -1

/-- Randomized oscillating activation for neuron `i`: `∏_{j < K} sign(u - t_{ij})`. -/
noncomputable def oscAct {m K : ℕ} (t : Fin m → Fin K → ℝ) (i : Fin m) (u : ℝ) : ℝ :=
  ∏ j : Fin K, signReal (u - t i j)

/-- A pair `(x, y)` of binary inputs is a `δ`-extensive collision for `(A, t)` if
`φ(Ax) = φ(Ay)` coordinatewise and `|x^T y| ≤ (1 - δ) * n`. -/
def IsDeltaExtensiveCollision {m n K : ℕ}
    (A : Fin m → Fin n → ℝ) (t : Fin m → Fin K → ℝ) (δ : ℝ)
    (x y : Fin n → Bool) : Prop :=
  (∀ i : Fin m,
    oscAct t i (∑ j : Fin n, A i j * spin (x j)) =
      oscAct t i (∑ j : Fin n, A i j * spin (y j))) ∧
  |∑ j : Fin n, spin (x j) * spin (y j)| ≤ (1 - δ) * (n : ℝ)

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

/-- Canonical bit-oracle mapping query bitstrings to binary bits of matrix `A` and
thresholds `t`. -/
noncomputable def realOracle {m n K : ℕ}
    (A : Fin m → Fin n → ℝ) (t : Fin m → Fin K → ℝ) (q : List Bool) : Bool :=
  match q with
  | isThresh :: isSign :: isFrac :: rest =>
      match decodeNatPF rest with
      | some (i, rest1) =>
          match decodeNatPF rest1 with
          | some (j, rest2) =>
              match decodeNatPF rest2 with
              | some (bitIdx, _) =>
                  if !isThresh then
                    if hi : i < m then
                      if hj : j < n then
                        realBit (A ⟨i, hi⟩ ⟨j, hj⟩) isSign isFrac bitIdx
                      else false
                    else false
                  else
                    if hi : i < m then
                      if hj : j < K then
                        realBit (t ⟨i, hi⟩ ⟨j, hj⟩) isSign isFrac bitIdx
                      else false
                    else false
              | none => false
          | none => false
      | none => false
  | _ => false

end NetworkModel

/-! ### Randomized Polynomial-Time Bit-Oracle Adversaries -/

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
inductive AdvInstr (q : ℕ) where
  | halt
  | step (next : Fin (q + 1)) (workWrite : Cell) (workRight : Bool)
      (queryWrite : Cell) (queryRight : Bool)
  | askOracle (ifTrue ifFalse : Fin (q + 1))

/-- Finite transition table receiving control state, work cell, query cell, and fresh coin bit. -/
abbrev AdvTable (q : ℕ) :=
  Fin (q + 1) → Cell → Cell → Bool → AdvInstr q

/-- Read bit `idx` rightward from the output tape (defaulting blank cells to `false`). -/
def readTapeBit (cs : List Cell) (idx : ℕ) : Bool :=
  match cs[idx]? with
  | some (some b) => b
  | _ => false

/-- Extract the output pair `(x, y) ∈ {false, true}^n × {false, true}^n` from the work tape. -/
def extractCollisionPair (n : ℕ) (work : Tape) : (Fin n → Bool) × (Fin n → Bool) :=
  (fun j => readTapeBit work.right j.val,
   fun j => readTapeBit work.right (n + j.val))

/-- Execute a bit-oracle randomized TM for up to `fuel` steps, consuming a fresh coin `coins fuel`
at each step and returning `none` if `fuel` expires before `.halt`. -/
def runAdvTM {q : ℕ} (M : AdvTable q) (oracle : List Bool → Bool) (coins : ℕ → Bool)
    (n : ℕ) : ℕ → Fin (q + 1) → Tape → Tape → Option ((Fin n → Bool) × (Fin n → Bool))
  | 0, _, _, _ => none
  | fuel + 1, st, work, query =>
      match M st (readHead work) (readHead query) (coins fuel) with
      | .halt => some (extractCollisionPair n work)
      | .step next ww wr qw qr =>
          runAdvTM M oracle coins n fuel next (moveTape work ww wr) (moveTape query qw qr)
      | .askOracle ifTrue ifFalse =>
          let next := if oracle (extractQuery query) then ifTrue else ifFalse
          runAdvTM M oracle coins n fuel next work ⟨[], []⟩

/-- Standard polynomial step bound `c * (n + 1) ^ p`. -/
def polyBound (c p n : ℕ) : ℕ :=
  c * (n + 1) ^ p

/-- A uniform probabilistic polynomial-time bit-oracle collision-finding adversary. -/
structure CollisionAdversary where
  states : ℕ
  coeff : ℕ
  deg : ℕ
  table : AdvTable states

/-- Execute adversary `adv` on input `(n, m)` with bit-oracle access to `(A, t)` and random tape
`coins`. -/
noncomputable def runCollisionAdv {m n K : ℕ} (adv : CollisionAdversary)
    (A : Fin m → Fin n → ℝ) (t : Fin m → Fin K → ℝ) (coins : ℕ → Bool) :
    Option ((Fin n → Bool) × (Fin n → Bool)) :=
  runAdvTM adv.table (realOracle A t) coins n
    (polyBound adv.coeff adv.deg n) 0
    (initTape (encodeNatPF n ++ encodeNatPF m)) ⟨[], []⟩

/-! ### Joint Probability Measure and Open Hardness Conjecture -/

/-- Centered Gaussian entry measure `N(0, 1 / n)`. -/
noncomputable def gaussianEntryMeasure (n : ℕ) : MeasureTheory.Measure ℝ :=
  ProbabilityTheory.gaussianReal 0 ⟨1 / (n : ℝ), div_nonneg zero_le_one (Nat.cast_nonneg n)⟩

instance isProbabilityMeasure_gaussianEntryMeasure (n : ℕ) :
    MeasureTheory.IsProbabilityMeasure (gaussianEntryMeasure n) :=
  ProbabilityTheory.instIsProbabilityMeasureGaussianReal 0 _

/-- Product measure on `m × n` weight matrices with i.i.d. `N(0, 1 / n)` entries. -/
noncomputable def gaussianMatrixMeasure (m n : ℕ) :
    MeasureTheory.Measure (Fin m → Fin n → ℝ) :=
  MeasureTheory.Measure.pi (fun _ : Fin m =>
    MeasureTheory.Measure.pi (fun _ : Fin n => gaussianEntryMeasure n))

instance isProbabilityMeasure_gaussianMatrixMeasure (m n : ℕ) :
    MeasureTheory.IsProbabilityMeasure (gaussianMatrixMeasure m n) := by
  unfold gaussianMatrixMeasure
  infer_instance

/-- Continuous uniform probability distribution on `[-κ, κ]` (`volume[|Icc (-κ) κ]`). -/
noncomputable def uniformIccMeasure (κ : ℝ) : MeasureTheory.Measure ℝ :=
  ProbabilityTheory.cond MeasureTheory.volume (Set.Icc (-κ) κ)

/-- Product measure on `m × K` activation thresholds with i.i.d. `Unif[-κ, κ]` entries. -/
noncomputable def thresholdMatrixMeasure (m K : ℕ) (κ : ℝ) :
    MeasureTheory.Measure (Fin m → Fin K → ℝ) :=
  MeasureTheory.Measure.pi (fun _ : Fin m =>
    MeasureTheory.Measure.pi (fun _ : Fin K => uniformIccMeasure κ))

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

/-- Joint probability measure over `(A, t, coins)` for dimensions `(m, n, K)` and window `κ`. -/
noncomputable def instanceMeasure (m n K : ℕ) (κ : ℝ) :
    MeasureTheory.Measure
      ((Fin m → Fin n → ℝ) × (Fin m → Fin K → ℝ) × (ℕ → Bool)) :=
  (gaussianMatrixMeasure m n).prod ((thresholdMatrixMeasure m K κ).prod coinStreamMeasure)

/-- `uniformIccMeasure κ` is a genuine probability measure whenever `0 < κ`. -/
theorem isProbabilityMeasure_uniformIcc {κ : ℝ} (hκ : 0 < κ) :
    MeasureTheory.IsProbabilityMeasure (uniformIccMeasure κ) := by
  apply ProbabilityTheory.cond_isProbabilityMeasure_of_finite
  · rw [Real.volume_Icc]
    have h2 : 0 < κ - -κ := by linarith
    exact (ENNReal.ofReal_pos.mpr h2).ne'
  · rw [Real.volume_Icc]
    exact ENNReal.ofReal_ne_top

/-- `instanceMeasure m n K κ` is a probability measure whenever `0 < κ`. -/
theorem isProbabilityMeasure_instanceMeasure (m n K : ℕ) {κ : ℝ} (hκ : 0 < κ) :
    MeasureTheory.IsProbabilityMeasure (instanceMeasure m n K κ) := by
  have : MeasureTheory.IsProbabilityMeasure (uniformIccMeasure κ) :=
    isProbabilityMeasure_uniformIcc hκ
  unfold instanceMeasure thresholdMatrixMeasure
  infer_instance

/-- Success probability that `adv` outputs a `δ`-extensive collision at input dimension `n`
and output dimension `m = ⌊α * n⌋`. -/
noncomputable def collisionSuccessProb (K : ℕ) (κ δ α : ℝ)
    (adv : CollisionAdversary) (n : ℕ) : ℝ≥0∞ :=
  let m := Nat.floor (α * (n : ℝ))
  instanceMeasure m n K κ
    { ω | ∃ x y : Fin n → Bool,
        runCollisionAdv adv ω.1 ω.2.1 ω.2.2 = some (x, y) ∧
        IsDeltaExtensiveCollision ω.1 ω.2.1 δ x y }

/-- A sequence `f : ℕ → ℝ≥0∞` is negligible if it decays faster than every inverse polynomial. -/
def IsNegligible (f : ℕ → ℝ≥0∞) : Prop :=
  ∀ d : ℕ, ∃ N : ℕ, 1 ≤ N ∧ ∀ n : ℕ, N ≤ n → (n : ℝ≥0∞) ^ d * f n ≤ 1

/--
**Open Conjecture (Benedetti, Bogdanov, Malatesta, Mézard, Perrupato, Rosen, Schwartzbach,
and Zecchina, `arXiv:2606.03807`, Conjecture 1.4):**
For every fixed odd `K ≥ 1`, `κ > 0`, and `δ ∈ (0, 1)`, there exists a threshold `α_⋆ ∈ (0, 1)`
such that for all densities `α ∈ [α_⋆, 1)`, every probabilistic polynomial-time bit-oracle
adversary finds a `δ`-extensive collision with at most negligible probability.
-/
def OscillatingSingleLayerCollisionHardness : Prop :=
  ∀ (K : ℕ), Odd K →
  ∀ (κ : ℝ), 0 < κ →
  ∀ (δ : ℝ), 0 < δ → δ < 1 →
    ∃ α_star : ℝ, 0 < α_star ∧ α_star < 1 ∧
      ∀ α : ℝ, α_star ≤ α → α < 1 →
        ∀ adv : CollisionAdversary,
          IsNegligible (collisionSuccessProb K κ δ α adv)

/-! ### Sanity Theorems -/

/-- Sanity check 1: odd oscillation parameter `K` is automatically positive (`K ≥ 1`). -/
theorem odd_K_pos {K : ℕ} (hK : Odd K) : 0 < K := by
  rcases hK with ⟨k, rfl⟩
  omega

/-- Sanity check 2: on the positive tail `u > κ`, all thresholds `t_{ij} ∈ [-κ, κ]` give `1`. -/
theorem oscAct_tail_pos {m K : ℕ} {κ u : ℝ} (t : Fin m → Fin K → ℝ) (i : Fin m)
    (ht : ∀ j : Fin K, -κ ≤ t i j ∧ t i j ≤ κ) (hu : κ < u) :
    oscAct t i u = 1 := by
  unfold oscAct
  refine Finset.prod_eq_one fun j _ => ?_
  have hle : t i j ≤ κ := (ht j).2
  have hnonneg : 0 ≤ u - t i j := by linarith
  simp [signReal, hnonneg]

/-- Sanity check 3: on the negative tail `u < -κ`, odd `K` yields `(-1)^K = -1`. -/
theorem oscAct_tail_neg {m K : ℕ} {κ u : ℝ} (hK : Odd K) (t : Fin m → Fin K → ℝ) (i : Fin m)
    (ht : ∀ j : Fin K, -κ ≤ t i j ∧ t i j ≤ κ) (hu : u < -κ) :
    oscAct t i u = -1 := by
  unfold oscAct
  have hterm : ∀ j ∈ (Finset.univ : Finset (Fin K)), signReal (u - t i j) = (-1 : ℝ) := by
    intro j _
    have hge : -κ ≤ t i j := (ht j).1
    have hlt : u - t i j < 0 := by linarith
    have hnot : ¬ (0 ≤ u - t i j) := not_le_of_gt hlt
    simp [signReal, hnot]
  rw [Finset.prod_eq_pow_card hterm, Finset.card_fin]
  exact hK.neg_one_pow

/-- Sanity check 4: every `δ`-extensive collision (`δ > 0`, `n ≥ 1`) has distinct inputs `x ≠ y`. -/
theorem isDeltaExtensiveCollision_ne {m n K : ℕ} {A : Fin m → Fin n → ℝ}
    {t : Fin m → Fin K → ℝ} {δ : ℝ} {x y : Fin n → Bool}
    (hδ : 0 < δ) (hn : 1 ≤ n) (hcol : IsDeltaExtensiveCollision A t δ x y) :
    x ≠ y := by
  intro heq
  subst heq
  have hsum : ∑ j : Fin n, spin (x j) * spin (x j) = (n : ℝ) := by
    have h1 : ∀ j ∈ (Finset.univ : Finset (Fin n)), spin (x j) * spin (x j) = (1 : ℝ) := by
      intro j _
      cases x j <;> norm_num [spin]
    rw [Finset.sum_eq_card_nsmul h1, Finset.card_fin, nsmul_eq_mul, mul_one]
  have hbound := hcol.2
  rw [hsum] at hbound
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  rw [abs_of_nonneg hn_pos.le] at hbound
  nlinarith

/-- Sanity check 5: collision success probability is always bounded by `1` when `κ > 0`. -/
theorem collisionSuccessProb_le_one (K : ℕ) {κ : ℝ} (hκ : 0 < κ) (δ α : ℝ)
    (adv : CollisionAdversary) (n : ℕ) :
    collisionSuccessProb K κ δ α adv n ≤ 1 := by
  unfold collisionSuccessProb
  dsimp only
  have : MeasureTheory.IsProbabilityMeasure
      (instanceMeasure (Nat.floor (α * (n : ℝ))) n K κ) :=
    isProbabilityMeasure_instanceMeasure (Nat.floor (α * (n : ℝ))) n K hκ
  exact MeasureTheory.prob_le_one

/-- Concrete zero-fuel adversary (`coeff = 0`) used as a sanity baseline. -/
def zeroFuelAdv : CollisionAdversary where
  states := 0
  coeff := 0
  deg := 0
  table _ _ _ _ := .halt

/-- Sanity check 6: the zero-fuel adversary has success probability `0` and is trivially
negligible. -/
theorem zeroFuelAdv_successProb_eq_zero (K : ℕ) (κ δ α : ℝ) (n : ℕ) :
    collisionSuccessProb K κ δ α zeroFuelAdv n = 0 := by
  have hnone : ∀ (m : ℕ) (A : Fin m → Fin n → ℝ) (t : Fin m → Fin K → ℝ) (coins : ℕ → Bool),
      runCollisionAdv zeroFuelAdv A t coins = none := by
    intro m A t coins
    unfold runCollisionAdv polyBound zeroFuelAdv
    simp [runAdvTM]
  unfold collisionSuccessProb
  dsimp only
  have hempty :
      { ω : (Fin (Nat.floor (α * (n : ℝ))) → Fin n → ℝ) ×
            (Fin (Nat.floor (α * (n : ℝ))) → Fin K → ℝ) × (ℕ → Bool) |
          ∃ x y : Fin n → Bool,
            runCollisionAdv zeroFuelAdv ω.1 ω.2.1 ω.2.2 = some (x, y) ∧
            IsDeltaExtensiveCollision ω.1 ω.2.1 δ x y } = ∅ := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
    intro x y h _
    rw [hnone] at h
    cases h
  rw [hempty, MeasureTheory.measure_empty]

end DriveCurated.Batch216.TC1122
