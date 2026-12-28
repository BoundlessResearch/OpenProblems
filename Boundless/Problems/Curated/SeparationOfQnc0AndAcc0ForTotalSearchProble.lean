import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Star.BigOperators
import Mathlib.Basic.Complex.Basic
import Mathlib.Basic.Complex.BigOperators
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sets
import Mathlib.Logic.Equiv.Defs
import Mathlib.Logic.Function.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# TC1106 — Separation of QNC0 and ACC0 for Total Search Problems

Reference:
- Michael de Oliveira and Min-Hsiu Hsieh, "Shallow quantum circuits beat prime
  modular circuits" (arXiv:2612.06204, Dec 2026), Section 1.4 Outlook & Section 2.
-/

namespace DriveCurated.Batch212.TC1106

/-! ### Search Problems -/

/-- A search problem family over bitstrings: on input `x : Fin n → Bool`, any
output string `y : Fin (outLen n) → Bool` satisfying `valid n x y` is valid. -/
structure SearchProblem where
  outLen : ℕ → ℕ
  valid : (n : ℕ) → (Fin n → Bool) → (Fin (outLen n) → Bool) → Prop

/-- A search problem is total if every nonempty input length `n ≥ 1` and
every `x ∈ {0, 1}^n` has at least one valid output string. -/
def IsTotalSearch (R : SearchProblem) : Prop :=
  ∀ (n : ℕ), 1 ≤ n → ∀ x : Fin n → Bool, ∃ y : Fin (R.outLen n) → Bool, R.valid n x y

/-! ### Constant-Depth Modular Boolean Circuits (`ACC^0`) -/

/-- Gates of an `ACC^0` circuit over `n` Boolean inputs, referencing earlier
gates by index in a topologically ordered list. -/
inductive ACC0Gate (n : ℕ) where
  | input : Fin n → ACC0Gate n
  | const : Bool → ACC0Gate n
  | not : ℕ → ACC0Gate n
  | and : List ℕ → ACC0Gate n
  | or : List ℕ → ACC0Gate n
  | modM : ℕ → List ℕ → ACC0Gate n

/-- An acyclic `ACC^0` circuit with `outLen` designated output gate indices. -/
structure ACC0Circuit (n outLen : ℕ) where
  gates : List (ACC0Gate n)
  outputs : Fin outLen → ℕ

/-- Auxiliary maximum over a list of natural numbers (0 on empty list). -/
def listMaxNat : List ℕ → ℕ
  | [] => 0
  | a :: as => max a (listMaxNat as)

/-- Evaluate gate `idx` of a gate list on input `x`, guarding recursive lookups
by `< idx` for well-founded termination. -/
def evalGate {n : ℕ} (gates : List (ACC0Gate n)) (x : Fin n → Bool) (idx : ℕ) : Bool :=
  match gates[idx]? with
  | none => false
  | some (.input i) => x i
  | some (.const b) => b
  | some (.not c) => if _h : c < idx then !(evalGate gates x c) else false
  | some (.and cs) =>
    cs.attach.all fun ⟨c, _⟩ => if _h : c < idx then evalGate gates x c else false
  | some (.or cs) =>
    cs.attach.any fun ⟨c, _⟩ => if _h : c < idx then evalGate gates x c else false
  | some (.modM m cs) =>
    let s : ℕ := (cs.attach.map fun ⟨c, _⟩ =>
      if _h : c < idx then (if evalGate gates x c then (1 : ℕ) else 0) else 0).sum
    if m = 0 then false else s % m == 0
termination_by idx

/-- Circuit depth of gate `idx` in a well-ordered gate list. -/
def gateDepth {n : ℕ} (gates : List (ACC0Gate n)) (idx : ℕ) : ℕ :=
  match gates[idx]? with
  | none => 0
  | some (.input _) => 0
  | some (.const _) => 0
  | some (.not c) => if _h : c < idx then gateDepth gates c + 1 else 0
  | some (.and cs) =>
    1 + listMaxNat (cs.attach.map fun ⟨c, _⟩ => if _h : c < idx then gateDepth gates c else 0)
  | some (.or cs) =>
    1 + listMaxNat (cs.attach.map fun ⟨c, _⟩ => if _h : c < idx then gateDepth gates c else 0)
  | some (.modM _ cs) =>
    1 + listMaxNat (cs.attach.map fun ⟨c, _⟩ => if _h : c < idx then gateDepth gates c else 0)
termination_by idx

/-- Evaluate all output wires of an `ACC^0` circuit. -/
def evalACC0 {n outLen : ℕ} (C : ACC0Circuit n outLen) (x : Fin n → Bool) :
    Fin outLen → Bool :=
  fun j => evalGate C.gates x (C.outputs j)

/-- Well-formedness of a single gate at position `idx`: acyclic predecessors
`< idx` and `modM` moduli uniformly bounded within `[2, M]`. -/
def ACC0GateWellFormed {n : ℕ} (M idx : ℕ) : ACC0Gate n → Prop
  | .input _ => True
  | .const _ => True
  | .not c => c < idx
  | .and cs => ∀ c ∈ cs, c < idx
  | .or cs => ∀ c ∈ cs, c < idx
  | .modM m cs => 2 ≤ m ∧ m ≤ M ∧ ∀ c ∈ cs, c < idx

/-- Well-formedness of an `ACC^0` circuit of modulus bound `M` and depth `≤ d`. -/
def ACC0WellFormed {n outLen : ℕ} (M d : ℕ) (C : ACC0Circuit n outLen) : Prop :=
  (∀ idx (h : idx < C.gates.length), ACC0GateWellFormed M idx (C.gates[idx]'h)) ∧
  (∀ j : Fin outLen, C.outputs j < C.gates.length) ∧
  (∀ j : Fin outLen, gateDepth C.gates (C.outputs j) ≤ d)

/-! ### Constant-Depth Quantum Circuits (`QNC^0`) -/

/-- A 1-qubit unitary matrix `U ∈ U(2)` acting on `ℂ²`. -/
structure Unitary1 where
  mat : Fin 2 → Fin 2 → ℂ
  unitary : ∀ j k : Fin 2, ∑ i : Fin 2, mat i j * star (mat i k) = if j = k then 1 else 0

/-- A 2-qubit unitary matrix `U ∈ U(4)` acting on `ℂ⁴`. -/
structure Unitary2 where
  mat : Fin 4 → Fin 4 → ℂ
  unitary : ∀ j k : Fin 4, ∑ i : Fin 4, mat i j * star (mat i k) = if j = k then 1 else 0

/-- A bounded-fan-in gate operation acting on `w` qubits drawn from a fixed
finite gate set `(g1, g2)`. -/
inductive QGateOp (w g1 g2 : ℕ) where
  | single (gateIdx : Fin g1) (target : Fin w) : QGateOp w g1 g2
  | two (gateIdx : Fin g2) (q₁ q₂ : Fin w) (hq : q₁ ≠ q₂) : QGateOp w g1 g2

/-- Target qubits touched by a quantum gate operation. -/
def QGateOp.targets {w g1 g2 : ℕ} : QGateOp w g1 g2 → List (Fin w)
  | .single _ q => [q]
  | .two _ q₁ q₂ _ => [q₁, q₂]

/-- A parallel layer is valid when its gates act on pairwise disjoint qubits. -/
def ValidLayer {w g1 g2 : ℕ} (layer : List (QGateOp w g1 g2)) : Prop :=
  (layer.flatMap QGateOp.targets).Nodup

/-- A `QNC^0` circuit on `width` qubits accepting `n` computational-basis input
wires (`|x, 0^{width - n}⟩`), executing sequential parallel gate layers, and
measuring the first `outLen` wires in the `Z` basis. -/
structure QNC0Circuit (n outLen g1 g2 : ℕ) where
  width : ℕ
  inBound : n ≤ width
  outBound : outLen ≤ width
  layers : List (List (QGateOp width g1 g2))

/-- Every layer in a `QNC^0` circuit acts on pairwise disjoint target qubits. -/
def ValidQNC0Circuit {n outLen g1 g2 : ℕ} (C : QNC0Circuit n outLen g1 g2) : Prop :=
  ∀ layer ∈ C.layers, ValidLayer layer

/-- Total number of 1- and 2-qubit gates in `C`. -/
def QNC0Circuit.size {n outLen g1 g2 : ℕ} (C : QNC0Circuit n outLen g1 g2) : ℕ :=
  (C.layers.map List.length).sum

/-- Number of sequential parallel layers in `C`. -/
def QNC0Circuit.depth {n outLen g1 g2 : ℕ} (C : QNC0Circuit n outLen g1 g2) : ℕ :=
  C.layers.length

/-- Integer division helper for binary decomposition of basis indices. -/
def halfFin {w : ℕ} (k : Fin (2 ^ (w + 1))) : Fin (2 ^ w) :=
  ⟨k.val / 2, by
    have hk := k.isLt
    have hpow : 2 ^ (w + 1) = 2 ^ w * 2 := Nat.pow_succ _ _
    omega⟩

/-- Map computational-basis index `k : Fin (2 ^ w)` to its `w`-bit string. -/
def idxToBits : (w : ℕ) → Fin (2 ^ w) → (Fin w → Bool)
  | 0, _ => Fin.elim0
  | w + 1, k => Fin.cases (decide (k.val % 2 = 1)) (idxToBits w (halfFin k))

/-- Map a `w`-bit string back to its computational-basis index in `Fin (2 ^ w)`. -/
def bitsToIdx : (w : ℕ) → (Fin w → Bool) → Fin (2 ^ w)
  | 0, _ => ⟨0, by decide⟩
  | w + 1, b =>
    let rest := bitsToIdx w (fun j => b j.succ)
    let bit : ℕ := if b 0 then 1 else 0
    ⟨2 * rest.val + bit, by
      have hr : rest.val < 2 ^ w := rest.isLt
      have hpow : 2 ^ (w + 1) = 2 ^ w * 2 := Nat.pow_succ _ _
      dsimp only [bit]
      split_ifs <;> omega⟩

private theorem idxToBits_succ_zero {w : ℕ} (k : Fin (2 ^ (w + 1))) :
    idxToBits (w + 1) k 0 = decide (k.val % 2 = 1) :=
  Fin.cases_zero

private theorem idxToBits_succ_succ {w : ℕ} (k : Fin (2 ^ (w + 1))) (j : Fin w) :
    idxToBits (w + 1) k j.succ = idxToBits w (halfFin k) j :=
  Fin.cases_succ j

theorem bitsToIdx_idxToBits (w : ℕ) (k : Fin (2 ^ w)) :
    bitsToIdx w (idxToBits w k) = k := by
  induction w with
  | zero =>
    apply Fin.ext
    have hk := k.isLt
    simp only [Nat.pow_zero] at hk
    dsimp only [bitsToIdx]
    omega
  | succ w ih =>
    apply Fin.ext
    dsimp only [bitsToIdx]
    simp only [idxToBits_succ_zero, idxToBits_succ_succ]
    rw [ih (halfFin k)]
    by_cases hm : k.val % 2 = 1 <;> simp [halfFin, hm] <;> omega

theorem idxToBits_bitsToIdx (w : ℕ) (b : Fin w → Bool) :
    idxToBits w (bitsToIdx w b) = b := by
  induction w with
  | zero =>
    funext i
    exact Fin.elim0 i
  | succ w ih =>
    funext i
    have hq : halfFin (bitsToIdx (w + 1) b) = bitsToIdx w (fun j => b j.succ) := by
      apply Fin.ext
      dsimp only [halfFin, bitsToIdx]
      by_cases hb0 : b 0 = true
      · simp [hb0]; omega
      · simp [hb0]
    have h0 : decide ((bitsToIdx (w + 1) b).val % 2 = 1) = b 0 := by
      by_cases hb0 : b 0 = true
      · simp only [hb0, decide_eq_true_eq]
        dsimp only [bitsToIdx]
        simp only [hb0, ↓reduceIte]
        omega
      · have hbf : b 0 = false := Bool.eq_false_iff.mpr hb0
        simp only [hbf, decide_eq_false_iff_not]
        dsimp only [bitsToIdx]
        simp only [hbf, Bool.false_eq_true, ↓reduceIte]
        omega
    refine Fin.cases ?_ ?_ i
    · rw [idxToBits_succ_zero, h0]
    · intro j
      rw [idxToBits_succ_succ, hq, ih]

/-- Bijection between computational-basis indices `Fin (2 ^ w)` and bitstrings
`Fin w → Bool`. -/
def qubitEquiv (w : ℕ) : Fin (2 ^ w) ≃ (Fin w → Bool) where
  toFun := idxToBits w
  invFun := bitsToIdx w
  left_inv := bitsToIdx_idxToBits w
  right_inv := idxToBits_bitsToIdx w

def boolToFin2 : Bool → Fin 2
  | false => 0
  | true => 1

def fin2ToBool : Fin 2 → Bool
  | 0 => false
  | _ => true

private theorem boolToFin2_fin2ToBool (a : Fin 2) : boolToFin2 (fin2ToBool a) = a := by
  revert a
  decide

private theorem fin2ToBool_boolToFin2 (b : Bool) : fin2ToBool (boolToFin2 b) = b := by
  revert b
  decide

def pairToFin4 : Bool × Bool → Fin 4
  | (false, false) => 0
  | (false, true) => 1
  | (true, false) => 2
  | (true, true) => 3

def fin4ToPair : Fin 4 → Bool × Bool
  | 0 => (false, false)
  | 1 => (false, true)
  | 2 => (true, false)
  | 3 => (true, true)

private theorem pairToFin4_fin4ToPair (a : Fin 4) : pairToFin4 (fin4ToPair a) = a := by
  revert a
  decide

private theorem fin4ToPair_pairToFin4 (p : Bool × Bool) : fin4ToPair (pairToFin4 p) = p := by
  revert p
  decide

/-- Factor `Fin w → Bool` into the remaining wires and one target wire `q`. -/
def split1Equiv {w : ℕ} (q : Fin w) :
    (Fin w → Bool) ≃ (({ i : Fin w // i ≠ q } → Bool) × Fin 2) where
  toFun x := (fun i => x i.1, boolToFin2 (x q))
  invFun p i := if h : i = q then fin2ToBool p.2 else p.1 ⟨i, h⟩
  left_inv x := by
    funext i
    by_cases h : i = q
    · subst h
      simp [fin2ToBool_boolToFin2]
    · simp [h]
  right_inv p := by
    apply Prod.ext
    · funext ⟨i, hi⟩
      simp [hi]
    · simp [boolToFin2_fin2ToBool]

/-- Factor `Fin w → Bool` into the remaining wires and two distinct target wires
`(q₁, q₂)`. -/
def split2Equiv {w : ℕ} {q₁ q₂ : Fin w} (hq : q₁ ≠ q₂) :
    (Fin w → Bool) ≃ (({ i : Fin w // i ≠ q₁ ∧ i ≠ q₂ } → Bool) × Fin 4) where
  toFun x := (fun i => x i.1, pairToFin4 (x q₁, x q₂))
  invFun p i :=
    if h₁ : i = q₁ then (fin4ToPair p.2).1
    else if h₂ : i = q₂ then (fin4ToPair p.2).2
    else p.1 ⟨i, ⟨h₁, h₂⟩⟩
  left_inv x := by
    funext i
    by_cases h₁ : i = q₁
    · subst h₁
      simp [fin4ToPair_pairToFin4]
    · by_cases h₂ : i = q₂
      · subst h₂
        simp [hq.symm, fin4ToPair_pairToFin4]
      · simp [h₁, h₂]
  right_inv p := by
    apply Prod.ext
    · funext ⟨i, hi⟩
      simp [hi.1, hi.2]
    · simp [hq.symm, pairToFin4_fin4ToPair]

/-- Apply a 1-qubit unitary `U` on wire `q` of a `w`-qubit state vector `ψ`. -/
def apply1Q (U : Fin 2 → Fin 2 → ℂ) {w : ℕ} (q : Fin w)
    (ψ : Fin (2 ^ w) → ℂ) : Fin (2 ^ w) → ℂ :=
  fun z =>
    let x := idxToBits w z
    ∑ a : Fin 2, U (boolToFin2 (x q)) a *
      ψ (bitsToIdx w (Function.update x q (fin2ToBool a)))

/-- Apply a 2-qubit unitary `U` on distinct wires `(q₁, q₂)` of a `w`-qubit
state vector `ψ`. -/
def apply2Q (U : Fin 4 → Fin 4 → ℂ) {w : ℕ} (q₁ q₂ : Fin w)
    (ψ : Fin (2 ^ w) → ℂ) : Fin (2 ^ w) → ℂ :=
  fun z =>
    let x := idxToBits w z
    ∑ a : Fin 4, U (pairToFin4 (x q₁, x q₂)) a *
      ψ (bitsToIdx w (Function.update (Function.update x q₁ (fin4ToPair a).1) q₂ (fin4ToPair a).2))

/-- Execute one primitive gate operation from `(gates1, gates2)` on state `ψ`. -/
def applyOp {w g1 g2 : ℕ} (gates1 : Fin g1 → Unitary1) (gates2 : Fin g2 → Unitary2) :
    QGateOp w g1 g2 → (Fin (2 ^ w) → ℂ) → (Fin (2 ^ w) → ℂ)
  | .single gi q, ψ => apply1Q (gates1 gi).mat q ψ
  | .two gi q₁ q₂ _, ψ => apply2Q (gates2 gi).mat q₁ q₂ ψ

/-- Execute all gates in a parallel layer on state `ψ`. -/
def applyLayer {w g1 g2 : ℕ} (gates1 : Fin g1 → Unitary1) (gates2 : Fin g2 → Unitary2)
    (layer : List (QGateOp w g1 g2)) (ψ : Fin (2 ^ w) → ℂ) : Fin (2 ^ w) → ℂ :=
  layer.foldl (fun acc op => applyOp gates1 gates2 op acc) ψ

/-- Initial computational-basis state `|x, 0^{w - n}⟩` on `w` qubits. -/
def initQState (w n : ℕ) (_hn : n ≤ w) (x : Fin n → Bool) : Fin (2 ^ w) → ℂ :=
  fun z =>
    if idxToBits w z = fun i : Fin w => if h : i.val < n then x ⟨i.val, h⟩ else false
    then 1 else 0

/-- Final `w`-qubit quantum state prepared by `C` on input `x`. -/
def evalQNC0State {n outLen g1 g2 : ℕ}
    (gates1 : Fin g1 → Unitary1) (gates2 : Fin g2 → Unitary2)
    (C : QNC0Circuit n outLen g1 g2) (x : Fin n → Bool) : Fin (2 ^ C.width) → ℂ :=
  C.layers.foldl (fun acc layer => applyLayer gates1 gates2 layer acc)
    (initQState C.width n C.inBound x)

/-- Marginal Born probability of measuring string `y : Fin m → Bool` on the
first `m ≤ w` wires of quantum state `ψ`, summing squared amplitudes over all
ancilla basis states. -/
noncomputable def bornProb (w m : ℕ) (hm : m ≤ w) (ψ : Fin (2 ^ w) → ℂ)
    (y : Fin m → Bool) : ℝ :=
  ∑ z : Fin (2 ^ w),
    if (fun j : Fin m => idxToBits w z ⟨j.val, lt_of_lt_of_le j.isLt hm⟩) = y then
      Complex.normSq (ψ z)
    else 0

/-- Probability that `QNC^0` circuit `C` outputs `y` on input `x`. -/
noncomputable def evalQNC0Prob {n outLen g1 g2 : ℕ}
    (gates1 : Fin g1 → Unitary1) (gates2 : Fin g2 → Unitary2)
    (C : QNC0Circuit n outLen g1 g2) (x : Fin n → Bool)
    (y : Fin outLen → Bool) : ℝ :=
  bornProb C.width outLen C.outBound (evalQNC0State gates1 gates2 C x) y

/-! ### Complexity Definitions and Open Separation Question -/

section ComplexityClasses

open Classical in
/-- `R` is solvable by polynomial-size constant-depth quantum circuits `QNC^0`
over a fixed finite gate set with worst-case bounded-error success `≥ 2/3`. -/
def SolvableByQNC0 (R : SearchProblem) : Prop :=
  ∃ (g1 g2 : ℕ) (gates1 : Fin g1 → Unitary1) (gates2 : Fin g2 → Unitary2)
    (D c k : ℕ),
    ∀ (n : ℕ), 1 ≤ n →
      ∃ C : QNC0Circuit n (R.outLen n) g1 g2,
        ValidQNC0Circuit C ∧
        C.depth ≤ D ∧
        C.width ≤ c * (n + 1) ^ k ∧
        C.size ≤ c * (n + 1) ^ k ∧
        ∀ x : Fin n → Bool,
          (∑ y ∈ Finset.univ.filter (fun y => R.valid n x y),
            evalQNC0Prob gates1 gates2 C x y) ≥ (2 : ℝ) / 3

open Classical in
/-- `R` is solvable on average (probability `≥ 2/3` over uniform `x ∈ {0, 1}^n`)
by a polynomial-size constant-depth `ACC^0` family with fixed modulus bound `M`. -/
def SolvableByACC0 (R : SearchProblem) : Prop :=
  ∃ M d c k N₀ : ℕ, 2 ≤ M ∧
    ∀ n : ℕ, N₀ ≤ n → 1 ≤ n →
      ∃ C : ACC0Circuit n (R.outLen n),
        ACC0WellFormed M d C ∧
        C.gates.length ≤ c * (n + 1) ^ k ∧
        3 * (Finset.univ.filter fun x : Fin n → Bool => R.valid n x (evalACC0 C x)).card ≥
          2 * 2 ^ n

end ComplexityClasses

/-- **Open Problem (de Oliveira & Hsieh 2026, arXiv:2612.06204 §1.4 Outlook):**
Does there exist a total search problem `R` solvable in `QNC^0` (bounded-error `≥ 2/3`)
that cannot be solved with average success `≥ 2/3` over uniform inputs by any
polynomial-size constant-depth `ACC^0` circuit family? -/
def QNC0BeatsACC0Search : Prop :=
  ∃ R : SearchProblem, IsTotalSearch R ∧ SolvableByQNC0 R ∧ ¬ SolvableByACC0 R

/-! ### Sanity Theorems (Unitarity and Born Probability Conservation) -/

private theorem ofReal_normSq_eq_mul_star (z : ℂ) :
    (Complex.normSq z : ℂ) = z * star z := by
  rw [Complex.star_def]
  exact (Complex.mul_conj z).symm

/-- Any unitary `m × m` matrix preserves the Euclidean norm squared `∑ |ψ_i|^2`. -/
theorem unitary_preserves_normSq {m : ℕ} (U : Fin m → Fin m → ℂ)
    (hU : ∀ j k : Fin m, ∑ i : Fin m, U i j * star (U i k) = if j = k then 1 else 0)
    (ψ : Fin m → ℂ) :
    ∑ i : Fin m, Complex.normSq (∑ j : Fin m, U i j * ψ j) =
      ∑ j : Fin m, Complex.normSq (ψ j) := by
  have hC :
      ((∑ i : Fin m, Complex.normSq (∑ j : Fin m, U i j * ψ j) : ℝ) : ℂ) =
        ((∑ j : Fin m, Complex.normSq (ψ j) : ℝ) : ℂ) := by
    simp_rw [Complex.ofReal_sum, ofReal_normSq_eq_mul_star, star_sum, star_mul']
    have hProd :
        ∑ i : Fin m, (∑ j : Fin m, U i j * ψ j) * ∑ j : Fin m, star (U i j) * star (ψ j) =
          ∑ j : Fin m, ∑ k : Fin m, (ψ j * star (ψ k)) * ∑ i : Fin m, U i j * star (U i k) := by
      trans ∑ i : Fin m, ∑ j : Fin m, ∑ k : Fin m,
          (U i j * ψ j) * (star (U i k) * star (ψ k))
      · refine Finset.sum_congr rfl fun i _ => ?_
        exact Fintype.sum_mul_sum _ _
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        ring
    rw [hProd]
    simp_rw [hU]
    have hCollapse : ∀ j : Fin m,
        (∑ k : Fin m, (ψ j * star (ψ k)) * if j = k then (1 : ℂ) else 0) = ψ j * star (ψ j) := by
      intro j
      have hIf : ∀ k : Fin m,
          (ψ j * star (ψ k)) * (if j = k then (1 : ℂ) else 0) =
            if j = k then ψ j * star (ψ k) else 0 := by
        intro k
        split_ifs <;> simp
      simp_rw [hIf, Fintype.sum_ite_eq]
    simp_rw [hCollapse]
  exact Complex.ofReal_inj.mp hC

/-- Single-qubit gate application preserves total state probability `∑ |ψ_z|^2`. -/
theorem apply1Q_preserves_normSq (U : Unitary1) {w : ℕ} (q : Fin w)
    (ψ : Fin (2 ^ w) → ℂ) :
    ∑ z : Fin (2 ^ w), Complex.normSq (apply1Q U.mat q ψ z) =
      ∑ z : Fin (2 ^ w), Complex.normSq (ψ z) := by
  let φ : (Fin w → Bool) → ℂ := fun x => ψ (bitsToIdx w x)
  have hL :
      ∑ z : Fin (2 ^ w), Complex.normSq (apply1Q U.mat q ψ z) =
        ∑ x : Fin w → Bool, Complex.normSq
          (∑ a : Fin 2, U.mat (boolToFin2 (x q)) a *
            φ (Function.update x q (fin2ToBool a))) := by
    refine Fintype.sum_equiv (qubitEquiv w) _ _ (fun z => ?_)
    simp [qubitEquiv, apply1Q, φ]
  have hR :
      ∑ z : Fin (2 ^ w), Complex.normSq (ψ z) =
        ∑ x : Fin w → Bool, Complex.normSq (φ x) := by
    refine Fintype.sum_equiv (qubitEquiv w) _ _ (fun z => ?_)
    simp [qubitEquiv, φ, bitsToIdx_idxToBits]
  rw [hL, hR]
  have hSplitL :
      ∑ x : Fin w → Bool, Complex.normSq
          (∑ a : Fin 2, U.mat (boolToFin2 (x q)) a *
            φ (Function.update x q (fin2ToBool a))) =
        ∑ p : ({ i : Fin w // i ≠ q } → Bool) × Fin 2,
          Complex.normSq (∑ a : Fin 2, U.mat p.2 a *
            φ ((split1Equiv q).symm (p.1, a))) := by
    refine Fintype.sum_equiv (split1Equiv q) _ _ (fun x => ?_)
    refine congrArg Complex.normSq (Finset.sum_congr rfl fun a _ => ?_)
    have hx : (split1Equiv q).symm ((split1Equiv q x).1, a) =
        Function.update x q (fin2ToBool a) := by
      funext i
      by_cases h : i = q
      · subst h
        simp [split1Equiv, Function.update_self]
      · simp [split1Equiv, h, Function.update_of_ne]
    change U.mat (boolToFin2 (x q)) a * φ (Function.update x q (fin2ToBool a)) =
      U.mat (boolToFin2 (x q)) a * φ ((split1Equiv q).symm ((split1Equiv q x).1, a))
    rw [hx]
  have hSplitR :
      ∑ x : Fin w → Bool, Complex.normSq (φ x) =
        ∑ p : ({ i : Fin w // i ≠ q } → Bool) × Fin 2,
          Complex.normSq (φ ((split1Equiv q).symm p)) := by
    refine Fintype.sum_equiv (split1Equiv q) _ _ (fun x => ?_)
    simp
  rw [hSplitL, hSplitR, Fintype.sum_prod_type, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun bg _ => ?_
  exact unitary_preserves_normSq U.mat U.unitary (fun a => φ ((split1Equiv q).symm (bg, a)))

/-- Two-qubit gate application on distinct wires preserves `∑ |ψ_z|^2`. -/
theorem apply2Q_preserves_normSq (U : Unitary2) {w : ℕ} {q₁ q₂ : Fin w} (hq : q₁ ≠ q₂)
    (ψ : Fin (2 ^ w) → ℂ) :
    ∑ z : Fin (2 ^ w), Complex.normSq (apply2Q U.mat q₁ q₂ ψ z) =
      ∑ z : Fin (2 ^ w), Complex.normSq (ψ z) := by
  let φ : (Fin w → Bool) → ℂ := fun x => ψ (bitsToIdx w x)
  have hL :
      ∑ z : Fin (2 ^ w), Complex.normSq (apply2Q U.mat q₁ q₂ ψ z) =
        ∑ x : Fin w → Bool, Complex.normSq
          (∑ a : Fin 4, U.mat (pairToFin4 (x q₁, x q₂)) a *
            φ (Function.update (Function.update x q₁ (fin4ToPair a).1) q₂ (fin4ToPair a).2)) := by
    refine Fintype.sum_equiv (qubitEquiv w) _ _ (fun z => ?_)
    simp [qubitEquiv, apply2Q, φ]
  have hR :
      ∑ z : Fin (2 ^ w), Complex.normSq (ψ z) =
        ∑ x : Fin w → Bool, Complex.normSq (φ x) := by
    refine Fintype.sum_equiv (qubitEquiv w) _ _ (fun z => ?_)
    simp [qubitEquiv, φ, bitsToIdx_idxToBits]
  rw [hL, hR]
  have hSplitL :
      ∑ x : Fin w → Bool, Complex.normSq
          (∑ a : Fin 4, U.mat (pairToFin4 (x q₁, x q₂)) a *
            φ (Function.update (Function.update x q₁ (fin4ToPair a).1) q₂ (fin4ToPair a).2)) =
        ∑ p : ({ i : Fin w // i ≠ q₁ ∧ i ≠ q₂ } → Bool) × Fin 4,
          Complex.normSq (∑ a : Fin 4, U.mat p.2 a *
            φ ((split2Equiv hq).symm (p.1, a))) := by
    refine Fintype.sum_equiv (split2Equiv hq) _ _ (fun x => ?_)
    refine congrArg Complex.normSq (Finset.sum_congr rfl fun a _ => ?_)
    have hx : (split2Equiv hq).symm ((split2Equiv hq x).1, a) =
        Function.update (Function.update x q₁ (fin4ToPair a).1) q₂ (fin4ToPair a).2 := by
      funext i
      by_cases h₁ : i = q₁
      · subst h₁
        simp [split2Equiv, Function.update_of_ne hq, Function.update_self]
      · by_cases h₂ : i = q₂
        · subst h₂
          simp [split2Equiv, hq.symm, Function.update_self]
        · simp [split2Equiv, h₁, h₂]
    change U.mat (pairToFin4 (x q₁, x q₂)) a *
        φ (Function.update (Function.update x q₁ (fin4ToPair a).1) q₂ (fin4ToPair a).2) =
      U.mat (pairToFin4 (x q₁, x q₂)) a * φ ((split2Equiv hq).symm ((split2Equiv hq x).1, a))
    rw [hx]
  have hSplitR :
      ∑ x : Fin w → Bool, Complex.normSq (φ x) =
        ∑ p : ({ i : Fin w // i ≠ q₁ ∧ i ≠ q₂ } → Bool) × Fin 4,
          Complex.normSq (φ ((split2Equiv hq).symm p)) := by
    refine Fintype.sum_equiv (split2Equiv hq) _ _ (fun x => ?_)
    simp
  rw [hSplitL, hSplitR, Fintype.sum_prod_type, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun bg _ => ?_
  exact unitary_preserves_normSq U.mat U.unitary (fun a => φ ((split2Equiv hq).symm (bg, a)))

/-- Computational-basis initial state `|x, 0^{w - n}⟩` is normalized. -/
theorem initQState_normSq (w n : ℕ) (hn : n ≤ w) (x : Fin n → Bool) :
    ∑ z : Fin (2 ^ w), Complex.normSq (initQState w n hn x z) = 1 := by
  let target : Fin w → Bool := fun i => if h : i.val < n then x ⟨i.val, h⟩ else false
  have hEq :
      ∑ z : Fin (2 ^ w), Complex.normSq (initQState w n hn x z) =
        ∑ b : Fin w → Bool, Complex.normSq (if b = target then (1 : ℂ) else 0) := by
    refine Fintype.sum_equiv (qubitEquiv w) _ _ (fun z => ?_)
    rfl
  rw [hEq]
  have hTerm : ∀ b : Fin w → Bool,
      Complex.normSq (if b = target then (1 : ℂ) else 0) =
        if b = target then (1 : ℝ) else 0 := by
    intro b
    split_ifs <;> simp
  simp_rw [hTerm, Fintype.sum_ite_eq']

/-- Marginal Born measurement probabilities over any `m ≤ w` measured wires sum to `1`
whenever the pre-measurement state is normalized. -/
theorem bornProb_sum_eq_one (w m : ℕ) (hm : m ≤ w) (ψ : Fin (2 ^ w) → ℂ)
    (hψ : ∑ z : Fin (2 ^ w), Complex.normSq (ψ z) = 1) :
    ∑ y : Fin m → Bool, bornProb w m hm ψ y = 1 := by
  unfold bornProb
  rw [Finset.sum_comm]
  simp_rw [Fintype.sum_ite_eq]
  exact hψ

private theorem applyOp_preserves_normSq {w g1 g2 : ℕ}
    (gates1 : Fin g1 → Unitary1) (gates2 : Fin g2 → Unitary2)
    (op : QGateOp w g1 g2) (ψ : Fin (2 ^ w) → ℂ) :
    ∑ z : Fin (2 ^ w), Complex.normSq (applyOp gates1 gates2 op ψ z) =
      ∑ z : Fin (2 ^ w), Complex.normSq (ψ z) := by
  cases op with
  | single gi q => exact apply1Q_preserves_normSq (gates1 gi) q ψ
  | two gi q₁ q₂ hq => exact apply2Q_preserves_normSq (gates2 gi) hq ψ

private theorem applyLayer_preserves_normSq {w g1 g2 : ℕ}
    (gates1 : Fin g1 → Unitary1) (gates2 : Fin g2 → Unitary2)
    (layer : List (QGateOp w g1 g2)) (ψ : Fin (2 ^ w) → ℂ) :
    ∑ z : Fin (2 ^ w), Complex.normSq (applyLayer gates1 gates2 layer ψ z) =
      ∑ z : Fin (2 ^ w), Complex.normSq (ψ z) := by
  induction layer generalizing ψ with
  | nil => rfl
  | cons op rest ih =>
    change ∑ z : Fin (2 ^ w), Complex.normSq
        (applyLayer gates1 gates2 rest (applyOp gates1 gates2 op ψ) z) =
      ∑ z : Fin (2 ^ w), Complex.normSq (ψ z)
    rw [ih, applyOp_preserves_normSq]

private theorem evalLayers_preserves_normSq {w g1 g2 : ℕ}
    (gates1 : Fin g1 → Unitary1) (gates2 : Fin g2 → Unitary2)
    (layers : List (List (QGateOp w g1 g2))) (ψ : Fin (2 ^ w) → ℂ) :
    ∑ z : Fin (2 ^ w), Complex.normSq
        (layers.foldl (fun acc layer => applyLayer gates1 gates2 layer acc) ψ z) =
      ∑ z : Fin (2 ^ w), Complex.normSq (ψ z) := by
  induction layers generalizing ψ with
  | nil => rfl
  | cons layer rest ih =>
    change ∑ z : Fin (2 ^ w), Complex.normSq
        (rest.foldl (fun acc l => applyLayer gates1 gates2 l acc)
          (applyLayer gates1 gates2 layer ψ) z) =
      ∑ z : Fin (2 ^ w), Complex.normSq (ψ z)
    rw [ih, applyLayer_preserves_normSq]

/-- Every `QNC^0` circuit produces a normalized output probability distribution. -/
theorem evalQNC0Prob_sum_eq_one {n outLen g1 g2 : ℕ}
    (gates1 : Fin g1 → Unitary1) (gates2 : Fin g2 → Unitary2)
    (C : QNC0Circuit n outLen g1 g2) (x : Fin n → Bool) :
    ∑ y : Fin outLen → Bool, evalQNC0Prob gates1 gates2 C x y = 1 := by
  apply bornProb_sum_eq_one
  unfold evalQNC0State
  rw [evalLayers_preserves_normSq, initQState_normSq]

/-- Concrete 2-qubit SWAP permutation on computational basis indices `Fin 4`. -/
def swapFin4 : Fin 4 → Fin 4
  | 0 => 0
  | 1 => 2
  | 2 => 1
  | 3 => 3

private theorem swapFin4_inj_iff (j k : Fin 4) : swapFin4 j = swapFin4 k ↔ j = k := by
  revert j k
  decide

/-- Concrete 2-qubit SWAP matrix. -/
def swapMat (i j : Fin 4) : ℂ :=
  if i = swapFin4 j then 1 else 0

/-- Verified `Unitary2` instance for the 2-qubit SWAP gate. -/
def swapUnitary2 : Unitary2 where
  mat := swapMat
  unitary := by
    intro j k
    have hterm : ∀ i : Fin 4,
        swapMat i j * star (swapMat i k) =
          if i = swapFin4 j then (if swapFin4 j = swapFin4 k then (1 : ℂ) else 0) else 0 := by
      intro i
      unfold swapMat
      split_ifs with h1 h2 h3 <;> simp_all
    simp_rw [hterm, Fintype.sum_ite_eq', swapFin4_inj_iff]

/-- Concrete 1-layer, 2-qubit SWAP circuit. -/
def swapCircuit2 : QNC0Circuit 2 2 0 1 where
  width := 2
  inBound := le_refl 2
  outBound := le_refl 2
  layers := [[.two 0 0 1 (by decide)]]

theorem swapCircuit2_valid : ValidQNC0Circuit swapCircuit2 := by
  intro layer hlayer
  dsimp only [swapCircuit2] at hlayer
  cases hlayer with
  | head =>
    simp [ValidLayer]
    decide
  | tail _ h => cases h

theorem swapLayer_bornProb_sum_eq_one (x : Fin 2 → Bool) :
    ∑ y : Fin 2 → Bool,
      evalQNC0Prob Fin.elim0 (fun _ => swapUnitary2) swapCircuit2 x y = 1 :=
  evalQNC0Prob_sum_eq_one Fin.elim0 (fun _ => swapUnitary2) swapCircuit2 x

end DriveCurated.Batch212.TC1106
