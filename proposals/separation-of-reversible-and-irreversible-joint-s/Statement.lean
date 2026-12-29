import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Int.Notation
import Mathlib.Logic.Function.Basic

/-!
# TC1091: Separation of Reversible and Irreversible Joint Space-Time Complexity Classes

Primary source:
  Michael P. Frank and M. Josephine Ammer,
  "Relativized Separation of Reversible and Irreversible Space-Time Complexity Classes",
  arXiv:1708.08480v1 [cs.ET] (MIT Reversible Computing Memo #M06, August 28, 2017).
  URL: https://arxiv.org/abs/1708.08480

Verbatim open quote:
  "Time and space complexity classes for reversible machines match conventional ones, but we
  conjecture that the joint space-time complexity classes are different, and that a particular
  reduction by Bennett minimizes the space-time product complexity of general reversible
  computations."

Formalization notes:
  - Uniform finite-state `k`-work-tape Turing machines (`MultiTM k q`) with a read-only
    two-way input tape indexed over `ℤ` (`inputAt`) and `k` two-way infinite work tapes
    over `ℤ` (`Cell := Option Bool`).
  - `stepCore` computes the single-step transition of `MultiTM` on `CoreConfig k q`, returning
    `none` upon halting (`.accept` or `.reject`) and `some c'` on `.step`.
  - `IsReversibleMultiTM M` requires global injectivity of `stepCore M x` on `CoreConfig k q`
    for every input `x : List Bool`.
  - `runSpaceTime` bounds both total step count (`fuel`) and total visited work-tape cells
    across all `k` work tapes (`∑ i : Fin k, (visited i).card ≤ spaceLim`).
  - Sanity theorems `shiftZ_injective`, `rtisp_subset_tisp`, `isReversibleMultiTM_shiftRight`,
    and `inTISP_univ` verify non-vacuity and reversible semantics.
-/

namespace DriveCurated.Batch208.TC1091

/-- Tape cell content (`none` represents blank). -/
abbrev Cell := Option Bool

/-- Head movement direction on a two-way infinite tape. -/
inductive Shift where
  | left
  | stay
  | right
  deriving DecidableEq, Repr

/-- Apply a head shift on `ℤ`. -/
def shiftZ : Shift → ℤ → ℤ
  | .left, p => p - 1
  | .stay, p => p
  | .right, p => p + 1

/-- Instruction of a `k`-work-tape Turing machine with `q + 1` control states. -/
inductive MultiInstr (k q : ℕ) where
  | accept
  | reject
  | step (next : Fin (q + 1)) (inMove : Shift) (write : Fin k → Cell) (workMove : Fin k → Shift)

/-- Uniform finite-state transition table for a `k`-work-tape Turing machine. -/
abbrev MultiTM (k q : ℕ) :=
  Fin (q + 1) → Cell → (Fin k → Cell) → MultiInstr k q

/-- Read-only input tape access at position `p : ℤ` (`none` outside `0 ≤ p < x.length`). -/
def inputAt (x : List Bool) (p : ℤ) : Cell :=
  if h : 0 ≤ p ∧ p.toNat < x.length then some (x[p.toNat]'h.2) else none

/-- Full machine configuration: control state, input head position, `k` work head positions,
and `k` work tape contents. -/
abbrev CoreConfig (k q : ℕ) :=
  Fin (q + 1) × ℤ × (Fin k → ℤ) × (Fin k → ℤ → Cell)

/-- Initial machine configuration with state `0`, all heads at `0`, and blank work tapes. -/
def initCore (k q : ℕ) : CoreConfig k q :=
  (0, 0, fun _ => 0, fun _ _ => none)

/-- Single non-halting transition step of `M` on input `x` (`none` on `.accept` or `.reject`). -/
def stepCore {k q : ℕ} (M : MultiTM k q) (x : List Bool) (c : CoreConfig k q) :
    Option (CoreConfig k q) :=
  let (state, inPos, workPos, tapes) := c
  let inCell := inputAt x inPos
  let workCells : Fin k → Cell := fun i => tapes i (workPos i)
  match M state inCell workCells with
  | .accept => none
  | .reject => none
  | .step next inMove write workMove =>
      some
        (next,
          shiftZ inMove inPos,
          fun i => shiftZ (workMove i) (workPos i),
          fun i p => if p = workPos i then write i else tapes i p)

/-- `M` is reversible if `stepCore M x` is injective across all configurations for every input. -/
def IsReversibleMultiTM {k q : ℕ} (M : MultiTM k q) : Prop :=
  ∀ (x : List Bool) (c₁ c₂ c' : CoreConfig k q),
    stepCore M x c₁ = some c' → stepCore M x c₂ = some c' → c₁ = c₂

/-- Execute `M` on `x` with space limit `spaceLim` (total distinct work-tape cells visited across
all `k` work tapes) and step fuel, returning `none` if space or time budget is exceeded. -/
def runSpaceTime {k q : ℕ} (M : MultiTM k q) (x : List Bool) (spaceLim : ℕ) :
    ℕ → CoreConfig k q → (Fin k → Finset ℤ) → Option Bool
  | 0, _, _ => none
  | fuel + 1, c, visited =>
      if spaceLim < ∑ i : Fin k, (visited i).card then none
      else
        let (state, inPos, workPos, tapes) := c
        let inCell := inputAt x inPos
        let workCells : Fin k → Cell := fun i => tapes i (workPos i)
        match M state inCell workCells with
        | .accept => some true
        | .reject => some false
        | .step next inMove write workMove =>
            let inPos' := shiftZ inMove inPos
            let workPos' : Fin k → ℤ := fun i => shiftZ (workMove i) (workPos i)
            let tapes' : Fin k → ℤ → Cell := fun i p =>
              if p = workPos i then write i else tapes i p
            let visited' : Fin k → Finset ℤ := fun i => insert (workPos' i) (visited i)
            runSpaceTime M x spaceLim fuel (next, inPos', workPos', tapes') visited'

/-- Language `L` belongs to `TISP(T, S)` if some `k`-work-tape TM (`k ≥ 1`) decides `L`
within time `T |x|` and visited work-tape space `S |x|`. -/
def InTISP (T S : ℕ → ℕ) (L : List Bool → Prop) : Prop :=
  ∃ (k q : ℕ) (M : MultiTM k q), 1 ≤ k ∧
    ∀ x : List Bool,
      let initVis : Fin k → Finset ℤ := fun _ => {0}
      (L x → runSpaceTime M x (S x.length) (T x.length) (initCore k q) initVis = some true) ∧
      (¬ L x → runSpaceTime M x (S x.length) (T x.length) (initCore k q) initVis = some false)

/-- Language `L` belongs to `RTISP(T, S)` if some reversible `k`-work-tape TM (`k ≥ 1`)
decides `L` within time `T |x|` and visited work-tape space `S |x|`. -/
def InRTISP (T S : ℕ → ℕ) (L : List Bool → Prop) : Prop :=
  ∃ (k q : ℕ) (M : MultiTM k q), 1 ≤ k ∧ IsReversibleMultiTM M ∧
    ∀ x : List Bool,
      let initVis : Fin k → Finset ℤ := fun _ => {0}
      (L x → runSpaceTime M x (S x.length) (T x.length) (initCore k q) initVis = some true) ∧
      (¬ L x → runSpaceTime M x (S x.length) (T x.length) (initCore k q) initVis = some false)

/-- A bound `f : ℕ → ℕ` is Turing-computable if its unary graph
`{ 1^n 0 1^{f(n)} : n ∈ ℕ }` is decided by some halting multi-tape Turing machine. -/
def IsComputableBound (f : ℕ → ℕ) : Prop :=
  ∃ (k q : ℕ) (M : MultiTM k q), 1 ≤ k ∧
    ∀ x : List Bool,
      let inGraph : Prop :=
        ∃ n : ℕ, x = List.replicate n true ++ [false] ++ List.replicate (f n) true
      ∃ (fuel spaceLim : ℕ),
        let initVis : Fin k → Finset ℤ := fun _ => {0}
        (inGraph → runSpaceTime M x spaceLim fuel (initCore k q) initVis = some true) ∧
        (¬ inGraph → runSpaceTime M x spaceLim fuel (initCore k q) initVis = some false)

/--
**Frank–Ammer Reversible Space-Time Separation Conjecture** (arXiv:1708.08480v1):
There exist Turing-computable time and space bounds `T, S` (`T n ≥ n + 1`, `S n ≥ max n 1`, so
space accounts for at least the input length and excludes the sublinear read-only-input regime
solved in §6) and a language `L` decidable by a conventional multi-tape Turing machine in
`TISP(T, S)` that cannot be decided by any reversible multi-tape Turing machine within
`RTISP(C * T + C, C * S + C)` for any constant factor `C ≥ 1`.
-/
def ReversibleSpaceTimeSeparationConjecture : Prop :=
  ∃ (T S : ℕ → ℕ) (L : List Bool → Prop),
    IsComputableBound T ∧ IsComputableBound S ∧
    (∀ n, n + 1 ≤ T n ∧ n ≤ S n ∧ 1 ≤ S n) ∧
    InTISP T S L ∧
    ∀ C : ℕ, 1 ≤ C → ¬ InRTISP (fun n => C * T n + C) (fun n => C * S n + C) L

/-! ### Sanity Theorems -/

/-- Sanity check 1: every head shift `shiftZ s` is injective on `ℤ`. -/
theorem shiftZ_injective (s : Shift) : Function.Injective (shiftZ s) := by
  intro a b h
  cases s <;> dsimp [shiftZ] at h <;> omega

/-- Sanity check 2: every reversible space-time class is contained in its irreversible
counterpart (`RTISP(T, S) ⊆ TISP(T, S)`). -/
theorem rtisp_subset_tisp {T S : ℕ → ℕ} {L : List Bool → Prop}
    (h : InRTISP T S L) : InTISP T S L :=
  let ⟨k, q, M, hk, _, hM⟩ := h
  ⟨k, q, M, hk, hM⟩

/-- Explicit 1-tape reversible machine that writes back the scanned work cell unchanged and
shifts both heads right. -/
def shiftRightTM : MultiTM 1 0 :=
  fun _ _ workCells => .step 0 .right workCells (fun _ => .right)

/-- Sanity check 3: `shiftRightTM` is genuinely reversible (`stepCore` is globally injective). -/
theorem isReversibleMultiTM_shiftRight : IsReversibleMultiTM shiftRightTM := by
  intro x c₁ c₂ c' h₁ h₂
  rcases c₁ with ⟨s₁, inPos₁, workPos₁, tapes₁⟩
  rcases c₂ with ⟨s₂, inPos₂, workPos₂, tapes₂⟩
  have h₁₂ : stepCore shiftRightTM x (s₁, inPos₁, workPos₁, tapes₁) =
      stepCore shiftRightTM x (s₂, inPos₂, workPos₂, tapes₂) :=
    h₁.trans h₂.symm
  change some ((0 : Fin 1), shiftZ .right inPos₁, fun i => shiftZ .right (workPos₁ i),
      fun i p => if p = workPos₁ i then tapes₁ i (workPos₁ i) else tapes₁ i p) =
    some ((0 : Fin 1), shiftZ .right inPos₂, fun i => shiftZ .right (workPos₂ i),
      fun i p => if p = workPos₂ i then tapes₂ i (workPos₂ i) else tapes₂ i p) at h₁₂
  injection h₁₂ with hprod
  have hin : shiftZ .right inPos₁ = shiftZ .right inPos₂ := congrArg (fun p => p.2.1) hprod
  have hwork : (fun i => shiftZ .right (workPos₁ i)) = (fun i => shiftZ .right (workPos₂ i)) :=
    congrArg (fun p => p.2.2.1) hprod
  have htapes :
      (fun i p => if p = workPos₁ i then tapes₁ i (workPos₁ i) else tapes₁ i p) =
      (fun i p => if p = workPos₂ i then tapes₂ i (workPos₂ i) else tapes₂ i p) :=
    congrArg (fun p => p.2.2.2) hprod
  have hs : s₁ = s₂ := Fin.ext (by omega)
  have hinPos : inPos₁ = inPos₂ := shiftZ_injective .right hin
  have hworkPos : workPos₁ = workPos₂ := by
    funext i
    exact shiftZ_injective .right (congr_fun hwork i)
  have htapesEq : tapes₁ = tapes₂ := by
    funext i p
    have hp := congr_fun (congr_fun htapes i) p
    have hl : (if p = workPos₁ i then tapes₁ i (workPos₁ i) else tapes₁ i p) = tapes₁ i p := by
      by_cases h : p = workPos₁ i
      · simp [h]
      · simp [h]
    have hr : (if p = workPos₂ i then tapes₂ i (workPos₂ i) else tapes₂ i p) = tapes₂ i p := by
      by_cases h : p = workPos₂ i
      · simp [h]
      · simp [h]
    rw [hl, hr] at hp
    exact hp
  subst hs
  subst hinPos
  subst hworkPos
  subst htapesEq
  rfl

/-- Trivial 1-tape machine that immediately accepts every input. -/
def acceptAllTM : MultiTM 1 0 :=
  fun _ _ _ => .accept

/-- Sanity check 4: the universal language `fun _ => True` is in `TISP(n + 1, 1)`. -/
theorem inTISP_univ : InTISP (fun n => n + 1) (fun _ => 1) (fun _ => True) := by
  refine ⟨1, 0, acceptAllTM, le_rfl, fun x => ⟨fun _ => ?_, fun h => (h trivial).elim⟩⟩
  change
    (if (1 : ℕ) < ∑ _i : Fin 1, ({0} : Finset ℤ).card then none else some true) = some true
  simp

end DriveCurated.Batch208.TC1091
