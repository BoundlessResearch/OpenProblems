import Mathlib.Data.Fin.Basic
import Mathlib.Data.List.Basic

/-!
# TC1218 — PSPACE-Hardness of Distinguishing Causal Distance Zero from Constant Gap for Logarithmic-Depth Balanced Decision Trees

Primary source:
Sebastian Ben Daniel (2026),
"Causal distance: comparing randomized computations that must be matched in time"
(`arXiv:2612.12703v1`), Section 7, Problem 4 (`pr:dt`).
Companion paper: Sebastian Ben Daniel (2026),
"The complexity of causal distance between randomized computations"
(`arXiv:2612.12708v1`), Section 8 ("Open problems", Problem 1).

Verbatim quote (`arXiv:2612.12703v1`, Section 7, `pr:dt`):
  "Is distinguishing $d=0$ from $d\ge\gamma$ $\mathsf{PSPACE}$-hard for balanced decision trees
  of logarithmic depth and a fixed $\gamma>0$?"
Next sentence:
  "Reading one random entry of a transcript loses a factor proportional to the number of entries;
  a positive answer seems to need an encoding in which logarithmically many queries expose a
  constant fraction of disagreement even after the second tape changes its challenges."

Formalization notes:
  - Self-contained Turing machine model (`P`, `PSPACE`, `FP`, `logBound`, `polyBound`,
    `pair`, `encodeNat`, `binary`), eliminating the batch common machine-model import
    and matching OpenProblems `v4.36.0` conventions.
  - Defines binary decision trees `DecisionTree N`, causal couplings `CausalCoupling N`,
    balanced predicate `2 * trueCount F = 2^N`, causal disagreement count `disagreeCount`,
    and the promise problem `(CausalDistZeroLang c, CausalDistFarLang c num den)` under
    logarithmic depth `≤ logBound c N` and fixed rational gap `γ = num / den > 0`.
  - Sanity witness `tc1218_sanity_witness` proves that for `N = 2`, the depth-1 projection tree
    `F(X) = X₀` is balanced and attains causal disagreement `0` with itself under the
    identity causal coupling.
-/

namespace DriveCurated.Batch240.TC1218

/-! ### Self-Contained Complexity Classes (`P`, `PSPACE`, `FP`) -/

abbrev Language := List Bool → Prop
abbrev Cell := Option Bool

structure Tape where
  left : List Cell
  right : List Cell

def move (t : Tape) (write : Cell) (goRight : Bool) : Tape :=
  if goRight then ⟨write :: t.left, t.right.tail⟩
  else ⟨t.left.tail, t.left.head?.join :: write :: t.right.tail⟩

inductive Instruction (q : Nat) where
  | accept | reject
  | step (next : Fin (q + 1)) (write : Cell) (goRight : Bool)

abbrev Table (q : Nat) := Fin (q + 1) → Cell → Bool → Instruction q

def run {q : Nat} (m : Table q) (choose : Nat → Bool) :
    Nat → Fin (q + 1) → Tape → Bool
  | 0, _, _ => false
  | fuel + 1, state, tape =>
      match m state tape.right.head?.join (choose fuel) with
      | .accept => true
      | .reject => false
      | .step next write dir => run m choose fuel next (move tape write dir)

def initTape (x : List Bool) : Tape := ⟨[], x.map some⟩

def TimeRecognized (branching : Bool) (T : Nat → Nat) (L : Language) : Prop :=
  ∃ (q : Nat) (m : Table q), ∀ x,
    L x ↔ ∃ choices : Nat → Bool,
      run m (fun i => branching && choices i) (T x.length) 0 (initTape x) = true

def polyBound (c k n : Nat) : Nat := c * (n + 1) ^ k
def logBound (c n : Nat) : Nat := c * (Nat.log2 (n + 1) + 1)

def P (L : Language) : Prop := ∃ c k, TimeRecognized false (polyBound c k) L

inductive Shift where
  | left | stay | right

inductive SInstruction (q : Nat) where
  | accept | reject
  | step (next : Fin (q + 1)) (write : Cell) (workRight : Bool) (input : Shift)

abbrev STable (q : Nat) := Fin (q + 1) → Cell → Cell → Bool → SInstruction q

def inputCell (x : List Bool) (pos : Nat) : Cell :=
  if pos = 0 then none else x[pos - 1]?

def shiftPos (n pos : Nat) : Shift → Nat
  | .left => pos - 1
  | .stay => pos
  | .right => min (pos + 1) (n + 1)

def span (t : Tape) : Nat := t.left.length + max 1 t.right.length

def srun {q : Nat} (m : STable q) (x : List Bool) (width : Nat) (choose : Nat → Bool) :
    Nat → Fin (q + 1) → Nat → Tape → Bool
  | 0, _, _, _ => false
  | f + 1, s, pos, t =>
      if width < span t then false else
      match m s (inputCell x pos) t.right.head?.join (choose f) with
      | .accept => true
      | .reject => false
      | .step next w d sh => srun m x width choose f next (shiftPos x.length pos sh) (move t w d)

def SpaceRecognized (branching : Bool) (S : Nat → Nat) (L : Language) : Prop :=
  ∃ (q : Nat) (m : STable q), ∀ x,
    L x ↔ ∃ (choices : Nat → Bool) (fuel : Nat),
      srun m x (S x.length) (fun i => branching && choices i) fuel 0 0 ⟨[], []⟩ = true

def PSPACE (L : Language) : Prop := ∃ c k, SpaceRecognized false (polyBound c k) L

def pair (x y : List Bool) : List Bool := List.replicate x.length true ++ [false] ++ x ++ y
def encodeNat (k : Nat) : List Bool := List.replicate k true ++ [false]

def binary : Nat → List Bool
  | 0 => []
  | n + 1 => ((n + 1) % 2 == 1) :: binary ((n + 1) / 2)
decreasing_by omega

def lengthLang (f : List Bool → List Bool) : Language :=
  fun z => ∃ x i, z = pair x (binary i) ∧ i < (f x).length

def bitLang (f : List Bool → List Bool) : Language :=
  fun z => ∃ x i, z = pair x (binary i) ∧ (f x).getD i false = true

def PolyLength (f : List Bool → List Bool) : Prop :=
  ∃ c k, ∀ x, (f x).length ≤ polyBound c k x.length

def FP (f : List Bool → List Bool) : Prop :=
  PolyLength f ∧ P (lengthLang f) ∧ P (bitLang f)

/-! ### Balanced Decision Trees, Causal Couplings, and Gap-PSPACE Hardness -/

/-- A binary decision tree querying `N` Boolean fair-coin bits. -/
inductive DecisionTree (N : Nat) where
  | leaf (b : Bool)
  | branch (var : Fin N) (lo hi : DecisionTree N)

def DecisionTree.eval {N : Nat} (x : Fin N → Bool) : DecisionTree N → Bool
  | .leaf b => b
  | .branch i lo hi => if x i then hi.eval x else lo.eval x

def DecisionTree.depth {N : Nat} : DecisionTree N → Nat
  | .leaf _ => 0
  | .branch _ lo hi => 1 + max lo.depth hi.depth

/-- A causal coupling `e` flips bit `i` as a deterministic Boolean function of the strictly
earlier bits `X_0, ..., X_{i-1}` (by Yao's principle, extremal causal couplings are deterministic). -/
abbrev CausalCoupling (N : Nat) := ∀ (i : Fin N), (Fin i.val → Bool) → Bool

/-- Applies causal coupling `e` to coin tape `x : Fin N → Bool`. -/
def applyCoupling {N : Nat} (e : CausalCoupling N) (x : Fin N → Bool) : Fin N → Bool :=
  fun i => xor (x i) (e i (fun j => x ⟨j.val, Nat.lt_trans j.isLt i.isLt⟩))

/-- List of all `2^N` Boolean tapes of length `N`. -/
def allTapes : (N : Nat) → List (Fin N → Bool)
  | 0 => [fun i => Fin.elim0 i]
  | N + 1 =>
      let prev := allTapes N
      (prev.map fun x => fun i : Fin (N + 1) => if h : i.val < N then x ⟨i.val, h⟩ else false) ++
      (prev.map fun x => fun i : Fin (N + 1) => if h : i.val < N then x ⟨i.val, h⟩ else true)

/-- Number of tapes on which `F` outputs `true`. -/
def trueCount {N : Nat} (F : DecisionTree N) : Nat :=
  ((allTapes N).filter (fun x => F.eval x)).length

/-- `F` is balanced iff `Pr[F(X) = true] = 1/2`. -/
def IsBalancedTree {N : Nat} (F : DecisionTree N) : Prop :=
  2 * trueCount F = 2 ^ N

/-- Number of tapes on which `F(X) ≠ G(e(X))`. -/
def disagreeCount {N : Nat} (F G : DecisionTree N) (e : CausalCoupling N) : Nat :=
  ((allTapes N).filter (fun x => F.eval x != G.eval (applyCoupling e x))).length

/-- Prefix-free encoding of a decision tree. -/
def encodeDecisionTree {N : Nat} : DecisionTree N → List Bool
  | .leaf b => [false, b]
  | .branch i lo hi => [true] ++ encodeNat i.val ++ encodeDecisionTree lo ++ encodeDecisionTree hi

/-- Yes-promise instances: balanced logarithmic-depth trees `(F, G)` with causal distance `d = 0`. -/
def CausalDistZeroLang (c : Nat) : Language :=
  fun w => ∃ (N : Nat) (F G : DecisionTree N),
    2 ≤ N ∧
    IsBalancedTree F ∧ IsBalancedTree G ∧
    F.depth ≤ logBound c N ∧ G.depth ≤ logBound c N ∧
    w = pair (encodeNat N) (pair (encodeDecisionTree F) (encodeDecisionTree G)) ∧
    ∃ e : CausalCoupling N, disagreeCount F G e = 0

/-- No-promise instances: balanced logarithmic-depth trees `(F, G)` with `d ≥ num / den`. -/
def CausalDistFarLang (c num den : Nat) : Language :=
  fun w => ∃ (N : Nat) (F G : DecisionTree N),
    2 ≤ N ∧
    IsBalancedTree F ∧ IsBalancedTree G ∧
    F.depth ≤ logBound c N ∧ G.depth ≤ logBound c N ∧
    w = pair (encodeNat N) (pair (encodeDecisionTree F) (encodeDecisionTree G)) ∧
    ∀ e : CausalCoupling N, num * (2 ^ N) ≤ den * disagreeCount F G e

/--
**Open Problem (`arXiv:2612.12703v1`, Section 7, Problem 4; `arXiv:2612.12708v1`, Section 8):**
Is distinguishing causal distance `d = 0` from `d ≥ γ` `PSPACE`-hard for balanced decision
trees of logarithmic depth and some fixed rational gap `γ = num / den > 0`?
-/
def CausalDistanceLogDepthPSPACEHard : Prop :=
  ∃ (c num den : Nat),
    1 ≤ c ∧ 1 ≤ num ∧ 1 ≤ den ∧
    ∀ (L : Language), PSPACE L →
      ∃ (f : List Bool → List Bool), FP f ∧
        (∀ x, L x → CausalDistZeroLang c (f x)) ∧
        (∀ x, ¬ L x → CausalDistFarLang c num den (f x))

/-- Sanity witness for TC1218: for `N = 2`, the depth-1 projection tree `F(X) = X₀` is balanced
and achieves causal disagreement `0` with itself under the identity causal coupling. -/
theorem tc1218_sanity_witness :
    let F : DecisionTree 2 := .branch ⟨0, by omega⟩ (.leaf false) (.leaf true)
    let idC : CausalCoupling 2 := fun _ _ => false
    IsBalancedTree F ∧ disagreeCount F F idC = 0 := by
  exact ⟨by dsimp [IsBalancedTree]; decide, by decide⟩

end DriveCurated.Batch240.TC1218
