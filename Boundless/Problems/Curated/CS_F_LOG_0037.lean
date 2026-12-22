import Mathlib.Data.Finset.Basic
import Mathlib.Data.Nat.Digits.Defs

/-!
# Open Problem CS-F-LOG-0037: Decidability of First-Order Definability for Regular Tree Languages

## Problem Statement
Given a regular language `L` of finite labelled ranked trees (represented by a deterministic
bottom-up finite tree automaton over finite labelled binary trees), is it decidable whether
`L` is definable by a first-order sentence over the ordered tree signature
`{=, <, S_1, S_2, (P_a)_{a in Sigma}}`, consisting of equality, the strict tree
(ancestor/descendant) order `<`, the indexed child/successor predicates `S_1` (left child)
and `S_2` (right child), and the unary label predicates `(P_a)` (Blumensath,
arXiv:2407.01169, Definition 2.6(b))?

## References
- Wolfgang Thomas,
  *Logical aspects in the study of tree languages*,
  Ninth Colloquium on Trees in Algebra and Programming (CAAP 1984), pp. 31-49.
- Achim Blumensath,
  *Some Remarks on First-Order Definable Tree Languages*,
  arXiv:2407.01169 (July 2024; Definition 2.6(b)).
-/

namespace Boundless.Curated.CS_F_LOG_0037

/-! ### Self-Delimiting Binary Encodings -/

/-- Little-endian binary representation of a natural number (empty list for 0). -/
def natToBits (n : ℕ) : List Bool :=
  (Nat.digits 2 n).map (· == 1)

/-- Self-delimiting encoding of a bitstring: each bit `b` is encoded as `[true, b]`,
terminated by `[false, false]`. -/
def delimitBits (bs : List Bool) : List Bool :=
  (bs.flatMap fun b => [true, b]) ++ [false, false]

/-- Self-delimiting binary encoding of a natural number. -/
def encodeNat (n : ℕ) : List Bool :=
  delimitBits (natToBits n)

/-! ### Finite Labelled Binary Trees and Tree Automata -/

/-- Finite full binary trees whose nodes carry labels from `Fin k`. -/
inductive BinTree (k : ℕ) where
  | leaf (label : Fin k)
  | branch (label : Fin k) (left right : BinTree k)

/-- A deterministic bottom-up finite tree automaton (DTA) over finite labelled binary trees
with label alphabet `Fin k` and state set `Fin numStates`. -/
structure DTA (k : ℕ) where
  numStates : ℕ
  posStates : 1 ≤ numStates
  leafTrans : Fin k → Fin numStates
  branchTrans : Fin k → Fin numStates → Fin numStates → Fin numStates
  accept : Fin numStates → Bool

/-- Bottom-up evaluation of a DTA on a finite labelled binary tree. -/
def DTA.run {k : ℕ} (A : DTA k) : BinTree k → Fin A.numStates
  | BinTree.leaf a => A.leafTrans a
  | BinTree.branch a l r => A.branchTrans a (A.run l) (A.run r)

/-- Acceptance predicate of a DTA on a finite labelled binary tree. -/
def DTA.accepts {k : ℕ} (A : DTA k) (t : BinTree k) : Bool :=
  A.accept (A.run t)

/-- Canonical self-delimiting binary encoding of a DTA over `Fin k`. -/
def encodeDTA (k : ℕ) (A : DTA k) : List Bool :=
  let alph := List.finRange k
  let states := List.finRange A.numStates
  let leafBits := alph.flatMap fun a => encodeNat (A.leafTrans a).val
  let branchBits :=
    alph.flatMap fun a =>
      states.flatMap fun s₁ =>
        states.flatMap fun s₂ =>
          encodeNat (A.branchTrans a s₁ s₂).val
  let accBits := states.map fun s => A.accept s
  encodeNat k ++ encodeNat A.numStates ++ leafBits ++ branchBits ++ delimitBits accBits

/-! ### First-Order Logic over the Ordered Tree Signature `{=, <, S_1, S_2, (P_a)}` -/

/-- Label at position `p : List Bool` (`false` = left, `true` = right) in tree `t`,
or `none` if `p` is not a valid node position of `t`. -/
def labelAt {k : ℕ} : BinTree k → List Bool → Option (Fin k)
  | BinTree.leaf a, [] => some a
  | BinTree.leaf _, _ :: _ => none
  | BinTree.branch a _ _, [] => some a
  | BinTree.branch _ l _, false :: rest => labelAt l rest
  | BinTree.branch _ _ r, true :: rest => labelAt r rest

/-- `p` is a valid node position in `t`. -/
def validPos {k : ℕ} (t : BinTree k) (p : List Bool) : Prop :=
  (labelAt t p).isSome = true

/-- First-order formulas over the ordered binary tree signature `{=, <, S_1, S_2, (P_a)}`:
- `eq x y`: equality `x = y`,
- `desc x y`: strict tree (ancestor/descendant) order `x < y`,
- `leftChild x y`: left-child successor `S_1(x, y)` (`y` is the left child of `x`),
- `rightChild x y`: right-child successor `S_2(x, y)` (`y` is the right child of `x`),
- `label a x`: unary label predicate `P_a(x)`. -/
inductive FOFormula (k : ℕ) where
  | eq (x y : ℕ)
  | desc (x y : ℕ)
  | leftChild (x y : ℕ)
  | rightChild (x y : ℕ)
  | label (a : Fin k) (x : ℕ)
  | neg (φ : FOFormula k)
  | conj (φ ψ : FOFormula k)
  | existsNode (x : ℕ) (φ : FOFormula k)

/-- Set of free variable indices in an FO formula. -/
def FOFormula.freeVars {k : ℕ} : FOFormula k → Finset ℕ
  | FOFormula.eq x y => {x, y}
  | FOFormula.desc x y => {x, y}
  | FOFormula.leftChild x y => {x, y}
  | FOFormula.rightChild x y => {x, y}
  | FOFormula.label _ x => {x}
  | FOFormula.neg φ => φ.freeVars
  | FOFormula.conj φ ψ => φ.freeVars ∪ ψ.freeVars
  | FOFormula.existsNode x φ => φ.freeVars.erase x

/-- Satisfaction of an FO formula in tree `t` under variable assignment `env : ℕ → List Bool`. -/
def evalFO {k : ℕ} (t : BinTree k) (env : ℕ → List Bool) : FOFormula k → Prop
  | FOFormula.eq x y => env x = env y
  | FOFormula.desc x y => List.IsPrefix (env x) (env y) ∧ env x ≠ env y
  | FOFormula.leftChild x y => env y = env x ++ [false]
  | FOFormula.rightChild x y => env y = env x ++ [true]
  | FOFormula.label a x => labelAt t (env x) = some a
  | FOFormula.neg φ => ¬ evalFO t env φ
  | FOFormula.conj φ ψ => evalFO t env φ ∧ evalFO t env ψ
  | FOFormula.existsNode x φ =>
      ∃ p : List Bool, validPos t p ∧
        evalFO t (fun v => if v = x then p else env v) φ

/-- The regular tree language recognized by `A` is definable by a first-order sentence
over `{=, <, S_1, S_2, (P_a)}`. -/
def isFODefinable (k : ℕ) (A : DTA k) : Prop :=
  ∃ φ : FOFormula k,
    φ.freeVars = ∅ ∧
    ∀ t : BinTree k, A.accepts t = true ↔ evalFO t (fun _ => []) φ

/-! ### Deterministic Single-Tape Turing Machine Model -/

/-- Head movement direction for a single-tape Turing machine. -/
inductive Dir where
  | left | stay | right
  deriving DecidableEq

/-- A deterministic single-tape Turing machine over the ternary tape alphabet
`Fin 3` (`0` = blank, `1` = `false`, `2` = `true`), with `numStates` states,
initial state `0`, and halting state `1` (requiring `2 ≤ numStates`). -/
structure DetTM where
  numStates : ℕ
  two_le : 2 ≤ numStates
  transition : Fin numStates → Fin 3 → Fin numStates × Fin 3 × Dir

/-- Machine configuration: control state, tape function `ℤ → Fin 3`, and head position. -/
structure TMConfig (M : DetTM) where
  state : Fin M.numStates
  tape : ℤ → Fin 3
  head : ℤ

/-- Initial configuration with input bits written on cells `0, 1, ..., input.length - 1`. -/
def DetTM.initConfig (M : DetTM) (input : List Bool) : TMConfig M where
  state := ⟨0, lt_of_lt_of_le (by decide) M.two_le⟩
  tape := fun i =>
    if h : 0 ≤ i ∧ i.toNat < input.length then
      if input[i.toNat]'h.2 then 2 else 1
    else 0
  head := 0

/-- Single transition step (halts once in state `1`). -/
def DetTM.step (M : DetTM) (cfg : TMConfig M) : TMConfig M :=
  if cfg.state.val = 1 then cfg
  else
    let (q', sym', dir) := M.transition cfg.state (cfg.tape cfg.head)
    let tape' := fun i => if i = cfg.head then sym' else cfg.tape i
    let head' := match dir with
      | Dir.left => cfg.head - 1
      | Dir.stay => cfg.head
      | Dir.right => cfg.head + 1
    ⟨q', tape', head'⟩

/-- Configuration after `t` steps. -/
def DetTM.run (M : DetTM) (input : List Bool) : ℕ → TMConfig M
  | 0 => M.initConfig input
  | t + 1 => M.step (M.run input t)

/-- `M` halts on `input` and outputs the single Boolean decision `b` on cell `0`
(followed by blank on cell `1`). -/
def DetTM.decidesAs (M : DetTM) (input : List Bool) (b : Bool) : Prop :=
  ∃ t : ℕ,
    let cfg := M.run input t
    cfg.state.val = 1 ∧
    cfg.tape 0 = (if b then 2 else 1) ∧
    cfg.tape 1 = 0

/-! ### Open Problem Statement -/

/-- **Open Problem CS-F-LOG-0037**:
Does there exist a deterministic Turing machine `M` that halts on the encoding of every
deterministic bottom-up finite tree automaton `A` (over any non-empty finite label
alphabet `Fin k`, `1 ≤ k`) and outputs `true` if and only if the regular tree language
recognized by `A` is definable by a first-order sentence over `{=, <, S_1, S_2, (P_a)}`? -/
def OpenProblem : Prop :=
  ∃ (M : DetTM),
    ∀ (k : ℕ) (A : DTA k),
      1 ≤ k →
      (isFODefinable k A → M.decidesAs (encodeDTA k A) true) ∧
      (¬ isFODefinable k A → M.decidesAs (encodeDTA k A) false)

end Boundless.Curated.CS_F_LOG_0037
