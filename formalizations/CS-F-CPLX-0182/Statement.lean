import Mathlib.Data.Fin.Basic

/-!
# CS-F-CPLX-0182 — Does $\mathsf{E}^{\mathsf{NP}}$ require near-maximum circuit size?

Let $\mathsf{E}^{\mathsf{NP}} = \mathsf{DTIME}[2^{O(n)}]^{\mathsf{NP}}$. Is there a language
$L \in \mathsf{E}^{\mathsf{NP}}$ such that, for infinitely many $n$, the Boolean function
$L \cap \{0,1\}^n$ has no Boolean circuit of size $2^n / n$?

## References
- Lijie Chen, Shuichi Hirahara, and Hanlin Ren,
  *Symmetric Exponential Time Requires Near-Maximum Circuit Size*,
  arXiv:2309.12912 (2023).
- Zeyong Li,
  *Symmetric Exponential Time Requires Near-Maximum Circuit Size: Simplified, Truly Uniform*,
  arXiv:2310.17762 (2023).
- Hanlin Ren and Ryan Williams,
  *Near-Maximum Circuit Lower Bounds for Exponential Time with Merlin-Arthur Queries*,
  arXiv:2607.09963 (2026).
-/

namespace Boundless.Curated.CS_F_CPLX_0182

/-- A single gate in a fan-in-2 Boolean circuit over the full binary basis $B_2$.
Gate `i` reads from two strictly earlier wires in `Fin (n + i)` so acyclicity holds by
construction. -/
structure Gate (n i : ℕ) where
  op : Bool → Bool → Bool
  left : Fin (n + i)
  right : Fin (n + i)

/-- A fan-in-2 Boolean circuit on `n` input variables with `size` gates. -/
structure BoolCircuit (n : ℕ) where
  size : ℕ
  gates : (i : Fin size) → Gate n i.val
  output : Fin (n + size)

/-- Recursive evaluation of wire `k < n + C.size` in `C` on Boolean input `x`. -/
def BoolCircuit.evalWire {n : ℕ} (C : BoolCircuit n) (x : Fin n → Bool) :
    (k : ℕ) → k < n + C.size → Bool
  | k, hk =>
    if h : k < n then
      x ⟨k, h⟩
    else
      let idx : Fin C.size := ⟨k - n, by omega⟩
      let g := C.gates idx
      have hidx : idx.val = k - n := rfl
      have hL : g.left.val < k := by
        have := g.left.isLt
        omega
      have hR : g.right.val < k := by
        have := g.right.isLt
        omega
      g.op
        (C.evalWire x g.left.val (by omega))
        (C.evalWire x g.right.val (by omega))
termination_by k => k

/-- Value computed by circuit `C` on input `x`. -/
def BoolCircuit.eval {n : ℕ} (C : BoolCircuit n) (x : Fin n → Bool) : Bool :=
  C.evalWire x C.output.val C.output.isLt

/-- Predicate asserting that circuit `C` computes the $n$-bit Boolean function `f`. -/
def BoolCircuit.computes {n : ℕ} (C : BoolCircuit n) (f : (Fin n → Bool) → Bool) : Prop :=
  ∀ x : Fin n → Bool, C.eval x = f x

/-- A CNF formula is a list of clauses, each a list of signed literals `(var, isPositive)`. -/
abbrev CnfFormula := List (List (ℕ × Bool))

/-- Evaluate a CNF formula under a truth assignment `α : ℕ → Bool`. -/
def evalCnf (φ : CnfFormula) (α : ℕ → Bool) : Bool :=
  φ.all fun clause => clause.any fun lit => (α lit.1 == lit.2)

/-- Satisfiability of a CNF formula (the canonical $\mathsf{NP}$-complete problem SAT). -/
def isSatisfiable (φ : CnfFormula) : Prop :=
  ∃ α : ℕ → Bool, evalCnf φ α = true

/-- Decode a binary-encoded natural number from tape symbols `1` (bit 0) and `2` (bit 1). -/
def decodeBinNat : List ℕ → Option ℕ
  | [] => none
  | [1] => some 0
  | [2] => some 1
  | 1 :: rest => (decodeBinNat rest).map (fun v => 2 * v)
  | 2 :: rest => (decodeBinNat rest).map (fun v => 2 * v + 1)
  | _ :: _ => none

/-- Decode a query string over `{1, 2, 3, 4, 5}` into a CNF formula:
`1`/`2` encode variable-index bits, `3` terminates a positive literal, `4` terminates a
negative literal, and `5` terminates a clause. -/
def decodeCnfAux : List ℕ → List ℕ → List (ℕ × Bool) → CnfFormula → Option CnfFormula
  | [], [], [], clauses => some clauses.reverse
  | [], _, _, _ => none
  | 1 :: rest, bits, curClause, clauses =>
    decodeCnfAux rest (1 :: bits) curClause clauses
  | 2 :: rest, bits, curClause, clauses =>
    decodeCnfAux rest (2 :: bits) curClause clauses
  | 3 :: rest, bits, curClause, clauses =>
    match decodeBinNat bits.reverse with
    | some v => decodeCnfAux rest [] ((v, true) :: curClause) clauses
    | none => none
  | 4 :: rest, bits, curClause, clauses =>
    match decodeBinNat bits.reverse with
    | some v => decodeCnfAux rest [] ((v, false) :: curClause) clauses
    | none => none
  | 5 :: rest, [], curClause, clauses =>
    decodeCnfAux rest [] [] (curClause.reverse :: clauses)
  | _ :: _, _, _, _ => none

/-- Decode a query tape string into a CNF formula. -/
def decodeCnf (q : List ℕ) : Option CnfFormula :=
  decodeCnfAux q [] [] []

/-- Specification of the canonical CNF-SAT oracle on query tape strings. -/
def satOracleSpec (q : List ℕ) : Prop :=
  match decodeCnf q with
  | some φ => isSatisfiable φ
  | none => False

/-- Predicate asserting that `O : List ℕ → Bool` is the exact CNF-SAT oracle. -/
def IsSatOracle (O : List ℕ → Bool) : Prop :=
  ∀ q : List ℕ, O q = true ↔ satOracleSpec q

/-- Encode a binary input string `x : List Bool` onto tape `0` using `1` for `false` and
`2` for `true` (`0` is reserved for blank). -/
def encodeBits (x : List Bool) : List ℕ :=
  x.map fun b => if b then 2 else 1

/-- Tape head movement direction on an oracle multitape Turing machine. -/
inductive Move where
  | left
  | stay
  | right
  deriving DecidableEq

/-- Integer offset induced by a head movement. -/
def Move.delta : Move → ℤ
  | .left => -1
  | .stay => 0
  | .right => 1

/-- A deterministic multitape oracle Turing machine. Tape `0` holds input and output,
tape `1` is the dedicated oracle query tape, and any additional tapes are work tapes.
When entering a state with `isQuery s = true`, the machine queries the oracle on the
contiguous non-blank prefix of tape `1` starting at cell `0`, clears tape `1`, resets its
head to `0`, and transitions to `queryYes` or `queryNo` in one step. -/
structure OracleTM where
  numTapes : ℕ
  hTapes : 2 ≤ numTapes
  numStates : ℕ
  hStates : 0 < numStates
  alphabetSize : ℕ
  hAlpha : 6 ≤ alphabetSize
  initState : Fin numStates
  isHalt : Fin numStates → Bool
  isQuery : Fin numStates → Bool
  queryYes : Fin numStates
  queryNo : Fin numStates
  transition :
    Fin numStates → (Fin numTapes → Fin alphabetSize) →
      Fin numStates × (Fin numTapes → Fin alphabetSize × Move)

/-- Runtime configuration of an oracle multitape Turing machine. -/
structure OracleConfig (M : OracleTM) where
  state : Fin M.numStates
  tapes : Fin M.numTapes → ℤ → ℕ
  heads : Fin M.numTapes → ℤ
  steps : ℕ

/-- Initial configuration with `input` on tape `0` at positions `0, ..., len - 1` and all
other cells blank (`0`). -/
def OracleTM.initConfig (M : OracleTM) (input : List ℕ) : OracleConfig M where
  state := M.initState
  tapes := fun t pos =>
    if t.val = 0 then
      if 0 ≤ pos then
        match input[pos.toNat]? with
        | some sym => sym
        | none => 0
      else 0
    else 0
  heads := fun _ => 0
  steps := 0

/-- Read the contiguous non-blank prefix of a tape starting at index `i` with fuel bound
`fuel`. Since tape `1` starts blank and its head moves at most one cell per step, fuel
`cfg.steps` is always sufficient to capture the entire written query. -/
def readNonBlankPrefix (tape : ℤ → ℕ) : ℕ → ℤ → List ℕ
  | 0, _ => []
  | fuel + 1, i =>
    let sym := tape i
    if sym = 0 then [] else sym :: readNonBlankPrefix tape fuel (i + 1)

/-- Single deterministic step of `M` with oracle `O`. -/
def OracleTM.step (M : OracleTM) (O : List ℕ → Bool) (cfg : OracleConfig M) :
    OracleConfig M :=
  if M.isHalt cfg.state then
    cfg
  else if M.isQuery cfg.state then
    let queryTape : Fin M.numTapes := ⟨1, by have := M.hTapes; omega⟩
    let q := readNonBlankPrefix (cfg.tapes queryTape) cfg.steps 0
    let ans := O q
    { state := if ans then M.queryYes else M.queryNo
      tapes := fun t pos => if t.val = 1 then 0 else cfg.tapes t pos
      heads := fun t => if t.val = 1 then 0 else cfg.heads t
      steps := cfg.steps + 1 }
  else
    let readSyms : Fin M.numTapes → Fin M.alphabetSize := fun t =>
      let sym := cfg.tapes t (cfg.heads t)
      if h : sym < M.alphabetSize then ⟨sym, h⟩ else ⟨0, by have := M.hAlpha; omega⟩
    let (nextState, actions) := M.transition cfg.state readSyms
    { state := nextState
      tapes := fun t pos =>
        if pos = cfg.heads t then (actions t).1.val else cfg.tapes t pos
      heads := fun t => cfg.heads t + (actions t).2.delta
      steps := cfg.steps + 1 }

/-- Run `M` with oracle `O` for `t` steps from the initial configuration on `input`. -/
def OracleTM.run (M : OracleTM) (O : List ℕ → Bool) (input : List ℕ) :
    ℕ → OracleConfig M
  | 0 => M.initConfig input
  | t + 1 => M.step O (M.run O input t)

/-- Membership of a binary language `L : List Bool → Bool` in
$\mathsf{E}^{\mathsf{NP}} = \mathsf{DTIME}[2^{O(n)}]^{\mathsf{NP}}$, modeled via the
canonical $\mathsf{NP}$-complete oracle CNF-SAT. -/
def InEWithNP (L : List Bool → Bool) : Prop :=
  ∃ (M : OracleTM) (c : ℕ), 0 < c ∧
    ∀ (O : List ℕ → Bool), IsSatOracle O →
      ∀ x : List Bool,
        ∃ t ≤ 2 ^ (c * (x.length + 1)),
          let cfg := M.run O (encodeBits x) t
          M.isHalt cfg.state = true ∧
          (cfg.tapes ⟨0, by have := M.hTapes; omega⟩ 0 = 2 ↔ L x = true)

/--
Does $\mathsf{E}^{\mathsf{NP}}$ require near-maximum circuit size?
There exists a language $L \in \mathsf{E}^{\mathsf{NP}} = \mathsf{DTIME}[2^{O(n)}]^{\mathsf{NP}}$
such that for infinitely many input lengths $n \ge 1$, the restriction of $L$ to $\{0,1\}^n$
cannot be computed by any fan-in-2 Boolean circuit of size at most $2^n / n$
(written without integer division as `C.size * n ≤ 2 ^ n`).
-/
def OpenProblem : Prop :=
  ∃ L : List Bool → Bool,
    InEWithNP L ∧
    ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ 1 ≤ n ∧
      ∀ C : BoolCircuit n, C.size * n ≤ 2 ^ n →
        ¬ C.computes (fun x => L (List.ofFn x))

end Boundless.Curated.CS_F_CPLX_0182
