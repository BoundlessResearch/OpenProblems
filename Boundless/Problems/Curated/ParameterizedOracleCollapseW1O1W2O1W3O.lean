import Mathlib.Data.Fin.Basic

/-!
# TC1203: Parameterized Oracle Collapse W[1]^{O₁} = W[2]^{O₁} ≠ W[3]^{O₁} and A[1]^{O₂} = A[2]^{O₂} ≠ A[3]^{O₂}

Primary source:
  Ralph C. Bottesch,
  "On W[1]-Hardness as Evidence for Intractability",
  arXiv:1712.05766v3 [cs.CC] (July 19, 2018), Section 2.1 (Definitions 2 & 4),
  Section 3 (Definition 8), and Section 5 ("Conclusion and open problems").
  URL: https://arxiv.org/abs/1712.05766

Verbatim open quote (arXiv:1712.05766v3, Section 5):
  "More precisely, we conjecture that there exist computable parameterized oracles O_1 and O_2
   such that: W[1]^{O_1}=W[2]^{O_1} but W[2]^{O_1}\neq W[3]^{O_1}, and A[1]^{O_2}=A[2]^{O_2}
   but A[2]^{O_2}\neq A[3]^{O_2}."

Immediately following text (`Acknowledgments`):
  "I thank Harry Buhrman, Sándor Kisfaludi-Bak, and Ronald de Wolf for helpful discussions."

Formalization notes:
  - Self-contained against Mathlib `v4.36.0` (standard one-tape Turing machine model for
    computable functions and oracles, plus Bottesch's oracle `(A)RAM` and `W[t]^O` / `A[t]^O`
    machine definitions).
  - Re-formalized faithfully against Definitions 2, 4, and 8 of `arXiv:1712.05766v3`, fixing two
    fatal defects in Batch 236 `Domain6_TheoryCS.lean`:
    1. `InWClass` previously allowed an arbitrary (uncomputable) `build : List Bool → Nat → WCircuit × Nat`
       with no time bound and static oracle gates detached from guessed witnesses, collapsing
       `W[1]^O = W[2]^O = W[3]^O` trivially for every oracle `O`. Here `W[t]^O` uses Bottesch's
       oracle `W[t]`-ARAM (Definition 8): guessed values enter write-protected guess registers
       `g_0, g_1, ...`, accessible only via indirect standard-register reads `r_{g_...}` and the
       explicit oracle-move instructions `SO_MOVE`, `GO_MOVE`, `ADDR_GO_MOVE`, `OO_MOVE`, `QUERY`,
       and every guess block after the first makes at most `c'` guesses.
    2. Both `W[t]^O` and `A[t]^O` enforce computable time/register bounds `f(k)(|x| + k + 1)^c`,
       computable tail-restriction `h(k)` (all guesses AND all oracle queries occur only within the
       last `h(k)` steps), balanced oracle parameter bounds `o_0 ≤ g(k)` (computable `g`), and
       `≤ t` quantifier blocks starting with existential (`t - 1` alternations).
  - Sanity witness verifies that the constant-false parameterized oracle is computable.
-/

namespace DriveCurated.Batch236.TC1203

/-- A tape cell; `none` is blank. -/
abbrev Cell := Option Bool

/-- Two-way infinite tape: cells to the left of the head (nearest first) and from the head on. -/
structure Tape where
  left : List Cell
  right : List Cell

/-- Write `write` under the head and move one cell. -/
def move (t : Tape) (write : Cell) (goRight : Bool) : Tape :=
  if goRight then ⟨write :: t.left, t.right.tail⟩
  else ⟨t.left.tail, t.left.head?.join :: write :: t.right.tail⟩

/-- Deterministic Turing machine instruction. -/
inductive Instruction (q : Nat) where
  | accept | reject
  | step (next : Fin (q + 1)) (write : Cell) (goRight : Bool)

/-- Deterministic TM transition table. -/
abbrev Table (q : Nat) := Fin (q + 1) → Cell → Instruction q

/-- Initial tape holding the input, head on its first bit. -/
def initTape (x : List Bool) : Tape := ⟨[], x.map some⟩

/-- Prefix-free pairing `1^|x| 0 x y`. -/
def pair (x y : List Bool) : List Bool := List.replicate x.length true ++ [false] ++ x ++ y

/-- Unary prefix-free natural number encoding `1^k 0`. -/
def encodeNat (k : Nat) : List Bool := List.replicate k true ++ [false]

/-- Prefix-free encoding of a list of natural numbers (oracle query instance). -/
def encodeNatList : List Nat → List Bool
  | [] => [false]
  | a :: rest => true :: encodeNat a ++ encodeNatList rest

/-- Execute a deterministic TM with fuel, returning `some (accepted, finalTape)` upon halting
    or `none` if fuel expires. -/
def runTapeTM {q : Nat} (m : Table q) : Nat → Fin (q + 1) → Tape → Option (Bool × Tape)
  | 0, _, _ => none
  | fuel + 1, st, tape =>
    match m st tape.right.head?.join with
    | .accept => some (true, tape)
    | .reject => some (false, tape)
    | .step next write dir => runTapeTM m fuel next (move tape write dir)

/-- Decode leading unary `1`s on the right half of the halted tape as a natural number. -/
def decodeUnaryPrefix : List Cell → Nat
  | some true :: rest => 1 + decodeUnaryPrefix rest
  | _ => 0

/-- Total computable function `f : Nat → Nat`. -/
def IsComputableNatFn (f : Nat → Nat) : Prop :=
  ∃ (q : Nat) (m : Table q), ∀ k : Nat, ∃ fuel : Nat, ∃ tape : Tape,
    runTapeTM m fuel 0 (initTape (encodeNat k)) = some (true, tape) ∧
    decodeUnaryPrefix tape.right = f k

/-- A parameterized decision problem on binary strings `x` and parameter `k`. -/
abbrev ParamProblem := List Bool → Nat → Prop

/-- A parameterized decision oracle `(querySequence, queryParam) ↦ Bool`
    (`arXiv:1712.05766v3`, Section 4: query instances encoded as integer sequences). -/
abbrev ParamOracle := List Nat → Nat → Bool

/-- Computability of a parameterized oracle `O` by a halting deterministic Turing machine. -/
def IsComputableParamOracle (O : ParamOracle) : Prop :=
  ∃ (q : Nat) (m : Table q), ∀ (qs : List Nat) (qp : Nat), ∃ fuel : Nat, ∃ tape : Tape,
    runTapeTM m fuel 0 (initTape (pair (encodeNatList qs) (encodeNat qp))) =
      some (O qs qp, tape)

/--
Instructions of Bottesch's oracle `(A)RAM` / `W[t]`-ARAM (`arXiv:1712.05766v3`, Definitions 2, 4, 8):
- Standard registers `r_0, r_1, ...` (`std`)
- Write-protected guess registers `g_0, g_1, ...` (`guess`)
- Write-only oracle registers `o_0, o_1, ...` (`oracle`, with `o_0` = query parameter `k'`,
  `o_1` = query length `L`, and `o_{2..L+1}` = query integer sequence).
-/
inductive ARAMInstr where
  | halt (acc : Bool) : ARAMInstr
  | loadConst (dst val : Nat) : ARAMInstr
  | mov (dst src : Nat) : ARAMInstr
  | loadInd (dst addrReg : Nat) : ARAMInstr
  | storeInd (addrReg src : Nat) : ARAMInstr
  | add (dst a b : Nat) : ARAMInstr
  | sub (dst a b : Nat) : ARAMInstr
  | mul (dst a b : Nat) : ARAMInstr
  | div (dst a b : Nat) : ARAMInstr
  | jmpLt (a b tgt : Nat) : ARAMInstr
  | jmpEq (a b tgt : Nat) : ARAMInstr
  | jmp (tgt : Nat) : ARAMInstr
  | guessStd (isUniv : Bool) (dst : Nat) : ARAMInstr
  | guessReg (isUniv : Bool) (gid : Nat) : ARAMInstr
  | loadByGuess (dst stdBase gid : Nat) : ARAMInstr
  | soMove : ARAMInstr
  | goMove : ARAMInstr
  | addrGoMove : ARAMInstr
  | ooMove : ARAMInstr
  | query : ARAMInstr

/-- Configuration of an oracle `(A)RAM`. -/
structure ARAMState where
  pc : Nat
  std : Nat → Nat
  guess : Nat → Nat
  oracle : Nat → Nat

/-- Functional register update. -/
def setReg (arr : Nat → Nat) (idx val : Nat) : Nat → Nat :=
  fun i => if i = idx then val else arr i

/-- Extract the integer query sequence `[o_2, ..., o_{1 + len}]` from the oracle registers. -/
def readOracleSeq (oracle : Nat → Nat) (len : Nat) : List Nat :=
  (List.range len).map (fun i => oracle (2 + i))

/-- Initial `(A)RAM` configuration on input `(x, k)`: `r_0 = |x|`, `r_1 = k`, and input bits
    placed in `r_2, r_3, ...`. -/
def initARAMState (x : List Bool) (k : Nat) : ARAMState where
  pc := 0
  std := fun idx =>
    if idx = 0 then x.length
    else if idx = 1 then k
    else if idx - 2 < x.length then if x.getD (idx - 2) false then 1 else 0
    else 0
  guess := fun _ => 0
  oracle := fun _ => 0

/--
Step-bounded semantics of a parameter-bounded, tail-nondeterministic, tail-restricted oracle `(A)RAM`:
- `wRestricted = false` models `A[t]^O` (guesses allowed into standard registers; unbounded block size).
- `wRestricted = true` models `W[t]^O` (guesses isolated in `guess` registers; at most `cBlock`
  guesses in every guess block after the first).
- Every register write must stay `≤ regBound = f(k)(|x| + k + 1)^c`.
- All guesses and all oracle queries occur only within the last `tailBound = h(k)` steps
  (`tailStarted` becomes `true` on the first guess or query and permits at most `tailBound` steps
  before halting).
- All oracle queries are balanced: `o_0 ≤ qParamBound = g(k)` and query length `o_1 ≤ regBound`.
- Alternations: starts with an existential guess (`blockMode`: `0` -> `1`) with `≤ t - 1`
  alternations between existential (`1`) and universal (`2`).
-/
def aramAccepts (O : ParamOracle) (wRestricted : Bool) (prog : List ARAMInstr)
    (regBound tailBound qParamBound cBlock : Nat) :
    Nat → Bool → Nat → Nat → Nat → Bool → Nat → ARAMState → Prop
  | 0, _, _, _, _, _, _, _ => False
  | stepsLeft + 1, tailStarted, tailLeft, blockMode, altRem, inFirstBlock, remInBlock, st =>
      match prog[st.pc]? with
      | none => False
      | some (.halt acc) => acc = true
      | some (.guessStd isUniv dst) =>
          if wRestricted then False
          else if tailStarted ∧ tailLeft = 0 then False
          else if ¬ tailStarted ∧ tailBound = 0 then False
          else
            let nextTailLeft := if tailStarted then tailLeft - 1 else tailBound - 1
            let wantMode : Nat := if isUniv then 2 else 1
            if blockMode = 0 then
              if isUniv then False
              else if altRem = 0 then False
              else
                ∃ v : Nat, v ≤ regBound ∧
                  aramAccepts O wRestricted prog regBound tailBound qParamBound cBlock
                    stepsLeft true nextTailLeft 1 (altRem - 1) true cBlock
                    { st with pc := st.pc + 1, std := setReg st.std dst v }
            else if blockMode = wantMode then
              if isUniv then
                ∀ v : Nat, v ≤ regBound →
                  aramAccepts O wRestricted prog regBound tailBound qParamBound cBlock
                    stepsLeft true nextTailLeft blockMode altRem inFirstBlock remInBlock
                    { st with pc := st.pc + 1, std := setReg st.std dst v }
              else
                ∃ v : Nat, v ≤ regBound ∧
                  aramAccepts O wRestricted prog regBound tailBound qParamBound cBlock
                    stepsLeft true nextTailLeft blockMode altRem inFirstBlock remInBlock
                    { st with pc := st.pc + 1, std := setReg st.std dst v }
            else if altRem = 0 then False
            else if isUniv then
              ∀ v : Nat, v ≤ regBound →
                aramAccepts O wRestricted prog regBound tailBound qParamBound cBlock
                  stepsLeft true nextTailLeft wantMode (altRem - 1) false cBlock
                  { st with pc := st.pc + 1, std := setReg st.std dst v }
            else
              ∃ v : Nat, v ≤ regBound ∧
                aramAccepts O wRestricted prog regBound tailBound qParamBound cBlock
                  stepsLeft true nextTailLeft wantMode (altRem - 1) false cBlock
                  { st with pc := st.pc + 1, std := setReg st.std dst v }
      | some (.guessReg isUniv gid) =>
          if tailStarted ∧ tailLeft = 0 then False
          else if ¬ tailStarted ∧ tailBound = 0 then False
          else
            let nextTailLeft := if tailStarted then tailLeft - 1 else tailBound - 1
            let wantMode : Nat := if isUniv then 2 else 1
            if blockMode = 0 then
              if isUniv then False
              else if altRem = 0 then False
              else
                ∃ v : Nat, v ≤ regBound ∧
                  aramAccepts O wRestricted prog regBound tailBound qParamBound cBlock
                    stepsLeft true nextTailLeft 1 (altRem - 1) true cBlock
                    { st with pc := st.pc + 1, guess := setReg st.guess gid v }
            else if blockMode = wantMode then
              if wRestricted ∧ ¬ inFirstBlock ∧ remInBlock = 0 then False
              else
                let nextRem := if wRestricted ∧ ¬ inFirstBlock then remInBlock - 1 else remInBlock
                if isUniv then
                  ∀ v : Nat, v ≤ regBound →
                    aramAccepts O wRestricted prog regBound tailBound qParamBound cBlock
                      stepsLeft true nextTailLeft blockMode altRem inFirstBlock nextRem
                      { st with pc := st.pc + 1, guess := setReg st.guess gid v }
                else
                  ∃ v : Nat, v ≤ regBound ∧
                    aramAccepts O wRestricted prog regBound tailBound qParamBound cBlock
                      stepsLeft true nextTailLeft blockMode altRem inFirstBlock nextRem
                      { st with pc := st.pc + 1, guess := setReg st.guess gid v }
            else if altRem = 0 then False
            else if wRestricted ∧ cBlock = 0 then False
            else
              let nextRem := if wRestricted then cBlock - 1 else 0
              if isUniv then
                ∀ v : Nat, v ≤ regBound →
                  aramAccepts O wRestricted prog regBound tailBound qParamBound cBlock
                    stepsLeft true nextTailLeft wantMode (altRem - 1) false nextRem
                    { st with pc := st.pc + 1, guess := setReg st.guess gid v }
              else
                ∃ v : Nat, v ≤ regBound ∧
                  aramAccepts O wRestricted prog regBound tailBound qParamBound cBlock
                    stepsLeft true nextTailLeft wantMode (altRem - 1) false nextRem
                    { st with pc := st.pc + 1, guess := setReg st.guess gid v }
      | some .query =>
          if tailStarted ∧ tailLeft = 0 then False
          else if ¬ tailStarted ∧ tailBound = 0 then False
          else if st.oracle 0 ≤ qParamBound ∧ st.oracle 1 ≤ regBound then
            let nextTailLeft := if tailStarted then tailLeft - 1 else tailBound - 1
            let ans := O (readOracleSeq st.oracle (st.oracle 1)) (st.oracle 0)
            let outVal := if ans then 1 else 0
            aramAccepts O wRestricted prog regBound tailBound qParamBound cBlock
              stepsLeft true nextTailLeft blockMode altRem inFirstBlock remInBlock
              { st with pc := st.pc + 1, std := setReg st.std 0 outVal }
          else False
      | some instr =>
          if tailStarted ∧ tailLeft = 0 then False
          else
            let nextTailLeft := if tailStarted then tailLeft - 1 else tailLeft
            let stepWith (st' : ARAMState) : Prop :=
              aramAccepts O wRestricted prog regBound tailBound qParamBound cBlock
                stepsLeft tailStarted nextTailLeft blockMode altRem inFirstBlock remInBlock st'
            match instr with
            | .loadConst dst val =>
                if val ≤ regBound then
                  stepWith { st with pc := st.pc + 1, std := setReg st.std dst val }
                else False
            | .mov dst src =>
                let val := st.std src
                if val ≤ regBound then
                  stepWith { st with pc := st.pc + 1, std := setReg st.std dst val }
                else False
            | .loadInd dst addrReg =>
                let val := st.std (st.std addrReg)
                if val ≤ regBound then
                  stepWith { st with pc := st.pc + 1, std := setReg st.std dst val }
                else False
            | .storeInd addrReg src =>
                let val := st.std src
                if val ≤ regBound then
                  stepWith { st with pc := st.pc + 1, std := setReg st.std (st.std addrReg) val }
                else False
            | .add dst a b =>
                let val := st.std a + st.std b
                if val ≤ regBound then
                  stepWith { st with pc := st.pc + 1, std := setReg st.std dst val }
                else False
            | .sub dst a b =>
                let val := st.std a - st.std b
                if val ≤ regBound then
                  stepWith { st with pc := st.pc + 1, std := setReg st.std dst val }
                else False
            | .mul dst a b =>
                let val := st.std a * st.std b
                if val ≤ regBound then
                  stepWith { st with pc := st.pc + 1, std := setReg st.std dst val }
                else False
            | .div dst a b =>
                let val := if st.std b = 0 then 0 else st.std a / st.std b
                if val ≤ regBound then
                  stepWith { st with pc := st.pc + 1, std := setReg st.std dst val }
                else False
            | .jmpLt a b tgt =>
                let nxt := if st.std a < st.std b then tgt else st.pc + 1
                stepWith { st with pc := nxt }
            | .jmpEq a b tgt =>
                let nxt := if st.std a = st.std b then tgt else st.pc + 1
                stepWith { st with pc := nxt }
            | .jmp tgt =>
                stepWith { st with pc := tgt }
            | .loadByGuess dst stdBase gid =>
                let val := st.std (stdBase + st.guess gid)
                if val ≤ regBound then
                  stepWith { st with pc := st.pc + 1, std := setReg st.std dst val }
                else False
            | .soMove =>
                let val := st.std 0
                if val ≤ regBound then
                  stepWith { st with pc := st.pc + 1, oracle := setReg st.oracle (st.std 1) val }
                else False
            | .goMove =>
                let val := st.guess (st.std 0)
                if val ≤ regBound then
                  stepWith { st with pc := st.pc + 1, oracle := setReg st.oracle (st.std 1) val }
                else False
            | .addrGoMove =>
                let val := st.std 0
                if val ≤ regBound then
                  stepWith
                    { st with pc := st.pc + 1, oracle := setReg st.oracle (st.guess (st.std 1)) val }
                else False
            | .ooMove =>
                let val := st.oracle (st.std 0)
                if val ≤ regBound then
                  stepWith { st with pc := st.pc + 1, oracle := setReg st.oracle (st.std 1) val }
                else False
            | .halt _ | .guessStd _ _ | .guessReg _ _ | .query => False

/-- Membership in Bottesch's `A[t]^O` (`A[t](O)_tail`, `t ≥ 1`): parameter-bounded,
    tail-nondeterministic `t`-alternating oracle ARAM with tail-restricted balanced access to `O`. -/
def InAClass (O : ParamOracle) (t : Nat) (L : ParamProblem) : Prop :=
  t ≥ 1 ∧
  ∃ (prog : List ARAMInstr) (c : Nat) (f g h : Nat → Nat),
    c ≥ 1 ∧ (∀ k, f k ≥ 1) ∧
    IsComputableNatFn f ∧ IsComputableNatFn g ∧ IsComputableNatFn h ∧
    ∀ (x : List Bool) (k : Nat),
      let bound := f k * (x.length + k + 1) ^ c
      L x k ↔
        aramAccepts O false prog bound (h k) (g k) 0 bound false 0 0 t true 0
          (initARAMState x k)

/-- Membership in Bottesch's `W[t]^O` (`W[t](O)_tail`, `t ≥ 1`): oracle `W[t]`-machine with
    guess-register isolation, `O(1)` guesses per block after the first, and tail-restricted
    balanced access to `O`. -/
def InWClass (O : ParamOracle) (t : Nat) (L : ParamProblem) : Prop :=
  t ≥ 1 ∧
  ∃ (prog : List ARAMInstr) (c cBlock : Nat) (f g h : Nat → Nat),
    c ≥ 1 ∧ (∀ k, f k ≥ 1) ∧
    IsComputableNatFn f ∧ IsComputableNatFn g ∧ IsComputableNatFn h ∧
    ∀ (x : List Bool) (k : Nat),
      let bound := f k * (x.length + k + 1) ^ c
      L x k ↔
        aramAccepts O true prog bound (h k) (g k) cBlock bound false 0 0 t true 0
          (initARAMState x k)

/--
Open Problem TC1203 (Bottesch, `arXiv:1712.05766v3`, Section 5):
Do there exist computable parameterized oracles `O₁` and `O₂` such that
`W[1]^{O₁} = W[2]^{O₁} ≠ W[3]^{O₁}` and `A[1]^{O₂} = A[2]^{O₂} ≠ A[3]^{O₂}`?
-/
def ParameterizedOracleHierarchyCollapse : Prop :=
  ∃ O1 O2 : ParamOracle,
    IsComputableParamOracle O1 ∧
    IsComputableParamOracle O2 ∧
    (∀ L : ParamProblem, InWClass O1 1 L ↔ InWClass O1 2 L) ∧
    (∃ L : ParamProblem, InWClass O1 3 L ∧ ¬ InWClass O1 2 L) ∧
    (∀ L : ParamProblem, InAClass O2 1 L ↔ InAClass O2 2 L) ∧
    (∃ L : ParamProblem, InAClass O2 3 L ∧ ¬ InAClass O2 2 L)

/-- Sanity witness for TC1203: the constant-false parameterized oracle is computable. -/
theorem tc1203_sanity_witness :
    IsComputableParamOracle (fun _ _ => false) := by
  refine ⟨0, fun _ _ => Instruction.reject, ?_⟩
  intro qs qp
  exact ⟨1, initTape (pair (encodeNatList qs) (encodeNat qp)), rfl⟩

end DriveCurated.Batch236.TC1203
