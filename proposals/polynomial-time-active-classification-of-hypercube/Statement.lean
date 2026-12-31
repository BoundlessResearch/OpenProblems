/-!
Open Problem DB1063 (`arXiv:1704.03564v2`, Section 1.2 and Section 4):
For an unknown linear threshold function (halfspace) over the Boolean hypercube `{0, 1}^N`
accessible via label queries and comparison queries, can a computationally efficient
active learning algorithm infer all `2^N` labels in `poly(N)` total time (specifically,
running in `poly(N)` time to produce a hypothesis that predicts every `x ∈ {0, 1}^N`
correctly in `poly(N)` time)?

Primary Source:
- Daniel M. Kane, Shachar Lovett, Shay Moran, and Jiapeng Zhang,
  "Active classification with comparison queries",
  arXiv:1704.03564v2 [cs.LG], Jun 2017 (FOCS 2017), Section 1.2 and Section 4.
-/

namespace DriveCurated.Batch257.DB1063

/-- Integer halfspace `(w, θ)` over `{0, 1}^N`. Every real halfspace on `{0, 1}^N`
    admits a strict integer realization with `w · x ≠ θ` for all `x ∈ {0, 1}^N`. -/
structure Halfspace (N : Nat) : Type where
  weights : Fin N → Int
  threshold : Int

def dotBoolAux : (N : Nat) → (Fin N → Int) → (Fin N → Bool) → Int
  | 0, _, _ => (0 : Int)
  | k + 1, w, x =>
    let last : Fin (k + 1) := ⟨k, by omega⟩
    dotBoolAux k (fun i => w ⟨i.1, by have := i.isLt; omega⟩)
      (fun i => x ⟨i.1, by have := i.isLt; omega⟩) +
    (if x last then w last else (0 : Int))

def dotBool {N : Nat} (w : Fin N → Int) (x : Fin N → Bool) : Int :=
  dotBoolAux N w x

def StrictHalfspace {N : Nat} (H : Halfspace N) : Prop :=
  ∀ x : Fin N → Bool, dotBool H.weights x ≠ H.threshold

def halfspaceLabel {N : Nat} (H : Halfspace N) (x : Fin N → Bool) : Bool :=
  decide (H.threshold ≤ dotBool H.weights x)

/-- Margin squared `(dot(w, x) - θ)^2` for exact comparison queries. -/
def marginSq {N : Nat} (H : Halfspace N) (x : Fin N → Bool) : Int :=
  let d := dotBool H.weights x - H.threshold
  d * d

/-- Comparison oracle answer comparing distances of `x` and `y` to the separating
    hyperplane: `0` if `x` is strictly closer, `1` if equidistant, `2` if `y` is closer. -/
def compAnswer {N : Nat} (H : Halfspace N) (x y : Fin N → Bool) : Nat :=
  let mx := marginSq H x
  let my := marginSq H y
  if mx < my then 0 else if mx = my then 1 else 2

/-- Word-RAM instructions equipped with optional coin-flip, label, and comparison oracles
    (used during the active learning phase; prediction phase uses pure non-oracle instructions). -/
abbrev Reg := Fin 16

inductive RAMInstr : Type
  | loadConst (r : Reg) (c : Nat)
  | mov (dst src : Reg)
  | add (dst a b : Reg)
  | sub (dst a b : Reg)
  | mul (dst a b : Reg)
  | div (dst a b : Reg)
  | mod (dst a b : Reg)
  | load (dst addr : Reg)
  | store (addr val : Reg)
  | jz (r : Reg) (target : Nat)
  | jlt (a b : Reg) (target : Nat)
  | randBit (dst : Reg)
  | queryLabel (addrReg dstReg : Reg)
  | queryComp (addr1Reg addr2Reg dstReg : Reg)
  | halt
  deriving DecidableEq

def NoOracleInstr : RAMInstr → Bool
  | .randBit _ => false
  | .queryLabel _ _ => false
  | .queryComp _ _ _ => false
  | _ => true

def IsPureWordRAMProg (prog : List RAMInstr) : Bool :=
  prog.all NoOracleInstr

structure RAMState : Type where
  pc : Nat
  regs : Reg → Nat
  mem : Nat → Nat
  coins : List Bool

def maskWord (w x : Nat) : Nat :=
  x % (2 ^ w)

def setReg (regs : Reg → Nat) (r : Reg) (v : Nat) : Reg → Nat :=
  fun r' => if r' = r then v else regs r'

def setMem (mem : Nat → Nat) (a v : Nat) : Nat → Nat :=
  fun a' => if a' = a then v else mem a'

def readVec {N : Nat} (mem : Nat → Nat) (base : Nat) : Fin N → Bool :=
  fun i => decide (mem (base + i.1) ≠ 0)

def readSlice (mem : Nat → Nat) (base : Nat) : Nat → List Nat
  | 0 => []
  | len + 1 => mem base :: readSlice mem (base + 1) len

def initMemAux (w : Nat) : Nat → List Nat → Nat → Nat
  | _, [], _ => 0
  | i, x :: xs, a => if a = i then maskWord w x else initMemAux w (i + 1) xs a

def listGet? {α : Type} : List α → Nat → Option α
  | [], _ => none
  | x :: _, 0 => some x
  | _ :: xs, k + 1 => listGet? xs k

def runOracleRAMLoop {N : Nat} (H : Halfspace N) (prog : List RAMInstr) (w : Nat)
    (st : RAMState) : Nat → Option (List Nat)
  | 0 => none
  | fuel + 1 =>
    match listGet? prog st.pc with
    | none => some (readSlice st.mem (st.regs 1) (st.regs 2))
    | some .halt => some (readSlice st.mem (st.regs 1) (st.regs 2))
    | some (.randBit dst) =>
      match st.coins with
      | [] => none
      | b :: rest =>
        let v := if b then 1 else 0
        runOracleRAMLoop H prog w
          { st with pc := st.pc + 1, regs := setReg st.regs dst (maskWord w v), coins := rest }
          fuel
    | some (.queryLabel addrReg dstReg) =>
      let x := readVec st.mem (st.regs addrReg)
      let ans := if halfspaceLabel H x then 1 else 0
      runOracleRAMLoop H prog w
        { st with pc := st.pc + 1, regs := setReg st.regs dstReg (maskWord w ans) }
        fuel
    | some (.queryComp addr1Reg addr2Reg dstReg) =>
      let x := readVec st.mem (st.regs addr1Reg)
      let y := readVec st.mem (st.regs addr2Reg)
      let ans := compAnswer H x y
      runOracleRAMLoop H prog w
        { st with pc := st.pc + 1, regs := setReg st.regs dstReg (maskWord w ans) }
        fuel
    | some instr =>
      let st' : RAMState := match instr with
        | .loadConst r c => { st with pc := st.pc + 1, regs := setReg st.regs r (maskWord w c) }
        | .mov d s => { st with pc := st.pc + 1, regs := setReg st.regs d (st.regs s) }
        | .add d a b => { st with pc := st.pc + 1, regs := setReg st.regs d (maskWord w (st.regs a + st.regs b)) }
        | .sub d a b => { st with pc := st.pc + 1, regs := setReg st.regs d (st.regs a - st.regs b) }
        | .mul d a b => { st with pc := st.pc + 1, regs := setReg st.regs d (maskWord w (st.regs a * st.regs b)) }
        | .div d a b => { st with pc := st.pc + 1, regs := setReg st.regs d (st.regs a / st.regs b) }
        | .mod d a b => { st with pc := st.pc + 1, regs := setReg st.regs d (st.regs a % st.regs b) }
        | .load d a => { st with pc := st.pc + 1, regs := setReg st.regs d (maskWord w (st.mem (st.regs a))) }
        | .store a v => { st with pc := st.pc + 1, mem := setMem st.mem (st.regs a) (maskWord w (st.regs v)) }
        | .jz r tgt => { st with pc := if st.regs r = 0 then tgt else st.pc + 1 }
        | .jlt a b tgt => { st with pc := if st.regs a < st.regs b then tgt else st.pc + 1 }
        | .randBit _ => st
        | .queryLabel _ _ => st
        | .queryComp _ _ _ => st
        | .halt => st
      runOracleRAMLoop H prog w st' fuel

def runLearnPhase {N : Nat} (H : Halfspace N) (prog : List RAMInstr) (w : Nat)
    (coins : List Bool) (fuel : Nat) : Option (List Nat) :=
  let st0 : RAMState :=
    { pc := 0
    , regs := setReg (fun _ => 0) 0 (maskWord w N)
    , mem := fun _ => 0
    , coins := coins }
  runOracleRAMLoop H prog w st0 fuel

def runPureRAMLoop (prog : List RAMInstr) (w : Nat) (st : RAMState) : Nat → Option Bool
  | 0 => none
  | fuel + 1 =>
    match listGet? prog st.pc with
    | none => some (decide (st.regs 1 ≠ 0))
    | some .halt => some (decide (st.regs 1 ≠ 0))
    | some instr =>
      let st' : RAMState := match instr with
        | .loadConst r c => { st with pc := st.pc + 1, regs := setReg st.regs r (maskWord w c) }
        | .mov d s => { st with pc := st.pc + 1, regs := setReg st.regs d (st.regs s) }
        | .add d a b => { st with pc := st.pc + 1, regs := setReg st.regs d (maskWord w (st.regs a + st.regs b)) }
        | .sub d a b => { st with pc := st.pc + 1, regs := setReg st.regs d (st.regs a - st.regs b) }
        | .mul d a b => { st with pc := st.pc + 1, regs := setReg st.regs d (maskWord w (st.regs a * st.regs b)) }
        | .div d a b => { st with pc := st.pc + 1, regs := setReg st.regs d (st.regs a / st.regs b) }
        | .mod d a b => { st with pc := st.pc + 1, regs := setReg st.regs d (st.regs a % st.regs b) }
        | .load d a => { st with pc := st.pc + 1, regs := setReg st.regs d (maskWord w (st.mem (st.regs a))) }
        | .store a v => { st with pc := st.pc + 1, mem := setMem st.mem (st.regs a) (maskWord w (st.regs v)) }
        | .jz r tgt => { st with pc := if st.regs r = 0 then tgt else st.pc + 1 }
        | .jlt a b tgt => { st with pc := if st.regs a < st.regs b then tgt else st.pc + 1 }
        | .randBit _ => st
        | .queryLabel _ _ => st
        | .queryComp _ _ _ => st
        | .halt => st
      runPureRAMLoop prog w st' fuel

def encodeBoolVec {N : Nat} (x : Fin N → Bool) : List Nat :=
  (List.finRange N).map (fun i => if x i then 1 else 0)

/-- Prediction phase (`evalProg`): given `N`, an evaluation point `x ∈ {0, 1}^N`,
    and the learned hypothesis word sequence `hyp`, computes `label(x)` deterministically
    without oracle access. -/
def runEvalPhase {N : Nat} (evalProg : List RAMInstr) (w : Nat)
    (x : Fin N → Bool) (hyp : List Nat) (fuel : Nat) : Option Bool :=
  let inp := encodeBoolVec x ++ hyp
  let regs0 := setReg (setReg (fun _ => 0) 0 (maskWord w N)) 1 (maskWord w hyp.length)
  let st0 : RAMState :=
    { pc := 0
    , regs := regs0
    , mem := initMemAux w 0 inp
    , coins := [] }
  runPureRAMLoop evalProg w st0 fuel

/-- Count coin-bit strings of length `k` satisfying predicate `ok`. -/
def countBoolSeqsAux (ok : List Bool → Bool) : Nat → List Bool → Nat
  | 0, acc => if ok acc.reverse then 1 else 0
  | k + 1, acc => countBoolSeqsAux ok k (false :: acc) + countBoolSeqsAux ok k (true :: acc)

def countBoolSeqs (k : Nat) (ok : List Bool → Bool) : Nat :=
  countBoolSeqsAux ok k []

/-- Test whether a learned hypothesis `hyp` induces an exact predictor for all `2^N`
    points of `{0, 1}^N` within the polynomial evaluation budget `evalBudget`. -/
def GoodHypothesis {N : Nat} (H : Halfspace N) (evalProg : List RAMInstr)
    (w evalBudget : Nat) (hyp : List Nat) : Prop :=
  ∀ x : Fin N → Bool, runEvalPhase evalProg w x hyp evalBudget = some (halfspaceLabel H x)

/--
Open Problem DB1063 (`arXiv:1704.03564v2`, Section 1.2):
Does there exist a polynomial-time active classification algorithm with label and comparison
queries over `{0, 1}^N` that, given `N ≥ 1` and oracle access to an unknown strict halfspace
`H` on `{0, 1}^N`, runs in `poly(N)` steps (Phase 1 `learnProg` using `O(log N)`-word or
`poly(N)`-addressable Word-RAM with optional coin flips) to produce a representation `hyp`,
from which a pure `poly(N)`-time predictor `evalProg` correctly infers all `2^N` labels
`halfspaceLabel H x` with probability at least `2/3`?
-/
def DB1063_PolyTimeActiveHypercubeHalfspaceComparisonLearning : Prop :=
  ∃ (learnProg evalProg : List RAMInstr) (cL dL cE dE cR dR : Nat),
    IsPureWordRAMProg evalProg = true ∧
    1 ≤ cL ∧ 1 ≤ cE ∧
    ∀ (N : Nat) (H : Halfspace N), 1 ≤ N → StrictHalfspace H →
      let learnBudget := cL * (N + 2) ^ dL
      let evalBudget := cE * (N + 2) ^ dE
      let numCoins := cR * (N + 2) ^ dR
      let wordBits := (dL + dE + 2) * (Nat.log2 (N + 2) + 8)
      ∃ good : List Bool → Bool,
        3 * countBoolSeqs numCoins good ≥ 2 * (2 ^ numCoins) ∧
        ∀ coins : List Bool, coins.length = numCoins → good coins = true →
          ∃ hyp : List Nat,
            runLearnPhase H learnProg wordBits coins learnBudget = some hyp ∧
            GoodHypothesis H evalProg wordBits evalBudget hyp

-- =========================================================================
-- Non-Vacuity & Exactness Sanity Checks
-- =========================================================================

private def sampleHalfspace2 : Halfspace 2 :=
  { weights := fun i => if i.1 = 0 then 2 else 4
  , threshold := 3 }

private def pt00 : Fin 2 → Bool := fun _ => false
private def pt10 : Fin 2 → Bool := fun i => decide (i.1 = 0)
private def pt01 : Fin 2 → Bool := fun i => decide (i.1 = 1)
private def pt11 : Fin 2 → Bool := fun _ => true

theorem db1063_sanity_strict_halfspace : StrictHalfspace sampleHalfspace2 := by
  intro x
  dsimp [sampleHalfspace2, dotBool, dotBoolAux]
  split <;> split <;> omega

theorem db1063_sanity_labels_and_comp :
    halfspaceLabel sampleHalfspace2 pt00 = false ∧
    halfspaceLabel sampleHalfspace2 pt10 = false ∧
    halfspaceLabel sampleHalfspace2 pt01 = true ∧
    halfspaceLabel sampleHalfspace2 pt11 = true ∧
    compAnswer sampleHalfspace2 pt10 pt11 = 0 ∧
    compAnswer sampleHalfspace2 pt10 pt01 = 1 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Small oracle RAM program verifying `queryLabel` and `queryComp` interact cleanly
    with `sampleHalfspace2` (`pt10` at address 0, `pt11` at address 2). -/
private def probeProg : List RAMInstr :=
  [ .loadConst 3 1
  , .loadConst 4 0
  , .store 4 3       -- mem[0] = 1 (pt10 = (1, 0))
  , .loadConst 4 2
  , .store 4 3       -- mem[2] = 1
  , .loadConst 4 3
  , .store 4 3       -- mem[3] = 1 (pt11 = (1, 1))
  , .loadConst 5 0
  , .loadConst 6 2
  , .queryLabel 5 7  -- reg[7] := label(pt10) = 0
  , .queryComp 5 6 8 -- reg[8] := comp(pt10, pt11) = 0
  , .loadConst 4 10
  , .store 4 7       -- mem[10] = 0
  , .loadConst 4 11
  , .store 4 8       -- mem[11] = 0
  , .queryLabel 6 7  -- reg[7] := label(pt11) = 1
  , .loadConst 4 12
  , .store 4 7       -- mem[12] = 1
  , .loadConst 1 10
  , .loadConst 2 3
  , .halt
  ]

theorem db1063_sanity_oracle_interaction :
    runLearnPhase sampleHalfspace2 probeProg 16 [] 30 = some [0, 0, 1] :=
  rfl

end DriveCurated.Batch257.DB1063
