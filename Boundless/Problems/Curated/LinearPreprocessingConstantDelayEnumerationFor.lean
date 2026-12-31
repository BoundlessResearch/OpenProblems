/-!
Open Problem DB1055 (`arXiv:2603.18709v1`, Section 4, Figure 4):
Does the concrete 9-atom conjunctive query `q(x1, ..., x9)` under the 8 binary
inclusion TGDs of Figure 4 allow answer enumeration with linear preprocessing time
and constant delay on databases satisfying those TGDs?

Primary Source:
- Nofar Carmeli, Carsten Lutz, and Marcin Przybyłko,
  "Let's Play Tag: Linear Time Evaluation of Conjunctive Queries under TGD Constraints",
  arXiv:2603.18709v1 [cs.DB], Mar 2026, Section 4 (Figure 4).
-/

namespace DriveCurated.Batch255.DB1055

inductive RelSym : Type
  | R1 | R2 | S1 | S2 | P1 | P2 | T1 | T2 | T3
  deriving DecidableEq

structure Fact : Type where
  rel : RelSym
  x : Nat
  y : Nat
  deriving DecidableEq

def relTag : RelSym → Nat
  | .R1 => 0
  | .R2 => 1
  | .S1 => 2
  | .S2 => 3
  | .P1 => 4
  | .P2 => 5
  | .T1 => 6
  | .T2 => 7
  | .T3 => 8

/-- Exact 8 inclusion TGDs `r1 ⊆ r2` (`∀ x y, r1(x,y) → r2(x,y)`) of Figure 4 (`arXiv:2603.18709v1`). -/
def fig4Inclusions : List (RelSym × RelSym) :=
  [ (.S1, .R1), (.S2, .R2), (.S1, .P1), (.S2, .P2)
  , (.T1, .S1), (.T1, .S2), (.R1, .T2), (.R1, .T3)
  ]

def hasFact (D : List Fact) (r : RelSym) (u v : Nat) : Bool :=
  D.any (fun f => decide (f = ⟨r, u, v⟩))

def SatisfiesFig4TGDs (D : List Fact) : Bool :=
  D.all (fun f =>
    fig4Inclusions.all (fun p =>
      !(decide (f.rel = p.1)) || hasFact D p.2 f.x f.y))

/-- Exact 9-atom conjunctive query `q(x1, ..., x9)` of Figure 4 (`arXiv:2603.18709v1`). -/
def matchFig4Tuple (D : List Fact) (x1 x2 x3 x4 x5 x6 x7 x8 x9 : Nat) : Bool :=
  hasFact D .R1 x1 x2 &&
  hasFact D .R2 x1 x3 &&
  hasFact D .S1 x4 x2 &&
  hasFact D .S2 x4 x3 &&
  hasFact D .P1 x6 x2 &&
  hasFact D .P2 x7 x3 &&
  hasFact D .T1 x8 x2 &&
  hasFact D .T2 x9 x3 &&
  hasFact D .T3 x5 x3

def IsFig4Answer (D : List Fact) (t : List Nat) : Prop :=
  ∃ x1 x2 x3 x4 x5 x6 x7 x8 x9 : Nat,
    t = [x1, x2, x3, x4, x5, x6, x7, x8, x9] ∧
    matchFig4Tuple D x1 x2 x3 x4 x5 x6 x7 x8 x9 = true

/-- Canonical domain normalization (`< 2*|D|+2`) so every active-domain ID fits
    in a single `O(log |D|)`-bit Word-RAM register without integer truncation. -/
def ValidFig4DB (D : List Fact) : Bool :=
  D.all (fun f => decide (f.x < 2 * D.length + 2) && decide (f.y < 2 * D.length + 2))

def encodeDBWords (D : List Fact) : List Nat :=
  D.length :: D.flatMap (fun f => [relTag f.rel, f.x, f.y])

def memListNat (xs : List Nat) : List (List Nat) → Bool
  | [] => false
  | y :: ys => decide (y = xs) || memListNat xs ys

def noDupListNat : List (List Nat) → Bool
  | [] => true
  | x :: xs => !(memListNat x xs) && noDupListNat xs

/-- Word-RAM enumeration instructions with 16 registers and 9-tuple output (`emit9`). -/
abbrev Reg := Fin 16

inductive EnumInstr : Type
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
  | emit9 (r0 r1 r2 r3 r4 r5 r6 r7 r8 : Reg)
  | halt
  deriving DecidableEq

structure RAMState : Type where
  pc : Nat
  regs : Reg → Nat
  mem : Nat → Nat

def maskWord (w x : Nat) : Nat :=
  x % (2 ^ w)

def setReg (regs : Reg → Nat) (r : Reg) (v : Nat) : Reg → Nat :=
  fun r' => if r' = r then v else regs r'

def setMem (mem : Nat → Nat) (a v : Nat) : Nat → Nat :=
  fun a' => if a' = a then v else mem a'

def initMemAux (w : Nat) : Nat → List Nat → Nat → Nat
  | _, [], _ => 0
  | i, x :: xs, a => if a = i then maskWord w x else initMemAux w (i + 1) xs a

def listGet? {α : Type} : List α → Nat → Option α
  | [], _ => none
  | x :: _, 0 => some x
  | _ :: xs, k + 1 => listGet? xs k

def maxNat (a b : Nat) : Nat :=
  if a ≤ b then b else a

def runEnumLoop (prog : List EnumInstr) (w : Nat) (st : RAMState)
    (emittedAny : Bool) (stepsSinceEmit preSteps maxDel : Nat)
    (acc : List (List Nat)) : Nat → Option (List (List Nat) × Nat × Nat)
  | 0 => none
  | fuel + 1 =>
    match listGet? prog st.pc with
    | none =>
      let pre := if emittedAny then preSteps else stepsSinceEmit
      let del := if emittedAny then maxNat maxDel (stepsSinceEmit + 1) else 0
      some (acc.reverse, pre, del)
    | some .halt =>
      let pre := if emittedAny then preSteps else stepsSinceEmit
      let del := if emittedAny then maxNat maxDel (stepsSinceEmit + 1) else 0
      some (acc.reverse, pre, del)
    | some (.emit9 r0 r1 r2 r3 r4 r5 r6 r7 r8) =>
      let tup :=
        [ st.regs r0, st.regs r1, st.regs r2, st.regs r3, st.regs r4
        , st.regs r5, st.regs r6, st.regs r7, st.regs r8 ]
      let pre := if emittedAny then preSteps else stepsSinceEmit
      let del := if emittedAny then maxNat maxDel (stepsSinceEmit + 1) else 0
      let st' : RAMState := { st with pc := st.pc + 1 }
      runEnumLoop prog w st' true 0 pre del (tup :: acc) fuel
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
        | .emit9 _ _ _ _ _ _ _ _ _ => st
        | .halt => st
      runEnumLoop prog w st' emittedAny (stepsSinceEmit + 1) preSteps maxDel acc fuel

def runEnum (prog : List EnumInstr) (w : Nat) (inp : List Nat) (fuel : Nat) :
    Option (List (List Nat) × Nat × Nat) :=
  let st0 : RAMState :=
    { pc := 0
    , regs := setReg (fun _ => 0) 0 (maskWord w inp.length)
    , mem := initMemAux w 0 inp
    }
  runEnumLoop prog w st0 false 0 0 0 [] fuel

/--
Open Problem DB1055 (`arXiv:2603.18709v1`, Section 4, Figure 4):
Does there exist a Word-RAM enumeration algorithm for the Figure 4 CQ `q(x1,...,x9)`
on databases satisfying the 8 Figure 4 inclusion TGDs that uses `O(|D|)` preprocessing
time and `O(1)` delay between consecutive answers?
-/
def DB1055_Fig4LinearPreConstantDelay : Prop :=
  ∃ (prog : List EnumInstr) (cPre cDel : Nat),
    1 ≤ cPre ∧ 1 ≤ cDel ∧
    ∀ D : List Fact,
      ValidFig4DB D = true →
      SatisfiesFig4TGDs D = true →
      let w := Nat.log2 (2 * D.length + 10) + 16
      ∃ (fuel : Nat) (out : List (List Nat)) (preSteps maxDel : Nat),
        runEnum prog w (encodeDBWords D) fuel = some (out, preSteps, maxDel) ∧
        preSteps ≤ cPre * (D.length + 1) ∧
        maxDel ≤ cDel ∧
        noDupListNat out = true ∧
        (∀ t : List Nat, t ∈ out ↔ IsFig4Answer D t)

-- =========================================================================
-- Non-Vacuity & Exactness Sanity Checks
-- =========================================================================

def sampleClosedFig4DB : List Fact :=
  [ ⟨.R1, 0, 0⟩, ⟨.R2, 0, 0⟩, ⟨.S1, 0, 0⟩, ⟨.S2, 0, 0⟩
  , ⟨.P1, 0, 0⟩, ⟨.P2, 0, 0⟩, ⟨.T1, 0, 0⟩, ⟨.T2, 0, 0⟩, ⟨.T3, 0, 0⟩
  ]

theorem db1055_sanity_valid_closed :
    ValidFig4DB sampleClosedFig4DB = true ∧
    SatisfiesFig4TGDs sampleClosedFig4DB = true := by
  exact ⟨rfl, rfl⟩

theorem db1055_sanity_answer_witness :
    IsFig4Answer sampleClosedFig4DB [0, 0, 0, 0, 0, 0, 0, 0, 0] := by
  exact ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, rfl, rfl⟩

theorem db1055_sanity_unclosed_rejected :
    SatisfiesFig4TGDs [⟨.T1, 0, 1⟩] = false := by
  rfl

end DriveCurated.Batch255.DB1055
