/-
Boundless Curated (literature; Curated Formal Open Problems (Drive), B170db-DB800): is there a
combined-complexity FPRAS for uniform operational consistent query answering under arbitrary keys
and functional dependencies?

Source: Calautti, Livshits, Pieris and Schneider, "The Complexity of Why-Provenance and Consistent
Query Answering under Operational Repairs" / "Uniform Operational Consistent Query Answering"
(arXiv:2312.08038, December 2023). Section 6 (Future Work) states: "...it remains open whether those
results can be extended to more general constraints such as arbitrary keys or even functional
dependencies." The paper resolves the combined complexity of uniform operational CQA for primary
keys; the extension to arbitrary keys and general functional dependencies is open.

What `Goal` states: for every fixed generalized-hypertreewidth bound `k ≥ 1` there is a word-RAM
program and polynomial time/randomness bounds such that, on every instance of a self-join-free
conjunctive query of generalized hypertreewidth `≤ k` under an arbitrary set of functional
dependencies, the program approximates the exact answer fraction
`|{operational subset repairs satisfying q}| / |{operational subset repairs}|` to within a factor
`(1 ± 1/ε)` with probability `≥ 3/4` over the random seed, in time polynomial in
`|D| + |Σ| + |q| + 1/ε`.

Formalisation choices and the caveat carried from the checker: FPRAS is encoded via a majority of
good random seeds (a set of distinct seeds of polynomial length with `4 * |good| ≥ 3 * 2^randLen`,
i.e. at least `3/4` of all seeds are good). Approximation uses exact rationals: the program outputs
a scaled integer `out`, read as `out / (1000·ε⁻¹-scale)`, and must lie in
`[(1-1/ε)·exact, (1+1/ε)·exact]`. Operational subset repairs are maximal consistent sub-instances
reached by deleting single violating facts. The exact repair counts are supplied as enumerated
no-duplicate lists (`allRep`, `satRep`), so the statement constrains the approximation itself, not
how the repairs are enumerated.
-/
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Log

namespace Boundless.Problems.Curated.CombinedOcqaFprasGeneralFds

/-! ### Word-RAM model (w-bit registers, indirect addressing, total halting) -/

/-- Word-RAM instructions operating on `w`-bit unsigned words (`mod 2^w`). -/
inductive WordRAMInstr where
  | loadConst (dst : Nat) (val : Nat)
  | mov (dst src : Nat)
  | loadInd (dst addrReg : Nat)
  | storeInd (addrReg src : Nat)
  | add (dst a b : Nat)
  | sub (dst a b : Nat)
  | mul (dst a b : Nat)
  | div (dst a b : Nat)
  | bitAnd (dst a b : Nat)
  | bitOr (dst a b : Nat)
  | bitXor (dst a b : Nat)
  | shl (dst a b : Nat)
  | shr (dst a b : Nat)
  | jz (reg target : Nat)
  | jlt (a b target : Nat)
  | halt (outReg : Nat)
  deriving DecidableEq

/-- A uniform word-RAM program is a finite list of instructions fixed before the instance. -/
abbrev WordRAMProg := List WordRAMInstr

/-- Execution state of a `w`-bit word-RAM. -/
structure WordRAMState where
  pc : Nat
  regs : Nat → Nat
  mem : Nat → Nat
  halted : Bool
  output : Nat

/-- Truncate a natural number to a `w`-bit unsigned machine word. -/
def maskWord (w x : Nat) : Nat := x % (2 ^ w)

/-- Initialize a `w`-bit word-RAM with binary input words in `mem[0..n-1]` and length `n`
in `regs[0]`. -/
def initWordRAM (w : Nat) (inputWords : List Nat) : WordRAMState :=
  { pc := 0
    regs := fun r => if r = 0 then maskWord w inputWords.length else 0
    mem := fun a => maskWord w (inputWords.getD a 0)
    halted := false
    output := 0 }

/-- Single deterministic execution step of a `w`-bit word-RAM. -/
def stepWordRAM (w : Nat) (prog : WordRAMProg) (st : WordRAMState) : WordRAMState :=
  if st.halted then st
  else match prog[st.pc]? with
  | none => { st with halted := true, output := 0 }
  | some instr =>
    match instr with
    | .loadConst d v =>
        { st with pc := st.pc + 1, regs := fun r => if r = d then maskWord w v else st.regs r }
    | .mov d s =>
        { st with pc := st.pc + 1, regs := fun r => if r = d then st.regs s else st.regs r }
    | .loadInd d a =>
        let addr := st.regs a
        { st with pc := st.pc + 1, regs := fun r => if r = d then st.mem addr else st.regs r }
    | .storeInd a s =>
        let addr := st.regs a
        { st with pc := st.pc + 1, mem := fun m => if m = addr then st.regs s else st.mem m }
    | .add d a b =>
        { st with pc := st.pc + 1, regs := fun r => if r = d then maskWord w (st.regs a + st.regs b) else st.regs r }
    | .sub d a b =>
        { st with pc := st.pc + 1, regs := fun r => if r = d then maskWord w (st.regs a - st.regs b) else st.regs r }
    | .mul d a b =>
        { st with pc := st.pc + 1, regs := fun r => if r = d then maskWord w (st.regs a * st.regs b) else st.regs r }
    | .div d a b =>
        let bv := st.regs b
        let q := if bv = 0 then 0 else st.regs a / bv
        { st with pc := st.pc + 1, regs := fun r => if r = d then maskWord w q else st.regs r }
    | .bitAnd d a b =>
        { st with pc := st.pc + 1, regs := fun r => if r = d then maskWord w (st.regs a &&& st.regs b) else st.regs r }
    | .bitOr d a b =>
        { st with pc := st.pc + 1, regs := fun r => if r = d then maskWord w (st.regs a ||| st.regs b) else st.regs r }
    | .bitXor d a b =>
        { st with pc := st.pc + 1, regs := fun r => if r = d then maskWord w (st.regs a ^^^ st.regs b) else st.regs r }
    | .shl d a b =>
        let shift := min w (st.regs b)
        { st with pc := st.pc + 1, regs := fun r => if r = d then maskWord w (st.regs a <<< shift) else st.regs r }
    | .shr d a b =>
        let shift := min w (st.regs b)
        { st with pc := st.pc + 1, regs := fun r => if r = d then maskWord w (st.regs a >>> shift) else st.regs r }
    | .jz reg tgt =>
        { st with pc := if st.regs reg = 0 then tgt else st.pc + 1 }
    | .jlt a b tgt =>
        { st with pc := if st.regs a < st.regs b then tgt else st.pc + 1 }
    | .halt outReg =>
        { st with halted := true, output := st.regs outReg }

/-- Iterate `stepWordRAM` for `steps` deterministic steps. -/
def runWordRAMSteps (w : Nat) (prog : WordRAMProg) : Nat → WordRAMState → WordRAMState
  | 0, st => st
  | n + 1, st => runWordRAMSteps w prog n (stepWordRAM w prog st)

/-- Execute a `w`-bit word-RAM for `steps` steps from the initial state. -/
def runWordRAM (w : Nat) (prog : WordRAMProg) (steps : Nat) (inputWords : List Nat) : WordRAMState :=
  runWordRAMSteps w prog steps (initWordRAM w inputWords)

/-- Standard logarithmic word-width schedule for word-RAM computations. -/
def stdWordWidth (len : Nat) : Nat :=
  max 64 (2 * (Nat.log2 (len + 1) + 1))

/-! ### Databases, functional dependencies and operational subset repairs -/

/-- A relational database fact: relation ID `rel`, tuple of domain constants `args`. -/
structure DBFact where
  rel : Nat
  args : List Nat
deriving DecidableEq

/-- A functional dependency `lhs → rhs` on relation `rel`. -/
structure FuncDep where
  rel : Nat
  lhs : List Nat
  rhs : List Nat
deriving DecidableEq

/-- A database instance `D` satisfies a functional dependency `fd`. -/
def satisfiesFD (D : List DBFact) (fd : FuncDep) : Prop :=
  ∀ f₁ ∈ D, ∀ f₂ ∈ D,
    f₁.rel = fd.rel → f₂.rel = fd.rel →
    (∀ i ∈ fd.lhs, f₁.args.getD i 0 = f₂.args.getD i 0) →
    (∀ j ∈ fd.rhs, f₁.args.getD j 0 = f₂.args.getD j 0)

/-- A database satisfies a set of functional dependencies `Σ`. -/
def satisfiesFDSet (D : List DBFact) (fds : List FuncDep) : Prop :=
  ∀ fd ∈ fds, satisfiesFD D fd

/-- An operational subset repair of `(D, Σ)`: a maximal consistent sub-instance `D' ⊆ D` reached
by a complete sequence of single-fact deletions removing FD violations. -/
def IsSubsetRepair (D : List DBFact) (fds : List FuncDep) (D' : List DBFact) : Prop :=
  D'.Nodup ∧
  (∀ f ∈ D', f ∈ D) ∧
  satisfiesFDSet D' fds ∧
  ∀ f ∈ D, f ∉ D' → ¬ satisfiesFDSet (f :: D') fds

/-- A Boolean conjunctive query atom. -/
structure CQAtom where
  rel : Nat
  vars : List Nat
deriving DecidableEq

/-- A self-join-free Boolean conjunctive query (every atom uses a distinct relation symbol). -/
structure SJFCQ where
  atoms : List CQAtom
  atoms_nonempty : atoms.length ≥ 1
  self_join_free : (atoms.map (·.rel)).Nodup

/-- Evaluation of a Boolean CQ `q` on database `D` via a homomorphism of variables. -/
def evalCQ (D : List DBFact) (q : SJFCQ) : Prop :=
  ∃ h : Nat → Nat,
    ∀ a ∈ q.atoms, DBFact.mk a.rel (a.vars.map h) ∈ D

/-- A generalized hypertree decomposition of width at most `k` for a Boolean CQ `q`. -/
structure GHD (q : SJFCQ) (k : Nat) where
  numBags : Nat
  numBags_pos : numBags ≥ 1
  parent : Fin numBags → Option (Fin numBags)
  acyclic : ∀ b p, parent b = some p → p.val < b.val
  bagVars : Fin numBags → List Nat
  edgeCover : Fin numBags → List CQAtom
  cover_valid : ∀ b, (edgeCover b).length ≤ k ∧ ∀ a ∈ edgeCover b, a ∈ q.atoms
  bag_covered : ∀ b, ∀ v ∈ bagVars b, ∃ a ∈ edgeCover b, v ∈ a.vars
  atoms_covered : ∀ a ∈ q.atoms, ∃ b, ∀ v ∈ a.vars, v ∈ bagVars b
  running_intersection : ∀ v (b₁ b₂ : Fin numBags),
    v ∈ bagVars b₁ → v ∈ bagVars b₂ →
    ∀ p, parent b₁ = some p → p.val ≥ b₂.val → v ∈ bagVars p

/-- Canonical encoding of the problem input and random seed as `List Nat`. -/
def encodeFact (f : DBFact) : List Nat := f.rel :: f.args.length :: f.args
def encodeFD (fd : FuncDep) : List Nat :=
  fd.rel :: fd.lhs.length :: fd.rhs.length :: (fd.lhs ++ fd.rhs)
def encodeAtom (a : CQAtom) : List Nat := a.rel :: a.vars.length :: a.vars

def encodeOCQAInput (D : List DBFact) (fds : List FuncDep) (q : SJFCQ)
    (epsDenom : Nat) (randBits : List Bool) : List Nat :=
  let dEnc := D.flatMap encodeFact
  let sEnc := fds.flatMap encodeFD
  let qEnc := q.atoms.flatMap encodeAtom
  let rEnc := randBits.map (fun b => if b then 1 else 0)
  [D.length, fds.length, q.atoms.length, epsDenom, rEnc.length,
   dEnc.length, sEnc.length, qEnc.length] ++ dEnc ++ sEnc ++ qEnc ++ rEnc

/-- **Open problem (Calautti, Livshits, Pieris & Schneider, arXiv:2312.08038, Section 6).** For
every fixed generalized-hypertreewidth bound `k ≥ 1`, is there a combined-complexity FPRAS on the
word-RAM for uniform operational consistent query answering of self-join-free conjunctive queries of
generalized hypertreewidth `≤ k` under arbitrary sets of functional dependencies? The program
approximates `|satRep| / |allRep|` within `(1 ± 1/ε)` with probability `≥ 3/4`. -/
def Goal : Prop :=
  ∀ k : Nat, k ≥ 1 →
  ∃ (prog : WordRAMProg) (c d cr dr : Nat),
    c ≥ 1 ∧ d ≥ 1 ∧ cr ≥ 1 ∧ dr ≥ 1 ∧
    ∀ (D : List DBFact) (fds : List FuncDep) (q : SJFCQ),
      Nonempty (GHD q k) →
      ∀ (epsDenom : Nat), epsDenom ≥ 2 →
      ∀ (allRep satRep : List (List DBFact)),
        allRep.Nodup →
        satRep.Nodup →
        (∀ R, R ∈ allRep ↔ IsSubsetRepair D fds R) →
        (∀ R, R ∈ satRep ↔ (R ∈ allRep ∧ evalCQ R q)) →
        allRep.length ≥ 1 →
        let n := D.length + fds.length + q.atoms.length + epsDenom + 1
        let randLen := cr * n ^ dr
        let scale := 1000 * epsDenom
        let goodSeeds : List (List Bool) → Prop := fun S =>
          S.Nodup ∧
          (∀ r ∈ S, r.length = randLen ∧
            let inp := encodeOCQAInput D fds q epsDenom r
            let st := runWordRAM (stdWordWidth inp.length) prog (c * n ^ d) inp
            st.halted = true ∧
            let approx : Rat := (st.output : Rat) / (scale : Rat)
            let exact : Rat := (satRep.length : Rat) / (allRep.length : Rat)
            let eps : Rat := (1 : Rat) / (epsDenom : Rat)
            (1 - eps) * exact ≤ approx ∧ approx ≤ (1 + eps) * exact)
        ∃ S : List (List Bool), goodSeeds S ∧ 4 * S.length ≥ 3 * (2 ^ randLen)

end Boundless.Problems.Curated.CombinedOcqaFprasGeneralFds
