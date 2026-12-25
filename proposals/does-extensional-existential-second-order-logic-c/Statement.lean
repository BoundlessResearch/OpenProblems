/-
Boundless Curated (literature; Curated Formal Open Problems (Drive), B170db-SE801): does
extensional existential second-order logic capture an NP-intermediate problem?

Source: Bodirsky and Guzmán Pro, "Extensional Existential Second-Order Logic" (arXiv:2511.08515,
November 2025; LICS 2026). The paper studies the fragment of existential second-order logic (ESO)
whose finite-model classes are closed under induced substructures ("extensional" ESO, the
expressive-power counterpart of hereditary first-order logic HerFO). It conjectures that, assuming
`P ≠ NP`, this fragment captures NP-intermediate problems, i.e. there is an extensional ESO
sentence whose finite model-checking problem is in NP, not in P and not NP-complete. Graph
isomorphism and monotone dualization are given as expressible candidates.

What `Goal` states: if `P ≠ NP` (phrased as: some language is in NP but not in P), then there is
a finite relational vocabulary `V` and an extensional ESO sentence `Φ` over `V` whose decision
language (over canonical encodings of finite `V`-structures) is NP-intermediate.

Formalisation choices and the reviewer caveat carried from the checker: the complexity classes use
a deterministic word-RAM with `Θ(log |x|)`-bit words (same model as other word-RAM entries). NP is
the witness-verifier definition (`x ∈ L ↔ ∃ w, |w| ≤ poly, V(enc(x,w)) halts and outputs 1`), and
NP-completeness uses a nonstandard coordinate-oracle word-RAM Karp reduction (the reduction program
answers `i ↦ i`-th output word, with `i = 0` giving the output length) rather than a single
length-bounded output function. An ESO sentence is extensional when its class of finite models is
closed under induced substructures. REVIEWER NOTE: confirm that the coordinate-oracle Karp
reduction and the witness-verifier NP definition encode the intended notion of NP-completeness.
-/
import Mathlib.Data.List.FinRange
import Mathlib.Data.Nat.Log

namespace Boundless.Problems.Curated.ExtensionalEsoNpIntermediate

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

/-- Total halting decision on a word-RAM within `timeBound` steps: halts on every input and
outputs nonzero iff `L x`. -/
def WordRAMDecidesInTime (prog : WordRAMProg) (wordBits : Nat → Nat) (timeBound : Nat → Nat)
    (L : List Nat → Prop) : Prop :=
  ∀ x : List Nat,
    let w := wordBits x.length
    let t := timeBound x.length
    let st := runWordRAM w prog t x
    st.halted = true ∧ (L x ↔ st.output ≠ 0)

/-! ### P, NP, Karp reductions and NP-intermediacy -/

/-- A language `L : List Nat → Prop` is in `P` if some fixed word-RAM program decides it in
polynomial time `c * (n + 1)^d`. -/
def WordRAMInP (L : List Nat → Prop) : Prop :=
  ∃ (prog : WordRAMProg) (c d : Nat), c ≥ 1 ∧ d ≥ 1 ∧
    WordRAMDecidesInTime prog stdWordWidth (fun n => c * (n + 1) ^ d) L

/-- Prefix-free pairing of an instance `x` and a witness `w`. -/
def encodePair (x w : List Nat) : List Nat :=
  [x.length, w.length] ++ x ++ w

/-- A language `L` is in `NP` if there is a polynomial-time word-RAM verifier `V` and a polynomial
witness-length bound such that `x ∈ L ↔ ∃ w, |w| ≤ p(|x|) ∧ V(enc(x, w)) = 1`. -/
def WordRAMInNP (L : List Nat → Prop) : Prop :=
  ∃ (ver : WordRAMProg) (c d cw dw : Nat), c ≥ 1 ∧ d ≥ 1 ∧ cw ≥ 1 ∧ dw ≥ 1 ∧
    (∀ inp : List Nat,
      let st := runWordRAM (stdWordWidth inp.length) ver (c * (inp.length + 1) ^ d) inp
      st.halted = true) ∧
    (∀ x : List Nat,
      L x ↔ ∃ w : List Nat, w.length ≤ cw * (x.length + 1) ^ dw ∧
        let inp := encodePair x w
        let st := runWordRAM (stdWordWidth inp.length) ver (c * (inp.length + 1) ^ d) inp
        st.halted = true ∧ st.output = 1)

/-- Polynomial-time many-one (Karp) reduction on the word-RAM model via a coordinate oracle: for
each index `i < outLen` running `red` on `i :: x` halts in polynomial time and outputs the `i`-th
word (with `i = 0` giving `outLen`). -/
def WordRAMPolyReduces (L₁ L₂ : List Nat → Prop) : Prop :=
  ∃ (red : WordRAMProg) (c d : Nat), c ≥ 1 ∧ d ≥ 1 ∧
    ∀ x : List Nat,
      let stLen := runWordRAM (stdWordWidth (x.length + 1)) red (c * (x.length + 2) ^ d) (0 :: x)
      stLen.halted = true ∧
      stLen.output ≤ c * (x.length + 1) ^ d ∧
      let y := (List.range stLen.output).map (fun i =>
        (runWordRAM (stdWordWidth (x.length + 1)) red (c * (x.length + 2) ^ d) ((i + 1) :: x)).output)
      (∀ i < stLen.output,
        (runWordRAM (stdWordWidth (x.length + 1)) red (c * (x.length + 2) ^ d) ((i + 1) :: x)).halted = true) ∧
      (L₁ x ↔ L₂ y)

/-- A language is `NP`-complete if it lies in `NP` and every `NP` language Karp-reduces to it. -/
def WordRAMNPComplete (L : List Nat → Prop) : Prop :=
  WordRAMInNP L ∧ ∀ L' : List Nat → Prop, WordRAMInNP L' → WordRAMPolyReduces L' L

/-- A language is `NP`-intermediate if it is in `NP`, neither in `P` nor `NP`-complete. -/
def WordRAMNPIntermediate (L : List Nat → Prop) : Prop :=
  WordRAMInNP L ∧ ¬ WordRAMInP L ∧ ¬ WordRAMNPComplete L

/-! ### Extensional existential second-order logic -/

/-- A finite relational vocabulary: each relation symbol `r < numRels` has arity `arity r ≥ 1`. -/
structure RelVocab where
  numRels : Nat
  arity : Fin numRels → Nat
  arity_pos : ∀ r, arity r ≥ 1

/-- A finite relational structure over vocabulary `V` with domain `Fin domSize` (`domSize ≥ 1`). -/
structure FinRelStruct (V : RelVocab) where
  domSize : Nat
  dom_pos : domSize ≥ 1
  interp : (r : Fin V.numRels) → (Fin (V.arity r) → Fin domSize) → Bool

/-- First-order formulas over a vocabulary `V` extended by `k` existential second-order relation
symbols of arities `esoArity : Fin k → Nat`. -/
inductive FOFormula (V : RelVocab) (k : Nat) (esoArity : Fin k → Nat) : Type where
  | eqVar : Nat → Nat → FOFormula V k esoArity
  | inputRel : (r : Fin V.numRels) → (Fin (V.arity r) → Nat) → FOFormula V k esoArity
  | esoRel : (j : Fin k) → (Fin (esoArity j) → Nat) → FOFormula V k esoArity
  | neg : FOFormula V k esoArity → FOFormula V k esoArity
  | conj : FOFormula V k esoArity → FOFormula V k esoArity → FOFormula V k esoArity
  | disj : FOFormula V k esoArity → FOFormula V k esoArity → FOFormula V k esoArity
  | ex : Nat → FOFormula V k esoArity → FOFormula V k esoArity
  | fa : Nat → FOFormula V k esoArity → FOFormula V k esoArity

/-- Exact first-order semantics on a finite structure `A` with second-order witness relations `W`
and variable assignment `env`. -/
def evalFO {V : RelVocab} {k : Nat} {esoArity : Fin k → Nat}
    (A : FinRelStruct V)
    (W : (j : Fin k) → (Fin (esoArity j) → Fin A.domSize) → Bool)
    (env : Nat → Fin A.domSize) : FOFormula V k esoArity → Prop
  | .eqVar x y => env x = env y
  | .inputRel r args => A.interp r (fun i => env (args i)) = true
  | .esoRel j args => W j (fun i => env (args i)) = true
  | .neg φ => ¬ evalFO A W env φ
  | .conj φ ψ => evalFO A W env φ ∧ evalFO A W env ψ
  | .disj φ ψ => evalFO A W env φ ∨ evalFO A W env ψ
  | .ex x φ => ∃ a : Fin A.domSize, evalFO A W (fun v => if v = x then a else env v) φ
  | .fa x φ => ∀ a : Fin A.domSize, evalFO A W (fun v => if v = x then a else env v) φ

/-- An Existential Second-Order (ESO) sentence over vocabulary `V`. -/
structure ESOSentence (V : RelVocab) where
  numESO : Nat
  esoArity : Fin numESO → Nat
  esoArity_pos : ∀ j, esoArity j ≥ 1
  body : FOFormula V numESO esoArity

/-- Satisfaction of an ESO sentence `Φ` on a finite relational structure `A`. -/
def satisfiesESO {V : RelVocab} (Φ : ESOSentence V) (A : FinRelStruct V) : Prop :=
  ∃ W : (j : Fin Φ.numESO) → (Fin (Φ.esoArity j) → Fin A.domSize) → Bool,
    evalFO A W (fun _ => ⟨0, A.dom_pos⟩) Φ.body

/-- An embedding (induced-substructure witness) from `A` into `B` over vocabulary `V`. -/
def IsEmbedding {V : RelVocab} (A B : FinRelStruct V) : Prop :=
  ∃ h : Fin A.domSize → Fin B.domSize,
    Function.Injective h ∧
    ∀ (r : Fin V.numRels) (t : Fin (V.arity r) → Fin A.domSize),
      A.interp r t = B.interp r (fun i => h (t i))

/-- An ESO sentence `Φ` is **extensional** if its class of finite models is closed under induced
substructures. -/
def IsExtensionalESO {V : RelVocab} (Φ : ESOSentence V) : Prop :=
  ∀ A B : FinRelStruct V, IsEmbedding A B → satisfiesESO Φ B → satisfiesESO Φ A

/-- Decode the `idx`-th tuple of arity `ar` over a domain of size `domSize`. -/
def decodeTuple (domSize : Nat) (hpos : domSize ≥ 1) (ar : Nat) (idx : Nat) : Fin ar → Fin domSize :=
  fun i =>
    let q := idx / (domSize ^ i.val)
    ⟨q % domSize, Nat.mod_lt q hpos⟩

/-- Canonical encoding of a finite relational structure `A` as a list of `Nat`s:
`[domSize] ++ flattened relation truth tables` in lexicographic tuple order. -/
def encodeFinRelStruct {V : RelVocab} (A : FinRelStruct V) : List Nat :=
  A.domSize :: ((List.finRange V.numRels).flatMap (fun r =>
    (List.range (A.domSize ^ V.arity r)).map (fun idx =>
      if A.interp r (decodeTuple A.domSize A.dom_pos (V.arity r) idx) then 1 else 0)))

/-- The decision language of an ESO sentence `Φ` over canonical encodings of finite structures. -/
def esoLang {V : RelVocab} (Φ : ESOSentence V) : List Nat → Prop :=
  fun code => ∃ A : FinRelStruct V, code = encodeFinRelStruct A ∧ satisfiesESO Φ A

/-- **Open problem (Bodirsky & Guzmán Pro, arXiv:2511.08515, Conjecture 6.1).** Assuming
`P ≠ NP`, does extensional existential second-order logic capture an NP-intermediate problem:
is there a finite vocabulary `V` and an extensional ESO sentence `Φ` whose finite-model-checking
language is NP-intermediate? -/
def Goal : Prop :=
  (∃ L : List Nat → Prop, WordRAMInNP L ∧ ¬ WordRAMInP L) →
  ∃ (V : RelVocab) (Φ : ESOSentence V),
    IsExtensionalESO Φ ∧ WordRAMNPIntermediate (esoLang Φ)

end Boundless.Problems.Curated.ExtensionalEsoNpIntermediate
