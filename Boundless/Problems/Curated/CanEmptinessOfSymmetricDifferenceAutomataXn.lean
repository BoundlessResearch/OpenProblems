/-
Boundless Curated (literature; Curated Formal Open Problems (Drive), B136db-TC806): can emptiness of
symmetric difference automata (XNFA) over a fixed alphabet be decided in truly subcubic time?

Question: an XNFA is a weighted automaton over `GF(2)`: it accepts a word when the number of
accepting runs is odd. Emptiness (and equivalence) is decidable with `O(|Σ| |Q|³)` field operations.
Chistikov, Piórkowski, Rino and van der Merwe (Algorithms and fine-grained complexity for
nondeterministic and symmetric difference automata, arXiv:2607.00742v1, 1 July 2026, Sec. 1.2)
ask whether the cubic dependency on `|Q|` is optimal: "It is open even for |Σ| = O(1) whether, for
XNFA, the dependency on |Q| can be made subcubic." Randomised `O(|Q| |δ|)` time is known.
Caveat: version v2 of the arXiv paper (27 November 2026, retitled "Evaluating Weighted Automata:
From the Boolean Semiring to Finite Fields") no longer contains the emptiness/equivalence section;
no reason is given and no answer was found, so v1 is the source.

What `Goal` states: for every fixed alphabet size `k ≥ 2` there are a deterministic word-RAM
program with `Θ(log n)`-bit words, an integer `q ≥ 1` and a constant `C` such that on every input
the program halts within its time bound and accepts exactly the encodings of empty `n`-state XNFA
over `k` letters, and the time bound on encodings of `n`-state automata is at most
`(C (n + 1)^{3q - 1})^{1/q} = O(n^{3 - 1/q})`.

Formalisation choices:
* Semantics: configuration vector `init · Δ_{w₁} ⋯ Δ_{w_ℓ}` over `GF(2)`, accepted iff its inner
  product with the final vector is `1`.
* Input: the word array `n, init bits, k·n·n transition bits, final bits` (length `1 + 2n + kn²`).
  The program must halt on every word array, also on non-encodings. The exponent `3 - 1/q` may
  depend on `k`, matching "for |Σ| = O(1)".
* Word-RAM: unsigned `w`-bit words with `w = c_w (⌊log₂(m + 1)⌋ + 1)` for input length `m`, unit-cost
  arithmetic, bit operations, shifts and indirect addressing.
-/
import Mathlib.Data.List.FinRange

namespace Boundless.Problems.Curated.XnfaEmptinessSubcubic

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
  deriving Repr, DecidableEq

/-- A uniform Word-RAM program is a finite list of instructions fixed before the instance. -/
abbrev WordRAMProg := List WordRAMInstr

/-- Execution state of a `w`-bit Word-RAM: program counter, register bank, memory, halted flag, output word. -/
structure WordRAMState where
  pc : Nat
  regs : Nat → Nat
  mem : Nat → Nat
  halted : Bool
  output : Nat

/-- Truncate a natural number to a `w`-bit unsigned machine word. -/
def maskWord (w x : Nat) : Nat := x % (2 ^ w)

/-- Initialize a `w`-bit Word-RAM with binary input words stored in `mem[0..n-1]` and length `n` in `regs[0]`. -/
def initWordRAM (w : Nat) (inputWords : List Nat) : WordRAMState :=
  { pc := 0
    regs := fun r => if r = 0 then maskWord w inputWords.length else 0
    mem := fun a => maskWord w (inputWords.getD a 0)
    halted := false
    output := 0 }

/-- Single deterministic execution step of a `w`-bit Word-RAM. -/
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

/-- Execute a `w`-bit Word-RAM for `steps` steps from initial state. -/
def runWordRAM (w : Nat) (prog : WordRAMProg) (steps : Nat) (inputWords : List Nat) : WordRAMState :=
  runWordRAMSteps w prog steps (initWordRAM w inputWords)

/-- Total halting decision on a `w`-bit Word-RAM within `timeBound` steps:
    halts on EVERY input (both yes and no instances) and outputs `1` iff `L x`. -/
def WordRAMDecidesInTime (prog : WordRAMProg) (wordBits : Nat → Nat) (timeBound : Nat → Nat)
    (L : List Nat → Prop) : Prop :=
  ∀ x : List Nat,
    let w := wordBits x.length
    let t := timeBound x.length
    let st := runWordRAM w prog t x
    st.halted = true ∧ (L x ↔ st.output ≠ 0)

/-- A symmetric difference automaton ($\mathrm{XNFA}$, equivalently a weighted finite automaton
    over $\mathrm{GF}(2)$) with `n` states over an alphabet of size `k`. -/
structure XNFA (k n : Nat) where
  init : Fin n → Bool
  trans : Fin k → Fin n → Fin n → Bool
  final : Fin n → Bool

/-- One-letter $\mathrm{GF}(2)$ vector-matrix multiplication step $v \mapsto v \cdot \Delta_a$. -/
def xnfaStep {k n : Nat} (A : XNFA k n) (a : Fin k) (v : Fin n → Bool) : Fin n → Bool :=
  fun q => (List.finRange n).foldl (fun acc p => xor acc (v p && A.trans a p q)) false

/-- Configuration vector $\lambda \cdot \Delta_{w_1} \cdots \Delta_{w_\ell} \in \mathrm{GF}(2)^n$
    after reading a word `w`. -/
def xnfaRun {k n : Nat} (A : XNFA k n) (w : List (Fin k)) : Fin n → Bool :=
  w.foldl (fun v a => xnfaStep A a v) A.init

/-- An `XNFA` accepts `w` iff the $\mathrm{GF}(2)$ inner product of its configuration vector
    with `A.final` is `true` (equivalently, the number of accepting runs on `w` is odd). -/
def xnfaAccepts {k n : Nat} (A : XNFA k n) (w : List (Fin k)) : Bool :=
  let v := xnfaRun A w
  (List.finRange n).foldl (fun acc q => xor acc (v q && A.final q)) false

/-- Emptiness predicate for an `XNFA`: no word over `Fin k` is accepted. -/
def xnfaIsEmpty {k n : Nat} (A : XNFA k n) : Prop :=
  ∀ w : List (Fin k), xnfaAccepts A w = false

/-- Encode a Boolean as a `0`/`1` Word-RAM machine word. -/
def boolToNat (b : Bool) : Nat := if b then 1 else 0

/-- Canonical Word-RAM input encoding of an `n`-state `k`-alphabet `XNFA`:
    the state count `n`, followed by `n` initial bits, `k * n * n` transition-matrix bits,
    and `n` final bits (total length `1 + 2 * n + k * n * n` words). -/
def encodeXNFA {k n : Nat} (A : XNFA k n) : List Nat :=
  n ::
    ((List.finRange n).map (fun q => boolToNat (A.init q)) ++
     (List.finRange k).flatMap (fun a =>
       (List.finRange n).flatMap (fun p =>
         (List.finRange n).map (fun q => boolToNat (A.trans a p q)))) ++
     (List.finRange n).map (fun q => boolToNat (A.final q)))

/-- Decision language of empty `k`-alphabet `XNFA`s with $n \ge 1$ states, encoded as
    Word-RAM input arrays. -/
def XNFAEmptinessLang (k : Nat) : List Nat → Prop :=
  fun x => ∃ (n : Nat) (A : XNFA k n), 1 ≤ n ∧ x = encodeXNFA A ∧ xnfaIsEmpty A

/-- For each fixed alphabet size `k ≥ 2`, XNFA emptiness is decidable in time `O(n^{3 - 1/q})`. -/
def Goal : Prop :=
  ∀ k : Nat, 2 ≤ k →
    ∃ (prog : WordRAMProg) (c_w C q : Nat) (timeBound : Nat → Nat),
      1 ≤ c_w ∧ 1 ≤ q ∧
      (∀ n : Nat, 1 ≤ n →
        (timeBound (1 + 2 * n + k * n * n)) ^ q ≤ C * (n + 1) ^ (3 * q - 1)) ∧
      WordRAMDecidesInTime prog (fun m => c_w * (Nat.log2 (m + 1) + 1)) timeBound
        (XNFAEmptinessLang k)

end Boundless.Problems.Curated.XnfaEmptinessSubcubic
