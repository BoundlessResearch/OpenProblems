/-
Boundless Curated (literature; Curated Formal Open Problems (Drive), B121db-DB657): the Strong
SetIntersection conjecture. Must every data structure that reports `F_i ∩ F_j` in `O(T + out)`
time use `Ω̃(N²/T)` space?

Source (Goldstein, Kopelowitz, Lewenstein, Porat, "Conditional Lower Bounds for Space/Time
Tradeoffs", WADS 2017, arXiv:1706.05847, Conjecture 4): "Strong SetIntersection Conjecture. Any
data structure for the SetIntersection problem that answers queries in O(T + op) time, where op is
the size of the output of the query, must use S = Ω̃(N²/T) space." Here a family `F` of sets has
total size `N`, and a query `(i, j)` reports `F_i ∩ F_j`. The same paper shows that the Strong
3SUM-Indexing conjecture implies it (Theorem 2). It is proved unconditionally only in the
pointer-machine model (Afshani–Nielsen, ICALP 2016, arXiv:1604.06264).

What `Goal` states (the conjecture direction): for all space and time functions `S, T` with
`1 ≤ T(N) ≤ N`, every word-RAM data structure as below satisfies
`N² ≤ K · S(N) · T(N) · (⌊log₂ N⌋ + 1)^c` for constants `K, c` and all large `N`, that is
`S(N) = Ω̃(N²/T(N))`.

Caveat: the lower bound is stated only against deterministic data structures with worst-case
query time on a word-RAM; randomized or amortised structures are not covered.

Formalisation choices:
* A data structure is an arbitrary preprocessing map `prep` (unbounded preprocessing time, as in
  the conjecture) whose output, a list of at most `S(N)` words, is the space, together with one
  fixed query program and one constant `C`. The program starts with `i, j`, the length of the
  stored list and the list itself in memory, and must halt within `C (T(N) + |F_i ∩ F_j| + 1)`
  steps with output `|F_i ∩ F_j|` and the elements listed from the address in register `1`.
* Word-RAM with `w = max 8 (2 (⌊log₂(N+1)⌋ + 2))`-bit words, i.e. `Θ(log N)`, enough to address
  `Ω(N²)` words; arithmetic, bitwise operations and shifts mod `2^w`; stored words are reduced
  mod `2^w`. Instances must fit: fewer than `2^w` sets, total size and elements below `2^w`.
* `Ω̃` is written with `⌊log₂ N⌋ + 1` in place of `log N` (equivalent up to the constant `K`).
-/
import Mathlib.Data.Finset.Card

namespace Boundless.Problems.Curated.StrongSetIntersectionConjecture

/-- Word-RAM instructions on `w`-bit words. -/
inductive Instr where
  | loadConst (dst val : Nat)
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

/-- A program is a finite instruction list, fixed before the input. -/
abbrev Prog := List Instr

/-- Program counter, registers, memory, halted flag, output word. -/
structure State where
  pc : Nat
  regs : Nat → Nat
  mem : Nat → Nat
  halted : Bool
  output : Nat

/-- Reduce to a `w`-bit word. -/
def mask (w x : Nat) : Nat := x % 2 ^ w

/-- Input words in `mem[0..]`, their number in register `0`. -/
def ramInit (w : Nat) (input : List Nat) : State :=
  { pc := 0
    regs := fun r => if r = 0 then mask w input.length else 0
    mem := fun a => mask w (input.getD a 0)
    halted := false
    output := 0 }

/-- Set register `d` to `v`. -/
def setReg (st : State) (d v : Nat) : Nat → Nat := fun r => if r = d then v else st.regs r

/-- One step; running off the program halts with output `0`. -/
def ramStep (w : Nat) (prog : Prog) (st : State) : State :=
  if st.halted then st
  else match prog[st.pc]? with
  | none => { st with halted := true, output := 0 }
  | some instr =>
    match instr with
    | .loadConst d v => { st with pc := st.pc + 1, regs := setReg st d (mask w v) }
    | .mov d s => { st with pc := st.pc + 1, regs := setReg st d (st.regs s) }
    | .loadInd d a => { st with pc := st.pc + 1, regs := setReg st d (st.mem (st.regs a)) }
    | .storeInd a s =>
        { st with pc := st.pc + 1,
                  mem := fun m => if m = st.regs a then st.regs s else st.mem m }
    | .add d a b => { st with pc := st.pc + 1, regs := setReg st d (mask w (st.regs a + st.regs b)) }
    | .sub d a b => { st with pc := st.pc + 1, regs := setReg st d (mask w (st.regs a - st.regs b)) }
    | .mul d a b => { st with pc := st.pc + 1, regs := setReg st d (mask w (st.regs a * st.regs b)) }
    | .div d a b =>
        { st with pc := st.pc + 1,
                  regs := setReg st d (mask w (if st.regs b = 0 then 0 else st.regs a / st.regs b)) }
    | .bitAnd d a b =>
        { st with pc := st.pc + 1, regs := setReg st d (mask w (st.regs a &&& st.regs b)) }
    | .bitOr d a b =>
        { st with pc := st.pc + 1, regs := setReg st d (mask w (st.regs a ||| st.regs b)) }
    | .bitXor d a b =>
        { st with pc := st.pc + 1, regs := setReg st d (mask w (st.regs a ^^^ st.regs b)) }
    | .shl d a b =>
        { st with pc := st.pc + 1, regs := setReg st d (mask w (st.regs a <<< min w (st.regs b))) }
    | .shr d a b =>
        { st with pc := st.pc + 1, regs := setReg st d (mask w (st.regs a >>> min w (st.regs b))) }
    | .jz r tgt => { st with pc := if st.regs r = 0 then tgt else st.pc + 1 }
    | .jlt a b tgt => { st with pc := if st.regs a < st.regs b then tgt else st.pc + 1 }
    | .halt r => { st with halted := true, output := st.regs r }

/-- Iterate `ramStep`. -/
def runSteps (w : Nat) (prog : Prog) : Nat → State → State
  | 0, st => st
  | n + 1, st => runSteps w prog n (ramStep w prog st)

/-- Run for `t` steps from the initial state. -/
def ramRun (w : Nat) (prog : Prog) (t : Nat) (input : List Nat) : State :=
  runSteps w prog t (ramInit w input)

/-- Total size `N = Σ |F_i|` of the family. -/
def totalSize (F : List (Finset Nat)) : Nat := (F.map Finset.card).sum

/-- Word width `Θ(log N)`. -/
def wordWidth (N : Nat) : Nat := max 8 (2 * (Nat.log2 (N + 1) + 2))

/-- The family fits in `w`-bit words. -/
def FitsInWords (w : Nat) (F : List (Finset Nat)) : Prop :=
  F.length < 2 ^ w ∧ totalSize F < 2 ^ w ∧ ∀ A ∈ F, ∀ x ∈ A, x < 2 ^ w

/-- Elements reported by a halted state: `output` many words from the address in register `1`. -/
def reported (st : State) : Finset Nat :=
  ((List.range st.output).map fun k => st.mem (st.regs 1 + k)).toFinset

/-- A word-RAM SetIntersection structure with space `S(N)` words and query time `O(T(N) + out)`. -/
def Solves (S T : Nat → Nat) : Prop :=
  ∃ (prog : Prog) (prep : List (Finset Nat) → List Nat) (C : Nat), 1 ≤ C ∧
    ∀ F : List (Finset Nat), 2 ≤ totalSize F → FitsInWords (wordWidth (totalSize F)) F →
      (prep F).length ≤ S (totalSize F) ∧
      ∀ (i j : Nat) (hi : i < F.length) (hj : j < F.length),
        (ramRun (wordWidth (totalSize F)) prog (C * (T (totalSize F) + (F[i] ∩ F[j]).card + 1))
            ([i, j, (prep F).length] ++ prep F)).halted = true ∧
        (ramRun (wordWidth (totalSize F)) prog (C * (T (totalSize F) + (F[i] ∩ F[j]).card + 1))
            ([i, j, (prep F).length] ++ prep F)).output = (F[i] ∩ F[j]).card ∧
        reported (ramRun (wordWidth (totalSize F)) prog
            (C * (T (totalSize F) + (F[i] ∩ F[j]).card + 1))
            ([i, j, (prep F).length] ++ prep F)) = F[i] ∩ F[j]

/-- Strong SetIntersection conjecture: `S(N) · T(N) = Ω̃(N²)`. -/
def Goal : Prop :=
  ∀ S T : Nat → Nat, (∀ N, 2 ≤ N → 1 ≤ T N ∧ T N ≤ N) → Solves S T →
    ∃ c K N₀ : Nat, 1 ≤ K ∧ ∀ N, N₀ ≤ N → N ^ 2 ≤ K * S N * T N * (Nat.log2 N + 1) ^ c

end Boundless.Problems.Curated.StrongSetIntersectionConjecture
