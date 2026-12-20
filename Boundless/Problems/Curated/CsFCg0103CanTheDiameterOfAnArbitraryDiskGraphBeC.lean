/-
Boundless Curated (literature; Curated Formal Open Problems (Drive), B122db-TC750): can the
diameter of an arbitrary disk graph be computed in truly subquadratic time?

Source (Timothy M. Chan, Hsien-Chih Chang, Jie Gao, Sándor Kisfaludi-Bak, Hung Le, Da Wei Zheng,
"Truly Subquadratic Time Algorithms for Diameter and Related Problems in Graphs of Bounded
VC-dimension", FOCS 2025, arXiv:2510.16346v1, Section 13): "Is there a truly subquadratic algorithm
for computing the diameter of arbitrary disk graphs?" They compute the diameter of unit-disk graphs
in `Õ(n^{2-1/18})` time and handle disks with `n^{o(1)}` distinct radii; de Berg, Jansen and Lamme
(arXiv:2604.23171) compute the diameter of arbitrary pseudodisk graphs up to additive error `2` in
`Õ(n^{2-1/14})` expected time, but no exact truly subquadratic algorithm is known.

What `Goal` states (the positive side): there are one fixed word-RAM program and rationals
`p/q < 2` and `C` such that for every list of `n ≥ 1` closed disks with integer centres and positive
integer radii whose intersection graph is connected, the program, run on the encoding of the disks,
halts within some `t` steps with `t^q ≤ C^q n^p` (i.e. `t = O(n^{2-ε})`) and outputs the exact
(hop) diameter of the intersection graph.

Caveat: only deterministic algorithms are covered; a randomized truly subquadratic algorithm (as
in the additive-2 result above) would not prove `Goal`.

Modelling choices:
* Every disk graph has a realisation with integer centres and radii (perturb to rationals, then
  scale), so integer input covers arbitrary disk graphs. Coordinates may be arbitrarily large.
* Word-RAM with word width taken from the input (trans-dichotomous, as in DB660 of the same
  batch): `w = 2 ⌊log₂(M + L + 2)⌋ + 8`, where `M` is the largest input word and `L = 3n` the input
  length. Words hold every coordinate and radius, and memory addresses reach `64 (M + L + 2)^2 ≥ n^2`
  words, more than any subquadratic run can touch. The time bound depends on `n` only. Unit-cost
  `+ - * / & | xor << >>` mod `2^w`, indirect addressing, conditional jumps.
* Disks are encoded as `[x₀, y₀, r₀, x₁, …]` with signed coordinates zig-zag encoded.
* Two closed disks are adjacent iff `(x₁-x₂)² + (y₁-y₂)² ≤ (r₁+r₂)²`. Disconnected graphs are
  excluded (their diameter is infinite; connectivity is easy to test).
* The diameter is the largest hop distance, computed by bounded reachability.
-/
import Mathlib.Data.Fintype.Fin

namespace Boundless.Problems.Curated.DiskGraphDiameterSubquadratic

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

/-- A closed disk with integer centre `(x, y)` and positive integer radius `r`. -/
structure Disk where
  x : Int
  y : Int
  r : Nat
  hr : 0 < r

/-- Two closed disks intersect. -/
def intersect (d₁ d₂ : Disk) : Bool :=
  decide ((d₁.x - d₂.x) * (d₁.x - d₂.x) + (d₁.y - d₂.y) * (d₁.y - d₂.y) ≤
    ((d₁.r + d₂.r : Nat) : Int) * ((d₁.r + d₂.r : Nat) : Int))

/-- The intersection graph (no loops) of a list of disks. -/
def diskGraph (disks : List Disk) : Fin disks.length → Fin disks.length → Bool :=
  fun i j => if i = j then false else intersect disks[i] disks[j]

/-- `v` is reachable from `u` in at most `k` hops. -/
def reachWithin {n : Nat} (g : Fin n → Fin n → Bool) : Nat → Fin n → Fin n → Bool
  | 0, u, v => decide (u = v)
  | k + 1, u, v => reachWithin g k u v || (List.finRange n).any (fun z => reachWithin g k u z && g z v)

/-- Hop distance (`none` if unreachable). -/
def dist {n : Nat} (g : Fin n → Fin n → Bool) (u v : Fin n) : Option Nat :=
  (List.range n).find? (fun k => reachWithin g k u v)

/-- The graph is connected. -/
def Connected {n : Nat} (g : Fin n → Fin n → Bool) : Prop := ∀ u v : Fin n, (dist g u v).isSome

/-- The diameter: the largest hop distance. -/
def diameter {n : Nat} (g : Fin n → Fin n → Bool) : Nat :=
  (List.finRange n).foldl (fun acc u =>
    (List.finRange n).foldl (fun acc₂ v => max acc₂ ((dist g u v).getD 0)) acc) 0

/-- Zig-zag encoding of an integer. -/
def encodeInt (z : Int) : Nat := if 0 ≤ z then 2 * z.toNat else 2 * (-z).toNat - 1

/-- Input words `[x₀, y₀, r₀, x₁, …]`. -/
def encodeDisks (disks : List Disk) : List Nat :=
  disks.flatMap (fun d => [encodeInt d.x, encodeInt d.y, d.r])

/-- Word width from the input: `2 ⌊log₂(max word + length + 2)⌋ + 8`. -/
def wordWidth (input : List Nat) : Nat := 2 * Nat.log2 (input.foldl max 0 + input.length + 2) + 8

/-- A deterministic word-RAM algorithm computes the diameter of every connected disk graph in
`O(n^{p/q})` time with `p/q < 2`. -/
def Goal : Prop :=
  ∃ (prog : Prog) (p q C : Nat), 0 < q ∧ p < 2 * q ∧ 0 < C ∧
    ∀ disks : List Disk, 1 ≤ disks.length → Connected (diskGraph disks) →
      ∃ t : Nat, t ^ q ≤ C ^ q * disks.length ^ p ∧
        (ramRun (wordWidth (encodeDisks disks)) prog t (encodeDisks disks)).halted = true ∧
        (ramRun (wordWidth (encodeDisks disks)) prog t (encodeDisks disks)).output =
          diameter (diskGraph disks)

end Boundless.Problems.Curated.DiskGraphDiameterSubquadratic
