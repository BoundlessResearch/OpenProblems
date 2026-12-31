/-!
Open Problem TC1328 (`LIPIcs.STACS.2022.55`, Section 4.1):
Can `log-CircuitSAT` be decided in `O(n^{2 - eps})` time for some `eps > 0`
on a deterministic multitape Turing machine?

Following Salamon and Wehar (STACS 2022, Sections 2, 3, and 4.1), `DTIME(t(n))`
denotes deterministic multitape Turing machines with read/write access to all
tapes (including the input tape). An instance of `log-CircuitSAT` is a bounded
fan-in Boolean circuit with `m >= 2` gates and `floor(log_2 m)` inputs,
encoded with `floor(log_2 m)` placeholder symbols out front followed by binary
gate indices so that the input length satisfies `n = Theta(m * log m)`.

Primary Source:
- András Z. Salamon and Michael Wehar,
  "Superlinear Lower Bounds Based on ETH",
  39th International Symposium on Theoretical Aspects of Computer Science
  (STACS 2022), LIPIcs Vol. 219, Article 55 (`10.4230/LIPIcs.STACS.2022.55` /
  `arXiv:2008.06805v5`), Section 2 and Section 4.1.
-/

namespace DriveCurated.Batch267.TC1328

-- =========================================================================
-- Core Helpers and Compact `Theta(m log m)` Binary Encoding
-- =========================================================================

def concatMap {α β : Type} (f : α → List β) : List α → List β
  | [] => []
  | x :: xs => f x ++ concatMap f xs

def listGetDBool : List Bool → Nat → Bool
  | [], _ => false
  | b :: _, 0 => b
  | _ :: bs, n + 1 => listGetDBool bs n

def floorLog2Fuel : Nat → Nat → Nat
  | _, 0 => 0
  | 0, _ + 1 => 0
  | 1, _ + 1 => 0
  | n + 2, fuel + 1 => 1 + floorLog2Fuel ((n + 2) / 2) fuel

def floorLog2 (n : Nat) : Nat :=
  floorLog2Fuel n (n + 1)

def bitLenFuel : Nat → Nat → Nat
  | _, 0 => 0
  | 0, _ + 1 => 0
  | n + 1, fuel + 1 => 1 + bitLenFuel ((n + 1) / 2) fuel

def bitLen (n : Nat) : Nat :=
  bitLenFuel n (n + 1)

def natBitsFuel : Nat → Nat → List Bool
  | _, 0 => []
  | 0, _ + 1 => []
  | n + 1, fuel + 1 =>
    decide ((n + 1) % 2 = 1) :: natBitsFuel ((n + 1) / 2) fuel

inductive TapeSym : Type
  | b0
  | b1
  | ph
  deriving DecidableEq

def boolToSym : Bool → TapeSym
  | false => .b0
  | true => .b1

/-- Self-delimiting binary encoding of a natural number over `{b0, b1}` (with `ph` delimiter). -/
def encodeNatSymPF (n : Nat) : List TapeSym :=
  concatMap (fun b => [.b0, boolToSym b]) (natBitsFuel n (n + 1)) ++ [.b1]

/-- Fixed `w`-bit binary representation of a wire index (`O(log m)` symbols per wire). -/
def fixedBinSym : Nat → Nat → List TapeSym
  | 0, _ => []
  | w + 1, n => boolToSym (decide (n % 2 = 1)) :: fixedBinSym w (n / 2)

def repPlace : Nat → List TapeSym
  | 0 => []
  | n + 1 => .ph :: repPlace n

-- =========================================================================
-- Standalone Core Lean 4 Deterministic Multitape Turing Machine (`MultiTapeTM`)
-- =========================================================================

inductive Move : Type
  | left
  | stay
  | right
  deriving DecidableEq

def moveHead (head : Nat) : Move → Nat
  | .left => head - 1
  | .stay => head
  | .right => head + 1

def readTape {α : Type} : List (Option α) → Nat → Option α
  | [], _ => none
  | x :: _, 0 => x
  | _ :: xs, n + 1 => readTape xs n

def writeTape {α : Type} : List (Option α) → Nat → Option α → List (Option α)
  | [], 0, v => [v]
  | [], n + 1, v => none :: writeTape [] n v
  | _ :: xs, 0, v => v :: xs
  | x :: xs, n + 1, v => x :: writeTape xs n v

/-- Deterministic multitape Turing machine with read/write access on all tapes. -/
structure MultiTapeTM : Type where
  numTapes : Nat
  hTapes : 0 < numTapes
  numStates : Nat
  hStates : 0 < numStates
  start : Fin numStates
  accept : Fin numStates
  step : Fin numStates → (Fin numTapes → Option TapeSym) →
    Option (Fin numStates × (Fin numTapes → Option TapeSym × Move))

def runMultiLoop (tm : MultiTapeTM) (q : Fin tm.numStates)
    (tapes : Fin tm.numTapes → List (Option TapeSym))
    (heads : Fin tm.numTapes → Nat) : Nat → Option Bool
  | 0 => none
  | fuel + 1 =>
    let cur : Fin tm.numTapes → Option TapeSym := fun i => readTape (tapes i) (heads i)
    match tm.step q cur with
    | none => some (q.val == tm.accept.val)
    | some (q', act) =>
      runMultiLoop tm q'
        (fun i => writeTape (tapes i) (heads i) (act i).1)
        (fun i => moveHead (heads i) (act i).2)
        fuel

def runMultiTM (tm : MultiTapeTM) (inp : List TapeSym) (fuel : Nat) : Option Bool :=
  runMultiLoop tm tm.start
    (fun i => if i.val = 0 then inp.map some else [])
    (fun _ => 0)
    fuel

-- =========================================================================
-- Bounded Fan-In Boolean Circuits with `floor(log_2 m)` Inputs (`log-CircuitSAT`)
-- =========================================================================

inductive GateOp : Type
  | const (v : Bool)
  | copy (u : Nat)
  | notG (u : Nat)
  | andG (u v : Nat)
  | orG (u v : Nat)

def ValidGateOp (curLen : Nat) : GateOp → Prop
  | .const _ => True
  | .copy u => u < curLen
  | .notG u => u < curLen
  | .andG u v => u < curLen ∧ v < curLen
  | .orG u v => u < curLen ∧ v < curLen

def ValidGates (curLen : Nat) : List GateOp → Prop
  | [] => True
  | g :: gs => ValidGateOp curLen g ∧ ValidGates (curLen + 1) gs

def evalGatesAux (acc : List Bool) : List GateOp → List Bool
  | [] => acc
  | g :: gs =>
    let b :=
      match g with
      | .const v => v
      | .copy u => listGetDBool acc u
      | .notG u => !(listGetDBool acc u)
      | .andG u v => listGetDBool acc u && listGetDBool acc v
      | .orG u v => listGetDBool acc u || listGetDBool acc v
    evalGatesAux (acc ++ [b]) gs

/-- Bounded fan-in Boolean circuit with `m >= 2` gates and `floor(log_2 m)` inputs. -/
structure LogCircInst : Type where
  gates : List GateOp
  outWire : Nat
  hMinGates : 2 ≤ gates.length
  hValid : ValidGates (floorLog2 gates.length) gates
  hOut : outWire < floorLog2 gates.length + gates.length

def LogCircuitSAT (inst : LogCircInst) : Prop :=
  ∃ xs : List Bool,
    xs.length = floorLog2 inst.gates.length ∧
    listGetDBool (evalGatesAux xs inst.gates) inst.outWire = true

def encodeGateCompact (w : Nat) : GateOp → List TapeSym
  | .const false => [.b0, .b0, .b0] ++ fixedBinSym w 0 ++ fixedBinSym w 0
  | .const true => [.b0, .b0, .b1] ++ fixedBinSym w 0 ++ fixedBinSym w 0
  | .copy u => [.b0, .b1, .b0] ++ fixedBinSym w u ++ fixedBinSym w 0
  | .notG u => [.b0, .b1, .b1] ++ fixedBinSym w u ++ fixedBinSym w 0
  | .andG u v => [.b1, .b0, .b0] ++ fixedBinSym w u ++ fixedBinSym w v
  | .orG u v => [.b1, .b0, .b1] ++ fixedBinSym w u ++ fixedBinSym w v

/-- Placeholder prefix of length `floor(log_2 m)` out front followed by compact
    `Theta(m * log m)` binary encoding of the circuit. -/
def encodeLogCirc (inst : LogCircInst) : List TapeSym :=
  let m := inst.gates.length
  let numIn := floorLog2 m
  let w := bitLen (numIn + m)
  repPlace numIn ++ encodeNatSymPF m ++
    concatMap (encodeGateCompact w) inst.gates ++ fixedBinSym w inst.outWire

def LogCircuitSATLang (inp : List TapeSym) : Prop :=
  ∃ inst : LogCircInst, encodeLogCirc inst = inp ∧ LogCircuitSAT inst

/-- Open Problem TC1328 (`LIPIcs.STACS.2022.55`, Section 4.1):
    Can `log-CircuitSAT` be decided in `O(n^{2 - eps})` time for some `eps > 0`
    on a deterministic multitape Turing machine (`eps = 1 / q`)? -/
def SubquadraticLogCircuitSAT : Prop :=
  ∃ (tm : MultiTapeTM) (q c : Nat),
    1 ≤ q ∧ 1 ≤ c ∧
    ∀ inp : List TapeSym,
      ∃ fuel : Nat, ∃ res : Bool,
        fuel ^ q ≤ c * (inp.length + 2) ^ (2 * q - 1) ∧
        runMultiTM tm inp fuel = some res ∧
        (res = true ↔ LogCircuitSATLang inp)

-- =========================================================================
-- Sanity Witnesses: 2-Gate Satisfiable and Unsatisfiable `log-CircuitSAT`
-- =========================================================================

def satOrInst : LogCircInst where
  gates := [.orG 0 0, .copy 1]
  outWire := 2
  hMinGates := by decide
  hValid := ⟨⟨by decide, by decide⟩, Nat.lt_succ_self 1, trivial⟩
  hOut := by decide

def unsatAndNotInst : LogCircInst where
  gates := [.notG 0, .andG 0 1]
  outWire := 2
  hMinGates := by decide
  hValid := ⟨Nat.zero_lt_one, ⟨by decide, by decide⟩, trivial⟩
  hOut := by decide

theorem tc1328_sanity_yes : LogCircuitSAT satOrInst :=
  ⟨[true], rfl, rfl⟩

theorem tc1328_sanity_no : ¬ LogCircuitSAT unsatAndNotInst := by
  rintro ⟨xs, hlen, heval⟩
  have hlen1 : xs.length = 1 := hlen
  cases xs with
  | nil => cases hlen1
  | cons b rest =>
    cases rest with
    | cons _ _ =>
      injection hlen1 with h0
      cases h0
    | nil =>
      cases b
      · cases heval
      · cases heval

end DriveCurated.Batch267.TC1328
