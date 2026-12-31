/-!
Open Problem TC1326 (`LIPIcs.LICS.2026.61`, Section 3 & Section 11 Open Problem 2):
Is the composed circuit complexity class `NC^2 ∘ MONOTONE` strictly contained
in `P/poly`?

Following Kawałek and Krzaczkowski (LICS 2026, Section 3 "Results"):
- `P/poly` is the class of languages recognized by families of polynomial-size
  Boolean circuits over binary `∧, ∨`, unary `¬`, and Boolean constants.
- `NC^2` is the class of languages recognized by families of polynomial-size
  Boolean circuits of depth `O(log^2 n)` over binary `∧, ∨`, unary `¬`, and
  Boolean constants.
- `MONOTONE` consists of monotone circuit families built from binary `∧, ∨`
  and Boolean constants (without `¬` gates), outputting polynomially many bits
  fed as inputs into the top `NC^2` circuit family in `NC^2 ∘ MONOTONE`.

Primary Source:
- Piotr Kawałek and Jacek Krzaczkowski,
  "Complexity Classes Arising from Circuits over Finite Algebraic Structures",
  41st Annual Symposium on Logic in Computer Science (LICS 2026),
  LIPIcs Vol. 380, Article 61 (`10.4230/LIPIcs.LICS.2026.61` /
  `arXiv:2604.21831`), Section 3 and Section 11 (Open Problem 2).
-/

namespace DriveCurated.Batch267.TC1326

-- =========================================================================
-- Core Helpers and Arithmetic Utilities
-- =========================================================================

def listGetDBool : List Bool → Nat → Bool
  | [], _ => false
  | b :: _, 0 => b
  | _ :: bs, n + 1 => listGetDBool bs n

def listGetDNat : List Nat → Nat → Nat
  | [], _ => 0
  | d :: _, 0 => d
  | _ :: ds, n + 1 => listGetDNat ds n

def maxNat (a b : Nat) : Nat :=
  if a ≤ b then b else a

def repZeroNat : Nat → List Nat
  | 0 => []
  | n + 1 => 0 :: repZeroNat n

def bitLenFuel : Nat → Nat → Nat
  | _, 0 => 0
  | 0, _ + 1 => 0
  | n + 1, fuel + 1 => 1 + bitLenFuel ((n + 1) / 2) fuel

/-- Binary bit-length `floor(log_2(n)) + 1` for `n >= 1`. -/
def bitLen (n : Nat) : Nat :=
  bitLenFuel n (n + 1)

-- =========================================================================
-- Topological DAG Boolean Circuits (`P/poly`, `NC^2`, `MONOTONE`, `NC^2 ∘ MONOTONE`)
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

def IsMonotoneOp : GateOp → Prop
  | .notG _ => False
  | _ => True

def IsMonotoneGates : List GateOp → Prop
  | [] => True
  | g :: gs => IsMonotoneOp g ∧ IsMonotoneGates gs

def AllLt (bound : Nat) : List Nat → Prop
  | [] => True
  | w :: ws => w < bound ∧ AllLt bound ws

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

def runDepthsAux (acc : List Nat) : List GateOp → List Nat
  | [] => acc
  | g :: gs =>
    let d :=
      match g with
      | .const _ => 0
      | .copy u => listGetDNat acc u + 1
      | .notG u => listGetDNat acc u + 1
      | .andG u v => maxNat (listGetDNat acc u) (listGetDNat acc v) + 1
      | .orG u v => maxNat (listGetDNat acc u) (listGetDNat acc v) + 1
    runDepthsAux (acc ++ [d]) gs

structure SingleCircuit (numIn : Nat) : Type where
  gates : List GateOp
  outWire : Nat
  hValid : ValidGates numIn gates
  hOut : outWire < numIn + gates.length

def evalSingle {n : Nat} (circ : SingleCircuit n) (xs : List Bool) : Bool :=
  listGetDBool (evalGatesAux xs circ.gates) circ.outWire

def depthSingle {n : Nat} (circ : SingleCircuit n) : Nat :=
  listGetDNat (runDepthsAux (repZeroNat n) circ.gates) circ.outWire

structure MultiMonotoneCircuit (numIn : Nat) : Type where
  gates : List GateOp
  outWires : List Nat
  hValid : ValidGates numIn gates
  hMono : IsMonotoneGates gates
  hOuts : AllLt (numIn + gates.length) outWires

def evalMulti {n : Nat} (circ : MultiMonotoneCircuit n) (xs : List Bool) : List Bool :=
  let wires := evalGatesAux xs circ.gates
  circ.outWires.map (fun w => listGetDBool wires w)

def InPPoly (L : List Bool → Prop) : Prop :=
  ∃ (c d : Nat), 0 < c ∧ 0 < d ∧
    ∀ n : Nat, ∃ C : SingleCircuit n,
      C.gates.length ≤ c * (n + 2) ^ d ∧
      ∀ xs : List Bool, xs.length = n →
        (L xs ↔ evalSingle C xs = true)

def InNC2CompMonotone (L : List Bool → Prop) : Prop :=
  ∃ (cM dM cC dC kC : Nat),
    0 < cM ∧ 0 < dM ∧ 0 < cC ∧ 0 < dC ∧ 0 < kC ∧
    ∀ n : Nat,
      ∃ (m : Nat) (M : MultiMonotoneCircuit n) (C : SingleCircuit m),
        M.outWires.length = m ∧
        M.gates.length + m ≤ cM * (n + 2) ^ dM ∧
        C.gates.length ≤ cC * (n + 2) ^ dC ∧
        depthSingle C ≤ kC * (bitLen (n + 2)) ^ 2 ∧
        ∀ xs : List Bool, xs.length = n →
          (L xs ↔ evalSingle C (evalMulti M xs) = true)

/-- Open Problem TC1326 (`LIPIcs.LICS.2026.61`, Section 11 Open Problem 2):
    Is `NC^2 ∘ MONOTONE` strictly contained in `P/poly`? -/
def NC2CompMonotoneStrictSubPPoly : Prop :=
  (∀ L : List Bool → Prop, InNC2CompMonotone L → InPPoly L) ∧
  (∃ L : List Bool → Prop, InPPoly L ∧ ¬ InNC2CompMonotone L)

-- =========================================================================
-- Sanity Witness: Non-Monotone Language `(x_0 = false)` is in Both Classes
-- =========================================================================

def negHeadLang : List Bool → Prop
  | [] => False
  | b :: _ => b = false

private theorem listGetDBool_append_exact (xs : List Bool) (v : Bool) :
    listGetDBool (xs ++ [v]) xs.length = v := by
  induction xs with
  | nil => rfl
  | cons _ tl ih => exact ih

private theorem bitLen_succ_pos (k : Nat) : 1 ≤ bitLen (k + 1) := by
  change 1 ≤ 1 + bitLenFuel ((k + 1) / 2) (k + 1)
  exact Nat.le_add_right 1 _

private theorem one_le_sq_bitLen (n : Nat) : 1 ≤ (bitLen (n + 2)) ^ 2 := by
  have h1 : 1 ≤ bitLen (n + 2) := bitLen_succ_pos (n + 1)
  cases hbl : bitLen (n + 2) with
  | zero =>
    rw [hbl] at h1
    cases h1
  | succ k =>
    exact Nat.succ_le_succ (Nat.zero_le _)

theorem tc1326_sanity_negHead_in_nc2_comp_monotone :
    InNC2CompMonotone negHeadLang := by
  refine ⟨1, 1, 1, 1, 1, by decide, by decide, by decide, by decide, by decide, ?_⟩
  intro n
  cases n with
  | zero =>
    let M0 : MultiMonotoneCircuit 0 := {
      gates := [.const false],
      outWires := [0],
      hValid := ⟨trivial, trivial⟩,
      hMono := ⟨trivial, trivial⟩,
      hOuts := ⟨by decide, trivial⟩
    }
    let C0 : SingleCircuit 1 := {
      gates := [.copy 0],
      outWire := 1,
      hValid := ⟨Nat.zero_lt_one, trivial⟩,
      hOut := by decide
    }
    refine ⟨1, M0, C0, rfl, by decide, by decide, ?_, ?_⟩
    · have hd : depthSingle C0 = 1 := rfl
      rw [hd]
      have hsq := one_le_sq_bitLen 0
      omega
    · intro xs hlen
      cases xs with
      | nil =>
        have hev : evalSingle C0 (evalMulti M0 []) = false := rfl
        rw [hev]
        constructor
        · intro h; cases h
        · intro h; cases h
      | cons _ _ => cases hlen
  | succ n' =>
    let M1 : MultiMonotoneCircuit (n' + 1) := {
      gates := [],
      outWires := [0],
      hValid := trivial,
      hMono := trivial,
      hOuts := ⟨Nat.zero_lt_succ n', trivial⟩
    }
    let C1 : SingleCircuit 1 := {
      gates := [.notG 0],
      outWire := 1,
      hValid := ⟨Nat.zero_lt_one, trivial⟩,
      hOut := by decide
    }
    refine ⟨1, M1, C1, rfl, ?_, ?_, ?_, ?_⟩
    · exact Nat.succ_le_succ (Nat.zero_le _)
    · exact Nat.succ_le_succ (Nat.zero_le _)
    · have hd : depthSingle C1 = 1 := rfl
      rw [hd]
      have hsq := one_le_sq_bitLen (n' + 1)
      omega
    · intro xs hlen
      cases xs with
      | nil => cases hlen
      | cons b rest =>
        have hev : evalSingle C1 (evalMulti M1 (b :: rest)) = !b := rfl
        rw [hev]
        cases b <;> constructor <;> intro h <;> first | rfl | cases h

theorem tc1326_sanity_negHead_in_ppoly : InPPoly negHeadLang := by
  refine ⟨1, 1, by decide, by decide, ?_⟩
  intro n
  cases n with
  | zero =>
    let C0 : SingleCircuit 0 := {
      gates := [.const false],
      outWire := 0,
      hValid := ⟨trivial, trivial⟩,
      hOut := by decide
    }
    refine ⟨C0, by decide, ?_⟩
    intro xs hlen
    cases xs with
    | nil =>
      have hev : evalSingle C0 [] = false := rfl
      rw [hev]
      constructor <;> intro h <;> cases h
    | cons _ _ => cases hlen
  | succ n' =>
    let C1 : SingleCircuit (n' + 1) := {
      gates := [.notG 0],
      outWire := n' + 1,
      hValid := ⟨Nat.zero_lt_succ n', trivial⟩,
      hOut := Nat.lt_succ_self (n' + 1)
    }
    refine ⟨C1, ?_, ?_⟩
    · exact Nat.succ_le_succ (Nat.zero_le _)
    · intro xs hlen
      cases xs with
      | nil => cases hlen
      | cons b rest =>
        have hev : evalSingle C1 (b :: rest) = !b := by
          change listGetDBool ((b :: rest) ++ [!b]) (n' + 1) = !b
          rw [← hlen]
          exact listGetDBool_append_exact (b :: rest) (!b)
        rw [hev]
        cases b <;> constructor <;> intro h <;> first | rfl | cases h

end DriveCurated.Batch267.TC1326
