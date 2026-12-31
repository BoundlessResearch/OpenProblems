/-!
Open Problem TC1278 (`arXiv:2603.25914v2`, FOCS 2026, Section 1; Viola Open Question 15.24):
Prove a worst-case `Ω((log n / log log n)^2)` cell-probe lower bound for dynamic 2D
range parity on an `n × n` grid with polynomial space `S ≤ n^c` and `w = Θ(log n)`-bit words.

Primary Source:
- Young Kun Ko,
  "An Ω((log n / log log n)^2) Cell-Probe Lower Bound for Dynamic Boolean Data Structures",
  arXiv:2603.25914v2 [cs.DS], Sep 2026 (FOCS 2026 to appear), Section 1.
-/

namespace DriveCurated.Batch255.TC1278

/-- Finite cell-probe decision tree over `S` cells of `w`-bit words (`TC1274`-style). -/
inductive CellOpTree (S w : Nat) (Ans : Type) : Type
  | ret (a : Ans)
  | read (cell : Fin S) (next : Fin (2 ^ w) → CellOpTree S w Ans)
  | write (cell : Fin S) (val : Fin (2 ^ w)) (next : CellOpTree S w Ans)

def writeMem {S w : Nat} (mem : Fin S → Fin (2 ^ w)) (c : Fin S) (v : Fin (2 ^ w)) :
    Fin S → Fin (2 ^ w) :=
  fun c' => if c' = c then v else mem c'

def runCellOpTree {S w : Nat} {Ans : Type} :
    CellOpTree S w Ans → (Fin S → Fin (2 ^ w)) → Ans × (Fin S → Fin (2 ^ w))
  | .ret a, mem => (a, mem)
  | .read c next, mem => runCellOpTree (next (mem c)) mem
  | .write c v next, mem => runCellOpTree next (writeMem mem c v)

inductive DepthLE {S w : Nat} {Ans : Type} : Nat → CellOpTree S w Ans → Prop
  | ret (d : Nat) (a : Ans) : DepthLE d (.ret a)
  | read (d : Nat) (c : Fin S) (next : Fin (2 ^ w) → CellOpTree S w Ans) :
      (∀ v : Fin (2 ^ w), DepthLE d (next v)) →
      DepthLE (d + 1) (.read c next)
  | write (d : Nat) (c : Fin S) (v : Fin (2 ^ w)) (next : CellOpTree S w Ans) :
      DepthLE d next →
      DepthLE (d + 1) (.write c v next)

structure RangeParityDS (n S w : Nat) : Type where
  initMem : Fin S → Fin (2 ^ w)
  updateTree : Fin n → Fin n → CellOpTree S w Unit
  queryTree : Fin n → Fin n → CellOpTree S w Bool

inductive RangeOp (n : Nat) : Type
  | update (x y : Fin n)
  | query (x y : Fin n)
  deriving DecidableEq

abbrev GridState (n : Nat) := Fin n → Fin n → Bool

def flipGrid {n : Nat} (g : GridState n) (x y : Fin n) : GridState n :=
  fun x' y' => if x' = x ∧ y' = y then !(g x' y') else g x' y'

def xorBool (a b : Bool) : Bool :=
  if a then !b else b

def rectParity {n : Nat} (g : GridState n) (x y : Fin n) : Bool :=
  (List.finRange n).foldl (fun acc x' =>
    (List.finRange n).foldl (fun acc2 y' =>
      if decide (x'.1 ≤ x.1) && decide (y'.1 ≤ y.1) then xorBool acc2 (g x' y') else acc2)
      acc) false

def execParityOps {n S w : Nat} (DS : RangeParityDS n S w)
    (mem : Fin S → Fin (2 ^ w)) (g : GridState n) : List (RangeOp n) → Bool
  | [] => true
  | .update x y :: rest =>
    let res := runCellOpTree (DS.updateTree x y) mem
    execParityOps DS res.2 (flipGrid g x y) rest
  | .query x y :: rest =>
    let res := runCellOpTree (DS.queryTree x y) mem
    decide (res.1 = rectParity g x y) && execParityOps DS res.2 g rest

def CorrectRangeParity {n S w : Nat} (DS : RangeParityDS n S w) : Prop :=
  ∀ ops : List (RangeOp n), ops.length ≤ n →
    execParityOps DS DS.initMem (fun _ _ => false) ops = true

def MaxDepthLE {n S w : Nat} (t : Nat) (DS : RangeParityDS n S w) : Prop :=
  (∀ x y : Fin n, DepthLE t (DS.updateTree x y)) ∧
  (∀ x y : Fin n, DepthLE t (DS.queryTree x y))

/--
Open Problem TC1278 (`arXiv:2603.25914v2`, Section 1):
For dynamic 2D range parity on an `n × n` grid with polynomial space `S = n^{c_S}` and
word size `w = c_W * (⌊log₂ n⌋ + 1)` bits, every correct deterministic cell-probe data
structure has worst-case probe depth `t = Ω((log n / log log n)^2)`.
-/
def TC1278_DynamicRangeParityLowerBound : Prop :=
  ∀ cW cS C N0 : Nat, 1 ≤ cW → 1 ≤ cS → 1 ≤ C →
    ∃ n : Nat, N0 ≤ n ∧ 16 ≤ n ∧
      ∀ DS : RangeParityDS n (n ^ cS) (cW * (Nat.log2 n + 1)),
        CorrectRangeParity DS →
        ∀ t : Nat, MaxDepthLE t DS →
          (Nat.log2 n) ^ 2 ≤ C * t * (Nat.log2 (Nat.log2 n + 2) + 1) ^ 2

-- =========================================================================
-- Non-Vacuity & Exactness Sanity Checks
-- =========================================================================

def cellIdx2x2 (x y : Fin 2) : Fin 4 :=
  ⟨2 * x.1 + y.1, by omega⟩

def toggleBit1 (v : Fin (2 ^ 1)) : Fin (2 ^ 1) :=
  ⟨(v.1 + 1) % 2, Nat.mod_lt _ (by decide)⟩

def bitToBool1 (v : Fin (2 ^ 1)) : Bool :=
  decide (v.1 = 1)

def trivialParityDS2 : RangeParityDS 2 4 1 :=
  { initMem := fun _ => ⟨0, by decide⟩
  , updateTree := fun x y =>
      .read (cellIdx2x2 x y) fun v =>
        .write (cellIdx2x2 x y) (toggleBit1 v) (.ret ())
  , queryTree := fun x y =>
      .read (cellIdx2x2 0 0) fun v00 =>
        if x.1 = 0 ∧ y.1 = 0 then .ret (bitToBool1 v00)
        else if x.1 = 0 then
          .read (cellIdx2x2 0 1) fun v01 => .ret (xorBool (bitToBool1 v00) (bitToBool1 v01))
        else if y.1 = 0 then
          .read (cellIdx2x2 1 0) fun v10 => .ret (xorBool (bitToBool1 v00) (bitToBool1 v10))
        else
          .read (cellIdx2x2 0 1) fun v01 =>
            .read (cellIdx2x2 1 0) fun v10 =>
              .read (cellIdx2x2 1 1) fun v11 =>
                .ret (xorBool (xorBool (bitToBool1 v00) (bitToBool1 v01))
                              (xorBool (bitToBool1 v10) (bitToBool1 v11)))
  }

theorem tc1278_sanity_depth_bound : MaxDepthLE 5 trivialParityDS2 := by
  constructor
  · intro x y
    exact DepthLE.read _ _ _ fun _ => DepthLE.write _ _ _ _ (DepthLE.ret _ _)
  · intro x y
    dsimp [trivialParityDS2]
    refine DepthLE.read _ _ _ fun _ => ?_
    split
    · exact DepthLE.ret _ _
    · split
      · exact DepthLE.read _ _ _ fun _ => DepthLE.ret _ _
      · split
        · exact DepthLE.read _ _ _ fun _ => DepthLE.ret _ _
        · exact DepthLE.read _ _ _ fun _ =>
            DepthLE.read _ _ _ fun _ =>
              DepthLE.read _ _ _ fun _ => DepthLE.ret _ _

theorem tc1278_sanity_trace_witness :
    execParityOps trivialParityDS2 trivialParityDS2.initMem (fun _ _ => false)
      [.update 0 1, .query 0 0, .query 1 1, .update 0 1, .query 1 1] = true := by
  rfl

end DriveCurated.Batch255.TC1278
