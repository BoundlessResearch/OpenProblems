/-!
Open Problem TC1270 (arXiv:2612.08850v1):
Depth-3 threshold for adversarial half-duplex communication complexity:
Does `CC(f) = C_a(f)` hold for all total functions `f : X × Y → Z` with `C_a(f) ≤ 3`?

Primary Source:
- Timur Kuptsov, "A Linear Gap Between Deterministic and Adversarial Half-Duplex Communication Complexity",
  arXiv:2612.08850v1 [cs.CC], Dec 2026, Section 6, Open Problem 2 ("Depth-3 threshold").
-/

namespace DriveCurated.Batch253.TC1270

/-- One player's local strategy tree in an adversarial half-duplex protocol (`HD^a`). -/
inductive HDTree (O : Type) : Type
  | leaf (ans : O)
  | send (bit : Bool) (next : HDTree O)
  | recv (onFalse onTrue : HDTree O)

def HDTree.depth {O : Type} : HDTree O → Nat
  | .leaf _ => 0
  | .send _ next => 1 + next.depth
  | .recv onFalse onTrue => 1 + max onFalse.depth onTrue.depth

def evalAgainstLeafLeft {O : Type} (ans a : O) : HDTree O → Prop
  | .leaf b => a = ans ∧ b = ans
  | .send _ nb => evalAgainstLeafLeft ans a nb
  | .recv b0 b1 => evalAgainstLeafLeft ans a b0 ∧ evalAgainstLeafLeft ans a b1

def evalAgainstLeafRight {O : Type} (ans b : O) : HDTree O → Prop
  | .leaf a => a = ans ∧ b = ans
  | .send _ na => evalAgainstLeafRight ans b na
  | .recv a0 a1 => evalAgainstLeafRight ans b a0 ∧ evalAgainstLeafRight ans b a1

/--
Adversarial half-duplex evaluation on a tree pair `(tA, tB)`:
- `(send xa, send yb)`: spent round; neither player learns the other's bit or receives adversarial input.
- `(send xa, recv)`: Alice sends `xa`, Bob receives `xa`.
- `(recv, send yb)`: Bob sends `yb`, Alice receives `yb`.
- `(recv, recv)`: silent round; adversary supplies independent bits `(i, j) : Bool × Bool`.
-/
def ComputesOnPair {O : Type} (ans : O) : HDTree O → HDTree O → Prop
  | .leaf a, tB => evalAgainstLeafLeft ans a tB
  | .send xa na, .leaf b => evalAgainstLeafRight ans b (.send xa na)
  | .send _ na, .send _ nb => ComputesOnPair ans na nb
  | .send xa na, .recv b0 b1 =>
    if xa then ComputesOnPair ans na b1 else ComputesOnPair ans na b0
  | .recv a0 a1, .leaf b => evalAgainstLeafRight ans b (.recv a0 a1)
  | .recv a0 a1, .send yb nb =>
    if yb then ComputesOnPair ans a1 nb else ComputesOnPair ans a0 nb
  | .recv a0 a1, .recv b0 b1 =>
    ComputesOnPair ans a0 b0 ∧ ComputesOnPair ans a0 b1 ∧
    ComputesOnPair ans a1 b0 ∧ ComputesOnPair ans a1 b1

structure HDProtocol (nx ny nz : Nat) : Type where
  alice : Fin nx → HDTree (Fin nz)
  bob : Fin ny → HDTree (Fin nz)

def ComputesHD {nx ny nz : Nat} (P : HDProtocol nx ny nz) (f : Fin nx → Fin ny → Fin nz) : Prop :=
  ∀ (x : Fin nx) (y : Fin ny), ComputesOnPair (f x y) (P.alice x) (P.bob y)

def HasHDComplexity {nx ny nz : Nat} (f : Fin nx → Fin ny → Fin nz) (d : Nat) : Prop :=
  ∃ P : HDProtocol nx ny nz,
    (∀ x : Fin nx, (P.alice x).depth ≤ d) ∧
    (∀ y : Fin ny, (P.bob y).depth ≤ d) ∧
    ComputesHD P f

/-- Standard deterministic two-party communication protocol tree (`CC(f)`). -/
inductive YaoTree (nx ny nz : Nat) : Type
  | leaf (ans : Fin nz)
  | alice (bit : Fin nx → Bool) (onFalse onTrue : YaoTree nx ny nz)
  | bob (bit : Fin ny → Bool) (onFalse onTrue : YaoTree nx ny nz)

def YaoTree.depth {nx ny nz : Nat} : YaoTree nx ny nz → Nat
  | .leaf _ => 0
  | .alice _ f0 f1 => 1 + max f0.depth f1.depth
  | .bob _ f0 f1 => 1 + max f0.depth f1.depth

def evalYao {nx ny nz : Nat} (t : YaoTree nx ny nz) (x : Fin nx) (y : Fin ny) : Fin nz :=
  match t with
  | .leaf ans => ans
  | .alice bit f0 f1 => if bit x then evalYao f1 x y else evalYao f0 x y
  | .bob bit f0 f1 => if bit y then evalYao f1 x y else evalYao f0 x y

def HasDetComplexity {nx ny nz : Nat} (f : Fin nx → Fin ny → Fin nz) (d : Nat) : Prop :=
  ∃ t : YaoTree nx ny nz, t.depth ≤ d ∧ ∀ x y, evalYao t x y = f x y

/--
Open Problem TC1270:
Does `CC(f) = C_a(f)` hold for all total finite functions `f : Fin nx → Fin ny → Fin nz`
with adversarial half-duplex complexity `C_a(f) ≤ 3`?
-/
def Depth3AdversarialHalfDuplexThreshold : Prop :=
  ∀ (nx ny nz : Nat) (f : Fin nx → Fin ny → Fin nz) (d : Nat),
    d ≤ 3 → HasHDComplexity f d → HasDetComplexity f d

-- Non-vacuity sanity checks on 1-bit equality `EQ_1` (depth 2)

def eq1 (x y : Fin 2) : Fin 2 :=
  if x.val = y.val then ⟨1, by omega⟩ else ⟨0, by omega⟩

def eq1HD : HDProtocol 2 2 2 :=
  { alice := fun x =>
      .send (decide (x.val = 1))
        (.recv
          (if x.val = 0 then .leaf ⟨1, by omega⟩ else .leaf ⟨0, by omega⟩)
          (if x.val = 1 then .leaf ⟨1, by omega⟩ else .leaf ⟨0, by omega⟩))
  , bob := fun y =>
      .recv
        (.send (decide (y.val = 1)) (if y.val = 0 then .leaf ⟨1, by omega⟩ else .leaf ⟨0, by omega⟩))
        (.send (decide (y.val = 1)) (if y.val = 1 then .leaf ⟨1, by omega⟩ else .leaf ⟨0, by omega⟩)) }

def eq1Yao : YaoTree 2 2 2 :=
  .alice (fun x => decide (x.val = 1))
    (.bob (fun y => decide (y.val = 1)) (.leaf ⟨1, by omega⟩) (.leaf ⟨0, by omega⟩))
    (.bob (fun y => decide (y.val = 1)) (.leaf ⟨0, by omega⟩) (.leaf ⟨1, by omega⟩))

theorem sanity_eq1_HD_and_Yao_depth2 :
    HasHDComplexity eq1 2 ∧ HasDetComplexity eq1 2 := by
  constructor
  · refine ⟨eq1HD, ?_, ?_, ?_⟩
    · intro x
      rcases x with ⟨xv, hxv⟩
      cases xv with
      | zero => simp [eq1HD, HDTree.depth]
      | succ xv1 =>
        cases xv1 with
        | zero => simp [eq1HD, HDTree.depth]
        | succ _ => omega
    · intro y
      rcases y with ⟨yv, hyv⟩
      cases yv with
      | zero => simp [eq1HD, HDTree.depth]
      | succ yv1 =>
        cases yv1 with
        | zero => simp [eq1HD, HDTree.depth]
        | succ _ => omega
    · intro x y
      rcases x with ⟨xv, hxv⟩
      rcases y with ⟨yv, hyv⟩
      cases xv with
      | zero =>
        cases yv with
        | zero => simp [eq1, eq1HD, ComputesOnPair, evalAgainstLeafLeft]
        | succ yv1 =>
          cases yv1 with
          | zero => simp [eq1, eq1HD, ComputesOnPair, evalAgainstLeafLeft]
          | succ _ => omega
      | succ xv1 =>
        cases xv1 with
        | zero =>
          cases yv with
          | zero => simp [eq1, eq1HD, ComputesOnPair, evalAgainstLeafLeft]
          | succ yv1 =>
            cases yv1 with
            | zero => simp [eq1, eq1HD, ComputesOnPair, evalAgainstLeafLeft]
            | succ _ => omega
        | succ _ => omega
  · refine ⟨eq1Yao, ?_, ?_⟩
    · simp [eq1Yao, YaoTree.depth]
    · intro x y
      rcases x with ⟨xv, hxv⟩
      rcases y with ⟨yv, hyv⟩
      cases xv with
      | zero =>
        cases yv with
        | zero => simp [eq1, eq1Yao, evalYao]
        | succ yv1 =>
          cases yv1 with
          | zero => simp [eq1, eq1Yao, evalYao]
          | succ _ => omega
      | succ xv1 =>
        cases xv1 with
        | zero =>
          cases yv with
          | zero => simp [eq1, eq1Yao, evalYao]
          | succ yv1 =>
            cases yv1 with
            | zero => simp [eq1, eq1Yao, evalYao]
            | succ _ => omega
        | succ _ => omega

end DriveCurated.Batch253.TC1270
