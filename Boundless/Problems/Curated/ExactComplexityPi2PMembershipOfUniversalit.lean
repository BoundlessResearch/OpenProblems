/-!
Open Problem SE1072 (`arXiv:2401.14737v1`, Section 1 & Section 5 Conjecture 1):
Are universality, universal safety model checking, and inclusion (universal PA model checking)
for deterministic limit Parikh automata over infinite words in `Pi_2^P` (matching their `Pi_2^P`
lower bound and thus establishing `Pi_2^P`-completeness under binary counter/set encodings)?

Primary Source:
- Mario Grobler and Sebastian Siebertz,
  "Deterministic Parikh Automata on Infinite Words",
  arXiv:2401.14737v1 [cs.FL], Jan 26, 2024, Sections 2, 3, and 5.
-/

namespace DriveCurated.Batch260.SE1072

-- =========================================================================
-- Prefix-Free Binary Encoding & Deterministic Halting Turing Machine
-- =========================================================================

def natToBitsAux : Nat → Nat → List Bool
  | 0, _ => []
  | _ + 1, 0 => []
  | fuel + 1, n => (if n % 2 = 1 then true else false) :: natToBitsAux fuel (n / 2)

def natToBits (n : Nat) : List Bool :=
  natToBitsAux (n + 1) n

def tagBits : List Bool → List Bool
  | [] => [false]
  | b :: bs => true :: b :: tagBits bs

def encodeBoolPF (b : Bool) : List Bool := [b]

def encodeNatPF (n : Nat) : List Bool :=
  tagBits (natToBits n)

def encodeListPF {α : Type} (ea : α → List Bool) : List α → List Bool
  | [] => [false]
  | x :: xs => true :: (ea x ++ encodeListPF ea xs)

def encodePairPF (x y : List Bool) : List Bool :=
  tagBits x ++ y

inductive Move : Type
  | left | stay | right
  deriving DecidableEq

def moveHead (h : Nat) : Move → Nat
  | .left => h - 1
  | .stay => h
  | .right => h + 1

def readTape : List (Option Bool) → Nat → Option Bool
  | [], _ => none
  | x :: _, 0 => x
  | _ :: xs, k + 1 => readTape xs k

def writeTape : List (Option Bool) → Nat → Option Bool → List (Option Bool)
  | [], 0, v => [v]
  | [], k + 1, v => none :: writeTape [] k v
  | _ :: xs, 0, v => v :: xs
  | x :: xs, k + 1, v => x :: writeTape xs k v

structure DetTM : Type where
  numStates : Nat
  start : Fin numStates
  accept : Fin numStates
  step : Fin numStates → Option Bool → Option (Fin numStates × Option Bool × Move)

def runDetLoop (tm : DetTM) (q : Fin tm.numStates) (tape : List (Option Bool))
    (head : Nat) : Nat → Option Bool
  | 0 => none
  | fuel + 1 =>
    match tm.step q (readTape tape head) with
    | none => some (decide (q = tm.accept))
    | some (q', w, m) =>
      runDetLoop tm q' (writeTape tape head w) (moveHead head m) fuel

def runDet (tm : DetTM) (inp : List Bool) (fuel : Nat) : Option Bool :=
  runDetLoop tm tm.start (inp.map some) 0 fuel

def polyBound (c d n : Nat) : Nat := c * (n + 1) ^ d

-- =========================================================================
-- Extended Naturals `N_infty`, Semilinear Sets, and Deterministic Limit PA
-- =========================================================================

/-- `N_infty = N union {infty}` (`arXiv:2401.14737v1`, Section 2.1). -/
inductive NatInf : Type where
  | fin (n : Nat)
  | inf
  deriving DecidableEq

def NatInf.add : NatInf → NatInf → NatInf
  | .fin a, .fin b => .fin (a + b)
  | .inf, _ => .inf
  | _, .inf => .inf

/-- Component-wise scalar product where `0 * infty = 0` and `z * infty = infty` for `z >= 1`. -/
def NatInf.scale : Nat → NatInf → NatInf
  | 0, _ => .fin 0
  | k + 1, .fin b => .fin ((k + 1) * b)
  | _ + 1, .inf => .inf

def encodeNatInfPF : NatInf → List Bool
  | .inf => [false]
  | .fin n => true :: encodeNatPF n

def addVecInf {d : Nat} (u v : Fin d → NatInf) : Fin d → NatInf :=
  fun j => NatInf.add (u j) (v j)

def scaleVecInf {d : Nat} (k : Nat) (v : Fin d → NatInf) : Fin d → NatInf :=
  fun j => NatInf.scale k (v j)

structure LinearSetInf (d : Nat) : Type where
  base : Fin d → NatInf
  periods : List (Fin d → NatInf)

def evalLinCombInf {d : Nat} : List Nat → List (Fin d → NatInf) → (Fin d → NatInf)
  | [], _ => fun _ => .fin 0
  | _ :: _, [] => fun _ => .fin 0
  | c :: cs, p :: ps => addVecInf (scaleVecInf c p) (evalLinCombInf cs ps)

def InLinearSetInf {d : Nat} (L : LinearSetInf d) (v : Fin d → NatInf) : Prop :=
  ∃ coeffs : List Nat,
    coeffs.length = L.periods.length ∧
    ∀ j : Fin d, v j = NatInf.add (L.base j) (evalLinCombInf coeffs L.periods j)

def InSemilinearInf {d : Nat} (S : List (LinearSetInf d)) (v : Fin d → NatInf) : Prop :=
  ∃ L ∈ S, InLinearSetInf L v

/-- Deterministic Limit Parikh Automaton `(Q, Sigma, q_0, delta, F, C)` over infinite words
    (`arXiv:2401.14737v1`, Sections 2.4 & 3, Definition 6). -/
structure DetLimitPA : Type where
  numStates : Nat
  hStates : 0 < numStates
  alphSize : Nat
  hAlph : 0 < alphSize
  dim : Nat
  hDim : 0 < dim
  initState : Fin numStates
  isAccepting : Fin numStates → Bool
  nextState : Fin numStates → Fin alphSize → Fin numStates
  transVec : Fin numStates → Fin alphSize → (Fin dim → Nat)
  acceptSet : List (LinearSetInf dim)

def runState (A : DetLimitPA) (w : Nat → Fin A.alphSize) : Nat → Fin A.numStates
  | 0 => A.initState
  | t + 1 => A.nextState (runState A w t) (w t)

def runStepVec (A : DetLimitPA) (w : Nat → Fin A.alphSize) (t : Nat) : Fin A.dim → Nat :=
  A.transVec (runState A w t) (w t)

def prefixSum (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => prefixSum f n + f n

/-- Limit value in `N_infty` of an infinite sequence of non-negative increments:
    `.inf` if nonzero infinitely often, else `.fin` of the finite total sum. -/
def HasLimitValue (f : Nat → Nat) : NatInf → Prop
  | .inf => ∀ N : Nat, ∃ t : Nat, N ≤ t ∧ 0 < f t
  | .fin s => ∃ N : Nat, (∀ t : Nat, N ≤ t → f t = 0) ∧ prefixSum f N = s

/-- Acceptance under the limit condition (`arXiv:2401.14737v1`, Section 3 item 6):
    infinitely many `i >= 1` enter an accepting state `p_i in F`, and the limit Parikh vector
    in `N_infty^d` belongs to `A.acceptSet`. -/
def DLPAAccepts (A : DetLimitPA) (w : Nat → Fin A.alphSize) : Prop :=
  (∀ N : Nat, ∃ t : Nat, N ≤ t ∧ 1 ≤ t ∧ A.isAccepting (runState A w t) = true) ∧
  ∃ lvec : Fin A.dim → NatInf,
    (∀ j : Fin A.dim, HasLimitValue (fun t => (runStepVec A w t) j) (lvec j)) ∧
    InSemilinearInf A.acceptSet lvec

def DLPAUniversal (A : DetLimitPA) : Prop :=
  ∀ w : Nat → Fin A.alphSize, DLPAAccepts A w

def DLPAIncluded (A1 A2 : DetLimitPA) : Prop :=
  A1.alphSize = A2.alphSize ∧
  ∀ w1 : Nat → Fin A1.alphSize,
    DLPAAccepts A1 w1 →
    ∀ w2 : Nat → Fin A2.alphSize,
      (∀ t : Nat, (w2 t).val = (w1 t).val) →
      DLPAAccepts A2 w2

-- =========================================================================
-- Binary Prefix-Free Encoding of `DetLimitPA` & `Pi_2^P` Membership
-- =========================================================================

def mapFinRangeAux {n : Nat} {α : Type} (f : Fin n → α) : (k : Nat) → k ≤ n → List α
  | 0, _ => []
  | k + 1, hk =>
      mapFinRangeAux f k (Nat.le_of_lt hk) ++ [f ⟨k, hk⟩]

def listOfFin {n : Nat} {α : Type} (f : Fin n → α) : List α :=
  mapFinRangeAux f n (Nat.le_refl n)

def encodeVecNatPF {d : Nat} (v : Fin d → Nat) : List Bool :=
  encodeListPF encodeNatPF (listOfFin v)

def encodeVecInfPF {d : Nat} (v : Fin d → NatInf) : List Bool :=
  encodeListPF encodeNatInfPF (listOfFin v)

def encodeLinearSetInfPF {d : Nat} (L : LinearSetInf d) : List Bool :=
  encodeVecInfPF L.base ++ encodeListPF encodeVecInfPF L.periods

def encodeDLPAPF (A : DetLimitPA) : List Bool :=
  let statesBits := encodeListPF (fun q : Fin A.numStates =>
    encodeBoolPF (A.isAccepting q) ++
    encodeListPF (fun a : Fin A.alphSize =>
      encodeNatPF (A.nextState q a).val ++ encodeVecNatPF (A.transVec q a))
      (listOfFin (fun a : Fin A.alphSize => a)))
    (listOfFin (fun q : Fin A.numStates => q))
  encodeNatPF A.numStates ++
  encodeNatPF A.alphSize ++
  encodeNatPF A.dim ++
  encodeNatPF A.initState.val ++
  statesBits ++
  encodeListPF encodeLinearSetInfPF A.acceptSet

/-- Polynomial hierarchy class `Pi_2^P` over binary strings. -/
def InPi2P (L : List Bool → Prop) : Prop :=
  ∃ (tm : DetTM) (c d : Nat),
    ∀ x : List Bool,
      L x ↔
        ∀ y : List Bool, y.length ≤ polyBound c d x.length →
          ∃ z : List Bool, z.length ≤ polyBound c d x.length ∧
            let inp := encodePairPF x (encodePairPF y z)
            runDet tm inp (polyBound c d inp.length) = some true

/-- Open Problem SE1072 (`arXiv:2401.14737v1`, Section 1 & Section 5 Conjecture 1):
    Are both universality and language inclusion for deterministic limit Parikh automata
    in `Pi_2^P` (matching their `Pi_2^P` lower bounds)? -/
def SE1072_DetLimitPAUnivInclInPi2P : Prop :=
  InPi2P (fun x => ∃ A : DetLimitPA, x = encodeDLPAPF A ∧ DLPAUniversal A) ∧
  InPi2P (fun x => ∃ A1 A2 : DetLimitPA,
    x = encodePairPF (encodeDLPAPF A1) (encodeDLPAPF A2) ∧ DLPAIncluded A1 A2)

-- =========================================================================
-- Sanity Witness: Universal 1-State Deterministic Limit PA Accepting `infty`
-- =========================================================================

def se1072WitnessPA : DetLimitPA :=
  { numStates := 1
    hStates := Nat.zero_lt_one
    alphSize := 2
    hAlph := Nat.zero_lt_succ 1
    dim := 1
    hDim := Nat.zero_lt_one
    initState := ⟨0, Nat.zero_lt_one⟩
    isAccepting := fun _ => true
    nextState := fun q _ => q
    transVec := fun _ _ _ => 1
    acceptSet := [{ base := fun _ => .inf, periods := [] }] }

theorem se1072_sanity_witness : DLPAUniversal se1072WitnessPA := by
  intro _w
  constructor
  · intro N
    exact ⟨N + 1, Nat.le_succ N, Nat.succ_le_succ (Nat.zero_le N), rfl⟩
  · refine ⟨fun _ => .inf, ?_, ?_⟩
    · intro _i N
      exact ⟨N, Nat.le_refl N, Nat.zero_lt_one⟩
    · refine ⟨{ base := fun _ => .inf, periods := [] }, List.Mem.head _, ?_⟩
      refine ⟨[], rfl, ?_⟩
      intro _j
      rfl

end DriveCurated.Batch260.SE1072
