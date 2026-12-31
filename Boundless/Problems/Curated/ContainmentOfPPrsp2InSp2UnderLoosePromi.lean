/-!
Open Problem TC1303 (`LIPIcs.STACS.2026.52`, Section 1, p. 5 & Section 2.1, pp. 9-10):
Does `P^{prSP_2} subseteq SP_2` hold—that is, is every language decidable in deterministic
polynomial time with loose adaptive access to a promise-`SP_2` oracle contained in `SP_2`?

Primary Source:
- Edward A. Hirsch and Ilya Volkovich,
  "Upper and Lower Bounds for the Linear Ordering Principle",
  STACS 2026 (LIPIcs 364:52), arXiv:2503.19188, Section 1 (p. 5) and Section 2,
  citing Chakaravarthy and Roy (CCC 2008 / ICALP 2011).
-/

namespace DriveCurated.Batch261.TC1303

-- =========================================================================
-- Prefix-Free Binary Encoding & Deterministic Halting Turing Machines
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

structure DetOutTM : Type where
  numStates : Nat
  start : Fin numStates
  step : Fin numStates → Option Bool → Option (Fin numStates × Option Bool × Move × Option Bool)

def runDetOutLoop (tm : DetOutTM) (q : Fin tm.numStates) (tape : List (Option Bool))
    (head : Nat) (out : List Bool) : Nat → Option (List Bool)
  | 0 => none
  | fuel + 1 =>
    match tm.step q (readTape tape head) with
    | none => some out
    | some (q', w, m, ob) =>
      let out' := match ob with | none => out | some b => out ++ [b]
      runDetOutLoop tm q' (writeTape tape head w) (moveHead head m) out' fuel

def runDetOut (tm : DetOutTM) (inp : List Bool) (fuel : Nat) : Option (List Bool) :=
  runDetOutLoop tm tm.start (inp.map some) 0 [] fuel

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
-- Promise Problems, `prSP_2` / `SP_2`, and Loose Oracle Access `P^{prSP_2}`
-- =========================================================================

abbrev BinLang := List Bool → Prop

/-- Promise problem `(YES, NO)` with disjoint YES and NO instance sets. -/
structure PromiseProb : Type where
  yes : BinLang
  no : BinLang
  hDisj : ∀ x : List Bool, ¬ (yes x ∧ no x)

/-- Symmetric alternation `prSP_2`: total polynomial-time deterministic verifier `V(x, y, z)`
    where `x in YES` yields an irrefutable `y` (`forall z, V(x,y,z) = true`) and
    `x in NO` yields an irrefutable `z` (`forall y, V(x,y,z) = false`). -/
def InPromiseSP2 (Pi : PromiseProb) : Prop :=
  ∃ (tm : DetTM) (c d mC mD : Nat),
    ∀ x : List Bool,
      let m := polyBound mC mD x.length
      (∀ y z : List Bool, y.length = m → z.length = m →
        let inp := encodePairPF x (encodePairPF y z)
        ∃ b : Bool, runDet tm inp (polyBound c d inp.length) = some b) ∧
      (Pi.yes x → ∃ y : List Bool, y.length = m ∧
        ∀ z : List Bool, z.length = m →
          let inp := encodePairPF x (encodePairPF y z)
          runDet tm inp (polyBound c d inp.length) = some true) ∧
      (Pi.no x → ∃ z : List Bool, z.length = m ∧
        ∀ y : List Bool, y.length = m →
          let inp := encodePairPF x (encodePairPF y z)
          runDet tm inp (polyBound c d inp.length) = some false)

/-- Total language class `SP_2`: `(L, not L) in prSP_2`. -/
def InSP2 (L : BinLang) : Prop :=
  InPromiseSP2 { yes := L, no := fun x => ¬ L x, hDisj := fun _ h => h.2 h.1 }

def encodeHistEntryPF (p : List Bool × Bool) : List Bool :=
  encodePairPF p.1 [p.2]

def encodeHistPF (hist : List (List Bool × Bool)) : List Bool :=
  encodeListPF encodeHistEntryPF hist

/-- Step-wise adaptive execution of query-generating `DetOutTM` `qTm`: at round `round`,
    `qTm` receives `(x, history)` and deterministically outputs the actual query string `q`,
    appending `(q, ans round q)` to the history. -/
def runOracleLoop (qTm : DetOutTM) (stepFuel : Nat) (x : List Bool)
    (ans : Nat → List Bool → Bool) :
    Nat → Nat → List (List Bool × Bool) → Option (List (List Bool × Bool))
  | 0, _, hist => some hist
  | rem + 1, round, hist =>
    let inp := encodePairPF x (encodeHistPF hist)
    match runDetOut qTm inp stepFuel with
    | none => none
    | some q =>
      runOracleLoop qTm stepFuel x ans rem (round + 1) (hist ++ [(q, ans round q)])

/-- `L in P^{prPi}` with loose adaptive oracle access (`LIPIcs.STACS.2026.52`, Section 2.1):
    at most `qBound = poly(|x|)` adaptive rounds, queries outside `Pi.yes union Pi.no`
    are permitted and may be answered arbitrarily (even inconsistently across rounds),
    yet the outer deterministic machine must decide `L x` correctly under every valid `ans`. -/
def InPWithLoosePromiseOracle (L : BinLang) (Pi : PromiseProb) : Prop :=
  ∃ (qTm : DetOutTM) (dTm : DetTM) (c d qC qD : Nat),
    ∀ (x : List Bool) (ans : Nat → List Bool → Bool),
      (∀ (r : Nat) (u : List Bool), Pi.yes u → ans r u = true) →
      (∀ (r : Nat) (u : List Bool), Pi.no u → ans r u = false) →
      let qBound := polyBound qC qD x.length
      let fuel := polyBound c d x.length
      ∃ fullHist : List (List Bool × Bool),
        runOracleLoop qTm fuel x ans qBound 0 [] = some fullHist ∧
        let finalInp := encodePairPF x (encodeHistPF fullHist)
        ∃ b : Bool,
          runDet dTm finalInp fuel = some b ∧ (L x ↔ b = true)

/-- TC1303 (Open Problem, Chakaravarthy & Roy 2008 / Hirsch & Volkovich, STACS 2026):
    Does `P^{prSP_2} subseteq SP_2` hold under loose access to a `prSP_2` oracle? -/
def TC1303_PprSP2SubsetSP2 : Prop :=
  ∀ (L : BinLang) (Pi : PromiseProb),
    InPromiseSP2 Pi → InPWithLoosePromiseOracle L Pi → InSP2 L

-- =========================================================================
-- Sanity Witness: Empty Language Belongs to `SP_2`
-- =========================================================================

def tc1303RejectTM : DetTM :=
  { numStates := 2
    start := ⟨0, Nat.zero_lt_succ 1⟩
    accept := ⟨1, Nat.succ_lt_succ Nat.zero_lt_one⟩
    step := fun _ _ => none }

theorem tc1303_sanity_witness : InSP2 (fun _ => False) := by
  have h1 : ∀ k : Nat, polyBound 1 0 k = 1 := fun _ => by simp [polyBound]
  have hm : ∀ k : Nat, polyBound 0 0 k = 0 := fun _ => by simp [polyBound]
  refine ⟨tc1303RejectTM, 1, 0, 0, 0, ?_⟩
  intro x
  refine ⟨?_, fun h => False.elim h, fun _ => ?_⟩
  · intro y z _hy _hz
    refine ⟨false, ?_⟩
    rw [h1]
    rfl
  · refine ⟨[], by simp [hm], fun y _hy => ?_⟩
    rfl

end DriveCurated.Batch261.TC1303
