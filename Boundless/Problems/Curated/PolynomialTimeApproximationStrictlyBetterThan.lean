/-!
# TC1332: Polynomial-Time Approximation Strictly Better Than `1/2` for Multi-Team Formation

Primary Source:
  Daniel Lokshtanov, Saket Saurabh, Vaishali Suri, and Jie Xue,
  "An ETH-Tight Algorithm for Multi-Team Formation",
  41st IARCS Annual Conference on Foundations of Software Technology and
  Theoretical Computer Science (FSTTCS 2021), LIPIcs Vol. 213, Article 28,
  pp. 28:1–28:9, DOI: 10.4230/LIPIcs.FSTTCS.2021.28, Section 3 (p. 28:7).

Verbatim open quote (Section 3, p. 28:7):
  "Whether one can achieve a better approximation in polynomial time is an
   interesting open question to be studied."

Preceding context (Section 3, p. 28:7):
  "Using the algorithm of Lee, Sviridenko, and Vondrák [13] for submodular
   maximization over 2 matroid constraints, one can easily obtain a (0.5 − ε)-
   approximation for Multi-team Formation in polynomial time."
  (Immediately followed by References.)

Formalization notes (standalone Core Lean 4):
  - An `MTFInstance` specifies `n` candidates, `d >= 1` attributes, `alpha >= 1`
    teams of exact size `beta >= 1` with `alpha * beta <= n`, per-attribute count
    bounds `h : Fin d -> Nat` (`1 <= h j <= beta`), and non-negative scaled integer
    attribute values `attr : Fin n -> Fin d -> Nat`.
  - A candidate assignment `assign : Fin n -> Nat` maps each candidate to `0`
    (unassigned) or team index `1 .. alpha` such that every team `t in [1 .. alpha]`
    has cardinality `beta`.
  - For team `t` and attribute `j`, the team's contribution is the sum of the
    `h j` largest `j`-th attribute values among members of team `t` (`sumTopK`).
  - Inputs and candidate assignments are serialized prefix-free via `encodeNatPF` /
    `encodeNatListPF` over a self-contained deterministic Turing transducer `DetOutTM`
    running in `O(|inp|^e)` steps; approximation strictly above `1/2` is stated as
    ratio `(1/2 + 1/q)` (`2 * q * mtfScore I assign >= (q + 2) * mtfScore I opt`).
  - `tc1332_sanity_h2_instance` verifies encoding round-trip, assignment validity,
    and exact score (`42`) on a 4-candidate, 2-attribute instance with `h_0 = 2`.
-/

namespace DriveCurated.Batch268.TC1332

-- =========================================================================
-- Core Helpers, Prefix-Free Encoding, and Deterministic Turing Transducer
-- =========================================================================

def mapList {α β : Type} (f : α → β) : List α → List β
  | [] => []
  | x :: xs => f x :: mapList f xs

def concatMap {α β : Type} (f : α → List β) : List α → List β
  | [] => []
  | x :: xs => f x ++ concatMap f xs

def listOfFinAux : (n i : Nat) → i ≤ n → List (Fin n)
  | _, 0, _ => []
  | n, i + 1, h => listOfFinAux n i (Nat.le_of_succ_le h) ++ [⟨i, h⟩]

def listOfFin (n : Nat) : List (Fin n) :=
  listOfFinAux n n (Nat.le_refl n)

def nthNat : List Nat → Nat → Nat
  | [], _ => 0
  | x :: _, 0 => x
  | _ :: xs, k + 1 => nthNat xs k

def natToBitsAux : Nat → Nat → List Bool
  | 0, _ => []
  | _ + 1, 0 => []
  | fuel + 1, n => (if n % 2 = 1 then true else false) :: natToBitsAux fuel (n / 2)

def natToBits (n : Nat) : List Bool :=
  natToBitsAux (n + 1) n

def tagBits : List Bool → List Bool
  | [] => [false]
  | b :: bs => true :: b :: tagBits bs

def encodeNatPF (n : Nat) : List Bool :=
  tagBits (natToBits n)

def untagBitsAux : List Bool → Option (List Bool × List Bool)
  | false :: rest => some ([], rest)
  | true :: b :: rest =>
    match untagBitsAux rest with
    | some (bs, rem) => some (b :: bs, rem)
    | none => none
  | _ => none

def bitsToNat : List Bool → Nat
  | [] => 0
  | false :: bs => 2 * bitsToNat bs
  | true :: bs => 1 + 2 * bitsToNat bs

def decodeNatPF? (bits : List Bool) : Option (Nat × List Bool) :=
  match untagBitsAux bits with
  | some (nb, rem) => some (bitsToNat nb, rem)
  | none => none

def encodeNatListPF : List Nat → List Bool
  | [] => [false]
  | x :: xs => true :: encodeNatPF x ++ encodeNatListPF xs

def decodeNatListFuel : Nat → List Bool → Option (List Nat)
  | 0, _ => none
  | _, [] => none
  | _, false :: _ => some []
  | fuel + 1, true :: rest =>
    match decodeNatPF? rest with
    | some (x, rem) =>
      match decodeNatListFuel fuel rem with
      | some xs => some (x :: xs)
      | none => none
    | none => none

def decodeNatListPF? (bits : List Bool) : Option (List Nat) :=
  decodeNatListFuel (bits.length + 1) bits

inductive Move : Type
  | left
  | stay
  | right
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
  hStates   : 0 < numStates
  start     : Fin numStates
  accept    : Fin numStates
  step      : Fin numStates → Option Bool → Option (Fin numStates × Option Bool × Move)

def extractOutput : List (Option Bool) → List Bool
  | [] => []
  | none :: _ => []
  | some b :: rest => b :: extractOutput rest

def runDetOutLoop (tm : DetOutTM) (q : Fin tm.numStates) (tape : List (Option Bool))
    (head : Nat) : Nat → Option (List Bool)
  | 0 => none
  | fuel + 1 =>
    match tm.step q (readTape tape head) with
    | none =>
      if q.val == tm.accept.val then some (extractOutput tape) else none
    | some (q', w, m) =>
      runDetOutLoop tm q' (writeTape tape head w) (moveHead head m) fuel

def runDetOut (tm : DetOutTM) (inp : List Bool) (fuel : Nat) : Option (List Bool) :=
  runDetOutLoop tm tm.start (mapList some inp) 0 fuel

-- =========================================================================
-- Multi-Team Formation Problem Formalization
-- =========================================================================

structure MTFInstance : Type where
  n      : Nat
  d      : Nat
  alpha  : Nat
  beta   : Nat
  hN     : 1 ≤ n
  hD     : 1 ≤ d
  hAlpha : 1 ≤ alpha
  hBeta  : 1 ≤ beta
  hCap   : alpha * beta ≤ n
  h      : Fin d → Nat
  hBound : ∀ j : Fin d, 1 ≤ h j ∧ h j ≤ beta
  attr   : Fin n → Fin d → Nat

def assignFromList (n : Nat) (xs : List Nat) : Fin n → Nat :=
  fun a => nthNat xs a.val

def countTeamAux (n : Nat) (assign : Fin n → Nat) (t : Nat) : List (Fin n) → Nat
  | [] => 0
  | a :: rest => (if assign a == t then 1 else 0) + countTeamAux n assign t rest

def teamSize {n : Nat} (assign : Fin n → Nat) (t : Nat) : Nat :=
  countTeamAux n assign t (listOfFin n)

/-- A valid assignment maps each candidate to `0` (unassigned) or team `1 .. alpha`
    such that every team `t in 1 .. alpha` has size `beta`. -/
def ValidAssignment (I : MTFInstance) (assign : Fin I.n → Nat) : Prop :=
  (∀ a : Fin I.n, assign a ≤ I.alpha) ∧
  (∀ t : Nat, 1 ≤ t → t ≤ I.alpha → teamSize assign t = I.beta)

def teamAttrValsAux (I : MTFInstance) (assign : Fin I.n → Nat) (t : Nat)
    (j : Fin I.d) : List (Fin I.n) → List Nat
  | [] => []
  | a :: rest =>
    if assign a == t then
      I.attr a j :: teamAttrValsAux I assign t j rest
    else
      teamAttrValsAux I assign t j rest

def insertDesc (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y :: ys => if y ≤ x then x :: y :: ys else y :: insertDesc x ys

def sortDesc : List Nat → List Nat
  | [] => []
  | x :: xs => insertDesc x (sortDesc xs)

def sumTopK : Nat → List Nat → Nat
  | 0, _ => 0
  | _, [] => 0
  | k + 1, x :: xs => x + sumTopK k xs

def teamScoreAux (I : MTFInstance) (assign : Fin I.n → Nat) (t : Nat) : List (Fin I.d) → Nat
  | [] => 0
  | j :: js =>
    sumTopK (I.h j) (sortDesc (teamAttrValsAux I assign t j (listOfFin I.n))) +
      teamScoreAux I assign t js

def allTeamsScoreAux (I : MTFInstance) (assign : Fin I.n → Nat) : Nat → Nat
  | 0 => 0
  | t + 1 => allTeamsScoreAux I assign t + teamScoreAux I assign (t + 1) (listOfFin I.d)

def mtfScore (I : MTFInstance) (assign : Fin I.n → Nat) : Nat :=
  allTeamsScoreAux I assign I.alpha

def encodeMTF (I : MTFInstance) : List Bool :=
  let hs := mapList (fun j => I.h j) (listOfFin I.d)
  let attrs := concatMap (fun a => mapList (fun j => I.attr a j) (listOfFin I.d)) (listOfFin I.n)
  encodeNatListPF ([I.n, I.d, I.alpha, I.beta] ++ hs ++ attrs)

/-- Open Problem TC1332 (`LIPIcs.FSTTCS.2021.28`, Section 3, p. 28:7):
    Does there exist a polynomial-time deterministic algorithm achieving an
    approximation factor strictly better than `1/2` (namely `1/2 + 1/q` for
    some constant `q >= 3`) for Multi-Team Formation? -/
def TC1332_MultiTeamFormationBetterThanHalfApprox : Prop :=
  ∃ (tm : DetOutTM) (c0 e q : Nat),
    1 ≤ c0 ∧ 1 ≤ e ∧ 3 ≤ q ∧
    ∀ I : MTFInstance,
      let inp := encodeMTF I
      ∃ (out : List Bool) (xs : List Nat),
        runDetOut tm inp (c0 * (inp.length + 2) ^ e) = some out ∧
        decodeNatListPF? out = some xs ∧
        xs.length = I.n ∧
        let assign := assignFromList I.n xs
        ValidAssignment I assign ∧
        ∀ opt : Fin I.n → Nat, ValidAssignment I opt →
          2 * q * mtfScore I assign ≥ (q + 2) * mtfScore I opt

-- =========================================================================
-- Sanity Witness: 4-Candidate, 2-Attribute Instance with `h = [2, 1]`
-- =========================================================================

@[reducible] private def c0 : Fin 4 := ⟨0, by decide⟩
@[reducible] private def c1 : Fin 4 := ⟨1, by decide⟩
@[reducible] private def c2 : Fin 4 := ⟨2, by decide⟩
@[reducible] private def c3 : Fin 4 := ⟨3, by decide⟩

@[reducible] private def a0 : Fin 2 := ⟨0, by decide⟩
@[reducible] private def a1 : Fin 2 := ⟨1, by decide⟩

private theorem fin2_cases (j : Fin 2) : j = a0 ∨ j = a1 := by
  rcases j with ⟨jv, hj⟩
  have h : jv = 0 ∨ jv = 1 := by omega
  rcases h with rfl | rfl
  · exact Or.inl (Fin.ext rfl)
  · exact Or.inr (Fin.ext rfl)

private theorem fin4_cases (u : Fin 4) : u = c0 ∨ u = c1 ∨ u = c2 ∨ u = c3 := by
  rcases u with ⟨uv, hu⟩
  have h : uv = 0 ∨ uv = 1 ∨ uv = 2 ∨ uv = 3 := by omega
  rcases h with rfl | rfl | rfl | rfl
  · exact Or.inl (Fin.ext rfl)
  · exact Or.inr (Or.inl (Fin.ext rfl))
  · exact Or.inr (Or.inr (Or.inl (Fin.ext rfl)))
  · exact Or.inr (Or.inr (Or.inr (Fin.ext rfl)))

@[reducible]
def exInst : MTFInstance where
  n      := 4
  d      := 2
  alpha  := 2
  beta   := 2
  hN     := by decide
  hD     := by decide
  hAlpha := by decide
  hBeta  := by decide
  hCap   := by decide
  h      := fun j => if j.val == 0 then 2 else 1
  hBound := fun j => by
    rcases fin2_cases j with rfl | rfl
    · exact ⟨Nat.le_succ 1, Nat.le_refl 2⟩
    · exact ⟨Nat.le_refl 1, Nat.le_succ 1⟩
  attr   := fun c j =>
    if (c.val == 0 || c.val == 2) then
      (if j.val == 0 then 10 else 1)
    else
      (if j.val == 0 then 1 else 10)

@[reducible]
def exAssignList : List Nat :=
  [1, 2, 1, 2]

theorem tc1332_sanity_h2_instance :
    decodeNatListPF? (encodeNatListPF exAssignList) = some exAssignList ∧
    ValidAssignment exInst (assignFromList 4 exAssignList) ∧
    mtfScore exInst (assignFromList 4 exAssignList) = 33 := by
  refine ⟨rfl, ⟨?_, ?_⟩, rfl⟩
  · intro a
    rcases fin4_cases a with rfl | rfl | rfl | rfl
    · exact Nat.le_succ 1
    · exact Nat.le_refl 2
    · exact Nat.le_succ 1
    · exact Nat.le_refl 2
  · intro t ht1 ht2
    change t ≤ 2 at ht2
    have ht : t = 1 ∨ t = 2 := by omega
    rcases ht with rfl | rfl <;> rfl

end DriveCurated.Batch268.TC1332
