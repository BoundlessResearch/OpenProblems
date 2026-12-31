/-!
Open Problem TC1279 (`arXiv:2112.03983v3`, Section 7):
Assuming the Exponential Time Hypothesis (ETH), can we rule out constant-factor
approximation algorithms for the parameterized `k`-Clique problem running in
`f(k) · n^{o(k)}` time?

Primary Source:
- Karthik C. S. and Subhash Khot,
  "Almost Polynomial Factor Inapproximability for Parameterized k-Clique",
  arXiv:2112.03983v3 [cs.CC], Jan 2025, Section 7.
-/

namespace DriveCurated.Batch255.TC1279

def PrefixInj {α : Type} (enc : α → List Bool) : Prop :=
  ∀ a b r1 r2 : _, enc a ++ r1 = enc b ++ r2 → a = b ∧ r1 = r2

private theorem append_assoc_local {α : Type} :
    ∀ (xs ys zs : List α), (xs ++ ys) ++ zs = xs ++ (ys ++ zs)
  | [], _, _ => rfl
  | x :: xs, ys, zs => congrArg (x :: ·) (append_assoc_local xs ys zs)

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

def encodePairPF {α β : Type} (ea : α → List Bool) (eb : β → List Bool) : α × β → List Bool
  | (a, b) => ea a ++ eb b

def encodeListPF {α : Type} (ea : α → List Bool) : List α → List Bool
  | [] => [false]
  | x :: xs => true :: (ea x ++ encodeListPF ea xs)

/-- Deterministic single-tape Turing transducer (`SE1055`-style). -/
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

/-- Well-formed 3-SAT instances and Exponential Time Hypothesis (`ETH`). -/
structure ThreeClause : Type where
  v1 : Nat
  v2 : Nat
  v3 : Nat
  b1 : Bool
  b2 : Bool
  b3 : Bool
  deriving DecidableEq

structure ThreeSATInst : Type where
  numVars : Nat
  clauses : List ThreeClause
  deriving DecidableEq

def ValidThreeSAT (inst : ThreeSATInst) : Bool :=
  inst.clauses.all (fun c =>
    decide (c.v1 < inst.numVars) &&
    decide (c.v2 < inst.numVars) &&
    decide (c.v3 < inst.numVars))

def evalThreeSAT (inst : ThreeSATInst) (α : Nat → Bool) : Bool :=
  inst.clauses.all (fun c =>
    decide (α c.v1 = c.b1) || decide (α c.v2 = c.b2) || decide (α c.v3 = c.b3))

def ThreeSATSat (inst : ThreeSATInst) : Prop :=
  ∃ α : Nat → Bool, evalThreeSAT inst α = true

def encodeThreeClausePF (c : ThreeClause) : List Bool :=
  encodePairPF encodeNatPF
    (encodePairPF encodeNatPF
      (encodePairPF encodeNatPF
        (encodePairPF encodeBoolPF (encodePairPF encodeBoolPF encodeBoolPF))))
    (c.v1, (c.v2, (c.v3, (c.b1, (c.b2, c.b3)))))

def encodeThreeSATPF (inst : ThreeSATInst) : List Bool :=
  encodePairPF encodeNatPF (encodeListPF encodeThreeClausePF) (inst.numVars, inst.clauses)

/-- Exponential Time Hypothesis (`ETH`): for every `K ≥ 1`, no deterministic algorithm
    decides all well-formed `3-SAT` instances in `poly(n + m) · 2^(n / K)` time. -/
def ETH : Prop :=
  ∀ K : Nat, 1 ≤ K →
    ¬ ∃ (tm : DetOutTM) (c d : Nat), 1 ≤ c ∧
      ∀ inst : ThreeSATInst, ValidThreeSAT inst = true →
        ∃ b : Bool,
          runDetOut tm (encodeThreeSATPF inst)
            (c * (inst.numVars + inst.clauses.length + 2) ^ d * 2 ^ (inst.numVars / K)) =
            some [b] ∧
          (b = true ↔ ThreeSATSat inst)

/-- Simple undirected graphs and `k`-Clique predicate. -/
structure Graph : Type where
  numVerts : Nat
  edges : List (Nat × Nat)
  deriving DecidableEq

def ValidGraph (G : Graph) : Bool :=
  G.edges.all (fun e =>
    decide (e.1 < G.numVerts) &&
    decide (e.2 < G.numVerts) &&
    !(decide (e.1 = e.2)))

def hasEdge (G : Graph) (u v : Nat) : Bool :=
  G.edges.any (fun e =>
    (decide (e.1 = u) && decide (e.2 = v)) ||
    (decide (e.1 = v) && decide (e.2 = u)))

def memNat (x : Nat) : List Nat → Bool
  | [] => false
  | y :: ys => decide (y = x) || memNat x ys

def noDupNat : List Nat → Bool
  | [] => true
  | x :: xs => !(memNat x xs) && noDupNat xs

def pairwiseEdges (G : Graph) : List Nat → Bool
  | [] => true
  | v :: vs => vs.all (fun u => hasEdge G v u) && pairwiseEdges G vs

def HasClique (G : Graph) (k : Nat) : Prop :=
  ∃ S : List Nat,
    S.length = k ∧
    noDupNat S = true ∧
    S.all (fun v => decide (v < G.numVerts)) = true ∧
    pairwiseEdges G S = true

def encodeGraphPF (G : Graph) : List Bool :=
  encodePairPF encodeNatPF (encodeListPF (encodePairPF encodeNatPF encodeNatPF))
    (G.numVerts, G.edges)

/-- Ruling out an `α`-factor approximation algorithm for `k`-Clique in `f(k) · n^{o(k)}` time. -/
def NoSubExpGapClique (alpha : Nat) : Prop :=
  ¬ ∃ (tm : DetOutTM) (f denom : Nat → Nat),
    (∀ M : Nat, ∃ k0 : Nat, ∀ k : Nat, k0 ≤ k → M ≤ denom k) ∧
    ∀ (k : Nat) (G : Graph),
      1 ≤ k → k ≤ G.numVerts → ValidGraph G = true →
      ∃ b : Bool,
        runDetOut tm (encodePairPF encodeGraphPF encodeNatPF (G, k))
          (f k * (G.numVerts + 2) ^ (k / denom k + 2)) = some [b] ∧
        (HasClique G k → b = true) ∧
        (¬ HasClique G (k / alpha) → b = false)

/--
Open Problem TC1279 (`arXiv:2112.03983v3`, Section 7):
Assuming `ETH`, is every constant-factor (`α ≥ 2`) approximation algorithm for the
parameterized `k`-Clique problem ruled out in `f(k) · n^{o(k)}` time?
-/
def TC1279_ETHImpliesNoSubExpConstApproxClique : Prop :=
  ETH → ∀ alpha : Nat, 2 ≤ alpha → NoSubExpGapClique alpha

-- =========================================================================
-- Non-Vacuity & Exactness Sanity Checks
-- =========================================================================

def sampleK3 : Graph :=
  { numVerts := 3, edges := [(0, 1), (0, 2), (1, 2)] }

def emptyG3 : Graph :=
  { numVerts := 3, edges := [] }

theorem tc1279_sanity_K3_clique :
    ValidGraph sampleK3 = true ∧ HasClique sampleK3 3 := by
  exact ⟨rfl, [0, 1, 2], rfl, rfl, rfl, rfl⟩

theorem tc1279_sanity_empty_no_edge :
    ValidGraph emptyG3 = true ∧ ¬ HasClique emptyG3 2 := by
  refine ⟨rfl, ?_⟩
  intro ⟨S, hlen, _, _, hpw⟩
  cases S with
  | nil => cases hlen
  | cons a tl =>
    cases tl with
    | nil => cases hlen
    | cons b _ =>
      change false = true at hpw
      cases hpw

theorem tc1279_sanity_reject_oob_3sat :
    ValidThreeSAT { numVars := 1, clauses := [⟨0, 1, 0, true, false, true⟩] } = false := by
  rfl

end DriveCurated.Batch255.TC1279
