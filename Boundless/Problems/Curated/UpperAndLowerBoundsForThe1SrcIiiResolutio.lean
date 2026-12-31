/-!
Open Problem SE1056 (`arXiv:2606.25895v1`, MFCS 2026 / Section 6):
Upper and lower bounds for the resolution system with 1-symmetries and justification
(`1-SRC-III`, written `SRC-III[1]` in Gaevoy 2026).

Primary Source:
- Nikita Gaevoy, "The Power of Small Symmetries",
  arXiv:2606.25895v1 [cs.CC], Jun 2026 (also LIPIcs MFCS 2026, 97),
  Section 2 (`definitions.tex`) and Section 6 (`open.tex`).
-/

namespace DriveCurated.Batch255.SE1056

/-- Propositional literal: variable index plus polarity (`true` = positive, `false` = negated). -/
structure Lit : Type where
  var : Nat
  pol : Bool
  deriving DecidableEq

def pos (v : Nat) : Lit := ⟨v, true⟩
def neg (v : Nat) : Lit := ⟨v, false⟩
def negLit (l : Lit) : Lit := ⟨l.var, !l.pol⟩

abbrev Clause := List Lit
abbrev CNF := List Clause
abbrev Assignment := Nat → Bool

def evalLit (α : Assignment) (l : Lit) : Bool :=
  decide (α l.var = l.pol)

def evalClause (α : Assignment) (c : Clause) : Bool :=
  c.any (evalLit α)

def evalCNF (α : Assignment) (F : CNF) : Bool :=
  F.all (evalClause α)

def SatCNF (F : CNF) : Prop :=
  ∃ α : Assignment, evalCNF α F = true

def UnsatCNF (F : CNF) : Prop :=
  ∀ α : Assignment, evalCNF α F = false

def memLit (l : Lit) : Clause → Bool
  | [] => false
  | x :: xs => decide (x = l) || memLit l xs

def eraseLit (l : Lit) : Clause → Clause
  | [] => []
  | x :: xs => if x = l then eraseLit l xs else x :: eraseLit l xs

def subClause (a b : Clause) : Bool :=
  a.all (fun l => memLit l b)

def sameClause (a b : Clause) : Bool :=
  subClause a b && subClause b a

/-- Exact set-based Resolution rule on pivot variable `p` (without weakening). -/
def isResolvent (c1 c2 res : Clause) (p : Nat) : Bool :=
  memLit (pos p) c1 &&
  memLit (neg p) c2 &&
  res.all (fun l => (memLit l c1 && !(decide (l = pos p))) ||
                    (memLit l c2 && !(decide (l = neg p)))) &&
  (eraseLit (pos p) c1).all (fun l => memLit l res) &&
  (eraseLit (neg p) c2).all (fun l => memLit l res)

/--
A 1-symmetry (`Gaevoy 2026`, `definitions.tex` l.7): a literal bijection commuting with
negation that differs from the identity on at most 1 variable's literal pair, hence
either the identity (`none`) or flipping the polarity of a single variable (`some v`).
-/
abbrev Flip1 := Option Nat

def applyFlip1 (s : Flip1) (l : Lit) : Lit :=
  match s with
  | none => l
  | some v => if l.var == v then ⟨l.var, !l.pol⟩ else l

def applyFlip1Clause (s : Flip1) (c : Clause) : Clause :=
  c.map (applyFlip1 s)

/--
Derivation rules of `1-SRC-III` (`Gaevoy 2026`, `definitions.tex` Sec. 2):
input clauses, binary resolution, and the justification-cut symmetry rule
(from an already-derived subderivation `B_1, ..., B_l ⊢ A` where each `s(B_i)` is
already present in the proof, infer `s(A)` for a 1-symmetry `s`; weakening is absent).
-/
inductive ProofStep : Type
  | inputClause (idx : Nat)
  | resolve (i j p : Nat)
  | symRule (s : Flip1) (target : Nat) (cutMatches : List (Nat × Nat))
  deriving DecidableEq

structure ProofLine : Type where
  clause : Clause
  step : ProofStep
  deriving DecidableEq

def listGet? {α : Type} : List α → Nat → Option α
  | [], _ => none
  | x :: _, 0 => some x
  | _ :: xs, k + 1 => listGet? xs k

def memNat (x : Nat) : List Nat → Bool
  | [] => false
  | y :: ys => decide (y = x) || memNat x ys

/-- Check that every backward path from `idx` in `π` reaches `cuts` before any `.inputClause`,
    and for any intermediate `.symRule`, covers both its target and its justification cut/matches. -/
def coveredByCut (π : List ProofLine) (cuts : List Nat) : Nat → Nat → Bool
  | 0, _ => false
  | fuel + 1, idx =>
    if memNat idx cuts then true
    else match listGet? π idx with
      | none => false
      | some line =>
        match line.step with
        | .inputClause _ => false
        | .resolve i j _ =>
          decide (i < idx) && decide (j < idx) &&
          coveredByCut π cuts fuel i && coveredByCut π cuts fuel j
        | .symRule _ target cm =>
          decide (target < idx) &&
          coveredByCut π cuts fuel target &&
          cm.all (fun pair =>
            decide (pair.1 < idx) && decide (pair.2 < idx) &&
            coveredByCut π cuts fuel pair.1 && coveredByCut π cuts fuel pair.2)

def validLineAt (F : CNF) (π : List ProofLine) (idx : Nat) (line : ProofLine) : Bool :=
  match line.step with
  | .inputClause k =>
    match listGet? F k with
    | none => false
    | some c => sameClause line.clause c
  | .resolve i j p =>
    match listGet? π i, listGet? π j with
    | some l1, some l2 =>
      decide (i < idx) && decide (j < idx) &&
      isResolvent l1.clause l2.clause line.clause p
    | _, _ => false
  | .symRule s target cm =>
    match listGet? π target with
    | none => false
    | some lt =>
      decide (target < idx) &&
      sameClause line.clause (applyFlip1Clause s lt.clause) &&
      coveredByCut π (cm.map Prod.fst) (target + 1) target &&
      cm.all (fun pair =>
        decide (pair.1 < idx) && decide (pair.2 < idx) &&
        match listGet? π pair.1, listGet? π pair.2 with
        | some lb, some lm => sameClause lm.clause (applyFlip1Clause s lb.clause)
        | _, _ => false)

def valid1SRCIIIProofAux (F : CNF) (π : List ProofLine) (idx : Nat) : List ProofLine → Bool
  | [] => true
  | l :: rest => validLineAt F π idx l && valid1SRCIIIProofAux F π (idx + 1) rest

def valid1SRCIIIProof (F : CNF) (π : List ProofLine) : Bool :=
  valid1SRCIIIProofAux F π 0 π

def valid1SRCIIIRefutation (F : CNF) (π : List ProofLine) : Bool :=
  valid1SRCIIIProof F π && π.any (fun l => decide (l.clause = []))

def cnfSize (F : CNF) : Nat :=
  F.foldl (fun acc c => acc + c.length + 1) 1

def proofSize (π : List ProofLine) : Nat :=
  π.foldl (fun acc l => acc + l.clause.length + 1) 1

def PolyBounded1SRCIII : Prop :=
  ∃ (c d : Nat), ∀ F : CNF, UnsatCNF F →
    ∃ π : List ProofLine, valid1SRCIIIRefutation F π = true ∧
      proofSize π ≤ c * (cnfSize F ^ d + 1)

/--
Open Problem SE1056 (`arXiv:2606.25895v1`, Section 6):
Establish super-polynomial lower bounds (or conversely polynomial upper bounds, `PolyBounded1SRCIII`)
for the `1-SRC-III` resolution-with-1-symmetries proof system.
-/
def SE1056_1SRCIII_LowerBound : Prop :=
  ¬ PolyBounded1SRCIII

-- =========================================================================
-- Non-Vacuity & Exactness Sanity Checks
-- =========================================================================

def sampleSymCNF : CNF :=
  [[pos 0, pos 1], [neg 0, pos 1], [pos 0, neg 1], [neg 0, neg 1]]

def sampleSymRefutation : List ProofLine :=
  [ { clause := [pos 0, pos 1], step := .inputClause 0 }
  , { clause := [neg 0, pos 1], step := .inputClause 1 }
  , { clause := [pos 1], step := .resolve 0 1 0 }
  , { clause := [pos 0, neg 1], step := .inputClause 2 }
  , { clause := [neg 0, neg 1], step := .inputClause 3 }
  , { clause := [neg 1], step := .symRule (some 1) 2 [(0, 3), (1, 4)] }
  , { clause := [], step := .resolve 2 5 1 }
  ]

theorem se1056_sanity_sym_refutation :
    valid1SRCIIIRefutation sampleSymCNF sampleSymRefutation = true := by
  rfl

def bogusDropLitProof : List ProofLine :=
  [ { clause := [pos 0], step := .inputClause 0 }
  , { clause := [neg 0, pos 1], step := .inputClause 1 }
  , { clause := [], step := .resolve 0 1 0 }
  ]

theorem se1056_sanity_reject_unsound_res :
    valid1SRCIIIRefutation [[pos 0], [neg 0, pos 1]] bogusDropLitProof = false := by
  rfl

def bogusUncutSymProof : List ProofLine :=
  [ { clause := [pos 0, pos 1], step := .inputClause 0 }
  , { clause := [neg 0, pos 1], step := .inputClause 1 }
  , { clause := [pos 1], step := .resolve 0 1 0 }
  , { clause := [neg 1], step := .symRule (some 1) 2 [] }
  , { clause := [], step := .resolve 2 3 1 }
  ]

theorem se1056_sanity_reject_unjustified_sym :
    valid1SRCIIIRefutation sampleSymCNF bogusUncutSymProof = false := by
  rfl

theorem se1056_sanity_unit_sat : SatCNF [[pos 0]] :=
  ⟨fun _ => true, by rfl⟩

end DriveCurated.Batch255.SE1056
