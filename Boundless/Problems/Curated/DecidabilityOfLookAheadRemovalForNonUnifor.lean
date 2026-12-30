/-!
Open Problem SE1066 (`arXiv:2503.21329v1`, Section 6 Conclusion):
Is it decidable whether an arbitrary (possibly non-uniform-copying) deterministic
top-down tree transducer with regular look-ahead (`DTOP^R`) has an equivalent
deterministic top-down tree transducer without look-ahead (`DTOP`)?

Primary Source:
- Sebastian Maneth and Helmut Seidl,
  "When is a Bottom-Up Deterministic Tree Translation Top-Down Deterministic?",
  arXiv:2503.21329v1 [cs.FL], Mar 2025, Section 2 and Section 6 (Conclusion).
-/

namespace DriveCurated.Batch258.SE1066

-- =========================================================================
-- Concrete Prefix-Free Binary Encoding & Deterministic Halting Turing Machine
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

-- =========================================================================
-- Ranked Alphabets, Trees, and Tree Transducers (DTOP^R vs DTOP)
-- =========================================================================

def getNatList : List Nat → Nat → Nat
  | [], _ => 0
  | x :: _, 0 => x
  | _ :: xs, k + 1 => getNatList xs k

def eqNatList : List Nat → List Nat → Bool
  | [], [] => true
  | x :: xs, y :: ys => decide (x = y) && eqNatList xs ys
  | _, _ => false

structure RankedAlphabet : Type where
  numSyms : Nat
  arities : List Nat
  deriving DecidableEq

def ValidAlphabet (A : RankedAlphabet) : Bool :=
  decide (1 ≤ A.numSyms) && decide (A.arities.length = A.numSyms)

def symArity (A : RankedAlphabet) (f : Nat) : Nat :=
  getNatList A.arities f

mutual
  inductive RankedTree : Type where
    | node (sym : Nat) (children : RankedTreeList)
  inductive RankedTreeList : Type where
    | nil
    | cons (head : RankedTree) (tail : RankedTreeList)
end

def rtLen : RankedTreeList → Nat
  | .nil => 0
  | .cons _ ts => rtLen ts + 1

mutual
  def validTree (A : RankedAlphabet) : RankedTree → Bool
    | .node f cs =>
      decide (f < A.numSyms) &&
      decide (rtLen cs = symArity A f) &&
      validTreeList A cs

  def validTreeList (A : RankedAlphabet) : RankedTreeList → Bool
    | .nil => true
    | .cons t ts => validTree A t && validTreeList A ts
end

/- Right-hand-side pattern of a top-down tree transducer rule:
    either invoke state `q` on input subtree variable `varIdx` (allowing
    non-uniform-copying across multiple occurrences of `varIdx`), or emit
    output symbol `sym` over sub-templates `args`. -/
mutual
  inductive RhsTemplate : Type where
    | call (q : Nat) (varIdx : Nat)
    | emit (sym : Nat) (args : RhsTemplateList)
  inductive RhsTemplateList : Type where
    | nil
    | cons (head : RhsTemplate) (tail : RhsTemplateList)
end

def rhsLen : RhsTemplateList → Nat
  | .nil => 0
  | .cons _ rs => rhsLen rs + 1

mutual
  def validRhs (Aout : RankedAlphabet) (numStates inArity : Nat) : RhsTemplate → Bool
    | .call q idx => decide (q < numStates) && decide (idx < inArity)
    | .emit g args =>
      decide (g < Aout.numSyms) &&
      decide (rhsLen args = symArity Aout g) &&
      validRhsList Aout numStates inArity args

  def validRhsList (Aout : RankedAlphabet) (numStates inArity : Nat) : RhsTemplateList → Bool
    | .nil => true
    | .cons r rs => validRhs Aout numStates inArity r && validRhsList Aout numStates inArity rs
end

mutual
  def evalTemplate (childEval : Nat → Nat → Option RankedTree) : RhsTemplate → Option RankedTree
    | .call q idx => childEval q idx
    | .emit g args =>
      match evalTemplateList childEval args with
      | none => none
      | some ts => some (.node g ts)

  def evalTemplateList (childEval : Nat → Nat → Option RankedTree) :
      RhsTemplateList → Option RankedTreeList
    | .nil => some .nil
    | .cons r rs =>
      match evalTemplate childEval r, evalTemplateList childEval rs with
      | some t, some ts => some (.cons t ts)
      | _, _ => none
end

/-- Bottom-up deterministic finite tree automaton transition `(sym, childLAs) -> outLA`. -/
structure LATrans : Type where
  sym : Nat
  childLAs : List Nat
  outLA : Nat
  deriving DecidableEq

def lookupLA (laDelta : List LATrans) (f : Nat) (hs : List Nat) : Option Nat :=
  match laDelta with
  | [] => none
  | tr :: rest =>
    if (tr.sym == f) && eqNatList tr.childLAs hs then some tr.outLA
    else lookupLA rest f hs

def noDupLA : List LATrans → Bool
  | [] => true
  | tr :: rest =>
    (match lookupLA rest tr.sym tr.childLAs with | none => true | some _ => false) &&
    noDupLA rest

mutual
  def evalLA (laDelta : List LATrans) : RankedTree → Option Nat
    | .node f cs =>
      match evalLAList laDelta cs with
      | none => none
      | some hs => lookupLA laDelta f hs

  def evalLAList (laDelta : List LATrans) : RankedTreeList → Option (List Nat)
    | .nil => some []
    | .cons t ts =>
      match evalLA laDelta t, evalLAList laDelta ts with
      | some h, some hs => some (h :: hs)
      | _, _ => none
end

/-- Rule `(q, sym, childLAs) -> rhs` of a `DTOP^R` transducer. -/
structure TDRule : Type where
  q : Nat
  sym : Nat
  childLAs : List Nat
  rhs : RhsTemplate

def lookupTDRule (rules : List TDRule) (q f : Nat) (hs : List Nat) : Option RhsTemplate :=
  match rules with
  | [] => none
  | rl :: rest =>
    if (rl.q == q) && (rl.sym == f) && eqNatList rl.childLAs hs then some rl.rhs
    else lookupTDRule rest q f hs

def noDupTDRules : List TDRule → Bool
  | [] => true
  | rl :: rest =>
    (match lookupTDRule rest rl.q rl.sym rl.childLAs with | none => true | some _ => false) &&
    noDupTDRules rest

structure DTopDownTTLA : Type where
  Ain : RankedAlphabet
  Aout : RankedAlphabet
  numStates : Nat
  laNumStates : Nat
  laDelta : List LATrans
  /-- Root axioms `(h, ax)` indexed by accepting look-ahead state `h`: `ax` uses at most
      variable index `0` (standing for the root input tree `t`, matching Section 2 of
      `arXiv:2503.21329v1`). -/
  axioms : List (Nat × RhsTemplate)
  rules : List TDRule

def lookupAxiom (axs : List (Nat × RhsTemplate)) (h : Nat) : Option RhsTemplate :=
  match axs with
  | [] => none
  | (h', ax) :: rest => if h' = h then some ax else lookupAxiom rest h

def noDupAxioms : List (Nat × RhsTemplate) → Bool
  | [] => true
  | (h, _) :: rest =>
    (match lookupAxiom rest h with | none => true | some _ => false) &&
    noDupAxioms rest

def ValidTTLA (M : DTopDownTTLA) : Bool :=
  ValidAlphabet M.Ain &&
  ValidAlphabet M.Aout &&
  decide (1 ≤ M.numStates) &&
  decide (1 ≤ M.laNumStates) &&
  noDupLA M.laDelta &&
  M.laDelta.all (fun tr =>
    decide (tr.sym < M.Ain.numSyms) &&
    decide (tr.childLAs.length = symArity M.Ain tr.sym) &&
    tr.childLAs.all (fun h => decide (h < M.laNumStates)) &&
    decide (tr.outLA < M.laNumStates)) &&
  noDupAxioms M.axioms &&
  M.axioms.all (fun pr =>
    decide (pr.1 < M.laNumStates) &&
    validRhs M.Aout M.numStates 1 pr.2) &&
  noDupTDRules M.rules &&
  M.rules.all (fun rl =>
    decide (rl.q < M.numStates) &&
    decide (rl.sym < M.Ain.numSyms) &&
    decide (rl.childLAs.length = symArity M.Ain rl.sym) &&
    rl.childLAs.all (fun h => decide (h < M.laNumStates)) &&
    validRhs M.Aout M.numStates (symArity M.Ain rl.sym) rl.rhs)

def getRes : List (Nat → Option RankedTree) → Nat → Option (Nat → Option RankedTree)
  | [], _ => none
  | f :: _, 0 => some f
  | _ :: fs, k + 1 => getRes fs k

mutual
  def evalTTLAState (M : DTopDownTTLA) : RankedTree → Nat → Option RankedTree
    | .node f cs => fun q =>
      match evalLAList M.laDelta cs with
      | none => none
      | some hs =>
        match lookupTDRule M.rules q f hs with
        | none => none
        | some rhs =>
          let childRes := evalTTLAChildren M cs
          evalTemplate (fun q' idx =>
            match getRes childRes idx with
            | none => none
            | some fn => fn q') rhs

  def evalTTLAChildren (M : DTopDownTTLA) : RankedTreeList → List (Nat → Option RankedTree)
    | .nil => []
    | .cons c cs => evalTTLAState M c :: evalTTLAChildren M cs
end

/-- Option-valued function semantics `[[t]]_M` of a `DTOP^R` transducer `M`. -/
def evalTTLA (M : DTopDownTTLA) (t : RankedTree) : Option RankedTree :=
  match evalLA M.laDelta t with
  | none => none
  | some h =>
    match lookupAxiom M.axioms h with
    | none => none
    | some ax => evalTemplate (fun q _ => evalTTLAState M t q) ax

/-- Deterministic top-down tree transducer without look-ahead (`DTOP`). -/
structure TTRule : Type where
  q : Nat
  sym : Nat
  rhs : RhsTemplate

def lookupTTRule (rules : List TTRule) (q f : Nat) : Option RhsTemplate :=
  match rules with
  | [] => none
  | rl :: rest => if (rl.q == q) && (rl.sym == f) then some rl.rhs else lookupTTRule rest q f

def noDupTTRules : List TTRule → Bool
  | [] => true
  | rl :: rest =>
    (match lookupTTRule rest rl.q rl.sym with | none => true | some _ => false) &&
    noDupTTRules rest

structure DTopDownTT : Type where
  numStates : Nat
  initState : Nat
  rules : List TTRule

def ValidTT (Ain Aout : RankedAlphabet) (M' : DTopDownTT) : Bool :=
  decide (1 ≤ M'.numStates) &&
  decide (M'.initState < M'.numStates) &&
  noDupTTRules M'.rules &&
  M'.rules.all (fun rl =>
    decide (rl.q < M'.numStates) &&
    decide (rl.sym < Ain.numSyms) &&
    validRhs Aout M'.numStates (symArity Ain rl.sym) rl.rhs)

mutual
  def evalTTState (M' : DTopDownTT) : RankedTree → Nat → Option RankedTree
    | .node f cs => fun q =>
      match lookupTTRule M'.rules q f with
      | none => none
      | some rhs =>
        let childRes := evalTTChildren M' cs
        evalTemplate (fun q' idx =>
          match getRes childRes idx with
          | none => none
          | some fn => fn q') rhs

  def evalTTChildren (M' : DTopDownTT) : RankedTreeList → List (Nat → Option RankedTree)
    | .nil => []
    | .cons c cs => evalTTState M' c :: evalTTChildren M' cs
end

def evalTT (M' : DTopDownTT) (t : RankedTree) : Option RankedTree :=
  evalTTState M' t M'.initState

def SameTreeTrans (M : DTopDownTTLA) (M' : DTopDownTT) : Prop :=
  ∀ t : RankedTree, validTree M.Ain t = true → evalTTLA M t = evalTT M' t

def HasLookAheadFreeEquiv (M : DTopDownTTLA) : Prop :=
  ∃ M' : DTopDownTT, ValidTT M.Ain M.Aout M' = true ∧ SameTreeTrans M M'

-- =========================================================================
-- Concrete Prefix-Free Encoding of DTopDownTTLA
-- =========================================================================

def encodeAlphabetPF (A : RankedAlphabet) : List Bool :=
  encodeNatPF A.numSyms ++ encodeListPF encodeNatPF A.arities

mutual
  def encodeRhsPF : RhsTemplate → List Bool
    | .call q idx => false :: (encodeNatPF q ++ encodeNatPF idx)
    | .emit g args => true :: (encodeNatPF g ++ encodeRhsListPF args)

  def encodeRhsListPF : RhsTemplateList → List Bool
    | .nil => [false]
    | .cons r rs => true :: (encodeRhsPF r ++ encodeRhsListPF rs)
end

def encodeLATransPF (tr : LATrans) : List Bool :=
  encodeNatPF tr.sym ++ encodeListPF encodeNatPF tr.childLAs ++ encodeNatPF tr.outLA

def encodeAxiomPF (pr : Nat × RhsTemplate) : List Bool :=
  encodeNatPF pr.1 ++ encodeRhsPF pr.2

def encodeTDRulePF (rl : TDRule) : List Bool :=
  encodeNatPF rl.q ++ encodeNatPF rl.sym ++ encodeListPF encodeNatPF rl.childLAs ++ encodeRhsPF rl.rhs

def encodeTTLAPF (M : DTopDownTTLA) : List Bool :=
  encodeAlphabetPF M.Ain ++
  encodeAlphabetPF M.Aout ++
  encodeNatPF M.numStates ++
  encodeNatPF M.laNumStates ++
  encodeListPF encodeLATransPF M.laDelta ++
  encodeListPF encodeAxiomPF M.axioms ++
  encodeListPF encodeTDRulePF M.rules

/--
Open Problem SE1066 (`arXiv:2503.21329v1`, Section 6 Conclusion):
Does there exist a deterministic halting Turing machine that, given the concrete
prefix-free encoding `encodeTTLAPF M` of an arbitrary valid (possibly
non-uniform-copying) deterministic top-down tree transducer `M` with regular
look-ahead (`DTOP^R`), decides whether `M` admits an equivalent deterministic
top-down tree transducer without look-ahead (`DTOP`)?
-/
def SE1066_LookAheadRemovalDecidable : Prop :=
  ∃ tm : DetOutTM, ∀ M : DTopDownTTLA,
    ValidTTLA M = true →
    ∃ (fuel : Nat) (b : Bool),
      runDetOut tm (encodeTTLAPF M) fuel = some [b] ∧
      (b = true ↔ HasLookAheadFreeEquiv M)

-- =========================================================================
-- Non-Vacuity & Semantics Sanity Checks
-- =========================================================================

private def alphaBinLeaf : RankedAlphabet := ⟨3, [2, 0, 0]⟩
private def alphaOut3 : RankedAlphabet := ⟨4, [3, 0, 0, 0]⟩

/-- Non-uniform-copying rule example from `arXiv:2503.21329v1`, Section 6:
    calling two distinct states on child 0 (`g(q_1(x_0), q_2(x_0), q_0(x_1))`). -/
private def sampleNonUnifTTLA : DTopDownTTLA :=
  { Ain := alphaBinLeaf
  , Aout := alphaOut3
  , numStates := 3
  , laNumStates := 1
  , laDelta := [⟨0, [0, 0], 0⟩, ⟨1, [], 0⟩, ⟨2, [], 0⟩]
  , axioms := [(0, .call 0 0)]
  , rules :=
      [ ⟨0, 0, [0, 0], .emit 0 (.cons (.call 1 0) (.cons (.call 2 0) (.cons (.call 0 1) .nil)))⟩
      , ⟨0, 1, [], .emit 1 .nil⟩
      , ⟨0, 2, [], .emit 2 .nil⟩
      , ⟨1, 1, [], .emit 1 .nil⟩
      , ⟨2, 1, [], .emit 2 .nil⟩
      ] }

theorem se1066_sanity_nonuniform_valid_and_eval :
    ValidTTLA sampleNonUnifTTLA = true ∧
    evalTTLA sampleNonUnifTTLA (.node 0 (.cons (.node 1 .nil) (.cons (.node 2 .nil) .nil))) =
      some (.node 0 (.cons (.node 1 .nil) (.cons (.node 2 .nil) (.cons (.node 2 .nil) .nil)))) :=
  ⟨rfl, rfl⟩

private def alphaNullary : RankedAlphabet := ⟨1, [0]⟩

private def sampleSingleNullaryLA : DTopDownTTLA :=
  { Ain := alphaNullary
  , Aout := alphaNullary
  , numStates := 1
  , laNumStates := 1
  , laDelta := [⟨0, [], 0⟩]
  , axioms := [(0, .call 0 0)]
  , rules := [⟨0, 0, [], .emit 0 .nil⟩] }

private def sampleSingleNullaryTT : DTopDownTT :=
  { numStates := 1
  , initState := 0
  , rules := [⟨0, 0, .emit 0 .nil⟩] }

theorem se1066_sanity_nullary_la_free :
    ValidTTLA sampleSingleNullaryLA = true ∧ HasLookAheadFreeEquiv sampleSingleNullaryLA := by
  refine ⟨rfl, sampleSingleNullaryTT, rfl, fun t ht => ?_⟩
  cases t with
  | node f cs =>
    cases f with
    | zero =>
      cases cs with
      | nil => rfl
      | cons _ _ =>
        dsimp [sampleSingleNullaryLA, alphaNullary, validTree, rtLen, symArity, getNatList] at ht
        cases ht
    | succ _ =>
      dsimp [sampleSingleNullaryLA, alphaNullary, validTree] at ht
      simp only [Bool.and_eq_true, decide_eq_true_eq] at ht
      omega

end DriveCurated.Batch258.SE1066
