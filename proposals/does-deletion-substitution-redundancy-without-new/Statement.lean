/-!
Open Problem SE1050 (arXiv:2612.13640v1):
Does `DSR^-` (deletion substitution redundancy without new variables) polynomially simulate `ER` (extended resolution)?

Primary Source:
- Shu Chi, "Polynomial Equivalence of DRAT and Deletion Substitution Redundancy Without New Variables", arXiv:2612.13640v1 [cs.LO], Dec 2026, Section 1 (quoting Buss and Thapen 2019, Section 6) and Corollary 1.2.
-/

namespace DriveCurated.Batch253.SE1050

/-- Append associativity proved in core Init. -/
theorem append_assoc_local {α : Type} :
    ∀ (xs ys zs : List α), (xs ++ ys) ++ zs = xs ++ (ys ++ zs)
  | [], _, _ => rfl
  | x :: xs, ys, zs => congrArg (x :: ·) (append_assoc_local xs ys zs)

/-- Prefix-injective binary encoding predicate. -/
def PrefixInj {α : Type} (enc : α → List Bool) : Prop :=
  ∀ a b r1 r2, enc a ++ r1 = enc b ++ r2 → a = b ∧ r1 = r2

theorem inj_of_prefixInj {α : Type} {enc : α → List Bool} (hp : PrefixInj enc) :
    ∀ a b, enc a = enc b → a = b := by
  intro a b h
  have h' : enc a ++ [] = enc b ++ [] := by rw [h]
  exact (hp a b [] [] h').1

def bitVal : Bool → Nat
  | false => 0
  | true => 1

def incBits : List Bool → List Bool
  | [] => [true]
  | false :: bs => true :: bs
  | true :: bs => false :: incBits bs

def natToBits : Nat → List Bool
  | 0 => []
  | n + 1 => incBits (natToBits n)

def bitsToNat : List Bool → Nat
  | [] => 0
  | b :: bs => bitVal b + 2 * bitsToNat bs

theorem bitsToNat_incBits : ∀ bs : List Bool, bitsToNat (incBits bs) = bitsToNat bs + 1
  | [] => rfl
  | false :: _ => by dsimp [incBits, bitsToNat, bitVal]; omega
  | true :: bs => by
    dsimp [incBits, bitsToNat, bitVal]
    have ih := bitsToNat_incBits bs
    omega

theorem bitsToNat_natToBits : ∀ n : Nat, bitsToNat (natToBits n) = n
  | 0 => rfl
  | n + 1 => by
    dsimp [natToBits]
    rw [bitsToNat_incBits, bitsToNat_natToBits n]

def tagBits : List Bool → List Bool
  | [] => [false]
  | b :: bs => true :: b :: tagBits bs

theorem prefixInj_tagBits : PrefixInj tagBits := by
  intro a
  induction a with
  | nil =>
    intro b r1 r2 h
    cases b with
    | nil =>
      dsimp [tagBits] at h
      injection h with _ htl
      exact ⟨rfl, htl⟩
    | cons _ _ =>
      dsimp [tagBits] at h
      cases h
  | cons b1 bs1 ih =>
    intro b r1 r2 h
    cases b with
    | nil =>
      dsimp [tagBits] at h
      cases h
    | cons b2 bs2 =>
      dsimp [tagBits] at h
      injection h with _ h1
      injection h1 with hb h2
      have res := ih bs2 r1 r2 h2
      have heq := res.1
      subst hb; subst heq
      exact ⟨rfl, res.2⟩

def encodeNatPF (n : Nat) : List Bool := tagBits (natToBits n)

theorem prefixInj_encodeNatPF : PrefixInj encodeNatPF := by
  intro a b r1 r2 h
  have res := prefixInj_tagBits (natToBits a) (natToBits b) r1 r2 h
  have ha := bitsToNat_natToBits a
  have hb := bitsToNat_natToBits b
  have hbits : bitsToNat (natToBits a) = bitsToNat (natToBits b) := congrArg bitsToNat res.1
  rw [ha, hb] at hbits
  exact ⟨hbits, res.2⟩

def encodeBoolPF (b : Bool) : List Bool := [b]

theorem prefixInj_encodeBoolPF : PrefixInj encodeBoolPF := by
  intro a b r1 r2 h
  dsimp [encodeBoolPF] at h
  injection h with ha hr
  exact ⟨ha, hr⟩

def encodePairPF {α β : Type} (ea : α → List Bool) (eb : β → List Bool) : α × β → List Bool
  | (a, b) => ea a ++ eb b

theorem prefixInj_encodePairPF {α β : Type} {ea : α → List Bool} {eb : β → List Bool}
    (ha : PrefixInj ea) (hb : PrefixInj eb) : PrefixInj (encodePairPF ea eb) := by
  intro p1 p2 r1 r2 h
  cases p1 with | mk a1 b1 =>
  cases p2 with | mk a2 b2 =>
  dsimp [encodePairPF] at h
  rw [append_assoc_local, append_assoc_local] at h
  have ra := ha a1 a2 (eb b1 ++ r1) (eb b2 ++ r2) h
  have rb := hb b1 b2 r1 r2 ra.2
  have eqA := ra.1; have eqB := rb.1
  subst eqA; subst eqB
  exact ⟨rfl, rb.2⟩

def encodeListPF {α : Type} (ea : α → List Bool) : List α → List Bool
  | [] => [false]
  | x :: xs => true :: (ea x ++ encodeListPF ea xs)

theorem prefixInj_encodeListPF {α : Type} {ea : α → List Bool}
    (ha : PrefixInj ea) : PrefixInj (encodeListPF ea) := by
  intro xs
  induction xs with
  | nil =>
    intro ys r1 r2 h
    cases ys with
    | nil =>
      dsimp [encodeListPF] at h
      injection h with _ hr
      exact ⟨rfl, hr⟩
    | cons _ _ =>
      dsimp [encodeListPF] at h
      cases h
  | cons x xs ih =>
    intro ys r1 r2 h
    cases ys with
    | nil =>
      dsimp [encodeListPF] at h
      cases h
    | cons y ys =>
      dsimp [encodeListPF] at h
      injection h with _ h1
      rw [append_assoc_local, append_assoc_local] at h1
      have rx := ha x y (encodeListPF ea xs ++ r1) (encodeListPF ea ys ++ r2) h1
      have rxs := ih ys r1 r2 rx.2
      have eqX := rx.1; have eqXs := rxs.1
      subst eqX; subst eqXs
      exact ⟨rfl, rxs.2⟩

/-- Deterministic single-tape Turing transducer with write-only binary output tape. -/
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

/-- Propositional literals, clauses, and CNF databases. -/
structure Lit : Type where
  var : Nat
  pol : Bool
  deriving DecidableEq

def negLit (l : Lit) : Lit := { var := l.var, pol := !l.pol }

abbrev Clause := List Lit
abbrev CNF := List Clause

def memNat (x : Nat) : List Nat → Bool
  | [] => false
  | y :: ys => if x = y then true else memNat x ys

def memLit (x : Lit) : Clause → Bool
  | [] => false
  | y :: ys => if x = y then true else memLit x ys

def memClause (C : Clause) : CNF → Bool
  | [] => false
  | D :: Ds => if C = D then true else memClause C Ds

def varsClause : Clause → List Nat
  | [] => []
  | l :: ls => l.var :: varsClause ls

def varsCNF : CNF → List Nat
  | [] => []
  | C :: Cs => varsClause C ++ varsCNF Cs

def allVarsInClause (vs : List Nat) (C : Clause) : Bool :=
  C.all (fun l => memNat l.var vs)

def isTautology (C : Clause) : Bool :=
  C.any (fun l => memLit (negLit l) C)

def isUnitOn (C : Clause) (l : Lit) : Bool :=
  match C with
  | [] => false
  | _ :: _ => C.all (fun x => decide (x = l))

def restrictClause (l : Lit) (C : Clause) : Option Clause :=
  if memLit l C then none
  else some (C.filter (fun x => !(decide (x = negLit l))))

def restrictCNF (l : Lit) (Γ : CNF) : CNF :=
  Γ.filterMap (restrictClause l)

def restrictCNFByNegClause (Γ : CNF) (C : Clause) : CNF :=
  C.foldl (fun acc l => restrictCNF (negLit l) acc) Γ

def negateClause (C : Clause) : CNF :=
  C.map (fun l => [negLit l])

def hasEmptyClause (Γ : CNF) : Bool :=
  Γ.any (fun C => C.isEmpty)

/-- Syntactic unit-propagation conflict derivation `Γ ⊢_1 ⊥`. -/
inductive UnitPropConflict : CNF → Prop
  | empty (Γ : CNF) : hasEmptyClause Γ = true → UnitPropConflict Γ
  | unit (Γ : CNF) (C : Clause) (l : Lit) :
      memClause C Γ = true →
      isUnitOn C l = true →
      UnitPropConflict (restrictCNF l Γ) →
      UnitPropConflict Γ

/-- Substitution values and finite substitutions (identity outside listed keys). -/
inductive SubstVal : Type
  | constFalse
  | constTrue
  | lit (l : Lit)
  deriving DecidableEq

abbrev Subst := List (Nat × SubstVal)

def lookupSubst (σ : Subst) (v : Nat) : SubstVal :=
  match σ with
  | [] => .lit { var := v, pol := true }
  | (k, val) :: rest => if k = v then val else lookupSubst rest v

def negSubstVal : SubstVal → SubstVal
  | .constFalse => .constTrue
  | .constTrue => .constFalse
  | .lit l => .lit (negLit l)

def applySubstLit (σ : Subst) (l : Lit) : SubstVal :=
  let v := lookupSubst σ l.var
  if l.pol then v else negSubstVal v

def applySubstClause (σ : Subst) : Clause → Option Clause
  | [] => some []
  | l :: ls =>
    match applySubstLit σ l, applySubstClause σ ls with
    | .constTrue, _ => none
    | _, none => none
    | .constFalse, some acc => some acc
    | .lit l', some acc =>
      if memLit (negLit l') acc then none else some (l' :: acc)

def substValVarsIn (vs : List Nat) : SubstVal → Bool
  | .constFalse => true
  | .constTrue => true
  | .lit l => memNat l.var vs

def substVarsIn (vs : List Nat) (σ : Subst) : Bool :=
  σ.all (fun (v, sv) => memNat v vs && substValVarsIn vs sv)

def eraseFirstClause (Q : Clause) : CNF → CNF
  | [] => []
  | C :: Cs => if C = Q then Cs else C :: eraseFirstClause Q Cs

/-- Steps of `DSR^-` (deletion substitution redundancy without new variables). -/
inductive DSRStep : Type
  | rup (C : Clause)
  | sr (C : Clause) (σ : Subst)
  | del (Q : Clause)

def ValidDSRMinusStep (V0 : List Nat) (Γ : CNF) (step : DSRStep) (Γ' : CNF) : Prop :=
  match step with
  | .rup C =>
    allVarsInClause V0 C = true ∧
    isTautology C = false ∧
    UnitPropConflict (negateClause C ++ Γ) ∧
    Γ' = C :: Γ
  | .sr C σ =>
    C ≠ [] ∧
    isTautology C = false ∧
    allVarsInClause V0 C = true ∧
    substVarsIn V0 σ = true ∧
    applySubstClause σ C = none ∧
    (∀ Q, memClause Q Γ = true →
      match applySubstClause σ Q with
      | none => True
      | some Q' => UnitPropConflict (negateClause Q' ++ restrictCNFByNegClause Γ C)) ∧
    Γ' = C :: Γ
  | .del Q =>
    memClause Q Γ = true ∧ Γ' = eraseFirstClause Q Γ

def ValidDSRMinusSeq (V0 : List Nat) : CNF → List DSRStep → CNF → Prop
  | Γ, [], Γ' => Γ = Γ'
  | Γ, s :: ss, Γ'' => ∃ Γ', ValidDSRMinusStep V0 Γ s Γ' ∧ ValidDSRMinusSeq V0 Γ' ss Γ''

def ValidDSRMinusRefutation (F0 : CNF) (steps : List DSRStep) : Prop :=
  ∃ Γ_end, ValidDSRMinusSeq (varsCNF F0) F0 steps Γ_end ∧ hasEmptyClause Γ_end = true

/-- Steps of Extended Resolution (`ER`): resolution and Tseitin extension `x ↔ (l1 ∨ l2)`. -/
inductive ERStep : Type
  | res (C1 C2 C : Clause) (p : Nat)
  | ext (x : Nat) (l1 l2 : Lit)

def isResolvent (C1 C2 : Clause) (p : Nat) (C : Clause) : Bool :=
  let lp : Lit := { var := p, pol := true }
  let ln : Lit := { var := p, pol := false }
  C1.all (fun z => decide (z = lp) || memLit z C) &&
  C2.all (fun z => decide (z = ln) || memLit z C) &&
  C.all (fun z => (memLit z C1 && !(decide (z = lp))) || (memLit z C2 && !(decide (z = ln))))

def ValidERStep (V0 : List Nat) (Γ : CNF) (step : ERStep) (Γ' : CNF) : Prop :=
  match step with
  | .res C1 C2 C p =>
    memClause C1 Γ = true ∧
    memClause C2 Γ = true ∧
    memLit { var := p, pol := true } C1 = true ∧
    memLit { var := p, pol := false } C2 = true ∧
    isResolvent C1 C2 p C = true ∧
    Γ' = C :: Γ
  | .ext x l1 l2 =>
    memNat x V0 = false ∧
    memNat x (varsCNF Γ) = false ∧
    l1.var ≠ x ∧
    l2.var ≠ x ∧
    Γ' =
      [{ var := x, pol := false }, l1, l2] ::
      [{ var := x, pol := true }, negLit l1] ::
      [{ var := x, pol := true }, negLit l2] :: Γ

def ValidERSeq (V0 : List Nat) : CNF → List ERStep → CNF → Prop
  | Γ, [], Γ' => Γ = Γ'
  | Γ, s :: ss, Γ'' => ∃ Γ', ValidERStep V0 Γ s Γ' ∧ ValidERSeq V0 Γ' ss Γ''

def ValidERRefutation (F0 : CNF) (steps : List ERStep) : Prop :=
  ∃ Γ_end, ValidERSeq (varsCNF F0) F0 steps Γ_end ∧ hasEmptyClause Γ_end = true

/-- Prefix-free binary encodings for CNF formulas, `ER`, and `DSR^-` refutations. -/
def encodeLitPF (l : Lit) : List Bool :=
  encodePairPF encodeNatPF encodeBoolPF (l.var, l.pol)

theorem prefixInj_encodeLitPF : PrefixInj encodeLitPF := by
  intro a b r1 r2 h
  have res := prefixInj_encodePairPF prefixInj_encodeNatPF prefixInj_encodeBoolPF
    (a.var, a.pol) (b.var, b.pol) r1 r2 h
  cases a; cases b
  dsimp at res
  have hv := congrArg Prod.fst res.1
  have hp := congrArg Prod.snd res.1
  dsimp at hv hp
  subst hv; subst hp
  exact ⟨rfl, res.2⟩

def encodeClausePF : Clause → List Bool := encodeListPF encodeLitPF
def encodeCNFPF : CNF → List Bool := encodeListPF encodeClausePF

theorem prefixInj_encodeClausePF : PrefixInj encodeClausePF :=
  prefixInj_encodeListPF prefixInj_encodeLitPF

theorem prefixInj_encodeCNFPF : PrefixInj encodeCNFPF :=
  prefixInj_encodeListPF prefixInj_encodeClausePF

def encodeSubstValPF : SubstVal → List Bool
  | .constFalse => [false, false]
  | .constTrue => [false, true]
  | .lit l => true :: encodeLitPF l

theorem prefixInj_encodeSubstValPF : PrefixInj encodeSubstValPF := by
  intro a b r1 r2 h
  cases a <;> cases b <;> dsimp [encodeSubstValPF] at h
  · injection h with _ h1; injection h1 with _ hr; exact ⟨rfl, hr⟩
  · injection h with _ h1; cases h1
  · cases h
  · injection h with _ h1; cases h1
  · injection h with _ h1; injection h1 with _ hr; exact ⟨rfl, hr⟩
  · cases h
  · cases h
  · cases h
  · injection h with _ h1
    have res := prefixInj_encodeLitPF _ _ r1 r2 h1
    rw [res.1]; exact ⟨rfl, res.2⟩

def encodeSubstPF : Subst → List Bool :=
  encodeListPF (encodePairPF encodeNatPF encodeSubstValPF)

theorem prefixInj_encodeSubstPF : PrefixInj encodeSubstPF :=
  prefixInj_encodeListPF (prefixInj_encodePairPF prefixInj_encodeNatPF prefixInj_encodeSubstValPF)

def encodeDSRStepPF : DSRStep → List Bool
  | .rup C => false :: false :: encodeClausePF C
  | .sr C σ => false :: true :: (encodeClausePF C ++ encodeSubstPF σ)
  | .del Q => true :: encodeClausePF Q

theorem prefixInj_encodeDSRStepPF : PrefixInj encodeDSRStepPF := by
  intro a b r1 r2 h
  cases a <;> cases b <;> dsimp [encodeDSRStepPF] at h
  · injection h with _ h1; injection h1 with _ h2
    have res := prefixInj_encodeClausePF _ _ r1 r2 h2
    rw [res.1]; exact ⟨rfl, res.2⟩
  · injection h with _ h1; cases h1
  · cases h
  · injection h with _ h1; cases h1
  · injection h with _ h1; injection h1 with _ h2
    rw [append_assoc_local, append_assoc_local] at h2
    have rc := prefixInj_encodeClausePF _ _ _ _ h2
    have rs := prefixInj_encodeSubstPF _ _ r1 r2 rc.2
    rw [rc.1, rs.1]; exact ⟨rfl, rs.2⟩
  · cases h
  · cases h
  · cases h
  · injection h with _ h1
    have res := prefixInj_encodeClausePF _ _ r1 r2 h1
    rw [res.1]; exact ⟨rfl, res.2⟩

def encodeERStepPF : ERStep → List Bool
  | .res C1 C2 C p =>
    false :: (encodeClausePF C1 ++ encodeClausePF C2 ++ encodeClausePF C ++ encodeNatPF p)
  | .ext x l1 l2 =>
    true :: (encodeNatPF x ++ encodeLitPF l1 ++ encodeLitPF l2)

def encodeDSRRefutationPF : List DSRStep → List Bool :=
  encodeListPF encodeDSRStepPF

theorem encodeDSRRefutationPF_injective :
    ∀ p1 p2, encodeDSRRefutationPF p1 = encodeDSRRefutationPF p2 → p1 = p2 :=
  inj_of_prefixInj (prefixInj_encodeListPF prefixInj_encodeDSRStepPF)

def encodeERInputPF (F0 : CNF) (pi : List ERStep) : List Bool :=
  encodePairPF encodeCNFPF (encodeListPF encodeERStepPF) (F0, pi)

/--
Open Problem SE1050:
Does `DSR^-` polynomially simulate `ER`? That is, is there a deterministic
polynomial-time transducer mapping every valid `ER` refutation of any CNF `F0`
to a valid `DSR^-` refutation of `F0`?
-/
def DSRMinusSimulatesER : Prop :=
  ∃ (tm : DetOutTM) (c d : Nat), ∀ (F0 : CNF) (pi_er : List ERStep),
    ValidERRefutation F0 pi_er →
    let inp := encodeERInputPF F0 pi_er
    ∃ out : List Bool,
      runDetOut tm inp (c * (inp.length ^ d + 1)) = some out ∧
      ∃ pi_dsr : List DSRStep,
        out = encodeDSRRefutationPF pi_dsr ∧
        ValidDSRMinusRefutation F0 pi_dsr

-- Non-vacuity and soundness sanity checks

theorem memLit_iff (x : Lit) : ∀ xs : Clause, memLit x xs = true ↔ x ∈ xs
  | [] => ⟨fun h => Bool.noConfusion h, fun h => nomatch h⟩
  | y :: ys => by
    dsimp [memLit]
    by_cases h : x = y
    · subst h; simp
    · simp [h, memLit_iff x ys]

theorem memClause_iff (C : Clause) : ∀ Γ : CNF, memClause C Γ = true ↔ C ∈ Γ
  | [] => ⟨fun h => Bool.noConfusion h, fun h => nomatch h⟩
  | D :: Ds => by
    dsimp [memClause]
    by_cases h : C = D
    · subst h; simp
    · simp [h, memClause_iff C Ds]

theorem hasEmptyClause_iff : ∀ Γ : CNF, hasEmptyClause Γ = true → [] ∈ Γ
  | [], h => by cases h
  | [] :: _, _ => List.Mem.head _
  | (_ :: _) :: Cs, h =>
    List.Mem.tail _ (hasEmptyClause_iff Cs (by exact h))

theorem isUnitOn_mem (l : Lit) : ∀ (C : Clause) (x : Lit),
    isUnitOn C l = true → x ∈ C → x = l := by
  intro C x hu hx
  cases C with
  | nil => cases hx
  | cons y ys =>
    dsimp [isUnitOn] at hu
    have aux : ∀ ts : Clause, ts.all (fun z => decide (z = l)) = true → x ∈ ts → x = l := by
      intro ts
      induction ts with
      | nil => intro _ hm; cases hm
      | cons z zs ih =>
        intro ha hm
        dsimp [List.all] at ha
        cases hz : decide (z = l) with
        | false => rw [hz] at ha; cases ha
        | true =>
          rw [hz] at ha
          have hzl : z = l := of_decide_eq_true hz
          cases hm with
          | head => exact hzl
          | tail _ hm' => exact ih ha hm'
    exact aux (y :: ys) hu hx

theorem unitPropConflict_sound (α : Nat → Bool) :
    ∀ Γ : CNF, (∀ C, C ∈ Γ →
      ∃ l, l ∈ C ∧ (if l.pol then α l.var else !(α l.var)) = true) →
    ¬ UnitPropConflict Γ := by
  intro Γ hSat hConf
  induction hConf with
  | empty Γ hEmp =>
    have hEmptyMem := hasEmptyClause_iff Γ hEmp
    obtain ⟨l, hl, _⟩ := hSat [] hEmptyMem
    cases hl
  | unit Γ C l hCmem hUnit _ ih =>
    have hCm := (memClause_iff C Γ).1 hCmem
    obtain ⟨l', hl'mem, hl'val⟩ := hSat C hCm
    have hl_eq : l' = l := isUnitOn_mem l C l' hUnit hl'mem
    rw [hl_eq] at hl'val
    apply ih
    intro D' hD'mem
    have memRestrict : ∀ xs : CNF, D' ∈ restrictCNF l xs →
        ∃ D, D ∈ xs ∧ restrictClause l D = some D' := by
      intro xs
      induction xs with
      | nil => intro h; cases h
      | cons E Es ihE =>
        intro h
        dsimp [restrictCNF, List.filterMap] at h
        cases hres : restrictClause l E with
        | none =>
          rw [hres] at h
          obtain ⟨D, hDm, hDr⟩ := ihE h
          exact ⟨D, List.Mem.tail _ hDm, hDr⟩
        | some E' =>
          rw [hres] at h
          cases h with
          | head => exact ⟨E, List.Mem.head _, hres⟩
          | tail _ ht =>
            obtain ⟨D, hDm, hDr⟩ := ihE ht
            exact ⟨D, List.Mem.tail _ hDm, hDr⟩
    obtain ⟨D, hDmem, hDres⟩ := memRestrict Γ hD'mem
    obtain ⟨m, hmMem, hmVal⟩ := hSat D hDmem
    dsimp [restrictClause] at hDres
    cases hml : memLit l D with
    | true => rw [hml] at hDres; cases hDres
    | false =>
      rw [hml] at hDres
      injection hDres with hD'eq
      have hm_ne_neg : m ≠ negLit l := by
        intro eqm
        subst eqm
        simp only [negLit] at hmVal
        cases hpol : l.pol <;> cases hval : α l.var <;> simp [hpol, hval] at hl'val hmVal
      have hmInD' : m ∈ D' := by
        rw [← hD'eq]
        simp [hmMem, hm_ne_neg]
      exact ⟨m, hmInD', hmVal⟩

theorem sanity_two_unit_er_and_dsr :
    let F0 : CNF := [[{ var := 0, pol := true }], [{ var := 0, pol := false }]]
    ValidERRefutation F0 [.res [{ var := 0, pol := true }] [{ var := 0, pol := false }] [] 0] ∧
    ValidDSRMinusRefutation F0 [.rup []] := by
  intro F0
  constructor
  · refine ⟨[] :: F0, ?_, by decide⟩
    refine ⟨[] :: F0, ⟨by decide, by decide, by decide, by decide, by decide, rfl⟩, rfl⟩
  · refine ⟨[] :: F0, ?_, by decide⟩
    refine ⟨[] :: F0, ⟨by decide, by decide, ?_, rfl⟩, rfl⟩
    exact UnitPropConflict.unit F0 [{ var := 0, pol := true }] { var := 0, pol := true }
      (by decide) (by decide)
      (UnitPropConflict.empty (restrictCNF { var := 0, pol := true } F0) (by decide))

theorem sanity_empty_sr_rejected (V0 : List Nat) (Γ Γ' : CNF) (σ : Subst) :
    ¬ ValidDSRMinusStep V0 Γ (.sr [] σ) Γ' := by
  intro h
  exact h.1 rfl

theorem sanity_unimplied_unit_rup_rejected :
    let F0 : CNF := [[{ var := 0, pol := true }], [{ var := 1, pol := true }]]
    ¬ ValidDSRMinusStep [0, 1] F0 (.rup [{ var := 1, pol := false }]) ([{ var := 1, pol := false }] :: F0) := by
  intro F0 h
  have hConf := h.2.2.1
  have hSat : ∀ C, C ∈ negateClause [{ var := 1, pol := false }] ++ F0 →
      ∃ l, l ∈ C ∧ (if l.pol then true else false) = true := by
    intro C hC
    dsimp [F0, negateClause, negLit] at hC
    cases hC with
    | head => exact ⟨{ var := 1, pol := true }, List.Mem.head _, rfl⟩
    | tail _ h1 =>
      cases h1 with
      | head => exact ⟨{ var := 0, pol := true }, List.Mem.head _, rfl⟩
      | tail _ h2 =>
        cases h2 with
        | head => exact ⟨{ var := 1, pol := true }, List.Mem.head _, rfl⟩
        | tail _ h3 => cases h3
  exact unitPropConflict_sound (fun _ => true) _ hSat hConf

end DriveCurated.Batch253.SE1050
