/-!
# SE1035 — Complexity of Checking Consistency of Linear Term Rewriting Rules with Minimal DFTAs

Primary source:
  Jakub Kopystiański and Jan Otop (2026),
  "Learning Tree Automata with Term Rewriting",
  IJCAI 2026 / arXiv:2605.07710v2 [cs.FL, cs.AI, cs.LO] (May 2026), Section 3.1, Section 3.2 & Section 7.
  URL: https://arxiv.org/abs/2605.07710

Verbatim open quote (`full.tex` Section 7 L1183):
  "While we have established several complexity bounds, the complexity of checking consistency
   of linear rules remains an open problem."

Immediately following sentence (`full.tex` L1185):
  "Beyond theoretical refinements, we aim to explore broader applications of this framework."

Also stated explicitly in Section 3.1 (`full.tex` L576–577) and Section 3.2 (`full.tex` L699):
  "Therefore, a natural question is what is the complexity of checking consistency of rules
   $l \to r$, in which both terms are linear. We leave this as an \emph{open problem} and
   propose a simple heuristic."
  "When $l,r$ are both linear terms, the complexity of checking consistency of $l \to r$ is left open."

Formalization notes:
  - Zero-import standalone Lean 4 `v4.36.0` formalization.
  - Fixes Batch 248 `Domain4_SoftwarePL.lean`'s fatal encoding omission (`encodeLinearTRSConsistencyInstance`
    omitted `A.delta` completely, collapsing distinct transition tables to identical bitstrings) and
    fixes arity-unconstrained transitions.
  - Models a ranked signature `sigArity` with at least one constant symbol, a concrete minimal
    bottom-up deterministic finite tree automaton (`DFTA`) with explicit transition table
    `deltaRows` indexed by `tupleIdx` over `Q^arity(f)`, linear rewrite rules `lhs -> rhs`, and
    the exact context-preservation consistency semantics `LinearTRSConsistent` (`c[σ(l)] ∈ L(A) ↔ c[σ(r)] ∈ L(A)`
    for all contexts `c` and ground substitutions `σ`).
  - Uses concrete prefix-free injective binary encodings (`encodeSE1035Inst`, proved injective in
    `encodeSE1035Inst_injective`) and deterministic polynomial-time Turing machine decidability (`InP`).
  - Sanity proofs verify `encodeSE1035Inst_injective`, a valid minimal 2-state DFTA positive witness
    (`se1035_sanity_yes`), and a negative inconsistency witness (`se1035_sanity_no`).
-/

namespace DriveCurated.Batch248.SE1035

/-! ### Standalone Deterministic Turing Machine Model and `P` -/

abbrev Language := List Bool → Prop

abbrev Cell := Option Bool

inductive Dir where
  | left | stay | right
  deriving DecidableEq, Repr

structure Tape where
  left : List Cell
  head : Cell
  right : List Cell
  deriving DecidableEq, Repr

def Tape.init : List Bool → Tape
  | [] => { left := [], head := none, right := [] }
  | b :: bs => { left := [], head := some b, right := bs.map some }

def Tape.move (t : Tape) (wr : Cell) : Dir → Tape
  | .stay => { t with head := wr }
  | .left =>
      match t.left with
      | [] => { left := [], head := none, right := wr :: t.right }
      | c :: cs => { left := cs, head := c, right := wr :: t.right }
  | .right =>
      match t.right with
      | [] => { left := wr :: t.left, head := none, right := [] }
      | c :: cs => { left := wr :: t.left, head := c, right := cs }

inductive DetAction (q : Nat) where
  | step (next : Fin (q + 1)) (wr : Cell) (d : Dir)
  | halt (acc : Bool)
  deriving DecidableEq, Repr

structure DetTM (q : Nat) where
  step : Fin (q + 1) → Cell → DetAction q

def runDetSteps {q : Nat} (M : DetTM q) (x : List Bool) (steps : Nat) : Option Bool :=
  let rec loop (k : Nat) (st : Fin (q + 1)) (t : Tape) : Option Bool :=
    match k with
    | 0 => none
    | k' + 1 =>
        match M.step st t.head with
        | .halt acc => some acc
        | .step next wr d => loop k' next (t.move wr d)
  loop steps ⟨0, Nat.zero_lt_succ q⟩ (Tape.init x)

def InP (L : Language) : Prop :=
  ∃ (q c d : Nat) (M : DetTM q), 1 ≤ c ∧ 1 ≤ d ∧
    ∀ x : List Bool,
      let steps := c * (x.length + 1) ^ d
      (L x → runDetSteps M x steps = some true) ∧
      (¬ L x → runDetSteps M x steps = some false)

/-! ### Prefix-Free Injective Binary Encodings -/

def PrefixInj {α : Type} (enc : α → List Bool) : Prop :=
  ∀ a b : α, ∀ r₁ r₂ : List Bool, enc a ++ r₁ = enc b ++ r₂ → a = b ∧ r₁ = r₂

def encodeNatPF : Nat → List Bool
  | 0 => [true]
  | n + 1 => false :: ((n + 1) % 2 == 1) :: encodeNatPF ((n + 1) / 2)
decreasing_by omega

def decodeNatPF : List Bool → Option (Nat × List Bool)
  | true :: rest => some (0, rest)
  | false :: b :: rest =>
      match decodeNatPF rest with
      | some (q, tail) => some (2 * q + (if b then 1 else 0), tail)
      | none => none
  | _ => none

theorem decodeNatPF_encodeNatPF (k : Nat) (rest : List Bool) :
    decodeNatPF (encodeNatPF k ++ rest) = some (k, rest) := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    cases k with
    | zero => simp [encodeNatPF, decodeNatPF]
    | succ n =>
        have ihm := ih ((n + 1) / 2) (by omega)
        have heq : encodeNatPF (n + 1) ++ rest =
            false :: ((n + 1) % 2 == 1) :: (encodeNatPF ((n + 1) / 2) ++ rest) := by
          rw [encodeNatPF]
          rfl
        rw [heq, decodeNatPF, ihm]
        dsimp only
        by_cases hmod : (n + 1) % 2 = 1
        · rw [hmod]
          have hb : (if (1 == 1 : Bool) then (1 : Nat) else 0) = 1 := by decide
          rw [hb]
          exact congrArg (fun x => some (x, rest)) (by omega)
        · have hmod0 : (n + 1) % 2 = 0 := by omega
          rw [hmod0]
          have hb : (if (0 == 1 : Bool) then (1 : Nat) else 0) = 0 := by decide
          rw [hb]
          exact congrArg (fun x => some (x, rest)) (by omega)

theorem prefixInj_encodeNatPF : PrefixInj encodeNatPF := by
  intro a b r₁ r₂ h
  have ha := congrArg decodeNatPF h
  rw [decodeNatPF_encodeNatPF a r₁, decodeNatPF_encodeNatPF b r₂] at ha
  injection ha with hpair
  injection hpair with hnum htail
  exact ⟨hnum, htail⟩

def encodeBoolPF (b : Bool) : List Bool := [b]

theorem prefixInj_encodeBoolPF : PrefixInj encodeBoolPF := by
  intro a b r₁ r₂ h
  dsimp only [encodeBoolPF] at h
  injection h with hab hr
  exact ⟨hab, hr⟩

def encodeListPF {α : Type} (enc : α → List Bool) : List α → List Bool
  | [] => [false]
  | x :: xs => true :: (enc x ++ encodeListPF enc xs)

theorem prefixInj_encodeListPF {α : Type} {enc : α → List Bool} (h : PrefixInj enc) :
    PrefixInj (encodeListPF enc) := by
  intro xs ys r₁ r₂ heq
  induction xs generalizing ys r₁ r₂ with
  | nil =>
      cases ys with
      | nil =>
          dsimp only [encodeListPF] at heq
          injection heq with _ hr
          exact ⟨rfl, hr⟩
      | cons _ _ =>
          dsimp only [encodeListPF] at heq
          cases heq
  | cons x xs ih =>
      cases ys with
      | nil =>
          dsimp only [encodeListPF] at heq
          cases heq
      | cons y ys =>
          dsimp only [encodeListPF] at heq
          injection heq with _ htail
          change enc x ++ encodeListPF enc xs ++ r₁ = enc y ++ encodeListPF enc ys ++ r₂ at htail
          rw [List.append_assoc, List.append_assoc] at htail
          obtain ⟨rfl, hrest⟩ := h x y _ _ htail
          obtain ⟨rfl, hr⟩ := ih ys r₁ r₂ hrest
          exact ⟨rfl, hr⟩

/-! ### Ranked Signatures, Terms, Linear Rules, and Minimal DFTAs -/

def allBool : List Bool → Bool
  | [] => true
  | b :: bs => b && allBool bs

def nthNat : List Nat → Nat → Nat
  | [], _ => 0
  | x :: _, 0 => x
  | _ :: xs, k + 1 => nthNat xs k

def nthBool : List Bool → Nat → Bool
  | [], _ => false
  | x :: _, 0 => x
  | _ :: xs, k + 1 => nthBool xs k

def nthRow : List (List Nat) → Nat → List Nat
  | [], _ => []
  | r :: _, 0 => r
  | _ :: rs, k + 1 => nthRow rs k

def memNat : Nat → List Nat → Bool
  | _, [] => false
  | x, y :: ys => (x == y) || memNat x ys

def nodupNat : List Nat → Bool
  | [] => true
  | x :: xs => (!memNat x xs) && nodupNat xs

inductive Term where
  | var (v : Nat)
  | app (f : Nat) (args : List Term)

mutual
  def wfTerm (arity : List Nat) : Term → Bool
    | .var _ => true
    | .app f args =>
        decide (f < arity.length) &&
        decide (args.length = nthNat arity f) &&
        wfTermList arity args

  def wfTermList (arity : List Nat) : List Term → Bool
    | [] => true
    | t :: ts => wfTerm arity t && wfTermList arity ts
end

mutual
  def varsTerm : Term → List Nat
    | .var v => [v]
    | .app _ args => varsTermList args

  def varsTermList : List Term → List Nat
    | [] => []
    | t :: ts => varsTerm t ++ varsTermList ts
end

def isGroundTerm (t : Term) : Bool :=
  (varsTerm t).isEmpty

def isLinearTerm (t : Term) : Bool :=
  nodupNat (varsTerm t)

def isContextTerm (arity : List Nat) (c : Term) : Bool :=
  wfTerm arity c && (varsTerm c == [0])

mutual
  def substTerm (sigma : Nat → Term) : Term → Term
    | .var v => sigma v
    | .app f args => .app f (substTermList sigma args)

  def substTermList (sigma : Nat → Term) : List Term → List Term
    | [] => []
    | t :: ts => substTerm sigma t :: substTermList sigma ts
end

def plugContext (c t : Term) : Term :=
  substTerm (fun v => if v == 0 then t else .var v) c

structure LinearRule where
  lhs : Term
  rhs : Term

def validLinearRule (arity : List Nat) (r : LinearRule) : Bool :=
  wfTerm arity r.lhs && isLinearTerm r.lhs &&
  wfTerm arity r.rhs && isLinearTerm r.rhs

def allValidRules (arity : List Nat) : List LinearRule → Bool
  | [] => true
  | r :: rs => validLinearRule arity r && allValidRules arity rs

structure DFTA where
  sigArity : List Nat
  numStates : Nat
  accept : List Bool
  deltaRows : List (List Nat)
  deriving DecidableEq, Repr

def hasConstant : List Nat → Bool
  | [] => false
  | k :: ks => (k == 0) || hasConstant ks

def validDeltaRows (Q : Nat) : List Nat → List (List Nat) → Bool
  | [], [] => true
  | k :: ks, row :: rows =>
      decide (row.length = Q ^ k) &&
      allBool (row.map (fun q => decide (q < Q))) &&
      validDeltaRows Q ks rows
  | _, _ => false

def validDFTA (A : DFTA) : Bool :=
  decide (1 ≤ A.sigArity.length) &&
  hasConstant A.sigArity &&
  decide (1 ≤ A.numStates) &&
  decide (A.accept.length = A.numStates) &&
  decide (A.deltaRows.length = A.sigArity.length) &&
  validDeltaRows A.numStates A.sigArity A.deltaRows

def tupleIdx (Q : Nat) : List Nat → Nat
  | [] => 0
  | q :: qs => q + Q * tupleIdx Q qs

def stepDFTA (A : DFTA) (f : Nat) (qs : List Nat) : Nat :=
  nthNat (nthRow A.deltaRows f) (tupleIdx A.numStates qs)

mutual
  def evalEnvDFTA (A : DFTA) (env : Nat → Nat) : Term → Nat
    | .var v => env v
    | .app f args => stepDFTA A f (evalEnvListDFTA A env args)

  def evalEnvListDFTA (A : DFTA) (env : Nat → Nat) : List Term → List Nat
    | [] => []
    | t :: ts => evalEnvDFTA A env t :: evalEnvListDFTA A env ts
end

def evalGroundDFTA (A : DFTA) (t : Term) : Nat :=
  evalEnvDFTA A (fun _ => 0) t

def acceptsGroundDFTA (A : DFTA) (t : Term) : Bool :=
  nthBool A.accept (evalGroundDFTA A t)

def IsMinimalDFTA (A : DFTA) : Prop :=
  (∀ q : Nat, q < A.numStates →
    ∃ t : Term, wfTerm A.sigArity t = true ∧ isGroundTerm t = true ∧ evalGroundDFTA A t = q) ∧
  (∀ q₁ q₂ : Nat, q₁ < A.numStates → q₂ < A.numStates → q₁ ≠ q₂ →
    ∃ c : Term, isContextTerm A.sigArity c = true ∧
      nthBool A.accept (evalEnvDFTA A (fun _ => q₁) c) ≠
      nthBool A.accept (evalEnvDFTA A (fun _ => q₂) c))

def LinearTRSConsistent (A : DFTA) (R : List LinearRule) : Prop :=
  ∀ r ∈ R, ∀ sigma : Nat → Term,
    (∀ v : Nat, wfTerm A.sigArity (sigma v) = true ∧ isGroundTerm (sigma v) = true) →
    ∀ c : Term, isContextTerm A.sigArity c = true →
      (acceptsGroundDFTA A (plugContext c (substTerm sigma r.lhs)) = true ↔
       acceptsGroundDFTA A (plugContext c (substTerm sigma r.rhs)) = true)

/-! ### Prefix-Free Encoding of `(A, R)` and Injectivity Proof -/

mutual
  def encodeTermPF : Term → List Bool
    | .var v => false :: encodeNatPF v
    | .app f args => true :: encodeNatPF f ++ encodeTermListPF args

  def encodeTermListPF : List Term → List Bool
    | [] => [false]
    | t :: ts => true :: (encodeTermPF t ++ encodeTermListPF ts)
end

mutual
  def termSize : Term → Nat
    | .var _ => 1
    | .app _ args => 1 + termListSize args

  def termListSize : List Term → Nat
    | [] => 1
    | t :: ts => 1 + termSize t + termListSize ts
end

theorem termSize_pos (t : Term) : 1 ≤ termSize t := by
  cases t <;> simp [termSize] <;> omega

theorem termListSize_pos (ts : List Term) : 1 ≤ termListSize ts := by
  cases ts <;> simp [termListSize] <;> omega

mutual
  def decodeTermFuel : Nat → List Bool → Option (Term × List Bool)
    | 0, _ => none
    | _ + 1, false :: rest =>
        match decodeNatPF rest with
        | some (v, tail) => some (.var v, tail)
        | none => none
    | fuel + 1, true :: rest =>
        match decodeNatPF rest with
        | some (f, tail₁) =>
            match decodeTermListFuel fuel tail₁ with
            | some (args, tail₂) => some (.app f args, tail₂)
            | none => none
        | none => none
    | _ + 1, [] => none

  def decodeTermListFuel : Nat → List Bool → Option (List Term × List Bool)
    | 0, _ => none
    | _ + 1, false :: rest => some ([], rest)
    | fuel + 1, true :: rest =>
        match decodeTermFuel fuel rest with
        | some (t, tail₁) =>
            match decodeTermListFuel fuel tail₁ with
            | some (ts, tail₂) => some (t :: ts, tail₂)
            | none => none
        | none => none
    | _ + 1, [] => none
end

theorem decodeTerm_encodeTerm_aux (fuel : Nat) :
    (∀ (t : Term) (rest : List Bool), termSize t ≤ fuel →
      decodeTermFuel fuel (encodeTermPF t ++ rest) = some (t, rest)) ∧
    (∀ (ts : List Term) (rest : List Bool), termListSize ts ≤ fuel →
      decodeTermListFuel fuel (encodeTermListPF ts ++ rest) = some (ts, rest)) := by
  induction fuel with
  | zero =>
      constructor
      · intro t _ h; have := termSize_pos t; omega
      · intro ts _ h; have := termListSize_pos ts; omega
  | succ n ih =>
      constructor
      · intro t rest hsz
        cases t with
        | var v =>
            have heq : encodeTermPF (.var v) ++ rest = false :: (encodeNatPF v ++ rest) := rfl
            rw [heq]
            change (match decodeNatPF (encodeNatPF v ++ rest) with
              | some (v', tail) => some (Term.var v', tail)
              | none => none) = some (Term.var v, rest)
            rw [decodeNatPF_encodeNatPF]
        | app f args =>
            have hle : termListSize args ≤ n := by
              dsimp only [termSize] at hsz
              omega
            have heq : encodeTermPF (.app f args) ++ rest =
                true :: (encodeNatPF f ++ (encodeTermListPF args ++ rest)) := by
              change true :: (encodeNatPF f ++ encodeTermListPF args) ++ rest = _
              rw [List.cons_append, List.append_assoc]
            rw [heq]
            change (match decodeNatPF (encodeNatPF f ++ (encodeTermListPF args ++ rest)) with
              | some (f', tail₁) =>
                  match decodeTermListFuel n tail₁ with
                  | some (args', tail₂) => some (Term.app f' args', tail₂)
                  | none => none
              | none => none) = some (Term.app f args, rest)
            rw [decodeNatPF_encodeNatPF]
            dsimp only
            rw [ih.2 args rest hle]
      · intro ts rest hsz
        cases ts with
        | nil =>
            have heq : encodeTermListPF [] ++ rest = false :: rest := rfl
            rw [heq]
            rfl
        | cons t ts' =>
            have hle1 : termSize t ≤ n := by
              dsimp only [termListSize] at hsz
              omega
            have hle2 : termListSize ts' ≤ n := by
              dsimp only [termListSize] at hsz
              omega
            have heq : encodeTermListPF (t :: ts') ++ rest =
                true :: (encodeTermPF t ++ (encodeTermListPF ts' ++ rest)) := by
              change true :: (encodeTermPF t ++ encodeTermListPF ts') ++ rest = _
              rw [List.cons_append, List.append_assoc]
            rw [heq]
            change (match decodeTermFuel n (encodeTermPF t ++ (encodeTermListPF ts' ++ rest)) with
              | some (t', tail₁) =>
                  match decodeTermListFuel n tail₁ with
                  | some (ts'', tail₂) => some (t' :: ts'', tail₂)
                  | none => none
              | none => none) = some (t :: ts', rest)
            rw [ih.1 t (encodeTermListPF ts' ++ rest) hle1]
            dsimp only
            rw [ih.2 ts' rest hle2]

theorem prefixInj_encodeTermPF : PrefixInj encodeTermPF := by
  intro a b r₁ r₂ heq
  let N := max (termSize a) (termSize b)
  have h1 := (decodeTerm_encodeTerm_aux N).1 a r₁ (Nat.le_max_left _ _)
  have h2 := (decodeTerm_encodeTerm_aux N).1 b r₂ (Nat.le_max_right _ _)
  have hd := congrArg (decodeTermFuel N) heq
  rw [h1, h2] at hd
  injection hd with hpair
  injection hpair with ht hr
  exact ⟨ht, hr⟩

def encodeLinearRulePF (r : LinearRule) : List Bool :=
  encodeTermPF r.lhs ++ encodeTermPF r.rhs

theorem prefixInj_encodeLinearRulePF : PrefixInj encodeLinearRulePF := by
  intro a b r₁ r₂ heq
  rcases a with ⟨la, ra⟩
  rcases b with ⟨lb, rb⟩
  dsimp only [encodeLinearRulePF] at heq
  rw [List.append_assoc, List.append_assoc] at heq
  obtain ⟨rfl, h1⟩ := prefixInj_encodeTermPF la lb _ _ heq
  obtain ⟨rfl, h2⟩ := prefixInj_encodeTermPF ra rb r₁ r₂ h1
  exact ⟨rfl, h2⟩

def encodeDFTA (A : DFTA) : List Bool :=
  encodeListPF encodeNatPF A.sigArity ++
  encodeNatPF A.numStates ++
  encodeListPF encodeBoolPF A.accept ++
  encodeListPF (encodeListPF encodeNatPF) A.deltaRows

theorem prefixInj_encodeDFTA : PrefixInj encodeDFTA := by
  intro a b r₁ r₂ heq
  rcases a with ⟨sa, qa, aa, da⟩
  rcases b with ⟨sb, qb, ab, db⟩
  dsimp only [encodeDFTA] at heq
  rw [List.append_assoc, List.append_assoc, List.append_assoc] at heq
  rw [List.append_assoc, List.append_assoc, List.append_assoc] at heq
  obtain ⟨rfl, h1⟩ := prefixInj_encodeListPF prefixInj_encodeNatPF sa sb _ _ heq
  obtain ⟨rfl, h2⟩ := prefixInj_encodeNatPF qa qb _ _ h1
  obtain ⟨rfl, h3⟩ := prefixInj_encodeListPF prefixInj_encodeBoolPF aa ab _ _ h2
  obtain ⟨rfl, h4⟩ := prefixInj_encodeListPF (prefixInj_encodeListPF prefixInj_encodeNatPF) da db r₁ r₂ h3
  exact ⟨rfl, h4⟩

def encodeSE1035Inst (A : DFTA) (R : List LinearRule) : List Bool :=
  encodeDFTA A ++ encodeListPF encodeLinearRulePF R

theorem encodeSE1035Inst_injective :
    ∀ A₁ A₂ R₁ R₂, encodeSE1035Inst A₁ R₁ = encodeSE1035Inst A₂ R₂ → A₁ = A₂ ∧ R₁ = R₂ := by
  intro A₁ A₂ R₁ R₂ heq
  have heq' : encodeSE1035Inst A₁ R₁ ++ [] = encodeSE1035Inst A₂ R₂ ++ [] := by
    rw [List.append_nil, List.append_nil]
    exact heq
  dsimp only [encodeSE1035Inst] at heq'
  rw [List.append_assoc, List.append_assoc] at heq'
  obtain ⟨rfl, hrest⟩ := prefixInj_encodeDFTA A₁ A₂ _ _ heq'
  obtain ⟨rfl, _⟩ := prefixInj_encodeListPF prefixInj_encodeLinearRulePF R₁ R₂ [] [] hrest
  exact ⟨rfl, rfl⟩

def LinearTRSConsistencyLang (x : List Bool) : Prop :=
  ∃ (A : DFTA) (R : List LinearRule),
    validDFTA A = true ∧
    IsMinimalDFTA A ∧
    allValidRules A.sigArity R = true ∧
    encodeSE1035Inst A R = x ∧
    LinearTRSConsistent A R

/--
**SE1035 (`arXiv:2605.07710v2`, Sections 3.1, 3.2 & 7):**
Is checking full consistency of a finite set of linear term rewriting rules `l → r` with the
language of a minimal deterministic finite tree automaton `A` decidable in deterministic
polynomial time (`P`)?
-/
def LinearTRSConsistencyInP : Prop :=
  InP LinearTRSConsistencyLang

/-! ### Non-Vacuity Sanity Witnesses -/

private def parityDFTA : DFTA :=
  { sigArity := [0, 1]
    numStates := 2
    accept := [false, true]
    deltaRows := [[0], [1, 0]] }

private def constTerm : Term := .app 0 []
private def flipConstTerm : Term := .app 1 [.app 0 []]
private def flipVarTerm : Term := .app 1 [.var 0]

private theorem parityDFTA_minimal : IsMinimalDFTA parityDFTA := by
  constructor
  · intro q hq
    have hcases : q = 0 ∨ q = 1 := by
      dsimp only [parityDFTA] at hq
      omega
    rcases hcases with rfl | rfl
    · exact ⟨constTerm, rfl, rfl, rfl⟩
    · exact ⟨flipConstTerm, rfl, rfl, rfl⟩
  · intro q₁ q₂ h1 h2 hne
    dsimp only [parityDFTA] at h1 h2
    refine ⟨.var 0, rfl, ?_⟩
    have hq1 : q₁ = 0 ∨ q₁ = 1 := by omega
    have hq2 : q₂ = 0 ∨ q₂ = 1 := by omega
    rcases hq1 with rfl | rfl <;> rcases hq2 with rfl | rfl
    · exact absurd rfl hne
    · intro hfalse; cases hfalse
    · intro hfalse; cases hfalse
    · exact absurd rfl hne

private def idLinearRule : LinearRule :=
  { lhs := flipVarTerm, rhs := flipVarTerm }

private def flipToConstRule : LinearRule :=
  { lhs := flipVarTerm, rhs := constTerm }

/-- Sanity witness 1 (YES): `parityDFTA` is valid, minimal, and consistent with `f(X) -> f(X)`. -/
theorem se1035_sanity_yes :
    validDFTA parityDFTA = true ∧
    IsMinimalDFTA parityDFTA ∧
    allValidRules parityDFTA.sigArity [idLinearRule] = true ∧
    LinearTRSConsistent parityDFTA [idLinearRule] := by
  refine ⟨rfl, parityDFTA_minimal, rfl, ?_⟩
  intro r hr sigma _ c _
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  subst hr
  exact Iff.rfl

/-- Sanity witness 2 (NO): `parityDFTA` is NOT consistent with `f(X) -> a` (`σ(X) = a`, context `X`). -/
theorem se1035_sanity_no :
    validDFTA parityDFTA = true ∧
    IsMinimalDFTA parityDFTA ∧
    allValidRules parityDFTA.sigArity [flipToConstRule] = true ∧
    ¬ LinearTRSConsistent parityDFTA [flipToConstRule] := by
  refine ⟨rfl, parityDFTA_minimal, rfl, ?_⟩
  intro hcons
  have hiff := hcons flipToConstRule (by simp) (fun _ => constTerm)
    (fun _ => ⟨rfl, rfl⟩) (.var 0) rfl
  have hl : acceptsGroundDFTA parityDFTA
      (plugContext (.var 0) (substTerm (fun _ => constTerm) flipToConstRule.lhs)) = true := rfl
  have hr : acceptsGroundDFTA parityDFTA
      (plugContext (.var 0) (substTerm (fun _ => constTerm) flipToConstRule.rhs)) = false := rfl
  have htrue := hiff.mp hl
  rw [hr] at htrue
  cases htrue

end DriveCurated.Batch248.SE1035
