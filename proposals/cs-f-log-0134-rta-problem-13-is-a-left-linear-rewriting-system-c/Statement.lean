/-
Boundless Curated (literature; Curated Formal Open Problems (Drive), B121db-SE655): is every
left-linear term rewriting system confluent when, for every critical pair `t ≈ s`, either
`s →= t` or `t →= s` (RTA open problem #13, Lévy 1991, the "last case")?

Source (RTA List of Open Problems #13, originator Jean-Jacques Lévy, April 1991): with critical
pairs written `t ≈ s` where `t = u[rσ] ← u[lσ] = gτ → dτ = s` for rules `l → r` and `g → d`,
"What if for every critical pair t ≈ s, either s →= t or t →= s? In the last case, especially, a
confluence proof would be interesting". Huet (1980) proved confluence when every critical pair
satisfies `t →|| s`; Oyamaguchi–Ohta (RTA 1997), Okui (RTA 1998) and Hirokawa–Nagele–van
Oostrom–Oyamaguchi (arXiv:1905.11733) give further criteria, none of which covers this case.

What `Goal` states: the conjectured positive answer. Every finite left-linear TRS whose critical
pairs `(t, s)` all satisfy `s →= t ∨ t →= s` (`→=` the reflexive closure of one-step
rewriting) is confluent on well-formed terms. A counterexample would refute `Goal`.

Formalisation choices:
* First-order terms over variables `Nat` and function symbols `Nat` with an arity map; rules are
  valid (well-formed sides, non-variable left-hand side, right-hand variables occur on the left).
* Critical pairs: two rules, renamed apart by injective renamings so that their variables are
  disjoint, a non-variable position `p` of the outer left-hand side `l₂'`, and a most general
  unifier `μ` of `l₂'|_p` and `l₁'`; the trivial overlap of a rule with itself at the root is
  excluded. As on the RTA page, `t = (l₂'[r₁']_p)μ` is the inner result and `s = r₂'μ` the
  outer one (the condition is symmetric in `t, s` anyway).
* Rewriting uses well-formed substitutions; confluence is required from well-formed terms.
-/

namespace Boundless.Problems.Curated.LeftLinearMixedCriticalPairsConfluence

/-- Reflexive-transitive closure of a relation. -/
inductive ReflTrans {α : Type} (R : α → α → Prop) : α → α → Prop where
  | refl (a : α) : ReflTrans R a a
  | step {a b c : α} : R a b → ReflTrans R b c → ReflTrans R a c

/-- The list has no repeated entries. -/
def ListNodup : List Nat → Prop
  | [] => True
  | x :: xs => x ∉ xs ∧ ListNodup xs

mutual
  /-- First-order terms: variables and applications of a function symbol to arguments. -/
  inductive Term where
    | var (v : Nat)
    | app (f : Nat) (args : TermList)

  /-- Argument lists. -/
  inductive TermList where
    | nil
    | cons (hd : Term) (tl : TermList)
end

/-- Length of an argument list. -/
def TermList.len : TermList → Nat
  | .nil => 0
  | .cons _ tl => tl.len + 1

mutual
  /-- Every symbol is applied to as many arguments as its arity. -/
  def Term.wf (arity : Nat → Nat) : Term → Prop
    | .var _ => True
    | .app f args => args.len = arity f ∧ TermList.wf arity args

  def TermList.wf (arity : Nat → Nat) : TermList → Prop
    | .nil => True
    | .cons hd tl => Term.wf arity hd ∧ TermList.wf arity tl
end

mutual
  /-- Variable occurrences, with multiplicity. -/
  def Term.vars : Term → List Nat
    | .var v => [v]
    | .app _ args => TermList.vars args

  def TermList.vars : TermList → List Nat
    | .nil => []
    | .cons hd tl => Term.vars hd ++ TermList.vars tl
end

/-- No variable occurs twice. -/
def Term.IsLinear (t : Term) : Prop := ListNodup t.vars

/-- The term is not a variable. -/
def Term.IsNonVar : Term → Prop
  | .var _ => False
  | .app _ _ => True

mutual
  /-- Simultaneous substitution. -/
  def Term.subst (σ : Nat → Term) : Term → Term
    | .var v => σ v
    | .app f args => .app f (TermList.subst σ args)

  def TermList.subst (σ : Nat → Term) : TermList → TermList
    | .nil => .nil
    | .cons hd tl => .cons (Term.subst σ hd) (TermList.subst σ tl)
end

/-- Variable renaming. -/
def rename (ρ : Nat → Nat) (t : Term) : Term := t.subst fun v => .var (ρ v)

/-- The `i`-th argument. -/
def TermList.get? : TermList → Nat → Option Term
  | .nil, _ => none
  | .cons hd _, 0 => some hd
  | .cons _ tl, i + 1 => tl.get? i

/-- Replace the `i`-th argument. -/
def TermList.set : TermList → Nat → Term → TermList
  | .nil, _, _ => .nil
  | .cons _ tl, 0, u => .cons u tl
  | .cons hd tl, i + 1, u => .cons hd (tl.set i u)

/-- Subterm at a position (the empty position is the root). -/
def Term.atPos? : Term → List Nat → Option Term
  | t, [] => some t
  | .var _, _ :: _ => none
  | .app _ args, i :: rest =>
      match args.get? i with
      | none => none
      | some sub => sub.atPos? rest

/-- Replace the subterm at a position. -/
def Term.replaceAt : Term → List Nat → Term → Term
  | _, [], u => u
  | .var v, _ :: _, _ => .var v
  | .app f args, i :: rest, u =>
      match args.get? i with
      | none => .app f args
      | some sub => .app f (args.set i (sub.replaceAt rest u))

/-- A rewrite rule `lhs → rhs`. -/
structure Rule where
  lhs : Term
  rhs : Term

/-- Well-formed sides, non-variable left-hand side, right-hand variables occur on the left. -/
def Rule.Valid (arity : Nat → Nat) (r : Rule) : Prop :=
  r.lhs.wf arity ∧ r.rhs.wf arity ∧ r.lhs.IsNonVar ∧ ∀ v, v ∈ r.rhs.vars → v ∈ r.lhs.vars

/-- A finite TRS over a ranked signature. -/
structure TRS where
  arity : Nat → Nat
  rules : List Rule
  valid : ∀ r, r ∈ rules → r.Valid arity

/-- Every left-hand side is linear. -/
def TRS.IsLeftLinear (R : TRS) : Prop := ∀ r, r ∈ R.rules → r.lhs.IsLinear

/-- Every substituted term is well formed. -/
def SubstWF (arity : Nat → Nat) (σ : Nat → Term) : Prop := ∀ v, (σ v).wf arity

/-- One rewrite step `t → u`. -/
def Step (R : TRS) (t u : Term) : Prop :=
  ∃ r, r ∈ R.rules ∧ ∃ (p : List Nat) (σ : Nat → Term),
    SubstWF R.arity σ ∧ t.atPos? p = some (r.lhs.subst σ) ∧ u = t.replaceAt p (r.rhs.subst σ)

/-- Reflexive closure `t →= u`. -/
def StepRefl (R : TRS) (t u : Term) : Prop := t = u ∨ Step R t u

/-- Many-step rewriting `t →* u`. -/
def Steps (R : TRS) : Term → Term → Prop := ReflTrans (Step R)

/-- `μ` is a most general unifier of `a` and `b`. -/
def IsMGU (arity : Nat → Nat) (a b : Term) (μ : Nat → Term) : Prop :=
  SubstWF arity μ ∧ a.subst μ = b.subst μ ∧
  ∀ θ : Nat → Term, SubstWF arity θ → a.subst θ = b.subst θ →
    ∃ δ : Nat → Term, SubstWF arity δ ∧ ∀ v, θ v = (μ v).subst δ

/-- `(t, s)` is a critical pair: `t` the inner result, `s` the outer (root) result. -/
def IsCriticalPair (R : TRS) (t s : Term) : Prop :=
  ∃ r₁ r₂, r₁ ∈ R.rules ∧ r₂ ∈ R.rules ∧
    ∃ (ρ₁ ρ₂ : Nat → Nat) (p : List Nat) (sub : Term) (μ : Nat → Term),
      (∀ x y, ρ₁ x = ρ₁ y → x = y) ∧
      (∀ x y, ρ₂ x = ρ₂ y → x = y) ∧
      (∀ v, v ∈ (rename ρ₁ r₁.lhs).vars → v ∉ (rename ρ₂ r₂.lhs).vars) ∧
      ¬ (r₁ = r₂ ∧ p = []) ∧
      (rename ρ₂ r₂.lhs).atPos? p = some sub ∧
      sub.IsNonVar ∧
      IsMGU R.arity sub (rename ρ₁ r₁.lhs) μ ∧
      t = ((rename ρ₂ r₂.lhs).replaceAt p (rename ρ₁ r₁.rhs)).subst μ ∧
      s = (rename ρ₂ r₂.rhs).subst μ

/-- Confluence on well-formed terms. -/
def Confluent (R : TRS) : Prop :=
  ∀ a b c : Term, a.wf R.arity → Steps R a b → Steps R a c →
    ∃ d, Steps R b d ∧ Steps R c d

/-- RTA open problem #13 (last case), conjectured positive answer. -/
def Goal : Prop :=
  ∀ R : TRS, R.IsLeftLinear →
    (∀ t s : Term, IsCriticalPair R t s → StepRefl R s t ∨ StepRefl R t s) →
    Confluent R

end Boundless.Problems.Curated.LeftLinearMixedCriticalPairsConfluence
