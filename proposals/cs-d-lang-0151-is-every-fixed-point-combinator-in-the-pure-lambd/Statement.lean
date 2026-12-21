/-
Boundless Curated (literature; Curated Formal Open Problems (Drive), B127db-SE675): is every
fixed-point combinator in the pure untyped λ-calculus a *least* fixed-point combinator with respect
to Helfer's operational β-normal-form preorder?

Source: Joseph Helfer, "Y is a least fixed point combinator" (arXiv:2504.19379, April 2025),
Section 4: "In fact, in light of [Bar84, Theorem 19.3.4], it is plausible that every fixed point
combinator is a least fixed point combinator." Helfer proves this for Curry's `Y` and sketches it
for Turing's `Θ`; the general statement is conjectural.

What `Goal` states: for every term `T`, if `T` is a fixed-point combinator then `T` is a least
fixed-point combinator — i.e. for all closed `F, M` with `F M ≈_β M`, the term `T F` is below `M`
in the preorder `≤_β` (`T F` agreeing with `M` on every β-normal form it produces on closed inputs).

Modelling choices and caveats (carried into the README):
* Terms are de Bruijn terms (canonical α-quotient); β-substitution `subst 0 arg body` is exact.
* `≤_β` here uses the β preorder only (β-normal forms under →_β). Helfer's paper states the preorder
  for R ∈ {β, βη}; the βη variant is not captured here.
* `LeBeta` and the fixed-point definitions quantify the test argument `M` over CLOSED terms. Helfer's
  informal statement speaks of "all λ-terms M"; the closed-term reading is used here. These two
  deviations from the paper are the stated modelling choices.
-/

namespace Boundless.Problems.Curated.EveryFixedPointCombinatorLeast

/-- Pure untyped lambda-calculus terms in de Bruijn index representation
    (canonically quotiented by α-equivalence). -/
inductive Term where
  | var (n : Nat)
  | app (t u : Term)
  | abs (body : Term)
  deriving DecidableEq, Repr

/-- Shift all free de Bruijn indices `≥ c` up by `d`. -/
def shiftUp (d c : Nat) : Term → Term
  | .var n => if n < c then .var n else .var (n + d)
  | .app t u => .app (shiftUp d c t) (shiftUp d c u)
  | .abs body => .abs (shiftUp d (c + 1) body)

/-- Capture-avoiding substitution of `s` for de Bruijn index `j`, decrementing
    all free indices strictly above `j` (so `subst 0 arg body` is exact β-substitution). -/
def subst (j : Nat) (s : Term) : Term → Term
  | .var n =>
    if n < j then .var n
    else if n = j then shiftUp j 0 s
    else .var (n - 1)
  | .app t u => .app (subst j s t) (subst j s u)
  | .abs body => .abs (subst (j + 1) s body)

/-- All free variables of `t` have de Bruijn index strictly less than `k`. -/
def NoFreeAbove (k : Nat) : Term → Prop
  | .var n => n < k
  | .app t u => NoFreeAbove k t ∧ NoFreeAbove k u
  | .abs body => NoFreeAbove (k + 1) body

/-- A lambda-term is closed (`t ∈ Λ̄`) iff it has no free variables. -/
def IsClosed (t : Term) : Prop :=
  NoFreeAbove 0 t

/-- One-step β-reduction (`→_β`), the least compatible relation containing β-contraction. -/
inductive BetaStep : Term → Term → Prop where
  | beta (body arg : Term) : BetaStep (.app (.abs body) arg) (subst 0 arg body)
  | appL {t t' u : Term} : BetaStep t t' → BetaStep (.app t u) (.app t' u)
  | appR {t u u' : Term} : BetaStep u u' → BetaStep (.app t u) (.app t u')
  | abs {b b' : Term} : BetaStep b b' → BetaStep (.abs b) (.abs b')

/-- Multi-step β-reduction (`↠_β`), reflexive-transitive closure of `→_β`. -/
inductive BetaRed : Term → Term → Prop where
  | refl (t : Term) : BetaRed t t
  | step {t u v : Term} : BetaStep t u → BetaRed u v → BetaRed t v

/-- β-equivalence (`≈_β`), least equivalence relation containing `→_β`. -/
inductive BetaEq : Term → Term → Prop where
  | ofStep {t u : Term} : BetaStep t u → BetaEq t u
  | refl (t : Term) : BetaEq t t
  | symm {t u : Term} : BetaEq t u → BetaEq u t
  | trans {t u v : Term} : BetaEq t u → BetaEq u v → BetaEq t v

/-- A term is β-reduced (in β-normal form) iff it admits no β-reduction step. -/
def IsBetaNF (t : Term) : Prop :=
  ∀ t' : Term, ¬ BetaStep t t'

/-- `nf` is a β-normal form of `t` iff `t ≈_β nf` and `nf` is β-reduced. -/
def HasBetaNF (t nf : Term) : Prop :=
  BetaEq t nf ∧ IsBetaNF nf

/-- Helfer's semi-defined function preorder `≤_β` on lambda-terms (Definition 2):
    `F ≤_β G` iff for every closed term `M`, whenever `F M` has a β-normal form `nf`,
    `G M` has the same β-normal form `nf`. -/
def LeBeta (F G : Term) : Prop :=
  ∀ M nf : Term, IsClosed M → HasBetaNF (.app F M) nf → HasBetaNF (.app G M) nf

/-- A closed term `T` is a fixed-point combinator iff `F (T F) ≈_β T F` for all terms `F`. -/
def IsFixedPointCombinator (T : Term) : Prop :=
  IsClosed T ∧ ∀ F : Term, BetaEq (.app F (.app T F)) (.app T F)

/-- A fixed-point combinator `T` is a least fixed-point combinator iff for all closed
    terms `F, M`, whenever `F M ≈_β M`, we have `T F ≤_β M`. -/
def IsLeastFixedPointCombinator (T : Term) : Prop :=
  IsFixedPointCombinator T ∧
  ∀ F M : Term, IsClosed F → IsClosed M → BetaEq (.app F M) M → LeBeta (.app T F) M

/-- Is every fixed-point combinator in the pure untyped λ-calculus a least fixed-point combinator
    with respect to the β-normal-form preorder `≤_β`? -/
def Goal : Prop :=
  ∀ T : Term, IsFixedPointCombinator T → IsLeastFixedPointCombinator T

end Boundless.Problems.Curated.EveryFixedPointCombinatorLeast
