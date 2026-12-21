/-
Boundless Curated (literature; Curated Formal Open Problems (Drive), B131db-SE686):
E. Tronci's conjecture on the adequacy of numeral systems admitting a storage operator, in the
pure untyped λ-calculus.

Source: Karim Nour, "Une réponse négative à la conjecture de E. Tronci pour les systèmes
numériques typés" (RAIRO Theor. Inform. Appl. 31(6), pp. 539–558, 1997/1998; arXiv:0905.0574).
The English abstract states verbatim: "This paper gives a negative answer to this conjecture for
the numeral systems typable in the J.-Y. Girard type system F. The E. Tronci's conjecture remains
open in pure λ-calculus." No resolution
has appeared as of December 2026.

What `Goal` states: in the pure untyped λ-calculus (de Bruijn terms), every numeral system `d`
(an injective family of closed β-normal terms with closed successor and zero-test combinators)
that admits a storage operator `O_d` also admits a closed predecessor combinator, i.e. is adequate.

Modelling choices:
* `LamTerm`/`BetaStep`/`BetaEq`/`HeadRed` are the pure untyped λ-calculus in de Bruijn indices,
  built from scratch (no types, no parameters, no axioms).
* `HasStorageOperator` encodes `(O_d θ_n f) ≻ (f τ_n)` with the fresh variable `f` represented by
  de Bruijn index `var 0` and `θ_n` shifted by `lamShift 1 0` so `var 0` is genuinely fresh,
  modelling β-normal numeral systems (`BetaNF`) and proper storage operators (closed `τ_n`) even when `θ_n` carries free variables.
* `IsAdequateNumeralSystem` does not constrain `P_d d_0`, matching the source.

Caveat: niche, low recent activity (difficulty borderline). Nearest site entry CS-D-LANG-0021 is
a distinct programming-languages question.
-/
import Mathlib.Logic.Function.Defs

namespace Boundless.Problems.Curated.TronciStorageOperatorAdequacy

/-- Pure untyped lambda-calculus terms in de Bruijn index representation. -/
inductive LamTerm where
  | var (idx : Nat)
  | app (fn arg : LamTerm)
  | abs (body : LamTerm)
  deriving DecidableEq, Repr

/-- De Bruijn index shift: increment all free variables `≥ cutoff` by `delta`. -/
def lamShift (delta cutoff : Nat) : LamTerm → LamTerm
  | .var k => if k < cutoff then .var k else .var (k + delta)
  | .app t u => .app (lamShift delta cutoff t) (lamShift delta cutoff u)
  | .abs t => .abs (lamShift delta (cutoff + 1) t)

/-- Capture-avoiding de Bruijn beta-substitution of `arg` for bound variable `level`
    while decrementing all free variables above `level` by 1. -/
def lamSubst (level : Nat) (arg : LamTerm) : LamTerm → LamTerm
  | .var k =>
      if k = level then arg
      else if k > level then .var (k - 1)
      else .var k
  | .app t u => .app (lamSubst level arg t) (lamSubst level arg u)
  | .abs t => .abs (lamSubst (level + 1) (lamShift 1 0 arg) t)

/-- A term is closed at binding depth `depth` iff every variable index is `< depth`. -/
def LamClosedAt (depth : Nat) : LamTerm → Prop
  | .var k => k < depth
  | .app t u => LamClosedAt depth t ∧ LamClosedAt depth u
  | .abs t => LamClosedAt (depth + 1) t

/-- A closed lambda-term has no free variables. -/
def LamClosed (t : LamTerm) : Prop := LamClosedAt 0 t

/-- One-step full beta-reduction `t →_β u`. -/
inductive BetaStep : LamTerm → LamTerm → Prop where
  | beta (body arg : LamTerm) :
      BetaStep (.app (.abs body) arg) (lamSubst 0 arg body)
  | appL {t t' u : LamTerm} :
      BetaStep t t' → BetaStep (.app t u) (.app t' u)
  | appR {t u u' : LamTerm} :
      BetaStep u u' → BetaStep (.app t u) (.app t u')
  | abs {t t' : LamTerm} :
      BetaStep t t' → BetaStep (.abs t) (.abs t')

/-- Beta-equivalence `t =_β u` (reflexive-symmetric-transitive closure of `BetaStep`). -/
inductive BetaEq : LamTerm → LamTerm → Prop where
  | step {t u : LamTerm} : BetaStep t u → BetaEq t u
  | refl (t : LamTerm) : BetaEq t t
  | symm {t u : LamTerm} : BetaEq t u → BetaEq u t
  | trans {t u v : LamTerm} : BetaEq t u → BetaEq u v → BetaEq t v

/-- A term is in beta-normal form iff no one-step beta-reduction applies to it. -/
def BetaNF (t : LamTerm) : Prop := ∀ u : LamTerm, ¬ BetaStep t u

/-- One-step head redex contraction on an application spine `((λx.t) u v₁ ... v_m)`. -/
inductive HeadRedexStep : LamTerm → LamTerm → Prop where
  | root (body arg : LamTerm) :
      HeadRedexStep (.app (.abs body) arg) (lamSubst 0 arg body)
  | spine {t t' u : LamTerm} :
      HeadRedexStep t t' → HeadRedexStep (.app t u) (.app t' u)

/-- One-step head reduction `λx₁...λx_n. ((λx.t) u v₁ ... v_m) ≻₁ λx₁...λx_n. (t[u/x] v₁ ... v_m)`. -/
inductive HeadStep : LamTerm → LamTerm → Prop where
  | redex {t t' : LamTerm} : HeadRedexStep t t' → HeadStep t t'
  | abs {t t' : LamTerm} : HeadStep t t' → HeadStep (.abs t) (.abs t')

/-- Multi-step head reduction `t ≻ u` (reflexive-transitive closure of `HeadStep`). -/
inductive HeadRed : LamTerm → LamTerm → Prop where
  | refl (t : LamTerm) : HeadRed t t
  | step {t u v : LamTerm} : HeadStep t u → HeadRed u v → HeadRed t v

/-- Church Boolean `True = λx.λy.x`. -/
def lamTrue : LamTerm := .abs (.abs (.var 1))

/-- Church Boolean `False = λx.λy.y`. -/
def lamFalse : LamTerm := .abs (.abs (.var 0))

/-- A numeral system (Nour 1997/1998; arXiv:0905.0574): an injective sequence `d : Nat → LamTerm`
    of closed beta-normal lambda-terms admitting closed successor `S_d` and zero-test `Z_d`. -/
def IsNumeralSystem (d : Nat → LamTerm) : Prop :=
  Function.Injective d ∧
  (∀ n : Nat, LamClosed (d n) ∧ BetaNF (d n)) ∧
  (∃ S : LamTerm, LamClosed S ∧ ∀ n : Nat, BetaEq (.app S (d n)) (d (n + 1))) ∧
  (∃ Z : LamTerm, LamClosed Z ∧
    BetaEq (.app Z (d 0)) lamTrue ∧
    ∀ n : Nat, BetaEq (.app Z (d (n + 1))) lamFalse)

/-- A numeral system `d` is adequate iff it admits a closed predecessor combinator `P_d`
    satisfying `P_d d_{n+1} =_β d_n` for all `n ∈ Nat` (Nour 1997/1998; arXiv:0905.0574). -/
def IsAdequateNumeralSystem (d : Nat → LamTerm) : Prop :=
  ∃ P : LamTerm, LamClosed P ∧ ∀ n : Nat, BetaEq (.app P (d (n + 1))) (d n)

/-- A closed lambda-term `O_d` is a storage operator for numeral system `d` iff
    for every `n`, there exists a closed term `τ_n =_β d_n` such that for every term
    `θ_n =_β d_n`, `(O_d θ_n f) ≻ (f τ_n)` for a fresh variable `f` (represented as
    `var 0`, with `θ_n` shifted by 1 so `var 0` does not occur free in `θ_n`). -/
def HasStorageOperator (d : Nat → LamTerm) : Prop :=
  ∃ O : LamTerm, LamClosed O ∧
    ∀ n : Nat, ∃ tau : LamTerm, LamClosed tau ∧ BetaEq tau (d n) ∧
      ∀ theta : LamTerm, BetaEq theta (d n) →
        HeadRed (.app (.app O (lamShift 1 0 theta)) (.var 0)) (.app (.var 0) tau)

/-- **E. Tronci's Conjecture (Nour, 1997/1998; arXiv:0905.0574)**:
    every numeral system in the pure untyped lambda-calculus that admits a storage
    operator is adequate. -/
def Goal : Prop :=
  ∀ d : Nat → LamTerm,
    IsNumeralSystem d → HasStorageOperator d → IsAdequateNumeralSystem d

end Boundless.Problems.Curated.TronciStorageOperatorAdequacy
