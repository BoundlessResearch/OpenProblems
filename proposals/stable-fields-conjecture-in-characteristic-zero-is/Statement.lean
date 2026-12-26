/-
Boundless Curated (literature; Curated Formal Open Problems (Drive), B173ai-AS1458): is every
infinite stable field of characteristic zero algebraically closed? (The Stable Fields Conjecture in
characteristic zero.)

Source: G. Conant, J. Freitag, C. Terry and J. Ye, "Progress on the stable fields conjecture"
(arXiv:2611.31356v2, 2026-12-03). The conjecture (Macintyre / Cherlin–Shelah / Podewski–Ziegler
lineage) asserts every infinite stable field is separably closed, hence in characteristic zero
algebraically closed. In v2 the authors resolve the POSITIVE-characteristic case (and show `ℂ(t)`
is unstable); their closing remark records that the main question that remains open is whether the
Stable Fields Conjecture holds in characteristic zero. No resolution of the characteristic-zero case
was found anywhere (arXiv title/abstract searches and a web search, December 2026).

What `Goal` states: every infinite field `F` of characteristic zero that is stable (in the sense
below) is algebraically closed (`IsAlgClosed F`).

Formalisation choices:
* Stability is formalised constructively via first-order logic in the language of rings rather than a
  bare `IsStable` predicate: `RingTerm n` / `RingFormula n` are the inductive syntax of terms and
  formulas with `n` free variables, `RingTerm.eval` / `RingFormula.Eval` the Tarski semantics in `F`.
  `IsStableField F` says no ring formula `φ(x̄, ȳ)` has the order property on arbitrarily long finite
  sequences — i.e. for every partition of the variables into `p + q` there is a bound `k` beyond
  which no `k`-element configuration realises `φ(aᵢ, b_j) ↔ i < j`. This is the order-property
  characterisation of (model-theoretic) stability of `Th(F)` for an infinite structure.
* Degenerate-case guards: `Infinite F` and `CharZero F` are required explicitly (every finite field
  is trivially stable but not algebraically closed, and the conjecture is only claimed in char 0 here).
* Caveat (literature currency): the positive-characteristic case was just resolved (Nov/Dec 2026);
  only the characteristic-zero statement, formalised here, remains open.
-/
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Data.Fin.Tuple.Basic

namespace Boundless.Problems.Curated.StableFieldsCharZero

/-- First-order terms in the language of rings with `n` free variables. -/
inductive RingTerm (n : ℕ) : Type
  | var : Fin n → RingTerm n
  | zero : RingTerm n
  | one : RingTerm n
  | add : RingTerm n → RingTerm n → RingTerm n
  | neg : RingTerm n → RingTerm n
  | mul : RingTerm n → RingTerm n → RingTerm n

/-- Evaluation of a ring term in a field `F` under an assignment `env : Fin n → F`. -/
def RingTerm.eval {F : Type*} [Field F] {n : ℕ} (env : Fin n → F) : RingTerm n → F
  | .var i => env i
  | .zero => 0
  | .one => 1
  | .add t1 t2 => t1.eval env + t2.eval env
  | .neg t => -(t.eval env)
  | .mul t1 t2 => t1.eval env * t2.eval env

/-- First-order formulas in the language of rings with `n` free variables. -/
inductive RingFormula : ℕ → Type
  | eq {n : ℕ} : RingTerm n → RingTerm n → RingFormula n
  | not {n : ℕ} : RingFormula n → RingFormula n
  | and {n : ℕ} : RingFormula n → RingFormula n → RingFormula n
  | ex {n : ℕ} : RingFormula (n + 1) → RingFormula n

/-- Tarski satisfaction relation for ring formulas in a field `F`. -/
def RingFormula.Eval {F : Type*} [Field F] : ∀ {n : ℕ}, (Fin n → F) → RingFormula n → Prop
  | _, env, .eq t1 t2 => t1.eval env = t2.eval env
  | _, env, .not φ => ¬ φ.Eval env
  | _, env, .and φ ψ => φ.Eval env ∧ ψ.Eval env
  | _, env, .ex φ => ∃ x : F, φ.Eval (Fin.cons x env)

/-- Concatenate `a : Fin p → F` and `b : Fin q → F` into `Fin (p + q) → F`. -/
def appendTuple {F : Type*} {p q : ℕ} (a : Fin p → F) (b : Fin q → F) : Fin (p + q) → F :=
  fun i => if h : i.val < p then a ⟨i.val, h⟩ else b ⟨i.val - p, by omega⟩

/-- Shelah stability of a field `F`: no ring formula `φ(x̄, ȳ)` has the order property on
    arbitrarily long finite sequences of tuples. -/
def IsStableField (F : Type*) [Field F] : Prop :=
  ∀ (p q : ℕ) (φ : RingFormula (p + q)),
    ∃ k : ℕ, ¬ ∃ (a : Fin k → Fin p → F) (b : Fin k → Fin q → F),
      ∀ i j : Fin k, (φ.Eval (appendTuple (a i) (b j)) ↔ i.val < j.val)

/-- **Stable Fields Conjecture in characteristic zero**: every infinite stable field of
    characteristic zero is algebraically closed. -/
def Goal : Prop :=
  ∀ (F : Type) [Field F],
    Infinite F → CharZero F → IsStableField F → IsAlgClosed F

end Boundless.Problems.Curated.StableFieldsCharZero
