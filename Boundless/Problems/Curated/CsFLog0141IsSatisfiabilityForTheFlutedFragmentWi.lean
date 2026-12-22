/-
Boundless Curated (literature): is satisfiability for the fluted fragment of first-order logic
with two transitive binary relations (and no equality) decidable?

Source (Ian Pratt-Hartmann and Lidia Tendera, "The Fluted Fragment with Transitive Relations",
APAL 2022 / arXiv:1906.09131): "The status of the decidability of FL with just two transitive
relations remains open."

What `Goal` states: there exists a total computable decider (in `Nat.Partrec`) that, given the
explicit natural-number encoding of any fluted sentence `φ` (arity-indexed so every atomic formula
applies strictly to a contiguous suffix of the quantified variables, with no equality and two
distinguished binary relations `t₁, t₂`), accepts if and only if `φ` is satisfied in some nonempty
relational structure where both `t₁` and `t₂` are interpreted as transitive binary relations.
-/
import Mathlib.Computability.Partrec

namespace Boundless.Problems.Curated.FlutedFragmentTwoTransitive

/-- Syntax of the fluted fragment (without equality) with two distinguished transitive binary
    relations `t1` and `t2`. A value of `FlutedForm n` has free variables `0, …, n - 1` (ordered
    from outermost to innermost), and every atom applies to a contiguous suffix of the variables. -/
inductive FlutedForm : Nat → Type where
  | rel {n : Nat} (predId arity : Nat) (h : arity ≤ n) : FlutedForm n
  | t1 {n : Nat} (h : 2 ≤ n) : FlutedForm n
  | t2 {n : Nat} (h : 2 ≤ n) : FlutedForm n
  | bot {n : Nat} : FlutedForm n
  | neg {n : Nat} (φ : FlutedForm n) : FlutedForm n
  | and {n : Nat} (φ ψ : FlutedForm n) : FlutedForm n
  | or {n : Nat} (φ ψ : FlutedForm n) : FlutedForm n
  | ex {n : Nat} (φ : FlutedForm (n + 1)) : FlutedForm n
  | all {n : Nat} (φ : FlutedForm (n + 1)) : FlutedForm n

/-- A relational structure interpreting arbitrary-arity predicates and two transitive binary
    relations `r1` and `r2` on a nonempty domain `D`. -/
structure FlutedStructure (D : Type) where
  nonempty : Nonempty D
  interp : (predId arity : Nat) → (Fin arity → D) → Prop
  r1 : D → D → Prop
  r1_trans : ∀ a b c, r1 a b → r1 b c → r1 a c
  r2 : D → D → Prop
  r2_trans : ∀ a b c, r2 a b → r2 b c → r2 a c

/-- Evaluation of a fluted formula at depth `n` under a variable assignment `env : Fin n → D`. -/
def eval {D : Type} (M : FlutedStructure D) : {n : Nat} → (Fin n → D) → FlutedForm n → Prop
  | n, env, .rel predId arity h =>
      M.interp predId arity (fun i : Fin arity =>
        env ⟨n - arity + i.val, by omega⟩)
  | n, env, .t1 h =>
      M.r1 (env ⟨n - 2, by omega⟩) (env ⟨n - 1, by omega⟩)
  | n, env, .t2 h =>
      M.r2 (env ⟨n - 2, by omega⟩) (env ⟨n - 1, by omega⟩)
  | _, _, .bot => False
  | _, env, .neg φ => ¬ eval M env φ
  | _, env, .and φ ψ => eval M env φ ∧ eval M env ψ
  | _, env, .or φ ψ => eval M env φ ∨ eval M env ψ
  | n, env, .ex φ =>
      ∃ d : D, eval M (fun i : Fin (n + 1) =>
        if hi : i.val < n then env ⟨i.val, hi⟩ else d) φ
  | n, env, .all φ =>
      ∀ d : D, eval M (fun i : Fin (n + 1) =>
        if hi : i.val < n then env ⟨i.val, hi⟩ else d) φ

/-- A fluted sentence (`FlutedForm 0`) is satisfiable iff some nonempty `FlutedStructure`
    satisfies it. -/
def IsSatisfiable (φ : FlutedForm 0) : Prop :=
  ∃ (D : Type) (M : FlutedStructure D), eval M Fin.elim0 φ

/-- Explicit Cantor-pair encoding of a fluted formula. -/
def encodeFluted : {n : Nat} → FlutedForm n → Nat
  | _, .rel predId arity _ => Nat.pair 0 (Nat.pair predId arity)
  | _, .t1 _ => Nat.pair 1 0
  | _, .t2 _ => Nat.pair 2 0
  | _, .bot => Nat.pair 3 0
  | _, .neg φ => Nat.pair 4 (encodeFluted φ)
  | _, .and φ ψ => Nat.pair 5 (Nat.pair (encodeFluted φ) (encodeFluted ψ))
  | _, .or φ ψ => Nat.pair 6 (Nat.pair (encodeFluted φ) (encodeFluted ψ))
  | _, .ex φ => Nat.pair 7 (encodeFluted φ)
  | _, .all φ => Nat.pair 8 (encodeFluted φ)

/-- **CS-F-LOG-0141 (Pratt-Hartmann & Tendera, APAL 2022, arXiv:1906.09131)**:
    is satisfiability for the fluted fragment with two transitive relations (no equality)
    decidable? -/
def Goal : Prop :=
  ∃ dec : Nat → Nat,
    Nat.Partrec (fun x => Part.some (dec x)) ∧
    ∀ φ : FlutedForm 0, (dec (encodeFluted φ) ≠ 0) ↔ IsSatisfiable φ

end Boundless.Problems.Curated.FlutedFragmentTwoTransitive
