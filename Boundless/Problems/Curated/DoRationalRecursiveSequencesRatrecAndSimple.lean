/-!
# SE974: Coincidence of `ratrec` and `simple ratrec` Rational Recursive Sequences

Primary source:
  Lorenzo Clemente, Maria Donten-Bury, Filip Mazowiecki, and Michał Pilipczuk,
  "On Rational Recursive Sequences",
  arXiv:2210.01635v1 [cs.FL] (04 Oct 2022) / STACS 2023 (LIPIcs 254, 23:1–23:18),
  Abstract and Section 1 (Conjecture 1) & Section 2 (Definition 4).
  URL: https://arxiv.org/abs/2210.01635

Verbatim open quote (arXiv:2210.01635v1, Abstract & Conjecture 1):
  "We conjecture that the classes ratrec and simple ratrec coincide."
  "Conjecture 1. The class of rational recursive sequences coincides with the class of simple
  rational recursive sequences."

Formalization notes:
  - Adapted standalone from Batch 227 `Domain4_SoftwarePL.lean` (verified faithful to Definition 4
    and Conjecture 1 over `ℚ`, with exact rational arithmetic `ExactRat`, multivariate polynomial
    AST `RatPoly`, division-free rational function evaluation `RatFunc.EvalRel` enforcing nonzero
    denominators at every step, and shift-invariant depth `k ≥ 1` simple rational recursion).
  - Sanity theorem proves the constant sequence `u(n) = 1` is both `ratrec` and `simple ratrec`.
-/

namespace DriveCurated.Batch227.SE974

/-- Exact rational numbers represented as integer numerator and positive natural denominator
    (division-free arithmetic). -/
structure ExactRat where
  num : Int
  den : Nat
  denPos : den ≥ 1

/-- Equality of two exact rationals via cross-multiplication. -/
def ExactRat.eqv (a b : ExactRat) : Prop :=
  a.num * Int.ofNat b.den = b.num * Int.ofNat a.den

/-- Exact rational addition. -/
def ExactRat.add (a b : ExactRat) : ExactRat :=
  ⟨a.num * Int.ofNat b.den + b.num * Int.ofNat a.den,
   a.den * b.den,
   Nat.mul_pos a.denPos b.denPos⟩

/-- Exact rational subtraction. -/
def ExactRat.sub (a b : ExactRat) : ExactRat :=
  ⟨a.num * Int.ofNat b.den - b.num * Int.ofNat a.den,
   a.den * b.den,
   Nat.mul_pos a.denPos b.denPos⟩

/-- Exact rational multiplication. -/
def ExactRat.mul (a b : ExactRat) : ExactRat :=
  ⟨a.num * b.num, a.den * b.den, Nat.mul_pos a.denPos b.denPos⟩

/-- Multivariate polynomial expressions in `m` variables over `ExactRat`. -/
inductive RatPoly (m : Nat) where
  | const (c : ExactRat)
  | var (i : Fin m)
  | add (p q : RatPoly m)
  | sub (p q : RatPoly m)
  | mul (p q : RatPoly m)

/-- Evaluate a multivariate polynomial at an assignment `env : Fin m → ExactRat`. -/
def RatPoly.eval {m : Nat} (env : Fin m → ExactRat) : RatPoly m → ExactRat
  | .const c => c
  | .var i => env i
  | .add p q => ExactRat.add (p.eval env) (q.eval env)
  | .sub p q => ExactRat.sub (p.eval env) (q.eval env)
  | .mul p q => ExactRat.mul (p.eval env) (q.eval env)

/-- A rational function `P / Q` in `m` variables over `ℚ`. -/
structure RatFunc (m : Nat) where
  numPoly : RatPoly m
  denPoly : RatPoly m

/-- `RatFunc.EvalRel f env y` holds iff `Q(env) ≠ 0` and `P(env) = Q(env) * y` (division-free). -/
def RatFunc.EvalRel {m : Nat} (f : RatFunc m) (env : Fin m → ExactRat) (y : ExactRat) : Prop :=
  (f.denPoly.eval env).num ≠ 0 ∧
  ExactRat.eqv (f.numPoly.eval env) (ExactRat.mul (f.denPoly.eval env) y)

/-- A sequence `u : Nat → ExactRat` is `ratrec` if it is the 0-th component of a system of
    `m ≥ 1` mutually recursive depth-1 rational equations `x_i(n+1) = f_i(x_0(n), ..., x_{m-1}(n))`
    that is well-defined (no zero denominator) at every step `n`. -/
def IsRatRec (u : Nat → ExactRat) : Prop :=
  ∃ (m : Nat) (hm : m ≥ 1) (sys : Fin m → RatFunc m) (xs : Nat → Fin m → ExactRat),
    (∀ n, ExactRat.eqv (xs n ⟨0, hm⟩) (u n)) ∧
    (∀ n (i : Fin m), (sys i).EvalRel (xs n) (xs (n + 1) i))

/-- A sequence `u : Nat → ExactRat` is `simple ratrec` if it satisfies a single depth-`k`
    (`k ≥ 1`) rational recurrence `u(n+k) = f(u(n), u(n+1), ..., u(n+k-1))` with nonzero
    denominator at every step `n`. -/
def IsSimpleRatRec (u : Nat → ExactRat) : Prop :=
  ∃ (k : Nat) (_hk : k ≥ 1) (f : RatFunc k),
    ∀ n : Nat, f.EvalRel (fun j : Fin k => u (n + j.val)) (u (n + k))

/-- SE974 Open Problem (Clemente, Donten-Bury, Mazowiecki & Pilipczuk 2022, Conjecture 1):
    Do the classes `ratrec` and `simple ratrec` coincide over the rational numbers?
    (Every `simple ratrec` sequence is trivially `ratrec`; the open direction is whether every
    `ratrec` sequence is `simple ratrec`.) -/
def RatRecEqualsSimpleRatRec : Prop :=
  ∀ u : Nat → ExactRat, IsRatRec u → IsSimpleRatRec u

/-- Sanity witness for SE974: the constant sequence `u(n) = 1` is both `ratrec` and
    `simple ratrec`. -/
theorem sanity_const_one_ratrec_and_simple :
    let one : ExactRat := ⟨1, 1, by decide⟩
    IsRatRec (fun _ => one) ∧ IsSimpleRatRec (fun _ => one) := by
  let one : ExactRat := ⟨1, 1, by decide⟩
  constructor
  · refine ⟨1, by decide, fun _ => ⟨.const one, .const one⟩, fun _ _ => one, ?_, ?_⟩
    · intro _; rfl
    · intro _ _
      refine ⟨?_, rfl⟩
      simp [RatPoly.eval, one]
  · refine ⟨1, by decide, ⟨.const one, .const one⟩, ?_⟩
    intro _
    refine ⟨?_, rfl⟩
    simp [RatPoly.eval, one]

end DriveCurated.Batch227.SE974
