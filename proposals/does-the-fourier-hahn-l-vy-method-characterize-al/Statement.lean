/-
Boundless Curated (literature; Curated Formal Open Problems (Drive), B134db-DB696): Pettie-Wang
Conjecture 1 for M = Z (the Fourier-Hahn-Levy characterization). Is every tractable integer turnstile
f-moment function a difference g = gPos - gNeg of two Levy-Khintchine-representable functions, with
polynomial cancellation overhead gPos(x) + gNeg(x) = O(poly(1/eps, log n)) * f(x)?

Source: Seth Pettie and Dingyu Wang, "A Unified Construction of Streaming Sketches via the
Levy-Khintchine Representation Theorem" (ITCS 2025, LIPIcs vol. 325, pp. 77:1-77:23; full version
arXiv:2410.17426v4, Apr 2026), Section 8.1, Conjecture 1: "We conjecture that the set of tractable
functions can be characterized using the Levy-Khintchine representation theorem via what we called
the Fourier-Hahn-Levy method." Their Levy-Tower sketch proves every Levy-Khintchine exponent is
tractable, and the 0-1-5 example shows some tractable functions are not directly representable but
are a difference of two representable ones with polylog overhead; Conjecture 1 asks whether this
captures ALL tractable functions. The naive single-function Levy-Khintchine characterization is
false (Lemma 12), so the difference form is essential.

CAVEAT (strength): `Goal` states only the OPEN direction, tractable => representable-as-difference.
The converse (every such difference is tractable) is the already-proven Levy-Tower theorem of the
same paper, so it is deliberately omitted; proving `Goal` resolves the open half of the
characterization.

What `Goal` states: for every f in T[Z] there are constants C, k1, k2 with, for all eps in (0, 1]
and n >= 2, representable gPos, gNeg approximating f within (1 ± eps) on {-n, ..., n} with overhead
gPos(x) + gNeg(x) <= C (1/eps)^k1 (log2 n + 1)^k2 f(x).

Modelling choices:
* `IsZTractable f` (Definitions 10-11, M = Z): f : Z -> R>=0, f 0 = 0, and for every eps, n there is
  a randomized sketch of poly(1/eps, log n) bits that (1 ± eps)-approximates the f-moment with
  success probability >= 2/3, under the bounded-coordinate promise |x v| < n. Success probability is
  an exact finite count over 2^R seeds (2 * 2^R <= 3 * count), avoiding a probability space.
* `IsLevyKhintchineRepZ g` (Theorem 6, Lemma 12): g x = A x^2 + integral over (0, infinity) of
  (1 - cos(x s)) dnu, with A >= 0 and integrability of min(s^2, 1); the Bochner `integral` is guarded
  by explicit `Integrable` hypotheses so no non-integrable function silently yields the junk value 0.
* The overhead is written multiplicatively (<= ... * f x), not divided by f x, to avoid Lean's
  a / 0 = 0 at the zeros of f.
-/
import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic

namespace Boundless.Problems.Curated.FourierHahnLevyTractabilityZ

/-- Apply a sequence of integer turnstile updates `(v, delta)` to the zero vector on `Fin n`. -/
def applyTurnstileStream (n : Nat) (stream : List (Fin n × Int)) : Fin n → Int :=
  stream.foldl (fun x upd => fun v => if v = upd.1 then x v + upd.2 else x v) (fun _ => 0)

/-- The `f`-moment `∑_{v ∈ [n]} f(x(v))` of a frequency vector `x : Fin n → Int`. -/
def fMoment {n : Nat} (f : Int → Real) (x : Fin n → Int) : Real :=
  (List.finRange n).foldl (fun acc v => acc + f (x v)) 0

/-- A randomized turnstile streaming sketch on `n`-coordinate integer streams using `S` bits of
    working memory and `R` bits of randomness. -/
structure RandTurnstileSketch (n S R : Nat) where
  init : Fin (2 ^ R) → Fin (2 ^ S)
  step : Fin (2 ^ R) → Fin (2 ^ S) → (Fin n × Int) → Fin (2 ^ S)
  est : Fin (2 ^ R) → Fin (2 ^ S) → Real

/-- Execute a randomized turnstile sketch on `stream` with random seed `r`. -/
def runTurnstileSketch {n S R : Nat} (alg : RandTurnstileSketch n S R)
    (r : Fin (2 ^ R)) (stream : List (Fin n × Int)) : Real :=
  alg.est r (stream.foldl (alg.step r) (alg.init r))

/-- Integer turnstile tractability class `T[Z]` (Pettie-Wang, Definitions 10-11): `f : Z → R≥0` with
    `f 0 = 0` is tractable if for every `eps ∈ (0, 1]` and `n ≥ 2` there is a randomized turnstile
    sketch using `poly(eps⁻¹, log n)` bits that `(1 ± eps)`-approximates `fMoment f x` with
    probability `≥ 2/3` on every stream whose final vector satisfies `‖x‖_∞ < n`. -/
noncomputable def IsZTractable (f : Int → Real) : Prop :=
  f 0 = 0 ∧
  (∀ z : Int, 0 ≤ f z) ∧
  ∃ (c k1 k2 : Nat), 1 ≤ c ∧
    ∀ (eps : Real), 0 < eps → eps ≤ 1 →
    ∀ (n : Nat), 2 ≤ n →
      ∃ (R : Nat)
        (alg : RandTurnstileSketch n
          (c * (Nat.ceil (1 / eps)) ^ k1 * (Nat.log2 n + 1) ^ k2) R),
        ∀ stream : List (Fin n × Int),
          let x := applyTurnstileStream n stream
          (∀ v : Fin n, Int.natAbs (x v) < n) →
          2 * (2 ^ R) ≤
            3 * (List.finRange (2 ^ R)).countP (fun r =>
              @decide (|runTurnstileSketch alg r stream - fMoment f x| ≤ eps * fMoment f x)
                (Classical.propDecidable _))

/-- One-dimensional real symmetric Levy-Khintchine representability on `Z` (Pettie-Wang, Theorem 6
    and Lemma 12): `g(x) = A x² + ∫_(0,∞) (1 - cos(xs)) dν` for some `A ≥ 0` and positive measure `ν`
    on `(0, ∞)` with `∫_(0,∞) min(s², 1) dν < ∞`. -/
def IsLevyKhintchineRepZ (g : Int → Real) : Prop :=
  ∃ (A : Real) (nu : MeasureTheory.Measure Real),
    let mu := MeasureTheory.Measure.restrict nu (Set.Ioi (0 : Real))
    0 ≤ A ∧
    MeasureTheory.Integrable (fun s : Real => min (s ^ 2) 1) mu ∧
    ∀ x : Int,
      MeasureTheory.Integrable (fun s : Real => 1 - Real.cos ((x : Real) * s)) mu ∧
      g x = A * ((x : Real) ^ 2) +
        MeasureTheory.integral mu (fun s : Real => 1 - Real.cos ((x : Real) * s))

/-- Pettie-Wang Conjecture 1 for `M = Z` (open direction only): every tractable integer turnstile
    moment function is a difference of two Levy-Khintchine-representable functions, within
    `(1 ± eps)` on `{-n, …, n}`, with multiplicative cancellation overhead `O(poly(eps⁻¹, log n))`. -/
def Goal : Prop :=
  ∀ f : Int → Real, IsZTractable f →
    ∃ (C k1 k2 : Nat), 1 ≤ C ∧
      ∀ (eps : Real), 0 < eps → eps ≤ 1 →
      ∀ (n : Nat), 2 ≤ n →
        ∃ (gPos gNeg : Int → Real),
          IsLevyKhintchineRepZ gPos ∧
          IsLevyKhintchineRepZ gNeg ∧
          (∀ x : Int, Int.natAbs x ≤ n →
            (1 - eps) * f x ≤ gPos x - gNeg x ∧
            gPos x - gNeg x ≤ (1 + eps) * f x) ∧
          (∀ x : Int, Int.natAbs x ≤ n →
            gPos x + gNeg x ≤
              (C : Real) * ((1 / eps) ^ k1) * (((Nat.log2 n + 1 : Nat) : Real) ^ k2) * f x)

end Boundless.Problems.Curated.FourierHahnLevyTractabilityZ
