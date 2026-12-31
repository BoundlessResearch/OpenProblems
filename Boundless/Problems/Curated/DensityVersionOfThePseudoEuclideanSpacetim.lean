/-!
# FM634 — Density Version of the Pseudo-Euclidean Spacetime Chromatic Number Problem in ℤ²

Primary source:
  James Davies (2023 / rev. Nov 2024; Acta Arithmetica 218(1):65-76, 2025),
  "Chromatic number of spacetime",
  arXiv:2308.16885v3 [math.CO] (submitted Aug 31, 2023, revised Nov 17, 2024),
  Abstract and Section 1 ("Introduction", Conjecture 6).
  URL: https://arxiv.org/abs/2308.16885

Verbatim open quote (`main.tex` Abstract L101):
  "The density version in $\mathbb{Z}^2$ remains open."
Preceding sentence (`main.tex` Abstract L100):
  "In fact, we prove a stronger density version."
Section 1 Conjecture 6 (`main.tex` L190-193, `conjecture`):
  "For every $\epsilon > 0$, there exists some positive integer $d$ so that if
   $I \subseteq \mathbb{Z}^2$ has upper density greater than $\epsilon$, then there
   is a pair of points $(x,y),(x',y') \in I$ with $(x-x')^2 - (y-y')^2 = d^2$."
Next sentence (`main.tex` L195-196):
  "Of course, a density version of Graham's theorem \cite{graham1980} (Theorem \ref{Graham})
   would imply Conjecture \ref{conjecture}, but this remains open (see \cite{Kovac})."

Status confirmation (2024-2026):
  - Bardestani and Mallahi-Karai (2017) proved a measurable analogue of Conjecture 6 in ℝ²,
    and Vjekoslav Kovač (arXiv:2309.09973v2, Proc. London Math. Soc. 2026) proved a
    measurable density version of Graham's theorem and related hyperbolic-form density
    theorems in ℝ². Both note the discrete ℤ² density conjecture remains open.

Formalization notes:
  - Standalone Lean 4 `v4.36.0` formalization (`Init` only, self-contained, no third-party dependencies).
  - Fixes three defects in Batch 219 `Batch219Deep10/FM_FoundationalMathematics.lean`:
    1. Restores the exact quantifier order of Davies's Conjecture 6: `d ≥ 1` depends ONLY
       on `ε = a / b > 0` (`∀ a b > 0, ∃ d ≥ 1, ∀ I, ...`), whereas Batch 219 quantified `k`
       inside `∀ A`, making its `OpenProblem_FM634` trivially provable in a few lines by
       pigeonhole on a single horizontal row `y = const` (`(x - x')^2 - 0^2 = |x - x'|^2`).
    2. Replaces corrupted `/ ` conjunction tokens and deprecated `v4.37.0-rc1` Mathlib
       dependencies (`Mathlib.Data.Int.Basic`, `Mathlib.Data.Real.Basic`, `Mathlib.Data.Finset.*`).
    3. Expresses `limsup_{R → ∞} |I ∩ [-R, R]²| / (2R + 1)² > a / b` (`HasUpperDensityGt`)
       via duplicate-free finite lists (`AllDistinct F`) inside `[-R, R]²` and a strict
       rational margin `a / b < p / q` achieved for infinitely many `R`, avoiding real-number
       and decidability assumptions while remaining logically equivalent to the ℝ-threshold statement.
  - Non-vacuity sanity proofs verify `hasHyperbolicSquareDiff_zero_of_nonempty` (necessity
    of `1 ≤ d`), subset monotonicity (`hasHyperbolicSquareDiff_subset`,
    `hasUpperDensityGt_subset`), explicit witnesses (`example_d1_pair`, `example_d4_pair`,
    `fullZ2_hasHyperbolicSquareDiff`), and kernel-checked `decide` verification that the
    parity checkerboard avoids `(x - x')^2 - (y - y')^2 = 1` on `[-2, 2]²`
    (`checkerboard_avoids_one_in_box2`).
-/

namespace DriveCurated.Batch219.FM634

/-- Lattice membership in the centered integer box `[-R, R] × [-R, R]`. -/
def InBox (R : Nat) (p : Int × Int) : Prop :=
  -(R : Int) ≤ p.1 ∧ p.1 ≤ (R : Int) ∧
  -(R : Int) ≤ p.2 ∧ p.2 ≤ (R : Int)

/-- Duplicate-free list predicate (`F.Nodup` equivalent without library assumptions). -/
def AllDistinct {α : Type} : List α → Prop
  | [] => True
  | x :: xs => ¬ (x ∈ xs) ∧ AllDistinct xs

/-- `I ⊆ ℤ²` has upper density `δ(I) = limsup_{R → ∞} |I ∩ [-R, R]²| / (2R + 1)² > a / b`
    (`a, b : Nat`). Holds iff there exists a strictly larger rational density `p / q > a / b`
    (`a * q < p * b`) attained on boxes `[-R, R]²` for arbitrarily large `R`. -/
def HasUpperDensityGt (I : Int × Int → Prop) (a b : Nat) : Prop :=
  ∃ p q : Nat, 0 < q ∧ a * q < p * b ∧
    ∀ R₀ : Nat, ∃ R : Nat, R₀ ≤ R ∧
      ∃ F : List (Int × Int),
        AllDistinct F ∧
        (∀ pt, pt ∈ F → InBox R pt ∧ I pt) ∧
        p * ((2 * R + 1) * (2 * R + 1)) ≤ q * F.length

/-- `I ⊆ ℤ²` contains two points `(x, y), (x', y')` satisfying
    `(x - x')² - (y - y')² = d²`. -/
def HasHyperbolicSquareDiff (I : Int × Int → Prop) (d : Nat) : Prop :=
  ∃ p q : Int × Int, I p ∧ I q ∧
    (p.1 - q.1) * (p.1 - q.1) - (p.2 - q.2) * (p.2 - q.2) = (d : Int) * (d : Int)

/-- **Open Problem FM634 (Davies, `arXiv:2308.16885v3`, Conjecture 6)**:
    For every `ε = a / b > 0` (`0 < a`, `0 < b`), there exists a positive integer `d ≥ 1`
    (depending only on `a, b`, not on `I`) such that every subset `I ⊆ ℤ²` with upper
    density `δ(I) > a / b` contains points `(x, y), (x', y') ∈ I` with
    `(x - x')² - (y - y')² = d²`. -/
def SpacetimeDensityConjectureZ2 : Prop :=
  ∀ a b : Nat, 0 < a → 0 < b →
    ∃ d : Nat, 1 ≤ d ∧
      ∀ I : Int × Int → Prop,
        HasUpperDensityGt I a b →
        HasHyperbolicSquareDiff I d

/-! ### Non-Vacuity Sanity Theorems -/

/-- Necessity of `1 ≤ d`: for `d = 0`, any nonempty set `I ⊆ ℤ²` trivially satisfies
    `HasHyperbolicSquareDiff I 0` using `p = q`. -/
theorem hasHyperbolicSquareDiff_zero_of_nonempty {I : Int × Int → Prop}
    (h : ∃ p : Int × Int, I p) : HasHyperbolicSquareDiff I 0 := by
  rcases h with ⟨p, hp⟩
  refine ⟨p, p, hp, hp, ?_⟩
  have h1 : p.1 - p.1 = 0 := by omega
  have h2 : p.2 - p.2 = 0 := by omega
  rw [h1, h2]
  decide

/-- Subset monotonicity of `HasHyperbolicSquareDiff`. -/
theorem hasHyperbolicSquareDiff_subset {I J : Int × Int → Prop} {d : Nat}
    (hIJ : ∀ pt, I pt → J pt) (h : HasHyperbolicSquareDiff I d) :
    HasHyperbolicSquareDiff J d := by
  rcases h with ⟨p, q, hp, hq, heq⟩
  exact ⟨p, q, hIJ p hp, hIJ q hq, heq⟩

/-- Subset monotonicity of `HasUpperDensityGt`. -/
theorem hasUpperDensityGt_subset {I J : Int × Int → Prop} {a b : Nat}
    (hIJ : ∀ pt, I pt → J pt) (h : HasUpperDensityGt I a b) :
    HasUpperDensityGt J a b := by
  rcases h with ⟨p, q, hq, hlt, hfreq⟩
  refine ⟨p, q, hq, hlt, ?_⟩
  intro R₀
  rcases hfreq R₀ with ⟨R, hR, F, hdist, hmem, hcard⟩
  exact ⟨R, hR, F, hdist, fun pt hpt => ⟨(hmem pt hpt).1, hIJ pt (hmem pt hpt).2⟩, hcard⟩

/-- Every `d : Nat` is realized on the full lattice `ℤ²` via `(d, 0)` and `(0, 0)`. -/
theorem fullZ2_hasHyperbolicSquareDiff (d : Nat) :
    HasHyperbolicSquareDiff (fun _ : Int × Int => True) d := by
  refine ⟨((d : Int), 0), (0, 0), trivial, trivial, ?_⟩
  have h1 : (d : Int) - 0 = (d : Int) := by omega
  have h2 : (0 : Int) - 0 = 0 := rfl
  have h3 : (0 : Int) * 0 = 0 := rfl
  have h4 : (d : Int) * (d : Int) - 0 = (d : Int) * (d : Int) := by omega
  dsimp only
  rw [h1, h2, h3]
  exact h4

/-- Concrete witness for `d = 1`: `(1, 0)` and `(0, 0)` satisfy `(1 - 0)² - (0 - 0)² = 1²`. -/
theorem example_d1_pair :
    HasHyperbolicSquareDiff (fun pt => pt = (0, 0) ∨ pt = (1, 0)) 1 :=
  ⟨(1, 0), (0, 0), Or.inr rfl, Or.inl rfl, by decide⟩

/-- Concrete non-axis-aligned witness for `d = 4`: `(5, 3)` and `(0, 0)` satisfy
    `(5 - 0)² - (3 - 0)² = 16 = 4²`. -/
theorem example_d4_pair :
    HasHyperbolicSquareDiff (fun pt => pt = (0, 0) ∨ pt = (5, 3)) 4 :=
  ⟨(5, 3), (0, 0), Or.inr rfl, Or.inl rfl, by decide⟩

/-- Finite Boolean quantifier over `Fin n`. -/
def allFin (n : Nat) (p : Fin n → Bool) : Bool :=
  match n with
  | 0 => true
  | k + 1 =>
      p ⟨k, Nat.lt_succ_self k⟩ &&
      allFin k (fun i => p ⟨i.val, Nat.lt_trans i.isLt (Nat.lt_succ_self k)⟩)

/-- Coordinate map from `Fin 5` onto `[-2, 2] ⊆ ℤ`. -/
def coord5 (i : Fin 5) : Int := (i.val : Int) - 2

/-- Decides whether the parity checkerboard `x + y ≡ 0 (mod 2)` avoids squared interval `1`
    on `[-2, 2]²` (showing why `d = 1` cannot suffice even at density `1/2`). -/
def checkerboardAvoids1Box2 : Bool :=
  allFin 5 fun x1 => allFin 5 fun y1 =>
  allFin 5 fun x2 => allFin 5 fun y2 =>
    let cx1 := coord5 x1
    let cy1 := coord5 y1
    let cx2 := coord5 x2
    let cy2 := coord5 y2
    !(decide ((cx1 + cy1) % 2 = 0) &&
      decide ((cx2 + cy2) % 2 = 0) &&
      decide ((cx1 - cx2) * (cx1 - cx2) - (cy1 - cy2) * (cy1 - cy2) = 1))

/-- Kernel-checked confirmation that no two points in `{(x, y) ∈ [-2, 2]² : 2 ∣ x + y}`
    satisfy `(x - x')² - (y - y')² = 1`. -/
theorem checkerboard_avoids_one_in_box2 : checkerboardAvoids1Box2 = true := by
  decide

end DriveCurated.Batch219.FM634
