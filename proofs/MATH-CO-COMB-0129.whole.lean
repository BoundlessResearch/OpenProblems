import Boundless.Problems.Curated.NondeterministicExcursionAlgebraicity
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Int.Interval
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.LinearAlgebra.TensorProduct.Finiteness
import Mathlib.RingTheory.Finiteness.Nakayama
import Mathlib.RingTheory.Localization.Integral
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Algebraicity of nondeterministic excursions

This proves Conjecture 6.7 of de Panafieu and Wallner, *Combinatorics of
nondeterministic walks* (arXiv:2311.03234v2).

* Choose only the lexicographically greatest compatible excursion for each
  word. A finite set of relative heights is enough to detect a larger rival:
  between any two nearby starts admitting completions, a competitor of
  minimum area relative to a fixed walk stays uniformly close. A pair of
  matching undershoots on both sides of a high peak would let us shave it.
* This gives an unambiguous lift with one unbounded height. Cut that height
  into finite bands, use first descent in the translation-invariant part,
  and obtain a proper finite polynomial system. The construction supports
  arbitrary letter weights in any integral domain (`Excursion.weighted`).
* Eliminate the system using its diagonal ideal, specialize to unit weights
  over the integers and convert to the coefficient convention of the question.

The algebraic tools come first; the final theorem assembles the pieces.
-/

noncomputable section
namespace Excursion
open Finset Boundless.Problems.Curated.NondeterministicExcursionAlgebraicity
open scoped TensorProduct Classical

section Diagonal
open Polynomial

/-- A nonzero tensor intertwining the two actions of `y` forces `y` to be
algebraic. Indeed, all multiples of a nonzero coordinate by powers of `y`
lie in the finite span of the left factors. -/
theorem intertwines {F E : Type} [Field F] [Field E] [Algebra F E]
    (y : E) (u : E ⊗[F] E) (hu : u ≠ 0)
    (h : u * (y ⊗ₜ[F] 1) = u * (1 ⊗ₜ[F] y)) : IsAlgebraic F y := by
  classical
  let b := Module.Basis.ofVectorSpace F E
  let e : E ⊗[F] E ≃ₗ[F] _ := TensorProduct.equivFinsuppOfBasisRight b
  obtain ⟨i, hi⟩ : ∃ i, e u i ≠ 0 := by
    by_contra! hn
    apply hu
    apply e.injective
    ext j
    simp [hn]
  let c := (Finsupp.lapply i : _ →ₗ[F] E).comp e.toLinearMap
  have hc (x z : E) : c (x ⊗ₜ[F] z) = b.repr z i • x :=
    TensorProduct.equivFinsuppOfBasisRight_apply_tmul_apply b x z i
  have cne : c u ≠ 0 := hi
  obtain ⟨s, hs⟩ := TensorProduct.exists_finset u
  let V := Submodule.span F (Prod.fst '' (s : Set (E × E)))
  have : Module.Finite F V := Module.Finite.span_of_finite F (s.finite_toSet.image _)
  have eq (n : ℕ) : u * ((y ^ n) ⊗ₜ[F] 1) = u * (1 ⊗ₜ[F] (y ^ n)) := by
    suffices u * (y ⊗ₜ[F] 1) ^ n = u * (1 ⊗ₜ[F] y) ^ n by
      simpa only [Algebra.TensorProduct.tmul_pow, one_pow] using this
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, pow_succ, ← mul_assoc, ih, mul_right_comm, h, mul_right_comm, mul_assoc]
  have hpow (n : ℕ) : y ^ n * c u ∈ V := by
    have he : y ^ n * c u = c (u * ((y ^ n) ⊗ₜ[F] 1)) := by
      rw [hs, sum_mul, map_sum, map_sum, mul_sum]
      apply sum_congr rfl
      intro p _
      rw [Algebra.TensorProduct.tmul_mul_tmul, hc, hc, mul_one, mul_smul_comm, mul_comm (y ^ n)]
    rw [he, eq, hs, sum_mul, map_sum]
    apply V.sum_mem
    intro p hp
    rw [Algebra.TensorProduct.tmul_mul_tmul, hc, mul_one]
    exact V.smul_mem _ (Submodule.subset_span ⟨p, hp, rfl⟩)
  let f : F[X] →ₗ[F] E := (LinearMap.mulRight F (c u)).comp (aeval y).toLinearMap
  have hf (p : F[X]) : f p ∈ V := by
    change aeval y p * c u ∈ V
    rw [aeval_eq_sum_range, sum_mul]
    apply V.sum_mem
    intro n _
    rw [smul_mul_assoc]
    exact V.smul_mem _ (hpow n)
  by_contra hn
  have inj : Function.Injective (aeval (R := F) y) := transcendental_iff_injective.mp hn
  apply Polynomial.not_finite (R := F)
  apply Module.Finite.of_injective (f.codRestrict V hf)
  intro p q hpq
  exact inj (mul_right_cancel₀ cne (congrArg Subtype.val hpq))

/-- Transfer the diagonal test to fraction fields. The multiplication map
detects that the tensor has not disappeared upon passage to the fields. -/
theorem diagonalTest {R A : Type} [CommRing R] [IsDomain R] [CommRing A] [IsDomain A]
    [Algebra R A] (hin : Function.Injective (algebraMap R A)) (y : A) (u : A ⊗[R] A)
    (hu : Algebra.TensorProduct.lmul' R u ≠ 0)
    (h : u * (y ⊗ₜ[R] 1) = u * (1 ⊗ₜ[R] y)) : IsAlgebraic R y := by
  let F := FractionRing R
  let E := FractionRing A
  let j := algebraMap A E
  have hj : Function.Injective j := IsFractionRing.injective A E
  have hr : Function.Injective (algebraMap R E) := by
    rw [IsScalarTower.algebraMap_eq R A E]
    exact hj.comp hin
  let : Algebra F E := (IsFractionRing.lift (K := F) hr).toAlgebra
  have : IsScalarTower R F E := IsScalarTower.of_algebraMap_eq (R := R) (S := F) (A := E)
    fun x => (IsFractionRing.lift_algebraMap (K := F) hr x).symm
  let f := IsScalarTower.toAlgHom R A E
  let g : A ⊗[R] A →ₐ[R] E ⊗[F] E :=
    (Algebra.TensorProduct.mapOfCompatibleSMul F R R E E).comp (Algebra.TensorProduct.map f f)
  have hg (x z : A) : g (x ⊗ₜ[R] z) = j x ⊗ₜ[F] j z := by
    simp only [g, AlgHom.comp_apply, Algebra.TensorProduct.map_tmul,
      Algebra.TensorProduct.mapOfCompatibleSMul_tmul, f, IsScalarTower.toAlgHom_apply, j]
  have hm (v : A ⊗[R] A) : Algebra.TensorProduct.lmul' F (g v) =
      j (Algebra.TensorProduct.lmul' R v) := by
    induction v using TensorProduct.inductionOn with
    | tmul x z => rw [hg, Algebra.TensorProduct.lmul'_apply_tmul,
        Algebra.TensorProduct.lmul'_apply_tmul, map_mul]
    | add x z hx hz => rw [map_add, map_add, hx, hz, map_add, map_add]
  have hne : g u ≠ 0 := by
    intro he
    apply hu
    apply hj
    rw [← hm, he, map_zero, map_zero]
  apply (isAlgebraic_algebraMap_iff (R := R) hj).mp
  apply (IsFractionRing.isAlgebraic_iff R F E).mpr
  apply intertwines (j y) (g u) hne
  simpa only [map_mul, hg, map_one] using congrArg g h

end Diagonal

section Systems
variable {R : Type} [CommRing R] [IsDomain R]
local notation "Series" => PowerSeries R
local notation "Base" => Polynomial R

/-- Algebraic elimination for a proper polynomial system. A presentation by
membership in the generated algebra makes the statement insensitive to the
number, shape or degree of the polynomial summands. -/
theorem properSystem {I : Type} [Finite I] (v : I → Series)
    (sys : ∀ i, ∃ a : R, ∃ p ∈ Algebra.adjoin Base (Set.range v),
      v i = PowerSeries.C a + PowerSeries.X * p) (i : I) : IsAlgebraic Base (v i) := by
  let B := Series ⊗[Base] Series
  let l : Series →ₐ[Base] B := Algebra.TensorProduct.includeLeft
  let r : Series →ₐ[Base] B := Algebra.TensorProduct.includeRight
  let d (z : Series) := l z - r z
  let J : Ideal B := Ideal.span (Set.range (fun j => d (v j)))
  have hd (z : Series) (hz : z ∈ Algebra.adjoin Base (Set.range v)) : d z ∈ J := by
    induction hz using Algebra.adjoin_induction with
    | mem z hz =>
      obtain ⟨j, rfl⟩ := hz
      exact Ideal.subset_span ⟨j, rfl⟩
    | algebraMap a => simp [d]
    | add x y _ _ hx hy =>
      have he : d (x + y) = d x + d y := by simp only [d, map_add]; ring
      rw [he]
      exact J.add_mem hx hy
    | mul x y _ _ hx hy =>
      have he : d (x * y) = l x * d y + r y * d x := by simp only [d, map_mul]; ring
      rw [he]
      exact J.add_mem (J.mul_mem_left _ hy) (J.mul_mem_left _ hx)
  have fix (p : Base) : l (p : Series) = r (p : Series) := by
    change l (algebraMap Base Series p) = r (algebraMap Base Series p)
    rw [l.commutes, r.commutes]
  have fx : l PowerSeries.X = r PowerSeries.X := by simpa using fix Polynomial.X
  have fc (a : R) : l (PowerSeries.C a) = r (PowerSeries.C a) := by
    simpa only [Polynomial.coe_C] using fix (Polynomial.C a)
  let X : B := l PowerSeries.X
  have hJ : J ≤ Ideal.span {X} * J := by
    apply Ideal.span_le.mpr
    rintro z ⟨j, rfl⟩
    obtain ⟨a, p, hp, he⟩ := sys j
    apply Ideal.mem_span_singleton_mul.mpr
    refine ⟨d p, hd p hp, ?_⟩
    simp only [d, he, map_add, map_mul, fc, fx, X]
    ring
  have fg : J.FG := Submodule.fg_span (Set.finite_range _)
  obtain ⟨u, hu, hkill⟩ := Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul
    (Ideal.span {X}) J fg hJ
  apply diagonalTest (R := Base) (A := Series) (Polynomial.coe_injective R) (v i) u
  · obtain ⟨z, hz⟩ := Ideal.mem_span_singleton.mp hu
    let m : B →ₐ[Base] Series := Algebra.TensorProduct.lmul' Base
    have mx : m X = PowerSeries.X := by
      change Algebra.TensorProduct.lmul' Base (PowerSeries.X ⊗ₜ[Base] (1 : Series)) = _
      rw [Algebra.TensorProduct.lmul'_apply_tmul, mul_one]
    intro hn
    change m u = 0 at hn
    have cut := congrArg PowerSeries.constantCoeff (congrArg m hz)
    simp [hn, mx] at cut
  · have hi : u * (l (v i) - r (v i)) = 0 :=
      hkill (d (v i)) (Ideal.subset_span ⟨i, rfl⟩)
    rw [mul_sub, sub_eq_zero] at hi
    exact hi

end Systems

/-- The coefficient convention used in the question. -/
theorem powerCoeffs (c : ℕ → ℕ) (s : PowerSeries ℤ)
    (hs : ∀ k, PowerSeries.coeff k s = c k) (j k : ℕ) :
    PowerSeries.coeff k (s ^ j) = seriesPowCoeff (fun n => c n) j k := by
  induction j generalizing k with
  | zero => simp [seriesPowCoeff, PowerSeries.coeff_one]
  | succ j ih =>
    rw [pow_succ, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp only [seriesPowCoeff, ih, hs]

/-- Turn a nonzero polynomial over integer polynomials into the rectangular
array in the catalog statement. -/
theorem rectangular (c : ℕ → ℕ) (s : PowerSeries ℤ) (hs : ∀ n, PowerSeries.coeff n s = c n)
    (h : IsAlgebraic (Polynomial ℤ) s) : IsAlgebraicOGF c := by
  obtain ⟨p, hp, he⟩ := h
  let dy := p.natDegree
  let dx := (range (dy + 1)).sup fun j => (p.coeff j).natDegree
  have bound (j : ℕ) (hj : j < dy + 1) : (p.coeff j).natDegree ≤ dx :=
    Finset.le_sup (f := fun j => (p.coeff j).natDegree) (mem_range.mpr hj)
  refine ⟨dx, dy, fun i j => (p.coeff j.val).coeff i.val, ?_, ?_⟩
  · let q := p.coeff dy
    have hq : q ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hp
    refine ⟨⟨q.natDegree, Nat.lt_succ_of_le (bound dy (Nat.lt_succ_self _))⟩,
      ⟨dy, Nat.lt_succ_self _⟩, ?_⟩
    exact (Polynomial.coeff_natDegree (p := q)).trans_ne (Polynomial.leadingCoeff_ne_zero.mpr hq)
  intro k
  rw [sum_comm]
  have hk := congrArg (PowerSeries.coeff k) he
  rw [Polynomial.aeval_eq_sum_range, map_sum, map_zero] at hk
  refine Eq.trans ?_ hk
  rw [← Fin.sum_univ_eq_sum_range]
  apply sum_congr rfl
  intro j _
  let q := p.coeff j.val
  change _ = PowerSeries.coeff k (q • s ^ j.val)
  rw [Algebra.smul_def]
  have hq : algebraMap (Polynomial ℤ) (PowerSeries ℤ) q =
      ∑ i : Fin (dx + 1), PowerSeries.C (q.coeff i.val) * PowerSeries.X ^ i.val := by
    nth_rw 1 [Polynomial.as_sum_range_C_mul_X_pow' q (Nat.lt_succ_of_le (bound _ j.isLt))]
    rw [map_sum, ← Fin.sum_univ_eq_sum_range]
    apply sum_congr rfl
    intro i _
    rw [map_mul, map_pow]
    change ((Polynomial.C (q.coeff i.val) : Polynomial ℤ) : PowerSeries ℤ) *
      ((Polynomial.X : Polynomial ℤ) : PowerSeries ℤ) ^ i.val = _
    rw [Polynomial.coe_C, Polynomial.coe_X]
  rw [hq, sum_mul, map_sum]
  apply sum_congr rfl
  intro i _
  rw [mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul', powerCoeffs c s hs]
  split <;> simp [q]

/-!
A finite-state walk on a half strip. The bottom band has its own transitions;
above it the transitions are translation invariant and change the band by
at most one. The first descent series will replace the entire upper strip.
The weight of an edge is a constant in the coefficient domain.
-/
section Bands
variable {R : Type} [CommRing R] {Q E : Type} [Fintype E]
variable (f : Q → E → ℕ × Q) (g : E → R)
local notation "Series" => PowerSeries R

/-- In positive band `l + 1`, the next band is `l + d` with `d` in `{0,1,2}`. -/
def Bulk (w : ℕ → Q → Series) : Prop :=
  ∀ l q, w (l + 1) q = PowerSeries.X *
    ∑ e, PowerSeries.C (g e) * w (l + (f q e).1) (f q e).2

theorem bulk_unique {w v : ℕ → Q → Series} (hw : Bulk f g w) (hv : Bulk f g v)
    (h0 : ∀ q, w 0 q = v 0 q) : w = v := by
  suffices ∀ n l q, PowerSeries.coeff n (w l q) = PowerSeries.coeff n (v l q) by
    funext l q
    exact PowerSeries.ext fun n => this n l q
  intro n
  induction n with
  | zero =>
    intro l q
    cases l with
    | zero => rw [h0]
    | succ l => rw [hw, hv, PowerSeries.coeff_zero_X_mul, PowerSeries.coeff_zero_X_mul]
  | succ n ih =>
    intro l q
    cases l with
    | zero => rw [h0]
    | succ l =>
      rw [hw, hv, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_succ_X_mul, map_sum, map_sum]
      simp only [PowerSeries.coeff_C_mul, ih]

variable [DecidableEq Q]

/-- Coefficients of first passage to state `r` in band zero. -/
def descentCount (r : Q) : ℕ → ℕ → Q → R
  | 0, l, q => if l = 0 ∧ q = r then 1 else 0
  | _ + 1, 0, _ => 0
  | n + 1, l + 1, q => ∑ e, g e * descentCount r n (l + (f q e).1) (f q e).2

def descent (r : Q) (l : ℕ) (q : Q) : Series :=
  PowerSeries.mk fun n => descentCount f g r n l q

theorem descent_base (r q : Q) : descent f g r 0 q = if q = r then 1 else 0 := by
  ext n
  cases n with
  | zero => by_cases h : q = r <;> simp [descent, descentCount, h]
  | succ n => by_cases h : q = r <;> simp [descent, descentCount, h, PowerSeries.coeff_one]

theorem descent_bulk (r : Q) : Bulk f g (descent f g r) := by
  intro l q
  ext n
  cases n with
  | zero => rw [PowerSeries.coeff_zero_X_mul]; simp [descent, descentCount]
  | succ n =>
    rw [PowerSeries.coeff_succ_X_mul, map_sum]
    simp [descent, descentCount, PowerSeries.coeff_C_mul]

variable [Fintype Q]

/-- First-step recurrence and the values one band below determine all values. -/
theorem through_band {w : ℕ → Q → Series} (hw : Bulk f g w) (l : ℕ) (q : Q) :
    w (l + 1) q = ∑ r, descent f g r 1 q * w l r := by
  let u (m : ℕ) (p : Q) := w (l + m) p
  let v (m : ℕ) (p : Q) := ∑ r, descent f g r m p * w l r
  have hu : Bulk f g u := by
    intro m p
    simp only [u, ← Nat.add_assoc]
    exact hw (l + m) p
  have hv : Bulk f g v := by
    intro m p
    dsimp [v]
    simp only [descent_bulk f g _ m p, mul_assoc, sum_mul, ← mul_sum]
    congr 1
    rw [sum_comm]
    simp only [mul_sum]
  have h0 : ∀ p, u 0 p = v 0 p := by
    intro p
    simp [u, v, descent_base]
  exact congrFun (congrFun (bulk_unique f g hu hv h0) 1) q

theorem constant_mem (U : Subalgebra (Polynomial R) Series) (a : R) : PowerSeries.C a ∈ U := by
  rw [← Polynomial.coe_C]
  exact U.algebraMap_mem (Polynomial.C a)

omit [DecidableEq Q] in
/-- Every boundary series is algebraic. `ground` asks that each bottom row
be a constant plus `X` times a polynomial in the first two bands. -/
theorem bands_algebraic [IsDomain R] (small : ∀ q e, (f q e).1 ≤ 2) (w : ℕ → Q → Series)
    (hw : Bulk f g w)
    (ground : ∀ U : Subalgebra (Polynomial R) Series, (∀ l, l ≤ 1 → ∀ q, w l q ∈ U) →
      ∀ q, ∃ a : R, ∃ p ∈ U, w 0 q = PowerSeries.C a + PowerSeries.X * p)
    (q : Q) : IsAlgebraic (Polynomial R) (w 0 q) := by
  classical
  let y : Option Q × Q → Series := fun z => match z.1 with
    | none => w 0 z.2
    | some r => descent f g r 1 z.2
  let U := Algebra.adjoin (Polynomial R) (Set.range y)
  have w0 (p : Q) : w 0 p ∈ U := Algebra.subset_adjoin ⟨(none, p), rfl⟩
  have t1 (r p : Q) : descent f g r 1 p ∈ U := Algebra.subset_adjoin ⟨(some r, p), rfl⟩
  have low (l : ℕ) (hl : l ≤ 1) (p : Q) : w l p ∈ U := by
    interval_cases l
    · exact w0 p
    · rw [through_band f g hw 0 p]
      exact U.sum_mem fun r _ => U.mul_mem (t1 r p) (w0 r)
  have first (r : Q) (l : ℕ) (hl : l ≤ 2) (p : Q) : descent f g r l p ∈ U := by
    interval_cases l
    · rw [descent_base]; split
      · exact U.one_mem
      · exact U.zero_mem
    · exact t1 r p
    · rw [through_band f g (descent_bulk f g r) 1 p]
      exact U.sum_mem fun a _ => U.mul_mem (t1 a p) (t1 r a)
  suffices ∀ z, ∃ a : R, ∃ p ∈ U, y z = PowerSeries.C a + PowerSeries.X * p from
    properSystem y this (none, q)
  rintro ⟨_ | r, p⟩
  · exact ground U low p
  · refine ⟨0, ∑ e, PowerSeries.C (g e) * descent f g r (0 + (f p e).1) (f p e).2, ?_, ?_⟩
    · exact U.sum_mem fun e _ => U.mul_mem (constant_mem U (g e))
        (first r _ (by simpa using small p e) _)
    · rw [map_zero, zero_add]
      exact descent_bulk f g r 0 p

end Bands

/-!
Bounding the separation of two compatible walks.

At threshold t below a high peak of the difference walk, take the two
positions just outside the component above t which contains the peak.
Both undershoots are in {1,...,D}. Two thresholds have the same pair of
undershoots. Flatten the two strips between their crossings, translating
the middle down. This changes no increment except by replacing it by zero.
-/

def radius (D : ℕ) : ℕ := D + 1 + D * D

def Cross (x : ℕ → ℤ) (n p : ℕ) (t : ℤ) (l r : ℕ) : Prop :=
  l < p ∧ p < r ∧ r ≤ n ∧ x l < t ∧ x r < t ∧
    (∀ j, l < j → j < r → t ≤ x j)

theorem crossings (x : ℕ → ℤ) {n p : ℕ} (hp : p ≤ n) {t : ℤ}
    (h0 : x 0 < t) (hn : x n < t) (ht : t ≤ x p) :
    ∃ l r, Cross x n p t l r := by
  let L := (range (p + 1)).filter fun i => x i < t
  let R := (Icc p n).filter fun i => x i < t
  have eL : L.Nonempty := ⟨0, mem_filter.mpr ⟨mem_range.mpr (by omega), h0⟩⟩
  have eR : R.Nonempty := ⟨n, mem_filter.mpr ⟨mem_Icc.mpr ⟨hp, le_rfl⟩, hn⟩⟩
  let l := L.max' eL
  let r := R.min' eR
  obtain ⟨hl, hlt⟩ := mem_filter.mp (L.max'_mem eL)
  obtain ⟨hr, hrt⟩ := mem_filter.mp (R.min'_mem eR)
  have hlp : l ≤ p := Nat.le_of_lt_succ (mem_range.mp hl)
  have hpr : p ≤ r ∧ r ≤ n := mem_Icc.mp hr
  have hne : l ≠ p := by intro e; change x l < t at hlt; rw [e] at hlt; omega
  have hne' : r ≠ p := by intro e; change x r < t at hrt; rw [e] at hrt; omega
  refine ⟨l, r, by omega, by omega, hpr.2, hlt, hrt, ?_⟩
  intro j hj hj'
  by_contra! hm
  by_cases h : j ≤ p
  · have hjm : j ∈ L := mem_filter.mpr ⟨mem_range.mpr (by omega), hm⟩
    exact (not_le.mpr hj) (le_max' L j hjm)
  · have hjm : j ∈ R := mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩, hm⟩
    exact (not_le.mpr hj') (min'_le R j hjm)

/-- The two crossing values lie at most D below the threshold. -/
theorem underside {x : ℕ → ℤ} {n p l r D : ℕ} {t : ℤ}
    (h : Cross x n p t l r)
    (step : ∀ j, j < n → |x (j+1) - x j| ≤ (D : ℤ)) :
    t - D ≤ x l ∧ t - D ≤ x r := by
  obtain ⟨hl, hr, hn, _, _, inner⟩ := h
  have a := inner (l+1) (by omega) (by omega)
  have b := inner (r-1) (by omega) (by omega)
  have c := abs_le.mp (step l (by omega))
  have d := abs_le.mp (step (r-1) (by omega))
  rw [Nat.sub_add_cancel (by omega)] at d
  omega

/-- Extract four cuts `a < b < p < c < d` with equal drop on both sides. -/
theorem cuts (D : ℕ) (x : ℕ → ℤ) {n p : ℕ} (hp : p ≤ n)
    (h0 : x 0 ≤ (D : ℤ)) (hn : x n = 0)
    (step : ∀ j, j < n → |x (j+1) - x j| ≤ (D : ℤ))
    (peak : (radius D : ℤ) < x p) :
    ∃ a b c d, a < b ∧ b < p ∧ p < c ∧ c < d ∧ d ≤ n ∧
      0 ≤ x a ∧ 0 ≤ x d ∧ x a < x b ∧ x b - x a = x c - x d ∧
      (∀ j, a < j → j < d → x a < x j ∧ x d < x j) ∧
      ∀ j, b < j → j < c → x b < x j := by
  let T := Fin (D * D + 1)
  let t (i : T) : ℤ := (D : ℤ) + 1 + i.val
  have ex (i : T) : ∃ l r, Cross x n p (t i) l r := by
    have := i.isLt
    apply crossings x hp
    · unfold t; omega
    · unfold t; omega
    · unfold radius at peak
      unfold t
      omega
  choose l r hlr using ex
  have ls (i : T) : t i - D ≤ x (l i) ∧ t i - D ≤ x (r i) :=
    underside (hlr i) step
  let code (i : T) : Fin D × Fin D :=
    (⟨(t i - x (l i) - 1).toNat, by have := (ls i).1; have := (hlr i).2.2.2.1; omega⟩,
     ⟨(t i - x (r i) - 1).toNat, by have := (ls i).2; have := (hlr i).2.2.2.2.1; omega⟩)
  obtain ⟨i, j, hij, he⟩ := Fintype.exists_ne_map_eq_of_card_lt code
    (by simp [T, Fintype.card_prod])
  obtain ⟨i, j, hlt, he⟩ : ∃ i j : T, i.val < j.val ∧ code i = code j := by
    rcases lt_or_gt_of_ne hij with h | h
    · exact ⟨i, j, h, he⟩
    · exact ⟨j, i, h, he.symm⟩
  have lcode : (t i - x (l i) - 1).toNat = (t j - x (l j) - 1).toNat :=
    congrArg (fun z : Fin D × Fin D => z.1.val) he
  have rcode : (t i - x (r i) - 1).toNat = (t j - x (r j) - 1).toNat :=
    congrArg (fun z : Fin D × Fin D => z.2.val) he
  have hti : (D : ℤ) < t i := by unfold t; omega
  have tij : t i < t j := by unfold t; omega
  have low := ls i
  obtain ⟨ai, di, nd, xa, xd, inside⟩ := hlr i
  obtain ⟨bj, cj, _, xb, xc, deeper⟩ := hlr j
  have ab : l i < l j := by
    by_contra! h
    rcases h.eq_or_lt with heq | hlt'
    · rw [heq] at lcode xb; omega
    · have := deeper (l i) hlt' (by omega); omega
  have cd : r j < r i := by
    by_contra! h
    rcases h.eq_or_lt with heq | hlt'
    · rw [heq] at rcode xd; omega
    · have := deeper (r i) (by omega) hlt'; omega
  refine ⟨l i, l j, r j, r i, ab, bj, cj, cd, nd, by omega, by omega, by omega, by omega, ?_, ?_⟩
  · intro k hk hk'
    have := inside k hk hk'
    omega
  · intro k hk hk'
    exact xb.trans_le (deeper k hk hk')

/-- Lower a positive peak, keeping each new value between the old value and
zero, and using only old or zero increments. -/
theorem lower_peak (D : ℕ) (x : ℕ → ℤ) {n p : ℕ} (hp : p ≤ n)
    (h0 : x 0 ≤ (D : ℤ)) (hn : x n = 0)
    (step : ∀ j, j < n → |x (j+1) - x j| ≤ (D : ℤ))
    (peak : (radius D : ℤ) < x p) :
    ∃ y : ℕ → ℤ, y 0 = x 0 ∧ y n = x n ∧ (0 ≤ y p ∧ y p < x p) ∧
      (∀ i, y i = x i ∨ (0 ≤ y i ∧ y i ≤ x i)) ∧
      ∀ i, y (i+1) - y i = x (i+1) - x i ∨ y (i+1) = y i := by
  obtain ⟨a, b, c, d, ab, bp, pc, cd, dn, ha, hd, up, balance, inner, deep⟩ :=
    cuts D x hp h0 hn step peak
  have mid (i : ℕ) (il : b ≤ i) (ir : i ≤ c) : x b - x a ≤ x i := by
    by_cases e : i = b
    · subst i; omega
    by_cases e' : i = c
    · subst i; omega
    -- Within the inner crossing the old height is at least the upper threshold.
    have := deep i (by omega) (by omega)
    omega
  let y (i : ℕ) := if i ≤ a then x i else if i ≤ b then x a
    else if i ≤ c then x i - (x b - x a) else if i ≤ d then x d else x i
  refine ⟨y, ?_, ?_, ?_, ?_, ?_⟩
  · simp [y]
  · unfold y; split_ifs <;> first | rfl | (congr 1; omega)
  · have := mid p (by omega) (by omega)
    unfold y; split_ifs <;> omega
  · intro i
    by_cases h : a < i ∧ i < d
    · have := inner i h.1 h.2
      have := mid i
      unfold y; split_ifs <;> omega
    · left; unfold y; split_ifs <;> first | rfl | (congr 1; omega)
  · intro i
    have eb : i = b → x i = x b := fun h => congrArg x h
    have ec : i = c → x i = x c := fun h => congrArg x h
    have ea : i = a → x i = x a := fun h => congrArg x h
    have ed : i = d → x i = x d := fun h => congrArg x h
    unfold y; split_ifs <;> omega

theorem shave (D : ℕ) (x : ℕ → ℤ) {n p : ℕ} (hp : p ≤ n)
    (h0 : |x 0| ≤ (D : ℤ)) (hn : x n = 0)
    (step : ∀ j, j < n → |x (j+1) - x j| ≤ (D : ℤ))
    (peak : (radius D : ℤ) < |x p|) :
    ∃ y : ℕ → ℤ, y 0 = x 0 ∧ y n = x n ∧ (y p).natAbs < (x p).natAbs ∧
      (∀ i, (y i).natAbs ≤ (x i).natAbs ∧ min 0 (x i) ≤ y i) ∧
      ∀ i, y (i+1) - y i = x (i+1) - x i ∨ y (i+1) = y i := by
  rcases lt_abs.mp peak with h | h
  · obtain ⟨y, ha, hb, hc, hd, he⟩ := lower_peak D x hp (abs_le.mp h0).2 hn step h
    refine ⟨y, ha, hb, by omega, ?_, he⟩
    intro i
    have := hd i
    omega
  · have step' (i : ℕ) (hi : i < n) : |(-x (i+1)) - -x i| ≤ (D : ℤ) := by
      rw [neg_sub_neg, abs_sub_comm]
      exact step i hi
    obtain ⟨y, ha, hb, hc, hd, he⟩ := lower_peak D (fun i => -x i) hp
      (by have := abs_le.mp h0; omega) (by simp [hn]) step' (by omega)
    refine ⟨fun i => -y i, ?_, ?_, ?_, ?_, ?_⟩ <;> dsimp only
    · omega
    · omega
    · omega
    · intro i
      have := hd i
      omega
    · intro i
      have := he i
      omega

abbrev Word := List (Finset ℤ)

def Bounded (L : ℕ) (w : Word) : Prop := ∀ A ∈ w, ∀ x ∈ A, |x| ≤ (L : ℤ)

/-- A compatible nonnegative walk from h to zero. Values after the last
letter are immaterial. -/
def Route (w : Word) (h : ℤ) (a : ℕ → ℤ) : Prop :=
  a 0 = h ∧ a w.length = 0 ∧ (∀ i, i ≤ w.length → 0 ≤ a i) ∧
    ∀ i (hi : i < w.length), a (i+1) - a i ∈ w[i]

def feasible (w : Word) (h : ℤ) : Prop := ∃ a, Route w h a

theorem route_tail {w : Word} {A : Finset ℤ} {h : ℤ} {a : ℕ → ℤ}
    (ha : Route (A :: w) h a) : a 1 - h ∈ A ∧ Route w (a 1) (fun i => a (i+1)) := by
  obtain ⟨e, f, g, m⟩ := ha
  have m0 : a 1 - a 0 ∈ A := m 0 (by simp)
  rw [e] at m0
  refine ⟨m0, rfl, f, ?_, ?_⟩
  · intro i hi; exact g (i+1) (by simpa)
  · intro i hi; exact m (i+1) (by simpa)

theorem route_prepend {w : Word} {A : Finset ℤ} {h b : ℤ} {a : ℕ → ℤ}
    (hh : 0 ≤ h) (hb : b ∈ A) (ha : Route w (h+b) a) :
    Route (A :: w) h (fun i => Nat.casesOn i h (fun j => a j)) := by
  obtain ⟨e, f, g, m⟩ := ha
  refine ⟨rfl, f, ?_, ?_⟩
  · rintro (_ | i) hi
    · exact hh
    · exact g i (by simpa using hi)
  · rintro (_ | i) hi
    · change a 0 - h ∈ A
      simpa [e] using hb
    · exact m i (by simpa using hi)

theorem feasible_nonneg {w : Word} {h : ℤ} (hw : feasible w h) : 0 ≤ h := by
  obtain ⟨a, e, _, g, _⟩ := hw
  exact e ▸ g 0 (by omega)

@[simp] theorem feasible_nil (h : ℤ) : feasible [] h ↔ h = 0 := by
  constructor
  · rintro ⟨a, e, f, _⟩
    exact e.symm.trans f
  · rintro rfl
    exact ⟨fun _ => 0, rfl, rfl, fun _ _ => le_rfl, fun _ hi => by simp at hi⟩

theorem feasible_cons {w : Word} {A : Finset ℤ} {h : ℤ} (hh : 0 ≤ h) :
    feasible (A :: w) h ↔ ∃ b ∈ A, feasible w (h + b) := by
  constructor
  · rintro ⟨a, ha⟩
    obtain ⟨hb, hw⟩ := route_tail ha
    exact ⟨a 1 - h, hb, (fun i => a (i+1)), by simpa using hw⟩
  · rintro ⟨b, hb, a, ha⟩
    exact ⟨_, route_prepend hh hb ha⟩

/-- Relate the walk presentation to the forward set update from the question. -/
theorem fold_iff (w : Word) (R : Finset ℤ) (hR : ∀ z ∈ R, 0 ≤ z) :
    0 ∈ w.foldl meanderStep R ↔ ∃ z ∈ R, feasible w z := by
  induction w generalizing R with
  | nil => simp
  | cons A w ih =>
    rw [List.foldl_cons, ih _ (by intro z hz; exact (mem_filter.mp hz).2)]
    constructor
    · rintro ⟨z, hz, hw⟩
      obtain ⟨⟨h, b⟩, hm, rfl⟩ := mem_image.mp (mem_filter.mp hz).1
      obtain ⟨hh, hb⟩ := mem_product.mp hm
      exact ⟨h, hh, (feasible_cons (hR h hh)).mpr ⟨b, hb, hw⟩⟩
    · rintro ⟨h, hh, hw⟩
      obtain ⟨b, hb, hv⟩ := (feasible_cons (hR h hh)).mp hw
      refine ⟨h+b, mem_filter.mpr ⟨?_, feasible_nonneg hv⟩, hv⟩
      exact mem_image.mpr ⟨(h,b), mem_product.mpr ⟨hh, hb⟩, rfl⟩

theorem reachable_iff (w : Word) : 0 ∈ reachable w ↔ feasible w 0 := by
  simpa [reachable] using fold_iff w {0} (by simp)

/-- If a second start, at distance at most D, permits a completion, it
permits a completion staying within radius D of the fixed reference path.
Choose one minimizing the area between the two profiles. -/
theorem nearby {L : ℕ} {w : Word} (hw : Bounded L w) {h k : ℤ} {a : ℕ → ℤ}
    (ha : Route w h a) (hk : feasible w k) (init : |k - h| ≤ ((2 * L : ℕ) : ℤ)) :
    ∃ b, Route w k b ∧ ∀ i, i ≤ w.length → |b i - a i| ≤ (radius (2 * L) : ℤ) := by
  classical
  let area (b : ℕ → ℤ) := ∑ i ∈ range (w.length + 1), (b i - a i).natAbs
  have ex : ∃ m, ∃ b, Route w k b ∧ area b = m := by
    obtain ⟨b, hb⟩ := hk
    exact ⟨_, b, hb, rfl⟩
  obtain ⟨b, hb, best⟩ := Nat.find_spec ex
  refine ⟨b, hb, ?_⟩
  intro p hp
  by_contra! high
  let x (i : ℕ) := b i - a i
  have dx (j : ℕ) (hj : j < w.length) : |x (j+1) - x j| ≤ ((2 * L : ℕ) : ℤ) := by
    have hA := hw w[j] (List.getElem_mem hj)
    have := abs_le.mp (hA _ (ha.2.2.2 j hj))
    have := abs_le.mp (hA _ (hb.2.2.2 j hj))
    unfold x
    rw [abs_le]
    omega
  obtain ⟨y, start, stop, strict, hy, inc⟩ := shave (2 * L) x hp
    (by simpa only [x, ha.1, hb.1] using init) (by simp [x, ha.2.1, hb.2.1]) dx high
  let c (i : ℕ) := a i + y i
  have hc : Route w k c := by
    refine ⟨by simp [c, start, x, ha.1, hb.1], by simp [c, stop, x, ha.2.1, hb.2.1], ?_, ?_⟩
    · intro i hi
      have lo := (hy i).2
      have := ha.2.2.1 i hi
      have := hb.2.2.1 i hi
      unfold x at lo
      unfold c
      omega
    · intro i hi
      rcases inc i with H | H
      · unfold x at H
        rw [show c (i+1) - c i = b (i+1) - b i by unfold c; omega]
        exact hb.2.2.2 i hi
      · rw [show c (i+1) - c i = a (i+1) - a i by unfold c; omega]
        exact ha.2.2.2 i hi
  have lt : area c < area b := by
    apply sum_lt_sum
    · intro i _
      simpa [c, x] using (hy i).1
    · exact ⟨p, mem_range.mpr (by omega), by simpa [c, x] using strict⟩
  exact (Nat.find_min ex (lt.trans_eq best)) ⟨c, hc, rfl⟩

section Choice
/-!
Canonical lifts. Read a proposed increment together with its letter. The
mask records the relative heights of lexicographically larger competitors,
discarding competitors which leave the band. A new competitor may branch
at the present letter. The previous lemma makes this truncation exact for
the test at final height zero.
-/

abbrev Offset (L : ℕ) := ↥(Set.Icc (-(radius (2*L) : ℤ)) (radius (2*L) : ℤ))
abbrev Mask (L : ℕ) := Set (Offset L)

def origin (L : ℕ) : Offset L := ⟨0, by simp⟩

variable {L : ℕ}

def update (D : Mask L) (A : Finset ℤ) (a new : ℤ) : Mask L :=
  {z | 0 ≤ new + z.val ∧ ∃ b ∈ A,
    (a < b ∧ z.val = b - a) ∨ ∃ y ∈ D, z.val = y.val + b - a}

/-- Number of accepting lifts, counting decisions of the main walk only. -/
def score : Word → ℤ → Mask L → ℕ
  | [], h, D => if h = 0 ∧ origin L ∉ D then 1 else 0
  | A :: w, h, D => ∑ a ∈ A, if 0 ≤ h + a then
      score w (h+a) (update D A a (h+a)) else 0

/-- Acceptance excludes any already tracked competitor which can stay close
all the way to its endpoint. -/
theorem lift_of_positive (w : Word) (h : ℤ) (D : Mask L) (hh : 0 ≤ h)
    (hs : score w h D ≠ 0) :
    ∃ a, Route w h a ∧ ∀ d ∈ D, ∀ b, Route w (h+d.val) b →
      (∀ i, i ≤ w.length → |b i - a i| ≤ (radius (2*L) : ℤ)) → False := by
  induction w generalizing h D with
  | nil =>
    simp [score] at hs
    obtain ⟨rfl, hs⟩ := hs
    refine ⟨fun _ => 0, ⟨rfl, rfl, fun _ _ => le_rfl, fun _ hi => by simp at hi⟩, ?_⟩
    intro d hd b hb _
    have h0 : (0 : ℤ) + d.val = 0 := (feasible_nil _).mp ⟨b, hb⟩
    have e : d = origin L := Subtype.ext (by simpa [origin] using h0)
    exact hs (e ▸ hd)
  | cons A w ih =>
    rw [score] at hs
    obtain ⟨u, hu, pos⟩ := exists_ne_zero_of_sum_ne_zero hs
    split at pos
    · rename_i hn
      obtain ⟨a, ha, ok⟩ := ih (h+u) (update D A u (h+u)) hn pos
      refine ⟨_, route_prepend hh hu ha, ?_⟩
      intro d hd b hb close
      obtain ⟨hv, ht⟩ := route_tail hb
      have near1 : |b 1 - a 0| ≤ (radius (2*L) : ℤ) := close 1 (by simp)
      rw [ha.1] at near1
      let z : Offset L := ⟨b 1 - (h+u), abs_le.mp near1⟩
      have hz : z ∈ update D A u (h+u) := by
        have nonneg := hb.2.2.1 1 (by simp)
        refine ⟨by dsimp [z]; omega, _, hv, Or.inr ⟨d, hd, ?_⟩⟩
        dsimp [z]; omega
      apply ok z hz (fun i => b (i+1))
      · simpa [z] using ht
      · intro i hi
        exact close (i+1) (by simpa using hi)
    · exact (pos rfl).elim

theorem no_route {w : Word} {h : ℤ} {D : Mask L} (hh : 0 ≤ h)
    (hf : ¬ feasible w h) : score w h D = 0 := by
  by_contra hn
  obtain ⟨a, ha, _⟩ := lift_of_positive w h D hh hn
  exact hf ⟨a, ha⟩

/-- A viable, newly introduced rival necessarily blocks acceptance, even
though the finite mask may discard some particular lifts of that rival. -/
theorem blocked {w : Word} (hw : Bounded L w) {h : ℤ} (hh : 0 ≤ h)
    {D : Mask L} {d : Offset L} (hd : d ∈ D)
    (hs : |d.val| ≤ ((2 * L : ℕ) : ℤ)) (hf : feasible w (h+d.val)) : score w h D = 0 := by
  by_contra hn
  obtain ⟨a, ha, ok⟩ := lift_of_positive w h D hh hn
  obtain ⟨b, hb, close⟩ := nearby hw ha hf (by simpa using hs)
  exact ok d hd b hb close

/-- If a solution exists and no current competitor can finish, the maximal
viable next increment contributes one lift; every other increment contributes
zero. Thus this construction counts words rather than realizations. -/
theorem unique_lift {w : Word} (hw : Bounded L w) {h : ℤ} {D : Mask L}
    (hf : feasible w h) (live : ∀ d ∈ D, 0 ≤ h + d.val)
    (clear : ∀ d ∈ D, ¬ feasible w (h + d.val)) :
    score w h D = 1 := by
  induction w generalizing h D with
  | nil =>
    rw [feasible_nil] at hf
    have ho : origin L ∉ D := by
      intro hm
      exact clear _ hm (by simp [origin, hf])
    simp [score, hf, ho]
  | cons A w ih =>
    have hh := feasible_nonneg hf
    have tail : Bounded L w := fun B hB => hw B (by simp [hB])
    have step := hw A (by simp)
    let F := A.filter fun u => feasible w (h+u)
    have hF : F.Nonempty := by
      obtain ⟨u, hu, hv⟩ := (feasible_cons hh).mp hf
      exact ⟨u, mem_filter.mpr ⟨hu, hv⟩⟩
    let m := F.max' hF
    obtain ⟨hm, fm⟩ : m ∈ A ∧ feasible w (h+m) := mem_filter.mp (F.max'_mem hF)
    have top (b : ℤ) (hb : b ∈ A) (fb : feasible w (h+b)) : b ≤ m :=
      le_max' F b (mem_filter.mpr ⟨hb, fb⟩)
    rw [score, sum_eq_single_of_mem m hm]
    · rw [ite_eq_left (feasible_nonneg fm)]
      apply ih tail fm (D := update D A m (h+m)) (fun _ hz => hz.1)
      rintro z ⟨_, b, hb, (⟨lt, ze⟩ | ⟨y, hy, ze⟩)⟩ fz
      · rw [show h + m + z.val = h + b by omega] at fz
        exact (not_le.mpr lt) (top b hb fz)
      · apply clear y hy
        apply (feasible_cons (live y hy)).mpr
        exact ⟨b, hb, by rwa [show h + y.val + b = h + m + z.val by omega]⟩
    · intro u hu hne
      split
      · rename_i hnu
        by_cases fu : feasible w (h+u)
        · have lt := lt_of_le_of_ne (top u hu fu) hne
          have small : |m-u| ≤ ((2 * L : ℕ) : ℤ) := by
            have := abs_le.mp (step m hm)
            have := abs_le.mp (step u hu)
            rw [abs_le]; omega
          let z : Offset L := ⟨m-u, abs_le.mp (small.trans (by unfold radius; omega))⟩
          have eq : h + u + z.val = h + m := by dsimp [z]; omega
          apply blocked tail hnu (d := z) _ small (eq.symm ▸ fm)
          exact ⟨by rw [eq]; exact feasible_nonneg fm, m, hm, Or.inl ⟨lt, rfl⟩⟩
        · exact no_route hnu fu
      · rfl

theorem score_start {w : Word} (hw : Bounded L w) :
    score w 0 (∅ : Mask L) = if 0 ∈ reachable w then 1 else 0 := by
  split
  · rename_i h
    exact unique_lift hw ((reachable_iff w).mp h) (by simp) (by simp)
  · rename_i h
    exact no_route le_rfl (mt (reachable_iff w).mpr h)
end Choice

section Counts
abbrev Letter (S : NStepSet) := ↥S.steps
abbrev Edge (S : NStepSet) := (A : Letter S) × ↥A.val

def decode {S : NStepSet} {n : ℕ} (w : Fin n → Letter S) : Word :=
  List.ofFn fun i => (w i).val

def stepBound (S : NStepSet) := (S.steps.biUnion id).sup Int.natAbs

theorem step_small {S : NStepSet} (e : Edge S) : |e.2.val| ≤ (stepBound S : ℤ) := by
  rw [← Int.natCast_natAbs]
  exact Int.ofNat_le.mpr (le_sup (f := Int.natAbs) (mem_biUnion.mpr ⟨_, e.1.property, e.2.property⟩))

theorem bounded_decode (S : NStepSet) {n : ℕ} (w : Fin n → Letter S) :
    Bounded (stepBound S) (decode w) := by
  intro A hA b hb
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hA
  exact step_small (S := S) ⟨w i, b, hb⟩

variable (S : NStepSet) {R : Type} [CommRing R] (P : Letter S → R) {L : ℕ}

/-- The weight belongs to the letter, not to the choice of an increment. -/
def weightedCount (n : ℕ) : R :=
  ∑ w : Fin n → Letter S, if 0 ∈ reachable (decode w) then ∏ i, P (w i) else 0

def total (h : ℤ) (D : Mask L) (n : ℕ) : R :=
  ∑ w : Fin n → Letter S, (∏ i, P (w i)) * (score (decode w) h D : R)

theorem total_start (n : ℕ) :
    total S P 0 (∅ : Mask (stepBound S)) n = weightedCount S P n := by
  unfold total weightedCount
  apply sum_congr rfl
  intro w _
  rw [score_start (bounded_decode S w)]
  split <;> simp

theorem ones_count (n : ℕ) :
    weightedCount S (fun _ => (1 : ℤ)) n = (excursionCount S n : ℤ) := by
  unfold weightedCount excursionCount
  rw [card_filter, Nat.cast_sum]
  apply sum_congr rfl
  intro w _
  simp [decode]

theorem total_zero (h : ℤ) (D : Mask L) :
    total S P h D 0 = if h = 0 ∧ origin L ∉ D then 1 else 0 := by
  unfold total
  rw [Fintype.sum_unique]
  simp [decode, score]

/-- Resolve a word into its first letter, its chosen lift there and its tail. -/
theorem total_succ (h : ℤ) (D : Mask L) (n : ℕ) :
    total S P h D (n+1) = ∑ e : Edge S, P e.1 * (if 0 ≤ h + e.2.val then
      total S P (h + e.2.val) (update D e.1.val e.2.val (h + e.2.val)) n else 0) := by
  unfold total
  rw [← (Fin.consEquiv (n := n) (fun _ => Letter S)).sum_comp, Fintype.sum_prod_type,
    Fintype.sum_sigma]
  apply sum_congr rfl
  intro A _
  have dec (w : Fin n → Letter S) :
      decode ((Fin.consEquiv (n := n) (fun _ => Letter S)) (A,w)) = A.val :: decode w := by
    change List.ofFn (fun i => (Fin.cons (α := fun _ => Letter S) A w i).val) = _
    rw [List.ofFn_succ]
    simp [decode]
  have wt (w : Fin n → Letter S) :
      (∏ i, P ((Fin.consEquiv (n := n) (fun _ => Letter S)) (A,w) i)) =
        P A * ∏ i, P (w i) := by
    change (∏ i, P (Fin.cons (α := fun _ => Letter S) A w i)) = _
    rw [Fin.prod_univ_succ]
    simp
  simp only [wt, dec, score, Nat.cast_sum, mul_sum]
  rw [sum_comm, ← sum_coe_sort]
  apply sum_congr rfl
  intro a _
  by_cases ha : 0 ≤ h + a.val <;> simp [ha, mul_sum, mul_assoc]

def walks (h : ℤ) (D : Mask L) : PowerSeries R := PowerSeries.mk (total S P h D)

theorem walks_eq (h : ℤ) (D : Mask L) :
    walks S P h D = PowerSeries.C (total S P h D 0) + PowerSeries.X *
      ∑ e : Edge S, PowerSeries.C (P e.1) * (if 0 ≤ h + e.2.val then
        walks S P (h + e.2.val) (update D e.1.val e.2.val (h + e.2.val)) else 0) := by
  ext n
  cases n with
  | zero =>
    rw [map_add, PowerSeries.coeff_zero_C, PowerSeries.coeff_zero_X_mul, add_zero]
    exact PowerSeries.coeff_mk _ _
  | succ n =>
    rw [map_add, PowerSeries.coeff_succ_C, zero_add, PowerSeries.coeff_succ_X_mul, map_sum]
    simp only [walks, PowerSeries.coeff_mk, total_succ, PowerSeries.coeff_C_mul]
    apply sum_congr rfl
    intro e _
    split <;> simp
end Counts

section Conclusion
/-! Block heights so one step can change the block index by at most one.
Even after a downward step from a positive block, every offset in the mask
fits above the floor. Only block zero needs a separate transition rule. -/

theorem high_update {L : ℕ} (D : Mask L) (A : Finset ℤ) (a h k : ℤ)
    (hh : (radius (2*L) : ℤ) ≤ h) (hk : (radius (2*L) : ℤ) ≤ k) :
    update D A a h = update D A a k := by
  ext z
  have low : -(radius (2*L) : ℤ) ≤ z.val := z.property.1
  simp [update, show 0 ≤ h + z.val by omega, show 0 ≤ k + z.val by omega]

theorem split_height (W k : ℕ) (hW : 0 < W) (z : ℤ)
    (hz : 0 ≤ z) (lt : z < ((k : ℤ) + 1) * W) :
    ∃ d : ℕ, d ≤ k ∧ ∃ r : Fin W, z = (d : ℤ) * W + r.val := by
  have lt' : z.toNat < (k + 1) * W := by
    have := Int.toNat_of_nonneg hz
    exact_mod_cast (show (z.toNat : ℤ) < ((k : ℤ) + 1) * W by rwa [this])
  refine ⟨z.toNat / W, Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hW).mpr lt'),
    ⟨z.toNat % W, Nat.mod_lt _ hW⟩, ?_⟩
  have he : z.toNat = z.toNat / W * W + z.toNat % W := by
    rw [mul_comm, Nat.div_add_mod]
  have he' := congrArg (fun m : ℕ => (m : ℤ)) he
  simpa only [Int.natCast_add, Int.natCast_mul, Int.toNat_of_nonneg hz] using he'

variable (S : NStepSet)

def width : ℕ := radius (2 * stepBound S) + stepBound S + 1

abbrev State := Fin (width S) × Mask (stepBound S)

variable {R : Type} [CommRing R] (P : Letter S → R)

def band (l : ℕ) (q : State S) : PowerSeries R :=
  walks S P ((l : ℤ) * width S + q.1.val) q.2

/-- One transition uniform in the index of the positive band. -/
theorem uniform_next (q : State S) (e : Edge S) :
    ∃ t : ℕ × State S, t.1 ≤ 2 ∧ ∀ l : ℕ,
      let h := ((l+1 : ℕ) : ℤ) * width S + q.1.val + e.2.val
      (if 0 ≤ h then walks S P h (update q.2 e.1.val e.2.val h) else 0) =
        band S P (l+t.1) t.2 := by
  let z := (width S : ℤ) + q.1.val + e.2.val
  have hq := q.1.isLt
  have he := abs_le.mp (step_small e)
  have hw : width S = radius (2 * stepBound S) + stepBound S + 1 := rfl
  have hz : (radius (2 * stepBound S) : ℤ) ≤ z := by unfold z; omega
  obtain ⟨d, hd, r, hr⟩ := split_height (width S) 2 (by omega) z (by omega)
    (by unfold z; norm_num; omega)
  refine ⟨(d, r, update q.2 e.1.val e.2.val z), hd, ?_⟩
  intro l
  dsimp only [band]
  have hn : 0 ≤ (l : ℤ) * width S := by positivity
  have high : (radius (2 * stepBound S) : ℤ) ≤
      ((l+1 : ℕ) : ℤ) * width S + q.1.val + e.2.val := by
    rw [Int.natCast_add, Int.natCast_one, add_mul, one_mul]
    unfold z at hz
    omega
  rw [ite_eq_left (by omega), high_update _ _ _ _ z high hz]
  congr 1
  rw [Int.natCast_add, Int.natCast_one, Int.natCast_add, add_mul, add_mul, one_mul]
  unfold z at hr
  omega

theorem bulk_band : ∃ f : State S → Edge S → ℕ × State S,
    (∀ q e, (f q e).1 ≤ 2) ∧ Bulk f (fun e => P e.1) (band S P) := by
  choose f hf trans using uniform_next S P
  refine ⟨f, hf, ?_⟩
  intro l q
  have pos : 0 < ((l+1 : ℕ) : ℤ) * width S + q.1.val := by
    have : 0 < width S := by unfold width; omega
    positivity
  unfold band at *
  rw [walks_eq, total_zero, ite_eq_right (by intro h; exact pos.ne' h.1), map_zero, zero_add]
  congr 1
  apply sum_congr rfl
  exact fun e _ => congrArg (PowerSeries.C (P e.1) * ·) (trans q e l)

theorem ground_band (U : Subalgebra (Polynomial R) (PowerSeries R))
    (low : ∀ l, l ≤ 1 → ∀ q, band S P l q ∈ U) (q : State S) :
    ∃ a : R, ∃ p ∈ U, band S P 0 q = PowerSeries.C a + PowerSeries.X * p := by
  simp only [band, Nat.cast_zero, zero_mul, zero_add]
  rw [walks_eq]
  refine ⟨_, _, ?_, rfl⟩
  apply U.sum_mem
  intro e _
  apply U.mul_mem (constant_mem U _)
  split
  · rename_i h
    have hq := q.1.isLt
    have he := abs_le.mp (step_small e)
    have hw : stepBound S < width S := by unfold width; omega
    obtain ⟨d, hd, r, hr⟩ := split_height (width S) 1 (by omega) _ h (by norm_num; omega)
    rw [hr]
    exact low d hd (r, _)
  · exact U.zero_mem

/-- Arbitrary letter weights in an integral domain are allowed. In particular,
one can keep a separate indeterminate for each letter. -/
theorem weighted [IsDomain R] :
    IsAlgebraic (Polynomial R) (PowerSeries.mk (weightedCount S P)) := by
  obtain ⟨f, small, recu⟩ := bulk_band S P
  let start : State S := (⟨0, by unfold width; omega⟩, ∅)
  have he : PowerSeries.mk (weightedCount S P) = band S P 0 start := by
    ext n
    simp only [start, band, Nat.cast_zero, zero_mul, zero_add, walks, PowerSeries.coeff_mk,
      total_start]
  rw [he]
  exact bands_algebraic f _ small _ recu (ground_band S P) start

theorem solve (S : NStepSet) : IsAlgebraicOGF (excursionCount S) := by
  refine rectangular _ _ ?_ (weighted S (fun _ => (1 : ℤ)))
  intro n
  rw [PowerSeries.coeff_mk, ones_count]
end Conclusion

end Excursion
end

theorem BR.solution : Boundless.Problems.Curated.NondeterministicExcursionAlgebraicity.Goal := by
  intro S
  exact Excursion.solve S
