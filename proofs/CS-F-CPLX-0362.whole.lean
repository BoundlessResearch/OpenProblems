import Boundless.Problems.Curated.CsFCplx0327IsThereA2nProbabilisticAlgebraicCommu
import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Basic.Complex.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# CS-F-CPLX-0362: 2n algebraic communication lower bound for inner product

We prove `Boundless.Problems.Curated.AlgebraicCommunicationInnerProduct.Goal`:
for every `n >= 3`, every bounded-error (error <= 1/3) finite-support probabilistic
algebraic communication protocol recognizing `S(IP_n)` over `ℝ` or `V(IP_n)` over `ℂ`
has cost at least `2 * n`.

## Proof outline

Work over any characteristic-zero field `K` (instantiated at `ℝ` and `ℂ`), with polynomial
ring `K[X_0, ..., X_{n-1}, Y_0, ..., Y_{n-1}]` and inner-product polynomial
`ipPoly = ∑ i, X_i * Y_i`.

1. **Univariate decomposition in `Y_0` and pseudo-remainder.**
   Writing `K[X, Y] ≃ A[Y_0]` where `A = K[X_0, ..., X_{n-1}, Y_1, ..., Y_{n-1}]`, we have
   `ipPoly = X_0 * Y_0 + tailA` with `tailA ≠ 0` (since `n >= 2`). Setting `X_0 = 0` shows
   `ipPoly ∣ X_0 * g → ipPoly ∣ g`. Pseudo-remaindering any `f` modulo `X_0 * Y_0 + tailA`
   then gives both:
   * **Primality (`ipPoly_prime`):** `ipPoly ∣ f * g → ipPoly ∣ f ∨ ipPoly ∣ g`.
   * **Nullstellensatz on the zero locus (`ipPoly_dvd_of_vanish`):** any polynomial vanishing
     on `{(x, y) | ∑ x_i y_i = 0}` is divisible by `ipPoly`.

2. **Derivation obstruction (`ipPoly_not_dvd_of_few_msgs`).**
   Suppose a test polynomial `Φ` at an internal node of depth `< 2 * n` is formed from `r < 2 * n`
   transcript messages, each depending solely on `X` (Alice) or solely on `Y` (Bob). Then
   either Alice sent `a < n` messages or Bob sent `b < n` messages; by `X ↔ Y` symmetry,
   assume Alice sent `a < n` messages `p_0, ..., p_{a-1} ∈ K[X]`.
   * If `∑_i X_i * (d p_k / d X_i) = 0` for all `k`, Euler's homogeneous identity in
     characteristic zero forces every `p_k` to be constant, so we pick `c = e_0`.
   * Otherwise, the `a × n` Jacobian matrix over `FractionRing K[X]` has a nontrivial kernel
     vector (since `a < n`); clearing denominators yields a nonzero `c : Fin n → K[X]`
     annihilating every `p_k` and not proportional to `X`.
   The derivation `D = ∑_i c_i * (d / d X_i)` annihilates every transcript message (hence `Φ`),
   while `ipPoly ∤ D(ipPoly)` (tested by substituting `Y_{i0} = X_{j0}`, `Y_{j0} = -X_{i0}`).
   Extracting the maximal power `ipPoly ^ m ∣ Φ` (bounded by the `Y_0`-degree of `Φ`) and
   applying `D` yields `Φ = 0` whenever `ipPoly ∣ Φ`.

3. **Non-vanishing witness and line perturbation.**
   If every tree in the support of a probabilistic protocol has depth `< 2 * n`, then every
   nonzero node test polynomial `Φ` across all trees in the support satisfies `ipPoly ∤ Φ`.
   By primality, `ipPoly` does not divide `Ψ = X_0 * ∏ Φ`, so by `ipPoly_dvd_of_vanish`
   there exists `(x, y)` with `∑ x_i y_i = 0`, `x_0 ≠ 0`, and `Φ(x, y) ≠ 0` for every
   nonzero test polynomial `Φ`. Along the line `t ↦ (x, y + t * e_0)`:
   * Over `ℝ`, continuity of univariate polynomials gives `δ > 0` on which every test
     polynomial preserves its sign (`< 0`, `= 0`, `> 0`), so the acceptance probability is
     constant on `(-δ, δ)`, contradicting that `t = 0` lies in `S(IP_n)` while
     `t = ±δ/2` (chosen with `x_0 * t > 0`) lies outside `S(IP_n)`.
   * Over `ℂ`, each nonzero univariate polynomial has finitely many roots, so since `ℂ` is
     infinite there exists `t ≠ 0` avoiding all roots, leaving all `= 0 / ≠ 0` branches
     unchanged while moving from `V(IP_n)` (`IP = 0`) outside `V(IP_n)` (`IP = x_0 * t ≠ 0`).
-/

open Boundless.Problems.Curated.AlgebraicCommunicationInnerProduct

namespace BR.CPLX0362

open MvPolynomial

/-! ### Section 1: Polynomial rings, embeddings, and the inner-product polynomial -/

abbrev Var (n : ℕ) := Fin n ⊕ Fin n
abbrev PolyXY (K : Type*) [CommSemiring K] (n : ℕ) := MvPolynomial (Var n) K
abbrev PolyX (K : Type*) [CommSemiring K] (n : ℕ) := MvPolynomial (Fin n) K

section PolyCore

variable {K : Type*} [Field K]

noncomputable def embedX {n : ℕ} : PolyX K n →ₐ[K] PolyXY K n :=
  MvPolynomial.rename Sum.inl

noncomputable def embedY {n : ℕ} : PolyX K n →ₐ[K] PolyXY K n :=
  MvPolynomial.rename Sum.inr

noncomputable def swapXY {n : ℕ} : PolyXY K n ≃ₐ[K] PolyXY K n :=
  MvPolynomial.renameEquiv K (Equiv.sumComm (Fin n) (Fin n))

noncomputable def ipPoly (K : Type*) [Field K] (n : ℕ) : PolyXY K n :=
  ∑ i : Fin n, MvPolynomial.X (Sum.inl i) * MvPolynomial.X (Sum.inr i)

lemma eval_ipPoly {n : ℕ} (x y : Fin n → K) :
    MvPolynomial.eval (Sum.elim x y) (ipPoly K n) = ∑ i : Fin n, x i * y i := by
  simp [ipPoly, map_sum]

lemma swapXY_ipPoly {n : ℕ} :
    swapXY (K := K) (ipPoly K n) = ipPoly K n := by
  simp only [ipPoly, map_sum, map_mul, swapXY, renameEquiv_apply, rename_X,
    Equiv.sumComm_apply, Sum.swap_inl, Sum.swap_inr]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

lemma swapXY_embedX {n : ℕ} (p : PolyX K n) :
    swapXY (K := K) (embedX p) = embedY p := by
  simp [swapXY, embedX, embedY, MvPolynomial.rename_rename, Function.comp_def]

lemma swapXY_embedY {n : ℕ} (q : PolyX K n) :
    swapXY (K := K) (embedY q) = embedX q := by
  simp [swapXY, embedX, embedY, MvPolynomial.rename_rename, Function.comp_def]

lemma eval_embedX {n : ℕ} (x y : Fin n → K) (p : PolyX K n) :
    MvPolynomial.eval (Sum.elim x y) (embedX p) = MvPolynomial.eval x p := by
  simp [embedX, MvPolynomial.eval_rename, Function.comp_def]

lemma eval_embedY {n : ℕ} (x y : Fin n → K) (q : PolyX K n) :
    MvPolynomial.eval (Sum.elim x y) (embedY q) = MvPolynomial.eval y q := by
  simp [embedY, MvPolynomial.eval_rename, Function.comp_def]

/-! ### Section 2: Univariate decomposition in `Y_0`, primality (L0), and zero-locus divisibility (L1) -/

section SplitY0

variable {n : ℕ}

def idx0 (hn : 2 ≤ n) : Fin n := ⟨0, by omega⟩
def idx1 (hn : 2 ≤ n) : Fin n := ⟨1, by omega⟩

lemma idx1_ne_idx0 (hn : 2 ≤ n) : idx1 hn ≠ idx0 hn := by
  intro h
  have hval : (1 : ℕ) = 0 := congrArg Fin.val h
  omega

abbrev RestVar (n : ℕ) (hn : 2 ≤ n) := { v : Var n // v ≠ Sum.inr (idx0 hn) }
abbrev BasePoly (K : Type*) [CommSemiring K] (n : ℕ) (hn : 2 ≤ n) := MvPolynomial (RestVar n hn) K

def splitEquiv (hn : 2 ≤ n) : Option (RestVar n hn) ≃ Var n where
  toFun
    | none => Sum.inr (idx0 hn)
    | some v => v.1
  invFun v := if hv : v = Sum.inr (idx0 hn) then none else some ⟨v, hv⟩
  left_inv o := by
    cases o with
    | none => simp
    | some v => simp [v.2]
  right_inv v := by
    by_cases hv : v = Sum.inr (idx0 hn)
    · simp [hv]
    · simp [hv]

noncomputable def toUni (hn : 2 ≤ n) : PolyXY K n ≃ₐ[K] Polynomial (BasePoly K n hn) :=
  (MvPolynomial.renameEquiv K (splitEquiv hn).symm).trans
    (MvPolynomial.optionEquivLeft K (RestVar n hn))

def vX0 (hn : 2 ≤ n) : RestVar n hn := ⟨Sum.inl (idx0 hn), by simp⟩

noncomputable def x0A (hn : 2 ≤ n) : BasePoly K n hn := MvPolynomial.X (vX0 hn)

noncomputable def tailA (hn : 2 ≤ n) : BasePoly K n hn :=
  ∑ i : Fin n,
    if h : i = idx0 hn then (0 : BasePoly K n hn)
    else MvPolynomial.X ⟨Sum.inl i, by simp⟩ * MvPolynomial.X ⟨Sum.inr i, by simp [h]⟩

lemma toUni_X_inl (hn : 2 ≤ n) (i : Fin n) :
    toUni (K := K) hn (MvPolynomial.X (Sum.inl i)) =
      Polynomial.C (MvPolynomial.X ⟨Sum.inl i, by simp⟩) := by
  simp [toUni, splitEquiv]

lemma toUni_X_inr_idx0 (hn : 2 ≤ n) :
    toUni (K := K) hn (MvPolynomial.X (Sum.inr (idx0 hn))) = Polynomial.X := by
  simp [toUni, splitEquiv]

lemma toUni_X_inr_ne (hn : 2 ≤ n) {i : Fin n} (hi : i ≠ idx0 hn) :
    toUni (K := K) hn (MvPolynomial.X (Sum.inr i)) =
      Polynomial.C (MvPolynomial.X ⟨Sum.inr i, by simp [hi]⟩) := by
  simp [toUni, splitEquiv, hi]

lemma toUni_ipPoly (hn : 2 ≤ n) :
    toUni (K := K) hn (ipPoly K n) =
      Polynomial.C (x0A (K := K) hn) * Polynomial.X + Polynomial.C (tailA (K := K) hn) := by
  unfold ipPoly
  rw [map_sum]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (idx0 hn))]
  rw [map_mul, toUni_X_inl, toUni_X_inr_idx0]
  congr 1
  rw [tailA, map_sum]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (idx0 hn))]
  simp only [↓reduceDIte, map_zero, zero_add]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hne : i ≠ idx0 hn := (Finset.mem_erase.mp hi).1
  simp only [hne, ↓reduceDIte, map_mul, toUni_X_inl, toUni_X_inr_ne hn hne]

lemma x0A_ne_zero (hn : 2 ≤ n) : (x0A (K := K) hn) ≠ 0 :=
  MvPolynomial.X_ne_zero (vX0 hn)

lemma tailA_ne_zero (hn : 2 ≤ n) : (tailA (K := K) hn) ≠ 0 := by
  intro hzero
  let a : RestVar n hn → K := fun v =>
    if v.1 = Sum.inl (idx1 hn) ∨ v.1 = Sum.inr (idx1 hn) then 1 else 0
  have hev : MvPolynomial.eval a (tailA (K := K) hn) = 0 := by
    rw [hzero, map_zero]
  have hval : MvPolynomial.eval a (tailA (K := K) hn) = 1 := by
    unfold tailA
    rw [map_sum]
    rw [Finset.sum_eq_single (idx1 hn)]
    · have hne : idx1 hn ≠ idx0 hn := idx1_ne_idx0 hn
      simp [hne, a]
    · intro i _ hi
      by_cases h0 : i = idx0 hn
      · simp [h0]
      · simp [h0, a, hi]
    · intro h
      exact absurd (Finset.mem_univ _) h
  rw [hval] at hev
  exact one_ne_zero hev

lemma toUni_ipPoly_natDegree (hn : 2 ≤ n) :
    (toUni (K := K) hn (ipPoly K n)).natDegree = 1 := by
  rw [toUni_ipPoly hn]
  have h1 : (Polynomial.C (x0A (K := K) hn) * Polynomial.X).natDegree = 1 := by
    rw [Polynomial.natDegree_C_mul_X _ (x0A_ne_zero hn)]
  have h2 : (Polynomial.C (tailA (K := K) hn)).natDegree <
      (Polynomial.C (x0A (K := K) hn) * Polynomial.X).natDegree := by
    rw [Polynomial.natDegree_C, h1]
    exact Nat.zero_lt_one
  rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt h2, h1]

lemma toUni_ipPoly_ne_zero (hn : 2 ≤ n) : toUni (K := K) hn (ipPoly K n) ≠ 0 := by
  intro h
  have hd := toUni_ipPoly_natDegree (K := K) hn
  rw [h, Polynomial.natDegree_zero] at hd
  exact Nat.zero_ne_one hd

lemma ipPoly_ne_zero (hn : 2 ≤ n) : ipPoly K n ≠ 0 := by
  intro h
  apply toUni_ipPoly_ne_zero (K := K) hn
  rw [h, map_zero]

/-- Pull out `vX0` from `BasePoly` so `x0A` becomes univariate `Polynomial.X`. -/
abbrev RestVar2 (n : ℕ) (hn : 2 ≤ n) := { u : RestVar n hn // u ≠ vX0 hn }

def splitEquivX0 (hn : 2 ≤ n) : Option (RestVar2 n hn) ≃ RestVar n hn where
  toFun
    | none => vX0 hn
    | some u => u.1
  invFun u := if hu : u = vX0 hn then none else some ⟨u, hu⟩
  left_inv o := by
    cases o with
    | none => simp
    | some u => simp [u.2]
  right_inv u := by
    by_cases hu : u = vX0 hn
    · simp [hu]
    · simp [hu]

noncomputable def toUniX0 (hn : 2 ≤ n) :
    BasePoly K n hn ≃ₐ[K] Polynomial (MvPolynomial (RestVar2 n hn) K) :=
  (MvPolynomial.renameEquiv K (splitEquivX0 hn).symm).trans
    (MvPolynomial.optionEquivLeft K (RestVar2 n hn))

lemma toUniX0_x0A (hn : 2 ≤ n) : toUniX0 (K := K) hn (x0A hn) = Polynomial.X := by
  simp [toUniX0, x0A, splitEquivX0]

lemma x0A_dvd_iff (hn : 2 ≤ n) (a : BasePoly K n hn) :
    x0A (K := K) hn ∣ a ↔ (toUniX0 (K := K) hn a).eval 0 = 0 := by
  constructor
  · rintro ⟨b, rfl⟩
    rw [map_mul, toUniX0_x0A, Polynomial.eval_mul, Polynomial.eval_X, zero_mul]
  · intro h0
    rw [← Polynomial.coeff_zero_eq_eval_zero] at h0
    have hdvd : Polynomial.X ∣ toUniX0 (K := K) hn a := Polynomial.X_dvd_iff.mpr h0
    rcases hdvd with ⟨q, hq⟩
    refine ⟨(toUniX0 (K := K) hn).symm q, ?_⟩
    apply (toUniX0 (K := K) hn).injective
    rw [map_mul, toUniX0_x0A, AlgEquiv.apply_symm_apply]
    exact hq

noncomputable def killX0 (hn : 2 ≤ n) : BasePoly K n hn →+* MvPolynomial (RestVar2 n hn) K :=
  (Polynomial.evalRingHom 0).comp (toUniX0 (K := K) hn).toRingHom

lemma killX0_eq_zero_iff (hn : 2 ≤ n) (a : BasePoly K n hn) :
    killX0 (K := K) hn a = 0 ↔ x0A (K := K) hn ∣ a := by
  exact (x0A_dvd_iff (K := K) hn a).symm

lemma killX0_x0A (hn : 2 ≤ n) : killX0 (K := K) hn (x0A hn) = 0 := by
  rw [killX0_eq_zero_iff]

lemma killX0_tailA_ne_zero (hn : 2 ≤ n) : killX0 (K := K) hn (tailA hn) ≠ 0 := by
  intro hzero
  have hdvd : x0A (K := K) hn ∣ tailA hn := (killX0_eq_zero_iff (K := K) hn _).mp hzero
  rcases hdvd with ⟨b, hb⟩
  let a : RestVar n hn → K := fun v =>
    if v.1 = Sum.inl (idx1 hn) ∨ v.1 = Sum.inr (idx1 hn) then 1 else 0
  have haX0 : MvPolynomial.eval a (x0A (K := K) hn) = 0 := by
    have hne : idx0 hn ≠ idx1 hn := (idx1_ne_idx0 hn).symm
    simp [x0A, vX0, a, hne]
  have hval : MvPolynomial.eval a (tailA (K := K) hn) = 1 := by
    unfold tailA
    rw [map_sum]
    rw [Finset.sum_eq_single (idx1 hn)]
    · have hne : idx1 hn ≠ idx0 hn := idx1_ne_idx0 hn
      simp [hne, a]
    · intro i _ hi
      by_cases h0 : i = idx0 hn
      · simp [h0]
      · simp [h0, a, hi]
    · intro h
      exact absurd (Finset.mem_univ _) h
  have hzeroEval : MvPolynomial.eval a (tailA (K := K) hn) = 0 := by
    rw [hb, map_mul, haX0, zero_mul]
  rw [hval] at hzeroEval
  exact one_ne_zero hzeroEval

lemma C_x0A_dvd_of_map_killX0_eq_zero (hn : 2 ≤ n) (q : Polynomial (BasePoly K n hn))
    (hq : q.map (killX0 (K := K) hn) = 0) :
    Polynomial.C (x0A (K := K) hn) ∣ q := by
  have hcoeff : ∀ k : ℕ, x0A (K := K) hn ∣ q.coeff k := by
    intro k
    rw [← killX0_eq_zero_iff (K := K) hn]
    have hk := congrArg (fun p : Polynomial _ => p.coeff k) hq
    simpa [Polynomial.coeff_map] using hk
  choose f hf using hcoeff
  refine ⟨∑ k ∈ q.support, Polynomial.monomial k (f k), ?_⟩
  apply AddMonoidAlgebra.ext
  apply Finsupp.ext
  intro k
  change q.coeff k = (Polynomial.C (x0A (K := K) hn) * ∑ j ∈ q.support, Polynomial.monomial j (f j)).coeff k
  rw [Polynomial.coeff_C_mul]
  have hsum : (∑ j ∈ q.support, Polynomial.monomial j (f j)).coeff k =
      ∑ j ∈ q.support, (Polynomial.monomial j (f j)).coeff k := by
    change (Polynomial.lcoeff (BasePoly K n hn) k)
      (∑ j ∈ q.support, Polynomial.monomial j (f j)) = _
    rw [map_sum]
    rfl
  rw [hsum]
  simp only [Polynomial.coeff_monomial]
  by_cases hk : k ∈ q.support
  · rw [Finset.sum_eq_single k]
    · simp [hf k]
    · intro j _ hjk
      simp [hjk]
    · intro h
      exact absurd hk h
  · rw [Polynomial.notMem_support_iff.mp hk]
    rw [Finset.sum_eq_zero]
    · rw [mul_zero]
    · intro j hj
      have hjk : j ≠ k := fun h => hk (h ▸ hj)
      simp [hjk]

/-- `ipPoly` does not share the factor `X_0`. -/
lemma toUni_ipPoly_dvd_of_mul_C_x0A (hn : 2 ≤ n) (g : Polynomial (BasePoly K n hn))
    (h : toUni (K := K) hn (ipPoly K n) ∣ Polynomial.C (x0A hn) * g) :
    toUni (K := K) hn (ipPoly K n) ∣ g := by
  rcases h with ⟨q, hq⟩
  have hmap : (Polynomial.C (x0A (K := K) hn) * g).map (killX0 hn) =
      (toUni (K := K) hn (ipPoly K n) * q).map (killX0 hn) := congrArg _ hq
  rw [Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_C, killX0_x0A,
    map_zero, zero_mul] at hmap
  rw [toUni_ipPoly hn, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C,
    Polynomial.map_C, Polynomial.map_X, killX0_x0A, map_zero, zero_mul, zero_add] at hmap
  have hCne : Polynomial.C (killX0 (K := K) hn (tailA hn)) ≠ 0 := by
    intro hc
    exact killX0_tailA_ne_zero (K := K) hn (Polynomial.C_eq_zero.mp hc)
  have hq0 : q.map (killX0 (K := K) hn) = 0 := by
    rcases mul_eq_zero.mp hmap.symm with h1 | h2
    · exact absurd h1 hCne
    · exact h2
  rcases C_x0A_dvd_of_map_killX0_eq_zero (K := K) hn q hq0 with ⟨q1, rfl⟩
  refine ⟨q1, ?_⟩
  have hC0 : Polynomial.C (x0A (K := K) hn) ≠ 0 := by
    intro hc
    exact x0A_ne_zero (K := K) hn (Polynomial.C_eq_zero.mp hc)
  apply mul_left_cancel₀ hC0
  calc
    Polynomial.C (x0A hn) * g = toUni hn (ipPoly K n) * (Polynomial.C (x0A hn) * q1) := hq
    _ = Polynomial.C (x0A hn) * (toUni hn (ipPoly K n) * q1) := by ring

lemma toUni_ipPoly_dvd_of_mul_C_x0A_pow (hn : 2 ≤ n) (d : ℕ) (g : Polynomial (BasePoly K n hn))
    (h : toUni (K := K) hn (ipPoly K n) ∣ Polynomial.C (x0A hn) ^ d * g) :
    toUni (K := K) hn (ipPoly K n) ∣ g := by
  induction d with
  | zero => simpa using h
  | succ d ih =>
    apply ih
    apply toUni_ipPoly_dvd_of_mul_C_x0A (K := K) hn
    have heq : Polynomial.C (x0A (K := K) hn) * (Polynomial.C (x0A hn) ^ d * g) =
        Polynomial.C (x0A hn) ^ (d + 1) * g := by ring
    rw [heq]
    exact h

/-- Homogenized pseudo-remainder of `f ∈ BasePoly[Y_0]` modulo `X_0 * Y_0 + tailA`. -/
noncomputable def pseudoRem (hn : 2 ≤ n) (f : Polynomial (BasePoly K n hn)) : BasePoly K n hn :=
  ∑ j ∈ Finset.range (f.natDegree + 1),
    f.coeff j * (-(tailA (K := K) hn)) ^ j * (x0A (K := K) hn) ^ (f.natDegree - j)

lemma toUni_ipPoly_dvd_x0_pow_mul_sub_pseudoRem (hn : 2 ≤ n) (f : Polynomial (BasePoly K n hn)) :
    toUni (K := K) hn (ipPoly K n) ∣
      Polynomial.C (x0A hn) ^ f.natDegree * f - Polynomial.C (pseudoRem hn f) := by
  have hdecomp : Polynomial.C (x0A (K := K) hn) ^ f.natDegree * f -
      Polynomial.C (pseudoRem hn f) =
      ∑ j ∈ Finset.range (f.natDegree + 1),
        Polynomial.C (f.coeff j) * Polynomial.C (x0A hn) ^ (f.natDegree - j) *
          ((Polynomial.C (x0A hn) * Polynomial.X) ^ j -
            (Polynomial.C (-(tailA (K := K) hn))) ^ j) := by
    have hmul : Polynomial.C (x0A (K := K) hn) ^ f.natDegree * f =
        ∑ j ∈ Finset.range (f.natDegree + 1),
          Polynomial.C (x0A hn) ^ f.natDegree * (Polynomial.C (f.coeff j) * Polynomial.X ^ j) := by
      rw [← Finset.mul_sum, ← Polynomial.as_sum_range_C_mul_X_pow f]
    rw [hmul, pseudoRem, map_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjle : j ≤ f.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hpow : Polynomial.C (x0A (K := K) hn) ^ f.natDegree =
        Polynomial.C (x0A hn) ^ (f.natDegree - j) * Polynomial.C (x0A hn) ^ j := by
      rw [← pow_add, Nat.sub_add_cancel hjle]
    simp only [map_mul, map_pow]
    rw [hpow]
    ring
  rw [hdecomp]
  refine Finset.dvd_sum fun j _ => ?_
  have hdvd : Polynomial.C (x0A (K := K) hn) * Polynomial.X -
      Polynomial.C (-(tailA (K := K) hn)) ∣
      (Polynomial.C (x0A hn) * Polynomial.X) ^ j -
        (Polynomial.C (-(tailA (K := K) hn))) ^ j :=
    sub_dvd_pow_sub_pow _ _ j
  have hip : Polynomial.C (x0A (K := K) hn) * Polynomial.X -
      Polynomial.C (-(tailA (K := K) hn)) = toUni hn (ipPoly K n) := by
    rw [toUni_ipPoly hn, map_neg, sub_neg_eq_add]
  rw [hip] at hdvd
  exact dvd_mul_of_dvd_right hdvd _

lemma toUni_ipPoly_dvd_C_iff (hn : 2 ≤ n) (h : BasePoly K n hn) :
    toUni (K := K) hn (ipPoly K n) ∣ Polynomial.C h ↔ h = 0 := by
  constructor
  · rintro ⟨q, hq⟩
    by_cases hq0 : q = 0
    · rw [hq0, mul_zero] at hq
      exact Polynomial.C_eq_zero.mp hq
    · have hdeg := congrArg Polynomial.natDegree hq
      rw [Polynomial.natDegree_C,
        Polynomial.natDegree_mul (toUni_ipPoly_ne_zero (K := K) hn) hq0,
        toUni_ipPoly_natDegree (K := K) hn] at hdeg
      omega
  · rintro rfl
    simp

/-- L0: `ipPoly` is prime in `K[X, Y]` for `n >= 2`. -/
theorem ipPoly_prime (hn : 2 ≤ n) (f g : PolyXY K n) (h : ipPoly K n ∣ f * g) :
    ipPoly K n ∣ f ∨ ipPoly K n ∣ g := by
  have hu : toUni (K := K) hn (ipPoly K n) ∣ toUni hn f * toUni hn g := by
    rcases h with ⟨q, hq⟩
    exact ⟨toUni hn q, by rw [← map_mul, hq, map_mul]⟩
  set P := toUni (K := K) hn (ipPoly K n)
  set F := toUni (K := K) hn f
  set G := toUni (K := K) hn g
  set rf := pseudoRem (K := K) hn F
  set rg := pseudoRem (K := K) hn G
  have h1 : P ∣ Polynomial.C (x0A hn) ^ F.natDegree * F - Polynomial.C rf :=
    toUni_ipPoly_dvd_x0_pow_mul_sub_pseudoRem (K := K) hn F
  have h2 : P ∣ Polynomial.C (x0A hn) ^ G.natDegree * G - Polynomial.C rg :=
    toUni_ipPoly_dvd_x0_pow_mul_sub_pseudoRem (K := K) hn G
  have hprod : P ∣ Polynomial.C (x0A hn) ^ F.natDegree * F *
      (Polynomial.C (x0A hn) ^ G.natDegree * G) := by
    have heq : Polynomial.C (x0A (K := K) hn) ^ F.natDegree * F *
        (Polynomial.C (x0A hn) ^ G.natDegree * G) =
        Polynomial.C (x0A hn) ^ F.natDegree * Polynomial.C (x0A hn) ^ G.natDegree * (F * G) := by
      ring
    rw [heq]
    exact dvd_mul_of_dvd_right hu _
  have hdiff : P ∣ Polynomial.C (x0A hn) ^ F.natDegree * F *
      (Polynomial.C (x0A hn) ^ G.natDegree * G) - Polynomial.C (rf * rg) := by
    have hid : Polynomial.C (x0A (K := K) hn) ^ F.natDegree * F *
        (Polynomial.C (x0A hn) ^ G.natDegree * G) - Polynomial.C (rf * rg) =
        (Polynomial.C (x0A hn) ^ F.natDegree * F - Polynomial.C rf) *
          (Polynomial.C (x0A hn) ^ G.natDegree * G) +
        Polynomial.C rf * (Polynomial.C (x0A hn) ^ G.natDegree * G - Polynomial.C rg) := by
      rw [map_mul]
      ring
    rw [hid]
    exact dvd_add (dvd_mul_of_dvd_left h1 _) (dvd_mul_of_dvd_right h2 _)
  have hC : P ∣ Polynomial.C (rf * rg) := by
    have hid : Polynomial.C (rf * rg) =
        Polynomial.C (x0A hn) ^ F.natDegree * F *
          (Polynomial.C (x0A hn) ^ G.natDegree * G) -
        (Polynomial.C (x0A hn) ^ F.natDegree * F *
          (Polynomial.C (x0A hn) ^ G.natDegree * G) - Polynomial.C (rf * rg)) := by
      ring
    rw [hid]
    exact dvd_sub hprod hdiff
  have hrfg : rf * rg = 0 := (toUni_ipPoly_dvd_C_iff (K := K) hn (rf * rg)).mp hC
  rcases mul_eq_zero.mp hrfg with hrf | hrg
  · left
    rw [hrf, map_zero, sub_zero] at h1
    have hF : P ∣ F := toUni_ipPoly_dvd_of_mul_C_x0A_pow (K := K) hn F.natDegree F h1
    rcases hF with ⟨q, hq⟩
    refine ⟨(toUni (K := K) hn).symm q, ?_⟩
    apply (toUni (K := K) hn).injective
    rw [map_mul, AlgEquiv.apply_symm_apply]
    exact hq
  · right
    rw [hrg, map_zero, sub_zero] at h2
    have hG : P ∣ G := toUni_ipPoly_dvd_of_mul_C_x0A_pow (K := K) hn G.natDegree G h2
    rcases hG with ⟨q, hq⟩
    refine ⟨(toUni (K := K) hn).symm q, ?_⟩
    apply (toUni (K := K) hn).injective
    rw [map_mul, AlgEquiv.apply_symm_apply]
    exact hq

lemma ipPoly_not_dvd_X0 (hn : 2 ≤ n) :
    ¬ (ipPoly K n ∣ MvPolynomial.X (Sum.inl (idx0 hn))) := by
  intro hdvd
  rcases hdvd with ⟨q, hq⟩
  have hu : toUni (K := K) hn (ipPoly K n) ∣ Polynomial.C (x0A hn) := by
    refine ⟨toUni hn q, ?_⟩
    have h1 := congrArg (toUni (K := K) hn) hq
    rw [toUni_X_inl hn (idx0 hn), map_mul] at h1
    exact h1
  exact x0A_ne_zero (K := K) hn ((toUni_ipPoly_dvd_C_iff (K := K) hn _).mp hu)

lemma eval_toUni (hn : 2 ≤ n) (z : Var n → K) (f : PolyXY K n) :
    Polynomial.eval₂ (MvPolynomial.eval (fun v : RestVar n hn => z v.1))
      (z (Sum.inr (idx0 hn))) (toUni (K := K) hn f) = MvPolynomial.eval z f := by
  induction f using MvPolynomial.induction_on with
  | C a =>
    simp [toUni, Polynomial.eval₂_C]
  | add p q hp hq =>
    rw [map_add, Polynomial.eval₂_add, map_add, hp, hq]
  | mul_X p v hp =>
    rw [map_mul, Polynomial.eval₂_mul, map_mul, hp]
    congr 1
    by_cases hv : v = Sum.inr (idx0 hn)
    · subst hv
      rw [toUni_X_inr_idx0 hn, Polynomial.eval₂_X, MvPolynomial.eval_X]
    · have hX : toUni (K := K) hn (MvPolynomial.X v) = Polynomial.C (MvPolynomial.X ⟨v, hv⟩) := by
        simp [toUni, splitEquiv, hv]
      rw [hX, Polynomial.eval₂_C, MvPolynomial.eval_X, MvPolynomial.eval_X]

/-- L1: any polynomial vanishing on `{(x, y) | ∑ x_i y_i = 0}` is divisible by `ipPoly`. -/
theorem ipPoly_dvd_of_vanish [Infinite K] (hn : 2 ≤ n) (f : PolyXY K n)
    (hvan : ∀ x y : Fin n → K, (∑ i : Fin n, x i * y i) = 0 →
      MvPolynomial.eval (Sum.elim x y) f = 0) :
    ipPoly K n ∣ f := by
  set F := toUni (K := K) hn f
  set r := pseudoRem (K := K) hn F
  have hXr : x0A (K := K) hn * r = 0 := by
    apply MvPolynomial.funext
    intro a
    rw [map_zero, map_mul]
    by_cases ha0 : a (vX0 hn) = 0
    · simp [x0A, ha0]
    · suffices hr0 : MvPolynomial.eval a r = 0 by rw [hr0, mul_zero]
      let x : Fin n → K := fun i => a ⟨Sum.inl i, by simp⟩
      let y0 : K := -(MvPolynomial.eval a (tailA (K := K) hn)) / a (vX0 hn)
      let y : Fin n → K := fun i =>
        if hi : i = idx0 hn then y0 else a ⟨Sum.inr i, by simp [hi]⟩
      have hxy_rest : (fun v : RestVar n hn => Sum.elim x y v.1) = a := by
        funext v
        rcases v with ⟨s, hs⟩
        cases s with
        | inl i => rfl
        | inr i =>
          have hi : i ≠ idx0 hn := fun h => hs (by simp [h])
          simp [y, hi]
      have hip0 : ∑ i : Fin n, x i * y i = 0 := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (idx0 hn))]
        have htail : ∑ i ∈ Finset.univ.erase (idx0 hn), x i * y i =
            MvPolynomial.eval a (tailA (K := K) hn) := by
          unfold tailA
          rw [map_sum]
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (idx0 hn))]
          simp only [↓reduceDIte, map_zero, zero_add]
          refine Finset.sum_congr rfl fun i hi => ?_
          have hne : i ≠ idx0 hn := (Finset.mem_erase.mp hi).1
          simp [hne, x, y]
        rw [htail]
        have hx0 : x (idx0 hn) = a (vX0 hn) := rfl
        have hy0 : y (idx0 hn) = y0 := by simp [y]
        rw [hx0, hy0]
        dsimp only [y0]
        field_simp [ha0]
        ring
      have hf0 : MvPolynomial.eval (Sum.elim x y) f = 0 := hvan x y hip0
      rcases toUni_ipPoly_dvd_x0_pow_mul_sub_pseudoRem (K := K) hn F with ⟨Q, hQ⟩
      have heval := congrArg (Polynomial.eval₂ (MvPolynomial.eval a) y0) hQ
      have hEvalF : Polynomial.eval₂ (MvPolynomial.eval a) y0 F = 0 := by
        have h := eval_toUni (K := K) hn (Sum.elim x y) f
        have hy0' : Sum.elim x y (Sum.inr (idx0 hn)) = y0 := by simp [y]
        rw [hxy_rest, hy0', hf0] at h
        exact h
      have hEvalIP : Polynomial.eval₂ (MvPolynomial.eval a) y0 (toUni hn (ipPoly K n)) = 0 := by
        have h := eval_toUni (K := K) hn (Sum.elim x y) (ipPoly K n)
        have hy0' : Sum.elim x y (Sum.inr (idx0 hn)) = y0 := by simp [y]
        rw [hxy_rest, hy0', eval_ipPoly, hip0] at h
        exact h
      rw [Polynomial.eval₂_sub, Polynomial.eval₂_mul, Polynomial.eval₂_pow,
        Polynomial.eval₂_C, Polynomial.eval₂_C, Polynomial.eval₂_mul,
        hEvalF, hEvalIP, mul_zero, zero_sub, zero_mul] at heval
      exact neg_eq_zero.mp heval
  have hr0 : r = 0 := by
    rcases mul_eq_zero.mp hXr with h1 | h2
    · exact absurd h1 (x0A_ne_zero (K := K) hn)
    · exact h2
  have hdvd := toUni_ipPoly_dvd_x0_pow_mul_sub_pseudoRem (K := K) hn F
  rw [show pseudoRem (K := K) hn F = 0 from hr0, map_zero, sub_zero] at hdvd
  have hF : toUni (K := K) hn (ipPoly K n) ∣ F :=
    toUni_ipPoly_dvd_of_mul_C_x0A_pow (K := K) hn F.natDegree F hdvd
  rcases hF with ⟨q, hq⟩
  refine ⟨(toUni (K := K) hn).symm q, ?_⟩
  apply (toUni (K := K) hn).injective
  rw [map_mul, AlgEquiv.apply_symm_apply]
  exact hq

end SplitY0

/-! ### Section 3: Derivations, Euler identity, kernel vector, and L2 -/

section DerivationObs

variable {n : ℕ}

/-- Euler's identity: in characteristic zero, `∑ X_i * (d p / d X_i) = 0` forces `p` constant. -/
lemma euler_eq_zero_imp_pderiv_eq_zero [CharZero K] (p : PolyX K n)
    (hp : ∑ i : Fin n, MvPolynomial.X i * MvPolynomial.pderiv i p = 0) :
    ∀ i : Fin n, MvPolynomial.pderiv i p = 0 := by
  have hcoeff_mon : ∀ (q : PolyX K n) (m : Fin n →₀ ℕ),
      (∑ i : Fin n, MvPolynomial.X i * MvPolynomial.pderiv i q).coeff m =
        ((∑ i : Fin n, m i : ℕ) : K) * q.coeff m := by
    intro q m
    induction q using MvPolynomial.induction_on' with
    | monomial u r =>
      simp only [MvPolynomial.X_mul_pderiv_monomial, MvPolynomial.coeff_sum,
        MvPolynomial.coeff_smul, MvPolynomial.coeff_monomial]
      by_cases hmu : u = m
      · subst hmu
        simp [Finset.sum_mul, Nat.cast_sum]
      · simp [hmu]
    | add p1 p2 hp1 hp2 =>
      simp only [map_add, mul_add, Finset.sum_add_distrib]
      have hadd1 : ∀ a b : PolyX K n, (a + b).coeff m = a.coeff m + b.coeff m := fun a b => by
        rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
      rw [hadd1, hadd1, hp1, hp2]
      ring
  have hconst : p = MvPolynomial.C (p.coeff 0) := by
    ext m
    by_cases hm : m = 0
    · subst hm
      simp [MvPolynomial.coeff_C]
    · have hne0 : (0 : Fin n →₀ ℕ) ≠ m := Ne.symm hm
      simp only [MvPolynomial.coeff_C, hne0, ↓reduceIte]
      have h0 : (∑ i : Fin n, MvPolynomial.X i * MvPolynomial.pderiv i p).coeff m = 0 := by
        rw [hp, AddMonoidAlgebra.coeff_zero]
        rfl
      rw [hcoeff_mon p m] at h0
      have hsum_ne : (∑ i : Fin n, m i : ℕ) ≠ 0 := by
        intro hsum
        apply hm
        ext i
        have hi := Finset.sum_eq_zero_iff.mp hsum i (Finset.mem_univ i)
        simpa using hi
      have hcast_ne : ((∑ i : Fin n, m i : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr hsum_ne
      exact (mul_eq_zero.mp h0).resolve_left hcast_ne
  intro i
  rw [hconst, MvPolynomial.pderiv_C]

/-- From `a < n` polynomials in `K[X]`, construct `c ∈ K[X]^n` in the Jacobian kernel
    that is not proportional to `X`. -/
lemma exists_kernel_vec [CharZero K] (hn : 2 ≤ n) {a : ℕ} (ha : a < n) (msgs : Fin a → PolyX K n) :
    ∃ c : Fin n → PolyX K n,
      (∀ k : Fin a, ∑ i : Fin n, c i * MvPolynomial.pderiv i (msgs k) = 0) ∧
      (∃ i j : Fin n, c i * MvPolynomial.X j ≠ c j * MvPolynomial.X i) := by
  by_cases heuler : ∀ k : Fin a, ∑ i : Fin n, MvPolynomial.X i * MvPolynomial.pderiv i (msgs k) = 0
  · refine ⟨fun i => if i = idx0 hn then 1 else 0, ?_, ?_⟩
    · intro k
      have hpd := euler_eq_zero_imp_pderiv_eq_zero (msgs k) (heuler k)
      simp [hpd]
    · refine ⟨idx0 hn, idx1 hn, ?_⟩
      have hne : idx1 hn ≠ idx0 hn := idx1_ne_idx0 hn
      simp [hne, MvPolynomial.X_ne_zero]
  · push Not at heuler
    rcases heuler with ⟨k0, hk0⟩
    let D := PolyX K n
    let F := FractionRing D
    let J : Matrix (Fin a) (Fin n) F := fun k i =>
      algebraMap D F (MvPolynomial.pderiv i (msgs k))
    let T : (Fin n → F) →ₗ[F] (Fin a → F) := Matrix.mulVecLin J
    have hnotinj : ¬ Function.Injective T := by
      intro hinj
      have hle := LinearMap.finrank_le_finrank_of_injective hinj
      rw [Module.finrank_fin_fun, Module.finrank_fin_fun] at hle
      omega
    have hker : ∃ v : Fin n → F, v ≠ 0 ∧ T v = 0 := by
      by_contra hnone
      push Not at hnone
      apply hnotinj
      intro u w huw
      have hdiff : T (u - w) = 0 := by rw [map_sub, huw, sub_self]
      by_contra hne
      exact hnone (u - w) (sub_ne_zero.mpr hne) hdiff
    rcases hker with ⟨v, hv0, hTv⟩
    have hmk : ∀ i : Fin n, ∃ pair : D × nonZeroDivisors D,
        IsLocalization.mk' F pair.1 pair.2 = v i :=
      fun i => IsLocalization.mk'_surjective (nonZeroDivisors D) (v i)
    choose pair hpair using hmk
    let num : Fin n → D := fun i => (pair i).1
    let den : Fin n → nonZeroDivisors D := fun i => (pair i).2
    let M : D := ∏ j : Fin n, (den j : D)
    have hMne : M ≠ 0 := by
      apply Finset.prod_ne_zero_iff.mpr
      intro j _
      exact nonZeroDivisors.ne_zero (den j).2
    let c : Fin n → D := fun i => num i * ∏ j ∈ Finset.univ.erase i, (den j : D)
    have hc_eq : ∀ i : Fin n, algebraMap D F (c i) = algebraMap D F M * v i := by
      intro i
      have hMsplit : M = (den i : D) * ∏ j ∈ Finset.univ.erase i, (den j : D) :=
        (Finset.mul_prod_erase Finset.univ (fun j => (den j : D)) (Finset.mem_univ i)).symm
      rw [hMsplit, map_mul, map_mul, ← hpair i]
      have hspec : algebraMap D F (den i : D) * IsLocalization.mk' F (num i) (den i) =
          algebraMap D F (num i) :=
        IsLocalization.mk'_spec' F (num i) (den i)
      calc
        algebraMap D F (num i) * algebraMap D F (∏ j ∈ Finset.univ.erase i, (den j : D))
            = algebraMap D F (den i : D) * IsLocalization.mk' F (num i) (den i) *
                algebraMap D F (∏ j ∈ Finset.univ.erase i, (den j : D)) := by rw [hspec]
        _ = algebraMap D F (den i : D) *
              algebraMap D F (∏ j ∈ Finset.univ.erase i, (den j : D)) *
              IsLocalization.mk' F (num i) (den i) := by ring
    have hc_ne : c ≠ 0 := by
      intro hc0
      apply hv0
      funext i
      have h1 : algebraMap D F M * v i = 0 := by
        rw [← hc_eq i, hc0, Pi.zero_apply, map_zero]
      have hM_F : algebraMap D F M ≠ 0 := by
        intro h0
        exact hMne (IsFractionRing.injective D F (by rw [h0, map_zero]))
      exact (mul_eq_zero.mp h1).resolve_left hM_F
    have hc_ker : ∀ k : Fin a, ∑ i : Fin n, c i * MvPolynomial.pderiv i (msgs k) = 0 := by
      intro k
      apply IsFractionRing.injective D F
      rw [map_zero, map_sum]
      have hTv_k : ∑ i : Fin n, J k i * v i = 0 := by
        have hk := congrFun hTv k
        simpa [T, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct] using hk
      calc
        ∑ i : Fin n, algebraMap D F (c i * MvPolynomial.pderiv i (msgs k))
            = ∑ i : Fin n, (algebraMap D F M * v i) * J k i := by
                refine Finset.sum_congr rfl fun i _ => ?_
                rw [map_mul, hc_eq i]
        _ = algebraMap D F M * ∑ i : Fin n, J k i * v i := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun i _ => by ring
        _ = 0 := by rw [hTv_k, mul_zero]
    refine ⟨c, hc_ker, ?_⟩
    by_contra hprop
    push Not at hprop
    have hj0 : ∃ j0 : Fin n, c j0 ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hc_ne (funext hall)
    rcases hj0 with ⟨j0, hj0⟩
    have hzero : c j0 * (∑ i : Fin n, MvPolynomial.X i * MvPolynomial.pderiv i (msgs k0)) = 0 := by
      calc
        c j0 * (∑ i : Fin n, MvPolynomial.X i * MvPolynomial.pderiv i (msgs k0))
            = ∑ i : Fin n, (c j0 * MvPolynomial.X i) * MvPolynomial.pderiv i (msgs k0) := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun i _ => by ring
        _ = ∑ i : Fin n, (c i * MvPolynomial.X j0) * MvPolynomial.pderiv i (msgs k0) := by
                refine Finset.sum_congr rfl fun i _ => by rw [hprop j0 i]
        _ = MvPolynomial.X j0 * (∑ i : Fin n, c i * MvPolynomial.pderiv i (msgs k0)) := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun i _ => by ring
        _ = 0 := by rw [hc_ker k0, mul_zero]
    exact hk0 ((mul_eq_zero.mp hzero).resolve_left hj0)

/-- The `X`-derivation `∑_i embedX (c i) * (d / d X_i)` on `K[X, Y]`. -/
noncomputable def dirDeriv (c : Fin n → PolyX K n) (f : PolyXY K n) : PolyXY K n :=
  ∑ i : Fin n, embedX (c i) * MvPolynomial.pderiv (Sum.inl i) f

lemma dirDeriv_C (c : Fin n → PolyX K n) (α : K) :
    dirDeriv c (MvPolynomial.C α) = 0 := by
  simp [dirDeriv]

lemma dirDeriv_add (c : Fin n → PolyX K n) (f g : PolyXY K n) :
    dirDeriv c (f + g) = dirDeriv c f + dirDeriv c g := by
  simp [dirDeriv, map_add, mul_add, Finset.sum_add_distrib]

lemma dirDeriv_mul (c : Fin n → PolyX K n) (f g : PolyXY K n) :
    dirDeriv c (f * g) = f * dirDeriv c g + dirDeriv c f * g := by
  simp only [dirDeriv, MvPolynomial.pderiv_mul, Finset.mul_sum, Finset.sum_mul,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

lemma dirDeriv_pow_succ (c : Fin n → PolyX K n) (f : PolyXY K n) (m : ℕ) :
    dirDeriv c (f ^ (m + 1)) = ((m + 1 : ℕ) : PolyXY K n) * f ^ m * dirDeriv c f := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, dirDeriv_mul, ih]
    push_cast
    ring

lemma dirDeriv_embedY (c : Fin n → PolyX K n) (q : PolyX K n) :
    dirDeriv c (embedY q) = 0 := by
  induction q using MvPolynomial.induction_on with
  | C a =>
    simp [embedY, dirDeriv_C]
  | add p1 p2 h1 h2 =>
    rw [map_add, dirDeriv_add, h1, h2, add_zero]
  | mul_X p j hp =>
    rw [map_mul, dirDeriv_mul, hp, zero_mul, add_zero]
    have hX : dirDeriv c (embedY (MvPolynomial.X j)) = 0 := by
      simp [dirDeriv, embedY]
    rw [hX, mul_zero]

lemma dirDeriv_embedX (c : Fin n → PolyX K n) (p : PolyX K n) :
    dirDeriv c (embedX p) = embedX (∑ i : Fin n, c i * MvPolynomial.pderiv i p) := by
  rw [dirDeriv, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul]
  congr 1
  exact MvPolynomial.pderiv_rename Sum.inl_injective i p

lemma dirDeriv_ipPoly (c : Fin n → PolyX K n) :
    dirDeriv c (ipPoly K n) = ∑ i : Fin n, embedX (c i) * MvPolynomial.X (Sum.inr i) := by
  unfold dirDeriv ipPoly
  have hterm : ∀ i : Fin n,
      MvPolynomial.pderiv (Sum.inl i)
        (∑ j : Fin n, MvPolynomial.X (Sum.inl j) * MvPolynomial.X (Sum.inr j) : PolyXY K n) =
        MvPolynomial.X (Sum.inr i) := by
    intro i
    rw [map_sum, Finset.sum_eq_single i]
    · rw [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X_self,
        MvPolynomial.pderiv_X_of_ne (by simp)]
      ring
    · intro j _ hji
      rw [MvPolynomial.pderiv_mul,
        MvPolynomial.pderiv_X_of_ne (by simp [hji]),
        MvPolynomial.pderiv_X_of_ne (by simp)]
      ring
    · intro h
      exact absurd (Finset.mem_univ i) h
  refine Finset.sum_congr rfl fun i _ => by rw [hterm i]

lemma ipPoly_not_dvd_dirDeriv_ipPoly (c : Fin n → PolyX K n)
    (hnonprop : ∃ i j : Fin n, c i * MvPolynomial.X j ≠ c j * MvPolynomial.X i) :
    ¬ (ipPoly K n ∣ dirDeriv c (ipPoly K n)) := by
  rcases hnonprop with ⟨i0, j0, hne⟩
  have hij : i0 ≠ j0 := by
    intro h
    subst h
    exact hne rfl
  let ψ : PolyXY K n →ₐ[K] PolyX K n :=
    MvPolynomial.aeval (Sum.elim MvPolynomial.X fun k =>
      if k = i0 then MvPolynomial.X j0
      else if k = j0 then -MvPolynomial.X i0
      else 0)
  have hψ_embedX : ∀ p : PolyX K n, ψ (embedX p) = p := by
    intro p
    rw [embedX]
    dsimp only [ψ]
    rw [MvPolynomial.aeval_rename]
    have hcomp : (Sum.elim (MvPolynomial.X (R := K))
        (fun k : Fin n => if k = i0 then MvPolynomial.X j0 else if k = j0 then -MvPolynomial.X i0 else 0)) ∘
        Sum.inl = MvPolynomial.X := rfl
    rw [hcomp, MvPolynomial.aeval_X_left]
    rfl
  have hψ_ip : ψ (ipPoly K n) = 0 := by
    unfold ipPoly
    rw [map_sum]
    have hsum : ∀ k : Fin n,
        ψ (MvPolynomial.X (Sum.inl k) * MvPolynomial.X (Sum.inr k)) =
          if k = i0 then MvPolynomial.X i0 * MvPolynomial.X j0
          else if k = j0 then -(MvPolynomial.X j0 * MvPolynomial.X i0)
          else 0 := by
      intro k
      by_cases h1 : k = i0
      · subst h1; simp [ψ]
      · by_cases h2 : k = j0
        · subst h2; simp [ψ, h1]
        · simp [ψ, h1, h2]
    simp_rw [hsum]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0)]
    have hj0_mem : j0 ∈ Finset.univ.erase i0 := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j0⟩
    rw [← Finset.add_sum_erase _ _ hj0_mem]
    have hrest : ∑ k ∈ (Finset.univ.erase i0).erase j0,
        (if k = i0 then MvPolynomial.X i0 * MvPolynomial.X j0
         else if k = j0 then -(MvPolynomial.X j0 * MvPolynomial.X i0)
         else (0 : PolyX K n)) = 0 := by
      refine Finset.sum_eq_zero fun k hk => ?_
      have hk2 : k ≠ j0 := (Finset.mem_erase.mp hk).1
      have hk1 : k ≠ i0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
      simp [hk1, hk2]
    rw [hrest, add_zero]
    simp only [↓reduceIte, hij.symm]
    ring
  have hψ_D : ψ (dirDeriv c (ipPoly K n)) = c i0 * MvPolynomial.X j0 - c j0 * MvPolynomial.X i0 := by
    rw [dirDeriv_ipPoly, map_sum]
    have hterm : ∀ k : Fin n,
        ψ (embedX (c k) * MvPolynomial.X (Sum.inr k)) =
          if k = i0 then c i0 * MvPolynomial.X j0
          else if k = j0 then -(c j0 * MvPolynomial.X i0)
          else 0 := by
      intro k
      rw [map_mul, hψ_embedX]
      by_cases h1 : k = i0
      · subst h1; simp [ψ]
      · by_cases h2 : k = j0
        · subst h2; simp [ψ, h1]
        · simp [ψ, h1, h2]
    simp_rw [hterm]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0)]
    have hj0_mem : j0 ∈ Finset.univ.erase i0 := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j0⟩
    rw [← Finset.add_sum_erase _ _ hj0_mem]
    have hrest : ∑ k ∈ (Finset.univ.erase i0).erase j0,
        (if k = i0 then c i0 * MvPolynomial.X j0
         else if k = j0 then -(c j0 * MvPolynomial.X i0)
         else (0 : PolyX K n)) = 0 := by
      refine Finset.sum_eq_zero fun k hk => ?_
      have hk2 : k ≠ j0 := (Finset.mem_erase.mp hk).1
      have hk1 : k ≠ i0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
      simp [hk1, hk2]
    rw [hrest, add_zero]
    simp only [↓reduceIte, hij.symm]
    ring
  rintro ⟨q, hq⟩
  have h0 := congrArg ψ hq
  rw [map_mul, hψ_ip, zero_mul, hψ_D] at h0
  exact hne (sub_eq_zero.mp h0)

lemma eq_zero_of_dirDeriv_eq_zero_of_ipPoly_dvd [CharZero K] (hn : 2 ≤ n) (c : Fin n → PolyX K n)
    (hndvd : ¬ (ipPoly K n ∣ dirDeriv c (ipPoly K n)))
    (Φ : PolyXY K n) (hD : dirDeriv c Φ = 0) (hdvd : ipPoly K n ∣ Φ) :
    Φ = 0 := by
  classical
  by_contra hΦ0
  set d := (toUni (K := K) hn Φ).natDegree
  have hbound : ∀ k : ℕ, ipPoly K n ^ k ∣ Φ → k ≤ d := by
    intro k hk
    rcases hk with ⟨q, hq⟩
    have hq0 : toUni (K := K) hn q ≠ 0 := by
      intro hq0
      apply hΦ0
      rw [hq]
      have hq' : q = 0 := (toUni (K := K) hn).injective (by rw [hq0, map_zero])
      rw [hq', mul_zero]
    have hp0 : toUni (K := K) hn (ipPoly K n) ^ k ≠ 0 :=
      pow_ne_zero k (toUni_ipPoly_ne_zero (K := K) hn)
    have hdeg : (toUni (K := K) hn Φ).natDegree =
        (toUni (K := K) hn (ipPoly K n) ^ k).natDegree + (toUni (K := K) hn q).natDegree := by
      rw [hq, map_mul, map_pow, Polynomial.natDegree_mul hp0 hq0]
    rw [Polynomial.natDegree_pow, toUni_ipPoly_natDegree (K := K) hn, mul_one] at hdeg
    omega
  let m := Nat.findGreatest (fun k => ipPoly K n ^ k ∣ Φ) d
  have h1le : 1 ≤ d := hbound 1 (by simpa using hdvd)
  have hm_ge : 1 ≤ m := Nat.le_findGreatest h1le (by simpa using hdvd)
  have hm_dvd : ipPoly K n ^ m ∣ Φ :=
    Nat.findGreatest_spec (P := fun k => ipPoly K n ^ k ∣ Φ) (m := 0) (Nat.zero_le d) (by rw [pow_zero]; exact one_dvd Φ)
  have hm_max : ¬ (ipPoly K n ^ (m + 1) ∣ Φ) := by
    intro hnext
    have hle := hbound (m + 1) hnext
    exact Nat.findGreatest_is_greatest (Nat.lt_succ_self m) hle hnext
  obtain ⟨m', hm'⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  rw [hm'] at hm_dvd hm_max
  rcases hm_dvd with ⟨R', hR'⟩
  have hR'_ndvd : ¬ (ipPoly K n ∣ R') := by
    rintro ⟨Q, rfl⟩
    apply hm_max
    refine ⟨Q, ?_⟩
    rw [hR']
    ring
  have hD0 : dirDeriv c (ipPoly K n ^ (m' + 1) * R') = 0 := by
    rw [← hR', hD]
  rw [dirDeriv_mul, dirDeriv_pow_succ] at hD0
  have hfac : ipPoly K n ^ m' *
      (ipPoly K n * dirDeriv c R' + ((m' + 1 : ℕ) : PolyXY K n) * dirDeriv c (ipPoly K n) * R') = 0 := by
    calc
      ipPoly K n ^ m' *
          (ipPoly K n * dirDeriv c R' + ((m' + 1 : ℕ) : PolyXY K n) * dirDeriv c (ipPoly K n) * R')
          = ipPoly K n ^ (m' + 1) * dirDeriv c R' +
              ((m' + 1 : ℕ) : PolyXY K n) * ipPoly K n ^ m' * dirDeriv c (ipPoly K n) * R' := by
              ring
      _ = 0 := hD0
  have hpow_ne : ipPoly K n ^ m' ≠ 0 := pow_ne_zero m' (ipPoly_ne_zero (K := K) hn)
  have hinner : ipPoly K n * dirDeriv c R' +
      ((m' + 1 : ℕ) : PolyXY K n) * dirDeriv c (ipPoly K n) * R' = 0 :=
    (mul_eq_zero.mp hfac).resolve_left hpow_ne
  have hm1_ne : ((m' + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m')
  have hdvd_prod : ipPoly K n ∣ dirDeriv c (ipPoly K n) * R' := by
    refine ⟨-(MvPolynomial.C (((m' + 1 : ℕ) : K)⁻¹) * dirDeriv c R'), ?_⟩
    have hmul : ((m' + 1 : ℕ) : PolyXY K n) * (dirDeriv c (ipPoly K n) * R') =
        -(ipPoly K n * dirDeriv c R') := by
      have h1 : ((m' + 1 : ℕ) : PolyXY K n) * (dirDeriv c (ipPoly K n) * R') =
          ((m' + 1 : ℕ) : PolyXY K n) * dirDeriv c (ipPoly K n) * R' := by ring
      rw [h1]
      exact eq_neg_of_add_eq_zero_right hinner
    have hC_eq : MvPolynomial.C (((m' + 1 : ℕ) : K)) = ((m' + 1 : ℕ) : PolyXY K n) := by
      simp
    have hinv : MvPolynomial.C (((m' + 1 : ℕ) : K)⁻¹) * ((m' + 1 : ℕ) : PolyXY K n) = 1 := by
      rw [← hC_eq, ← map_mul, inv_mul_cancel₀ hm1_ne, map_one]
    calc
      dirDeriv c (ipPoly K n) * R'
          = (MvPolynomial.C (((m' + 1 : ℕ) : K)⁻¹) * ((m' + 1 : ℕ) : PolyXY K n)) *
              (dirDeriv c (ipPoly K n) * R') := by rw [hinv, one_mul]
      _ = MvPolynomial.C (((m' + 1 : ℕ) : K)⁻¹) *
            (((m' + 1 : ℕ) : PolyXY K n) * (dirDeriv c (ipPoly K n) * R')) := by ring
      _ = MvPolynomial.C (((m' + 1 : ℕ) : K)⁻¹) * (-(ipPoly K n * dirDeriv c R')) := by rw [hmul]
      _ = ipPoly K n * -(MvPolynomial.C (((m' + 1 : ℕ) : K)⁻¹) * dirDeriv c R') := by ring
  rcases ipPoly_prime (K := K) hn _ _ hdvd_prod with h1 | h2
  · exact hndvd h1
  · exact hR'_ndvd h2

lemma dirDeriv_aeval_eq_zero {r : ℕ} (c : Fin n → PolyX K n) (hist : Fin r → PolyXY K n)
    (hkill : ∀ k : Fin r, dirDeriv c (hist k) = 0) (P : MvPolynomial (Fin r) K) :
    dirDeriv c (MvPolynomial.aeval hist P) = 0 := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    simp [dirDeriv_C]
  | add p1 p2 h1 h2 =>
    rw [map_add, dirDeriv_add, h1, h2, add_zero]
  | mul_X p k hp =>
    rw [map_mul, dirDeriv_mul, hp, zero_mul, add_zero, MvPolynomial.aeval_X, hkill k, mul_zero]

/-- L2 (Alice half): if fewer than `n` transcript entries depend on `X`, no nonzero
    polynomial of the transcript is divisible by `ipPoly`. -/
lemma ipPoly_not_dvd_of_few_alice [CharZero K] (hn : 2 ≤ n) {r : ℕ}
    (isAlice : Fin r → Bool) (hist : Fin r → PolyXY K n)
    (hinv : ∀ k : Fin r,
      if isAlice k then ∃ p : PolyX K n, hist k = embedX p
      else ∃ q : PolyX K n, hist k = embedY q)
    (ha : (Finset.univ.filter fun k : Fin r => isAlice k = true).card < n)
    (test : MvPolynomial (Fin r) K)
    (hne : MvPolynomial.aeval hist test ≠ 0) :
    ¬ (ipPoly K n ∣ MvPolynomial.aeval hist test) := by
  classical
  let S := { k : Fin r // isAlice k = true }
  let e : S ≃ Fin (Fintype.card S) := Fintype.equivFin S
  have hcard : Fintype.card S < n := by
    simpa [S, Fintype.card_subtype] using ha
  have hA : ∀ s : S, ∃ p : PolyX K n, hist s.1 = embedX p := by
    intro s
    have hk := hinv s.1
    rw [s.2] at hk
    simpa using hk
  choose pA hpA using hA
  let msgs : Fin (Fintype.card S) → PolyX K n := fun j => pA (e.symm j)
  rcases exists_kernel_vec (K := K) hn hcard msgs with ⟨c, hcker, hnonprop⟩
  have hkill : ∀ k : Fin r, dirDeriv c (hist k) = 0 := by
    intro k
    cases hbk : isAlice k with
    | false =>
      have hk := hinv k
      rw [hbk] at hk
      rcases hk with ⟨q, hq⟩
      rw [hq, dirDeriv_embedY]
    | true =>
      let s : S := ⟨k, hbk⟩
      have hhs : hist k = embedX (msgs (e s)) := by
        simpa [msgs, s] using hpA s
      rw [hhs, dirDeriv_embedX, hcker (e s), map_zero]
  have hD : dirDeriv c (MvPolynomial.aeval hist test) = 0 :=
    dirDeriv_aeval_eq_zero c hist hkill test
  have hndvd : ¬ (ipPoly K n ∣ dirDeriv c (ipPoly K n)) :=
    ipPoly_not_dvd_dirDeriv_ipPoly c hnonprop
  intro hdvd
  exact hne (eq_zero_of_dirDeriv_eq_zero_of_ipPoly_dvd hn c hndvd _ hD hdvd)

/-- L2 (full): if `r < 2 * n`, then no nonzero polynomial of `r` separated Alice/Bob messages
    is divisible by `ipPoly`. -/
theorem ipPoly_not_dvd_of_few_msgs [CharZero K] (hn : 2 ≤ n) {r : ℕ} (hr : r < 2 * n)
    (isAlice : Fin r → Bool) (hist : Fin r → PolyXY K n)
    (hinv : ∀ k : Fin r,
      if isAlice k then ∃ p : PolyX K n, hist k = embedX p
      else ∃ q : PolyX K n, hist k = embedY q)
    (test : MvPolynomial (Fin r) K)
    (hne : MvPolynomial.aeval hist test ≠ 0) :
    ¬ (ipPoly K n ∣ MvPolynomial.aeval hist test) := by
  have hsplit : (Finset.univ.filter fun k : Fin r => isAlice k = true).card +
      (Finset.univ.filter fun k : Fin r => (!isAlice k) = true).card = r := by
    have hdisj : Disjoint (Finset.univ.filter fun k : Fin r => isAlice k = true)
        (Finset.univ.filter fun k : Fin r => (!isAlice k) = true) := by
      rw [Finset.disjoint_filter]
      intro k _ h1 h2
      rw [h1] at h2
      cases h2
    have hunion : (Finset.univ.filter fun k : Fin r => isAlice k = true) ∪
        (Finset.univ.filter fun k : Fin r => (!isAlice k) = true) = Finset.univ := by
      ext k
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      cases isAlice k <;> simp
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
  by_cases ha : (Finset.univ.filter fun k : Fin r => isAlice k = true).card < n
  · exact ipPoly_not_dvd_of_few_alice hn isAlice hist hinv ha test hne
  · have hb : (Finset.univ.filter fun k : Fin r => (!isAlice k) = true).card < n := by omega
    let hist' : Fin r → PolyXY K n := fun k => swapXY (K := K) (hist k)
    have hinv' : ∀ k : Fin r,
        if (!isAlice k) then ∃ p : PolyX K n, hist' k = embedX p
        else ∃ q : PolyX K n, hist' k = embedY q := by
      intro k
      have hk := hinv k
      cases hbk : isAlice k with
      | true =>
        rw [hbk] at hk
        rcases hk with ⟨p, hp⟩
        exact ⟨p, by simp [hist', hp, swapXY_embedX]⟩
      | false =>
        rw [hbk] at hk
        rcases hk with ⟨q, hq⟩
        exact ⟨q, by simp [hist', hq, swapXY_embedY]⟩
    have haeval_swap_all : ∀ P : MvPolynomial (Fin r) K,
        MvPolynomial.aeval hist' P = swapXY (K := K) (MvPolynomial.aeval hist P) := by
      intro P
      induction P using MvPolynomial.induction_on with
      | C a =>
        simp only [MvPolynomial.aeval_C, AlgEquiv.commutes]
      | add p1 p2 h1 h2 =>
        rw [map_add, map_add, map_add, h1, h2]
      | mul_X p k hp =>
        rw [map_mul, map_mul, map_mul, hp, MvPolynomial.aeval_X, MvPolynomial.aeval_X]
    have haeval_swap := haeval_swap_all test
    have hne' : MvPolynomial.aeval hist' test ≠ 0 := by
      rw [haeval_swap]
      intro h0
      exact hne ((swapXY (K := K)).injective (by rw [h0, map_zero]))
    have hndvd' := ipPoly_not_dvd_of_few_alice hn (fun k => !isAlice k) hist' hinv' hb test hne'
    intro hdvd
    apply hndvd'
    rw [haeval_swap]
    rcases hdvd with ⟨q, hq⟩
    refine ⟨swapXY (K := K) q, ?_⟩
    have h1 := congrArg (swapXY (K := K)) hq
    rw [map_mul, swapXY_ipPoly] at h1
    exact h1

end DerivationObs

/-- Product avoidance: given finitely many nonzero polynomials not divisible by `ipPoly`,
    there exists `(x, y)` on `{IP = 0}` with `x_0 ≠ 0` avoiding all of them. -/
theorem exists_witness_on_ip_zero [Infinite K] {n : ℕ} (hn : 2 ≤ n) (polys : List (PolyXY K n))
    (hndvd : ∀ Φ ∈ polys, ¬ (ipPoly K n ∣ Φ)) :
    ∃ x y : Fin n → K,
      (∑ i : Fin n, x i * y i) = 0 ∧
      x (idx0 hn) ≠ 0 ∧
      ∀ Φ ∈ polys, MvPolynomial.eval (Sum.elim x y) Φ ≠ 0 := by
  let Ψ : PolyXY K n := MvPolynomial.X (Sum.inl (idx0 hn)) * polys.prod
  have hΨ : ¬ (ipPoly K n ∣ Ψ) := by
    have hprod_ndvd : ∀ l : List (PolyXY K n),
        (∀ Φ ∈ l, ¬ (ipPoly K n ∣ Φ)) → ¬ (ipPoly K n ∣ l.prod) := by
      intro l hl
      induction l with
      | nil =>
        intro h1
        have hX : ipPoly K n ∣ MvPolynomial.X (Sum.inl (idx0 hn)) :=
          dvd_trans h1 (one_dvd _)
        exact ipPoly_not_dvd_X0 (K := K) hn hX
      | cons a tl ih =>
        intro hdiv
        rw [List.prod_cons] at hdiv
        rcases ipPoly_prime (K := K) hn a tl.prod hdiv with h1 | h2
        · exact hl a (by simp) h1
        · exact ih (fun Φ hΦ => hl Φ (by simp [hΦ])) h2
    intro hdiv
    rcases ipPoly_prime (K := K) hn _ _ hdiv with h1 | h2
    · exact ipPoly_not_dvd_X0 (K := K) hn h1
    · exact hprod_ndvd polys hndvd h2
  have hex : ∃ x y : Fin n → K,
      (∑ i : Fin n, x i * y i) = 0 ∧ MvPolynomial.eval (Sum.elim x y) Ψ ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hΨ (ipPoly_dvd_of_vanish hn Ψ hall)
  rcases hex with ⟨x, y, hip, hΨne⟩
  refine ⟨x, y, hip, ?_, ?_⟩
  · intro hx0
    apply hΨne
    simp [Ψ, hx0]
  · intro Φ hΦ hΦ0
    apply hΨne
    have hprod0 : MvPolynomial.eval (Sum.elim x y) polys.prod = 0 := by
      rw [map_list_prod]
      exact List.prod_eq_zero (List.mem_map.mpr ⟨Φ, hΦ, hΦ0⟩)
    simp [Ψ, hprod0]

/-- Univariate slice `t ↦ Φ(x, y + t * e_0)` as a `Polynomial K`. -/
noncomputable def lineSlice {n : ℕ} (hn : 2 ≤ n) (x y : Fin n → K) (Φ : PolyXY K n) :
    Polynomial K :=
  MvPolynomial.aeval
    (Sum.elim (fun i => Polynomial.C (x i))
      (fun i => if i = idx0 hn then Polynomial.C (y i) + Polynomial.X else Polynomial.C (y i)))
    Φ

lemma eval_lineSlice {n : ℕ} (hn : 2 ≤ n) (x y : Fin n → K) (Φ : PolyXY K n) (t : K) :
    (lineSlice hn x y Φ).eval t =
      MvPolynomial.eval (Sum.elim x (Function.update y (idx0 hn) (y (idx0 hn) + t))) Φ := by
  induction Φ using MvPolynomial.induction_on with
  | C a =>
    rw [lineSlice, MvPolynomial.aeval_C, Polynomial.algebraMap_eq, Polynomial.eval_C,
      MvPolynomial.eval_C]
  | add p q hp hq =>
    rw [lineSlice, map_add, Polynomial.eval_add, ← lineSlice, ← lineSlice, hp, hq, map_add]
  | mul_X p v hp =>
    rw [lineSlice, map_mul, Polynomial.eval_mul, ← lineSlice, hp, map_mul]
    congr 1
    rw [MvPolynomial.aeval_X, MvPolynomial.eval_X]
    cases v with
    | inl i =>
      simp only [Sum.elim_inl, Polynomial.eval_C]
    | inr i =>
      simp only [Sum.elim_inr]
      by_cases hi : i = idx0 hn
      · subst hi
        simp only [↓reduceIte, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X,
          Function.update_self]
      · simp only [hi, ↓reduceIte, Polynomial.eval_C, Function.update_of_ne hi]

end PolyCore

/-! ### Section 4: Protocol AST translation, real lower bound, and complex lower bound -/

section ProtocolLowerBounds

lemma le_foldl_max (l : List ℕ) (acc : ℕ) :
    acc ≤ l.foldl max acc ∧ ∀ x ∈ l, x ≤ l.foldl max acc := by
  induction l generalizing acc with
  | nil => simp
  | cons a tl ih =>
    have h := ih (max acc a)
    refine ⟨le_trans (le_max_left acc a) h.1, ?_⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hmem
    · exact le_trans (le_max_right acc x) h.1
    · exact h.2 x hmem

lemma protoCostR_le_maxCostR {n : ℕ} (dist : List (ℝ × AlgProtoR n 0))
    (p : ℝ × AlgProtoR n 0) (hp : p ∈ dist) :
    protoCostR p.2 ≤ maxCostR dist :=
  (le_foldl_max (dist.map fun q => protoCostR q.2) 0).2 _ (List.mem_map.mpr ⟨p, hp, rfl⟩)

lemma protoCostC_le_maxCostC {n : ℕ} (dist : List (ℝ × AlgProtoC n 0))
    (p : ℝ × AlgProtoC n 0) (hp : p ∈ dist) :
    protoCostC p.2 ≤ maxCostC dist :=
  (le_foldl_max (dist.map fun q => protoCostC q.2) 0).2 _ (List.mem_map.mpr ⟨p, hp, rfl⟩)

lemma snocVec_eval {K : Type} [Field K] {n r : ℕ}
    (z : Var n → K) (hist : Fin r → PolyXY K n) (mPoly : PolyXY K n) :
    (fun i : Fin (r + 1) => MvPolynomial.eval z (snocVec hist mPoly i)) =
      snocVec (fun j : Fin r => MvPolynomial.eval z (hist j)) (MvPolynomial.eval z mPoly) := by
  funext i
  unfold snocVec
  split_ifs <;> rfl

/-- Translate `AlgPoly F k` into `MvPolynomial (Fin k) K` via a coefficient map `f : F → K`. -/
noncomputable def algPolyToMv {F K : Type} [CommSemiring K] {k : ℕ} (f : F → K) :
    AlgPoly F k → MvPolynomial (Fin k) K
  | .const c => MvPolynomial.C (f c)
  | .var i => MvPolynomial.X i
  | .add p q => algPolyToMv f p + algPolyToMv f q
  | .mul p q => algPolyToMv f p * algPolyToMv f q

lemma eval_algPolyToMvR {k : ℕ} (p : AlgPoly ℝ k) (x : Fin k → ℝ) :
    MvPolynomial.eval x (algPolyToMv id p) = evalPolyR p x := by
  induction p with
  | const c => simp [algPolyToMv, evalPolyR]
  | var i => simp [algPolyToMv, evalPolyR]
  | add p q hp hq => simp [algPolyToMv, evalPolyR, map_add, hp, hq]
  | mul p q hp hq => simp [algPolyToMv, evalPolyR, map_mul, hp, hq]

lemma eval_aeval_eq {K : Type} [CommRing K] {n r : ℕ}
    (z : Var n → K) (hist : Fin r → PolyXY K n) (P : MvPolynomial (Fin r) K) :
    MvPolynomial.eval z (MvPolynomial.aeval hist P) =
      MvPolynomial.eval (fun k => MvPolynomial.eval z (hist k)) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p k hp => simp [map_mul, hp]

/-! #### Real protocols (`S(IP_n)`) -/

section RealCase

noncomputable def collectTestsR {n r : ℕ} :
    AlgProtoR n r → (Fin r → PolyXY ℝ n) → List (PolyXY ℝ n)
  | .leaf _, _ => []
  | .node fromAlice msg test lt eq gt, hist =>
    let mPoly : PolyXY ℝ n :=
      if fromAlice then embedX (algPolyToMv id msg) else embedY (algPolyToMv id msg)
    let hist' := snocVec hist mPoly
    let Φ := MvPolynomial.aeval hist' (algPolyToMv id test)
    Φ :: (collectTestsR lt hist' ++ collectTestsR eq hist' ++ collectTestsR gt hist')

lemma collectTestsR_not_dvd {n r : ℕ} (hn : 2 ≤ n) (T : AlgProtoR n r)
    (hdepth : r + protoCostR T < 2 * n)
    (isAlice : Fin r → Bool) (hist : Fin r → PolyXY ℝ n)
    (hinv : ∀ k : Fin r,
      if isAlice k then ∃ p : PolyX ℝ n, hist k = embedX p
      else ∃ q : PolyX ℝ n, hist k = embedY q) :
    ∀ Φ ∈ collectTestsR T hist, Φ = 0 ∨ ¬ (ipPoly ℝ n ∣ Φ) := by
  induction T with
  | leaf acc =>
    intro Φ hΦ
    simp [collectTestsR] at hΦ
  | @node r fromAlice msg test lt eq gt ih_lt ih_eq ih_gt =>
    intro Φ hΦ
    dsimp only [collectTestsR] at hΦ
    set mPoly : PolyXY ℝ n :=
      if fromAlice then embedX (algPolyToMv id msg) else embedY (algPolyToMv id msg)
    set hist' := snocVec hist mPoly
    set isAlice' := snocVec isAlice fromAlice
    have hinv' : ∀ k : Fin (r + 1),
        if isAlice' k then ∃ p : PolyX ℝ n, hist' k = embedX p
        else ∃ q : PolyX ℝ n, hist' k = embedY q := by
      intro k
      unfold isAlice' hist' snocVec
      by_cases hlt : k.val < r
      · simp only [hlt, ↓reduceDIte]
        exact hinv ⟨k.val, hlt⟩
      · simp only [hlt, ↓reduceDIte]
        cases fromAlice with
        | true => exact ⟨algPolyToMv id msg, by simp [mPoly]⟩
        | false => exact ⟨algPolyToMv id msg, by simp [mPoly]⟩
    have hcost : protoCostR (AlgProtoR.node fromAlice msg test lt eq gt) =
        1 + max (protoCostR lt) (max (protoCostR eq) (protoCostR gt)) := rfl
    have hlt_lt : r + 1 + protoCostR lt < 2 * n := by omega
    have hlt_eq : r + 1 + protoCostR eq < 2 * n := by omega
    have hlt_gt : r + 1 + protoCostR gt < 2 * n := by omega
    rcases List.mem_cons.mp hΦ with rfl | htail
    · by_cases h0 : MvPolynomial.aeval hist' (algPolyToMv id test) = 0
      · exact Or.inl h0
      · exact Or.inr (ipPoly_not_dvd_of_few_msgs hn (by omega) isAlice' hist' hinv' _ h0)
    · rw [List.mem_append, List.mem_append] at htail
      rcases htail with (h1 | h2) | h3
      · exact ih_lt hlt_lt isAlice' hist' hinv' Φ h1
      · exact ih_eq hlt_eq isAlice' hist' hinv' Φ h2
      · exact ih_gt hlt_gt isAlice' hist' hinv' Φ h3

lemma runProtoR_eq_of_same_sign {n r : ℕ} (T : AlgProtoR n r)
    (x y x' y' : Fin n → ℝ) (hist : Fin r → PolyXY ℝ n)
    (hsame : ∀ Φ ∈ collectTestsR T hist,
      (MvPolynomial.eval (Sum.elim x' y') Φ < 0 ↔ MvPolynomial.eval (Sum.elim x y) Φ < 0) ∧
      (MvPolynomial.eval (Sum.elim x' y') Φ = 0 ↔ MvPolynomial.eval (Sum.elim x y) Φ = 0)) :
    runProtoR T x' y' (fun k => MvPolynomial.eval (Sum.elim x' y') (hist k)) =
      runProtoR T x y (fun k => MvPolynomial.eval (Sum.elim x y) (hist k)) := by
  induction T with
  | leaf acc => rfl
  | @node r fromAlice msg test lt eq gt ih_lt ih_eq ih_gt =>
    set mPoly : PolyXY ℝ n :=
      if fromAlice then embedX (algPolyToMv id msg) else embedY (algPolyToMv id msg)
    set hist' := snocVec hist mPoly
    set Φ := MvPolynomial.aeval hist' (algPolyToMv id test)
    have hm1 : (if fromAlice then evalPolyR msg x else evalPolyR msg y) =
        MvPolynomial.eval (Sum.elim x y) mPoly := by
      cases fromAlice <;> simp [mPoly, eval_embedX, eval_embedY, eval_algPolyToMvR]
    have hm2 : (if fromAlice then evalPolyR msg x' else evalPolyR msg y') =
        MvPolynomial.eval (Sum.elim x' y') mPoly := by
      cases fromAlice <;> simp [mPoly, eval_embedX, eval_embedY, eval_algPolyToMvR]
    have hh1 : snocVec (fun k => MvPolynomial.eval (Sum.elim x y) (hist k))
        (if fromAlice then evalPolyR msg x else evalPolyR msg y) =
        (fun k => MvPolynomial.eval (Sum.elim x y) (hist' k)) := by
      rw [hm1, ← snocVec_eval]
    have hh2 : snocVec (fun k => MvPolynomial.eval (Sum.elim x' y') (hist k))
        (if fromAlice then evalPolyR msg x' else evalPolyR msg y') =
        (fun k => MvPolynomial.eval (Sum.elim x' y') (hist' k)) := by
      rw [hm2, ← snocVec_eval]
    have ht1 : evalPolyR test (fun k => MvPolynomial.eval (Sum.elim x y) (hist' k)) =
        MvPolynomial.eval (Sum.elim x y) Φ := by
      rw [← eval_algPolyToMvR, ← eval_aeval_eq]
    have ht2 : evalPolyR test (fun k => MvPolynomial.eval (Sum.elim x' y') (hist' k)) =
        MvPolynomial.eval (Sum.elim x' y') Φ := by
      rw [← eval_algPolyToMvR, ← eval_aeval_eq]
    have hΦsame := hsame Φ (by simp [collectTestsR, Φ, hist', mPoly])
    have hlt_same : ∀ ψ ∈ collectTestsR lt hist',
        (MvPolynomial.eval (Sum.elim x' y') ψ < 0 ↔ MvPolynomial.eval (Sum.elim x y) ψ < 0) ∧
        (MvPolynomial.eval (Sum.elim x' y') ψ = 0 ↔ MvPolynomial.eval (Sum.elim x y) ψ = 0) :=
      fun ψ hψ => hsame ψ (by simp [collectTestsR, hist', mPoly, hψ])
    have heq_same : ∀ ψ ∈ collectTestsR eq hist',
        (MvPolynomial.eval (Sum.elim x' y') ψ < 0 ↔ MvPolynomial.eval (Sum.elim x y) ψ < 0) ∧
        (MvPolynomial.eval (Sum.elim x' y') ψ = 0 ↔ MvPolynomial.eval (Sum.elim x y) ψ = 0) :=
      fun ψ hψ => hsame ψ (by simp [collectTestsR, hist', mPoly, hψ])
    have hgt_same : ∀ ψ ∈ collectTestsR gt hist',
        (MvPolynomial.eval (Sum.elim x' y') ψ < 0 ↔ MvPolynomial.eval (Sum.elim x y) ψ < 0) ∧
        (MvPolynomial.eval (Sum.elim x' y') ψ = 0 ↔ MvPolynomial.eval (Sum.elim x y) ψ = 0) :=
      fun ψ hψ => hsame ψ (by simp [collectTestsR, hist', mPoly, hψ])
    simp only [runProtoR, hh1, hh2, ht1, ht2]
    by_cases h1 : MvPolynomial.eval (Sum.elim x y) Φ < 0
    · have h1' : MvPolynomial.eval (Sum.elim x' y') Φ < 0 := hΦsame.1.mpr h1
      simp only [h1, h1', ↓reduceIte]
      exact ih_lt hist' hlt_same
    · have h1' : ¬ (MvPolynomial.eval (Sum.elim x' y') Φ < 0) := fun h => h1 (hΦsame.1.mp h)
      simp only [h1, h1', ↓reduceIte]
      by_cases h2 : MvPolynomial.eval (Sum.elim x y) Φ = 0
      · have h2' : MvPolynomial.eval (Sum.elim x' y') Φ = 0 := hΦsame.2.mpr h2
        simp only [h2, h2', ↓reduceIte]
        exact ih_eq hist' heq_same
      · have h2' : MvPolynomial.eval (Sum.elim x' y') Φ ≠ 0 := fun h => h2 (hΦsame.2.mp h)
        simp only [h2, h2', ↓reduceIte]
        exact ih_gt hist' hgt_same

lemma exists_pos_same_sign (q : Polynomial ℝ) (h0 : q.eval 0 ≠ 0) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, |t| < δ →
      (q.eval t < 0 ↔ q.eval 0 < 0) ∧ (q.eval t = 0 ↔ q.eval 0 = 0) := by
  have hcont : ContinuousAt (fun t => q.eval t) 0 := q.continuous.continuousAt
  rw [Metric.continuousAt_iff] at hcont
  rcases hcont |q.eval 0| (abs_pos.mpr h0) with ⟨δ, hδ, hball⟩
  refine ⟨δ, hδ, fun t ht => ?_⟩
  have hdist : |q.eval t - q.eval 0| < |q.eval 0| := by
    have := hball (by simpa [Real.dist_eq] using ht)
    simpa [Real.dist_eq] using this
  constructor
  · constructor <;> intro h <;> rcases lt_or_gt_of_ne h0 with hneg | hpos
    · exact hneg
    · rw [abs_of_pos hpos] at hdist
      linarith [(abs_lt.mp hdist).1]
    · rw [abs_of_neg hneg] at hdist
      linarith [(abs_lt.mp hdist).2]
    · exact absurd h (not_lt_of_ge (le_of_lt hpos))
  · constructor
    · intro hqt
      rw [hqt, zero_sub, abs_neg] at hdist
      exact absurd hdist (lt_irrefl _)
    · intro hq0
      exact absurd hq0 h0

lemma exists_pos_same_sign_list (qs : List (Polynomial ℝ))
    (h0 : ∀ q ∈ qs, q.eval 0 ≠ 0) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ q ∈ qs, ∀ t : ℝ, |t| < δ →
      (q.eval t < 0 ↔ q.eval 0 < 0) ∧ (q.eval t = 0 ↔ q.eval 0 = 0) := by
  induction qs with
  | nil =>
    exact ⟨1, zero_lt_one, by simp⟩
  | cons q tl ih =>
    rcases exists_pos_same_sign q (h0 q (by simp)) with ⟨δ1, hδ1, hq1⟩
    rcases ih (fun r hr => h0 r (by simp [hr])) with ⟨δ2, hδ2, htl⟩
    refine ⟨min δ1 δ2, lt_min hδ1 hδ2, fun r hr t ht => ?_⟩
    rcases List.mem_cons.mp hr with rfl | hmem
    · exact hq1 t (lt_of_lt_of_le ht (min_le_left _ _))
    · exact htl r hmem t (lt_of_lt_of_le ht (min_le_right _ _))

theorem real_lower_bound (n : ℕ) (hn : 2 ≤ n) (dist : List (ℝ × AlgProtoR n 0))
    (hvalid : IsValidProbProtoR n dist (RealIPThreshold n)) :
    2 * n ≤ maxCostR dist := by
  classical
  by_contra hlt
  push Not at hlt
  let allTests : List (PolyXY ℝ n) :=
    (dist.map fun p => collectTestsR p.2 Fin.elim0).flatten
  have hall : ∀ Φ ∈ allTests, Φ = 0 ∨ ¬ (ipPoly ℝ n ∣ Φ) := by
    intro Φ hΦ
    rw [List.mem_flatten] at hΦ
    rcases hΦ with ⟨L, hL, hΦL⟩
    rw [List.mem_map] at hL
    rcases hL with ⟨p, hp, rfl⟩
    have hcost : 0 + protoCostR p.2 < 2 * n := by
      have := protoCostR_le_maxCostR dist p hp
      omega
    exact collectTestsR_not_dvd hn p.2 hcost Fin.elim0 Fin.elim0 (fun k => k.elim0) Φ hΦL
  let nzTests : List (PolyXY ℝ n) := allTests.filter fun Φ => decide (Φ ≠ 0)
  have hnz_ndvd : ∀ Φ ∈ nzTests, ¬ (ipPoly ℝ n ∣ Φ) := by
    intro Φ hΦ
    have hmem := List.mem_filter.mp hΦ
    have hne : Φ ≠ 0 := of_decide_eq_true hmem.2
    exact (hall Φ hmem.1).resolve_left hne
  rcases exists_witness_on_ip_zero (K := ℝ) hn nzTests hnz_ndvd with ⟨x, y, hip0, hx0, hnz_eval⟩
  let qs : List (Polynomial ℝ) := nzTests.map (lineSlice hn x y)
  have hqs0 : ∀ q ∈ qs, q.eval 0 ≠ 0 := by
    intro q hq
    rcases List.mem_map.mp hq with ⟨Φ, hΦ, rfl⟩
    rw [eval_lineSlice]
    have hupd : Function.update y (idx0 hn) (y (idx0 hn) + 0) = y := by
      simp [Function.update_eq_self]
    rw [hupd]
    exact hnz_eval Φ hΦ
  rcases exists_pos_same_sign_list qs hqs0 with ⟨δ, hδ, hδ_same⟩
  let t : ℝ := if 0 < x (idx0 hn) then δ / 2 else -(δ / 2)
  have ht_abs : |t| < δ := by
    by_cases hxpos : 0 < x (idx0 hn)
    · simp only [t, hxpos, ↓reduceIte, abs_of_pos (half_pos hδ)]
      linarith
    · simp only [t, hxpos, ↓reduceIte, abs_neg, abs_of_pos (half_pos hδ)]
      linarith
  have hxt_pos : 0 < x (idx0 hn) * t := by
    rcases lt_or_gt_of_ne hx0 with hxneg | hxpos
    · have hnot : ¬ (0 < x (idx0 hn)) := not_lt.mpr (le_of_lt hxneg)
      simp only [t, hnot, ↓reduceIte, mul_neg]
      have h1 : x (idx0 hn) * (δ / 2) < 0 := mul_neg_of_neg_of_pos hxneg (half_pos hδ)
      linarith
    · simp only [t, hxpos, ↓reduceIte]
      exact mul_pos hxpos (half_pos hδ)
  let y' : Fin n → ℝ := Function.update y (idx0 hn) (y (idx0 hn) + t)
  have hsame_all : ∀ Φ ∈ allTests,
      (MvPolynomial.eval (Sum.elim x y') Φ < 0 ↔ MvPolynomial.eval (Sum.elim x y) Φ < 0) ∧
      (MvPolynomial.eval (Sum.elim x y') Φ = 0 ↔ MvPolynomial.eval (Sum.elim x y) Φ = 0) := by
    intro Φ hΦ
    by_cases h0 : Φ = 0
    · subst h0
      simp
    · have hΦnz : Φ ∈ nzTests := List.mem_filter.mpr ⟨hΦ, decide_eq_true h0⟩
      have hqmem : lineSlice hn x y Φ ∈ qs := List.mem_map.mpr ⟨Φ, hΦnz, rfl⟩
      have hs := hδ_same (lineSlice hn x y Φ) hqmem t ht_abs
      rw [eval_lineSlice, eval_lineSlice] at hs
      have hupd0 : Function.update y (idx0 hn) (y (idx0 hn) + 0) = y := by
        simp [Function.update_eq_self]
      rw [hupd0] at hs
      exact hs
  have hprob : acceptProbR dist x y' = acceptProbR dist x y := by
    unfold acceptProbR
    congr 2
    refine List.filter_congr fun p hp => ?_
    have hrun := runProtoR_eq_of_same_sign p.2 x y x y' Fin.elim0 fun Φ hΦ =>
      hsame_all Φ (List.mem_flatten.mpr ⟨collectTestsR p.2 Fin.elim0,
        List.mem_map.mpr ⟨p, hp, rfl⟩, hΦ⟩)
    have helim1 : (fun k : Fin 0 => MvPolynomial.eval (Sum.elim x y') (Fin.elim0 k)) = Fin.elim0 :=
      funext fun k => k.elim0
    have helim2 : (fun k : Fin 0 => MvPolynomial.eval (Sum.elim x y) (Fin.elim0 k)) = Fin.elim0 :=
      funext fun k => k.elim0
    rw [helim1, helim2] at hrun
    exact hrun
  have hS_yes : RealIPThreshold n x y := by
    unfold RealIPThreshold
    rw [← Fin.sum_univ_def, hip0]
  have hS_no : ¬ RealIPThreshold n x y' := by
    unfold RealIPThreshold
    rw [← Fin.sum_univ_def]
    have hip' : ∑ i : Fin n, x i * y' i = x (idx0 hn) * t := by
      have hdiff : (∑ i : Fin n, x i * y' i) - (∑ i : Fin n, x i * y i) = x (idx0 hn) * t := by
        rw [← Finset.sum_sub_distrib, Finset.sum_eq_single (idx0 hn)]
        · simp [y', Function.update_self]
          ring
        · intro i _ hi
          simp [y', Function.update_of_ne hi]
        · intro h
          exact absurd (Finset.mem_univ _) h
      linarith
    rw [hip']
    exact not_le.mpr hxt_pos
  have hge := (hvalid.2.2 x y).1 hS_yes
  have hle := (hvalid.2.2 x y').2 hS_no
  rw [hprob] at hle
  linarith

end RealCase

/-! #### Complex protocols (`V(IP_n)`) -/

section ComplexCase

def pairToComplex (p : ComplexPair) : ℂ := ⟨p.1, p.2⟩
def complexToPair (z : ℂ) : ComplexPair := (z.re, z.im)

lemma pairToComplex_complexToPair (z : ℂ) : pairToComplex (complexToPair z) = z := by
  cases z
  rfl

lemma complexToPair_pairToComplex (p : ComplexPair) : complexToPair (pairToComplex p) = p := by
  cases p
  rfl

lemma pairToComplex_cAdd (z w : ComplexPair) :
    pairToComplex (cAdd z w) = pairToComplex z + pairToComplex w := by
  apply Complex.ext <;> rfl

lemma pairToComplex_cMul (z w : ComplexPair) :
    pairToComplex (cMul z w) = pairToComplex z * pairToComplex w := by
  apply Complex.ext <;> rfl

lemma pairToComplex_cSum (l : List ComplexPair) :
    pairToComplex (cSum l) = (l.map pairToComplex).sum := by
  induction l with
  | nil =>
    apply Complex.ext <;> rfl
  | cons a tl ih =>
    simp [cSum, pairToComplex_cAdd, ih]

lemma pairToComplex_eq_zero_iff (p : ComplexPair) :
    pairToComplex p = 0 ↔ p = ((0 : ℝ), (0 : ℝ)) := by
  cases p with
  | mk a b =>
    constructor
    · intro h
      have h1 : a = 0 := congrArg Complex.re h
      have h2 : b = 0 := congrArg Complex.im h
      simp [h1, h2]
    · intro h
      rcases Prod.mk.inj h with ⟨rfl, rfl⟩
      apply Complex.ext <;> rfl

lemma eval_algPolyToMvC {k : ℕ} (p : AlgPoly ComplexPair k) (z : Fin k → ComplexPair) :
    MvPolynomial.eval (fun i => pairToComplex (z i)) (algPolyToMv pairToComplex p) =
      pairToComplex (evalPolyC p z) := by
  induction p with
  | const c => simp [algPolyToMv, evalPolyC]
  | var i => simp [algPolyToMv, evalPolyC]
  | add p q hp hq => simp [algPolyToMv, evalPolyC, map_add, hp, hq, pairToComplex_cAdd]
  | mul p q hp hq => simp [algPolyToMv, evalPolyC, map_mul, hp, hq, pairToComplex_cMul]

noncomputable def collectTestsC {n r : ℕ} :
    AlgProtoC n r → (Fin r → PolyXY ℂ n) → List (PolyXY ℂ n)
  | .leaf _, _ => []
  | .node fromAlice msg test eq neq, hist =>
    let mPoly : PolyXY ℂ n :=
      if fromAlice then embedX (algPolyToMv pairToComplex msg)
      else embedY (algPolyToMv pairToComplex msg)
    let hist' := snocVec hist mPoly
    let Φ := MvPolynomial.aeval hist' (algPolyToMv pairToComplex test)
    Φ :: (collectTestsC eq hist' ++ collectTestsC neq hist')

lemma collectTestsC_not_dvd {n r : ℕ} (hn : 2 ≤ n) (T : AlgProtoC n r)
    (hdepth : r + protoCostC T < 2 * n)
    (isAlice : Fin r → Bool) (hist : Fin r → PolyXY ℂ n)
    (hinv : ∀ k : Fin r,
      if isAlice k then ∃ p : PolyX ℂ n, hist k = embedX p
      else ∃ q : PolyX ℂ n, hist k = embedY q) :
    ∀ Φ ∈ collectTestsC T hist, Φ = 0 ∨ ¬ (ipPoly ℂ n ∣ Φ) := by
  induction T with
  | leaf acc =>
    intro Φ hΦ
    simp [collectTestsC] at hΦ
  | @node r fromAlice msg test eq neq ih_eq ih_neq =>
    intro Φ hΦ
    dsimp only [collectTestsC] at hΦ
    set mPoly : PolyXY ℂ n :=
      if fromAlice then embedX (algPolyToMv pairToComplex msg)
      else embedY (algPolyToMv pairToComplex msg)
    set hist' := snocVec hist mPoly
    set isAlice' := snocVec isAlice fromAlice
    have hinv' : ∀ k : Fin (r + 1),
        if isAlice' k then ∃ p : PolyX ℂ n, hist' k = embedX p
        else ∃ q : PolyX ℂ n, hist' k = embedY q := by
      intro k
      unfold isAlice' hist' snocVec
      by_cases hlt : k.val < r
      · simp only [hlt, ↓reduceDIte]
        exact hinv ⟨k.val, hlt⟩
      · simp only [hlt, ↓reduceDIte]
        cases fromAlice with
        | true => exact ⟨algPolyToMv pairToComplex msg, by simp [mPoly]⟩
        | false => exact ⟨algPolyToMv pairToComplex msg, by simp [mPoly]⟩
    have hcost : protoCostC (AlgProtoC.node fromAlice msg test eq neq) =
        1 + max (protoCostC eq) (protoCostC neq) := rfl
    have hlt_eq : r + 1 + protoCostC eq < 2 * n := by omega
    have hlt_neq : r + 1 + protoCostC neq < 2 * n := by omega
    rcases List.mem_cons.mp hΦ with rfl | htail
    · by_cases h0 : MvPolynomial.aeval hist' (algPolyToMv pairToComplex test) = 0
      · exact Or.inl h0
      · exact Or.inr (ipPoly_not_dvd_of_few_msgs hn (by omega) isAlice' hist' hinv' _ h0)
    · rw [List.mem_append] at htail
      rcases htail with h1 | h2
      · exact ih_eq hlt_eq isAlice' hist' hinv' Φ h1
      · exact ih_neq hlt_neq isAlice' hist' hinv' Φ h2

lemma runProtoC_eq_of_same_zero {n r : ℕ} (T : AlgProtoC n r)
    (x y x' y' : Fin n → ℂ) (hist : Fin r → PolyXY ℂ n)
    (hsame : ∀ Φ ∈ collectTestsC T hist,
      MvPolynomial.eval (Sum.elim x' y') Φ = 0 ↔ MvPolynomial.eval (Sum.elim x y) Φ = 0) :
    runProtoC T (fun i => complexToPair (x' i)) (fun i => complexToPair (y' i))
        (fun k => complexToPair (MvPolynomial.eval (Sum.elim x' y') (hist k))) =
      runProtoC T (fun i => complexToPair (x i)) (fun i => complexToPair (y i))
        (fun k => complexToPair (MvPolynomial.eval (Sum.elim x y) (hist k))) := by
  induction T with
  | leaf acc => rfl
  | @node r fromAlice msg test eq neq ih_eq ih_neq =>
    set mPoly : PolyXY ℂ n :=
      if fromAlice then embedX (algPolyToMv pairToComplex msg)
      else embedY (algPolyToMv pairToComplex msg)
    set hist' := snocVec hist mPoly
    set Φ := MvPolynomial.aeval hist' (algPolyToMv pairToComplex test)
    have hm1 : (if fromAlice then evalPolyC msg (fun i => complexToPair (x i))
          else evalPolyC msg (fun i => complexToPair (y i))) =
        complexToPair (MvPolynomial.eval (Sum.elim x y) mPoly) := by
      cases fromAlice with
      | true =>
        simp only [↓reduceIte, mPoly, eval_embedX]
        have h := eval_algPolyToMvC msg (fun i => complexToPair (x i))
        simp only [pairToComplex_complexToPair] at h
        rw [h, complexToPair_pairToComplex]
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, mPoly, eval_embedY]
        have h := eval_algPolyToMvC msg (fun i => complexToPair (y i))
        simp only [pairToComplex_complexToPair] at h
        rw [h, complexToPair_pairToComplex]
    have hm2 : (if fromAlice then evalPolyC msg (fun i => complexToPair (x' i))
          else evalPolyC msg (fun i => complexToPair (y' i))) =
        complexToPair (MvPolynomial.eval (Sum.elim x' y') mPoly) := by
      cases fromAlice with
      | true =>
        simp only [↓reduceIte, mPoly, eval_embedX]
        have h := eval_algPolyToMvC msg (fun i => complexToPair (x' i))
        simp only [pairToComplex_complexToPair] at h
        rw [h, complexToPair_pairToComplex]
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, mPoly, eval_embedY]
        have h := eval_algPolyToMvC msg (fun i => complexToPair (y' i))
        simp only [pairToComplex_complexToPair] at h
        rw [h, complexToPair_pairToComplex]
    have hh1 : snocVec (fun k => complexToPair (MvPolynomial.eval (Sum.elim x y) (hist k)))
        (if fromAlice then evalPolyC msg (fun i => complexToPair (x i))
          else evalPolyC msg (fun i => complexToPair (y i))) =
        (fun k => complexToPair (MvPolynomial.eval (Sum.elim x y) (hist' k))) := by
      rw [hm1]
      funext k
      unfold hist' snocVec
      split_ifs <;> rfl
    have hh2 : snocVec (fun k => complexToPair (MvPolynomial.eval (Sum.elim x' y') (hist k)))
        (if fromAlice then evalPolyC msg (fun i => complexToPair (x' i))
          else evalPolyC msg (fun i => complexToPair (y' i))) =
        (fun k => complexToPair (MvPolynomial.eval (Sum.elim x' y') (hist' k))) := by
      rw [hm2]
      funext k
      unfold hist' snocVec
      split_ifs <;> rfl
    have ht1 : (evalPolyC test (fun k => complexToPair (MvPolynomial.eval (Sum.elim x y) (hist' k))) = (0, 0)) ↔
        (MvPolynomial.eval (Sum.elim x y) Φ = 0) := by
      rw [← pairToComplex_eq_zero_iff, ← eval_algPolyToMvC]
      simp only [pairToComplex_complexToPair, Φ, eval_aeval_eq]
    have ht2 : (evalPolyC test (fun k => complexToPair (MvPolynomial.eval (Sum.elim x' y') (hist' k))) = (0, 0)) ↔
        (MvPolynomial.eval (Sum.elim x' y') Φ = 0) := by
      rw [← pairToComplex_eq_zero_iff, ← eval_algPolyToMvC]
      simp only [pairToComplex_complexToPair, Φ, eval_aeval_eq]
    have hΦsame := hsame Φ (by simp [collectTestsC, Φ, hist', mPoly])
    have heq_same : ∀ ψ ∈ collectTestsC eq hist',
        MvPolynomial.eval (Sum.elim x' y') ψ = 0 ↔ MvPolynomial.eval (Sum.elim x y) ψ = 0 :=
      fun ψ hψ => hsame ψ (by simp [collectTestsC, hist', mPoly, hψ])
    have hneq_same : ∀ ψ ∈ collectTestsC neq hist',
        MvPolynomial.eval (Sum.elim x' y') ψ = 0 ↔ MvPolynomial.eval (Sum.elim x y) ψ = 0 :=
      fun ψ hψ => hsame ψ (by simp [collectTestsC, hist', mPoly, hψ])
    simp only [runProtoC, hh1, hh2]
    by_cases h1 : MvPolynomial.eval (Sum.elim x y) Φ = 0
    · have h1a := ht1.mpr h1
      have h1b := ht2.mpr (hΦsame.mpr h1)
      simp only [h1a, h1b, ↓reduceIte]
      exact ih_eq hist' heq_same
    · have h1a : evalPolyC test (fun k => complexToPair (MvPolynomial.eval (Sum.elim x y) (hist' k))) ≠ (0, 0) :=
        fun h => h1 (ht1.mp h)
      have h1b : evalPolyC test (fun k => complexToPair (MvPolynomial.eval (Sum.elim x' y') (hist' k))) ≠ (0, 0) :=
        fun h => h1 (hΦsame.mp (ht2.mp h))
      simp only [h1a, h1b, ↓reduceIte]
      exact ih_neq hist' hneq_same

lemma zero_mem_rootsUnion (qs : List (Polynomial ℂ)) :
    (0 : ℂ) ∈ qs.foldr (fun q acc => q.roots.toFinset ∪ acc) ({0} : Finset ℂ) := by
  induction qs with
  | nil => simp
  | cons q tl ih =>
    simp only [List.foldr_cons, Finset.mem_union]
    exact Or.inr ih

lemma mem_rootsUnion {qs : List (Polynomial ℂ)} {q : Polynomial ℂ} (hq : q ∈ qs) {t : ℂ}
    (ht : t ∈ q.roots.toFinset) :
    t ∈ qs.foldr (fun r acc => r.roots.toFinset ∪ acc) ({0} : Finset ℂ) := by
  induction qs with
  | nil => simp at hq
  | cons a tl ih =>
    simp only [List.foldr_cons, Finset.mem_union]
    rcases List.mem_cons.mp hq with rfl | htl
    · exact Or.inl ht
    · exact Or.inr (ih htl)

lemma exists_avoid_roots (qs : List (Polynomial ℂ)) (h0 : ∀ q ∈ qs, q ≠ 0) :
    ∃ t : ℂ, t ≠ 0 ∧ ∀ q ∈ qs, q.eval t ≠ 0 := by
  classical
  let bad : Finset ℂ := qs.foldr (fun q acc => q.roots.toFinset ∪ acc) {0}
  rcases Infinite.exists_notMem_finset bad with ⟨t, ht⟩
  refine ⟨t, fun h => ht (h ▸ zero_mem_rootsUnion qs), fun q hq hev => ?_⟩
  have hroot : t ∈ q.roots.toFinset := by
    rw [Multiset.mem_toFinset, Polynomial.mem_roots (h0 q hq)]
    exact hev
  exact ht (mem_rootsUnion hq hroot)

theorem complex_lower_bound (n : ℕ) (hn : 2 ≤ n) (dist : List (ℝ × AlgProtoC n 0))
    (hvalid : IsValidProbProtoC n dist (ComplexIPVariety n)) :
    2 * n ≤ maxCostC dist := by
  classical
  by_contra hlt
  push Not at hlt
  let allTests : List (PolyXY ℂ n) :=
    (dist.map fun p => collectTestsC p.2 Fin.elim0).flatten
  have hall : ∀ Φ ∈ allTests, Φ = 0 ∨ ¬ (ipPoly ℂ n ∣ Φ) := by
    intro Φ hΦ
    rw [List.mem_flatten] at hΦ
    rcases hΦ with ⟨L, hL, hΦL⟩
    rw [List.mem_map] at hL
    rcases hL with ⟨p, hp, rfl⟩
    have hcost : 0 + protoCostC p.2 < 2 * n := by
      have := protoCostC_le_maxCostC dist p hp
      omega
    exact collectTestsC_not_dvd hn p.2 hcost Fin.elim0 Fin.elim0 (fun k => k.elim0) Φ hΦL
  let nzTests : List (PolyXY ℂ n) := allTests.filter fun Φ => decide (Φ ≠ 0)
  have hnz_ndvd : ∀ Φ ∈ nzTests, ¬ (ipPoly ℂ n ∣ Φ) := by
    intro Φ hΦ
    have hmem := List.mem_filter.mp hΦ
    have hne : Φ ≠ 0 := of_decide_eq_true hmem.2
    exact (hall Φ hmem.1).resolve_left hne
  rcases exists_witness_on_ip_zero (K := ℂ) hn nzTests hnz_ndvd with ⟨x, y, hip0, hx0, hnz_eval⟩
  let qs : List (Polynomial ℂ) := nzTests.map (lineSlice hn x y)
  have hqs_ne : ∀ q ∈ qs, q ≠ 0 := by
    intro q hq hq0
    rcases List.mem_map.mp hq with ⟨Φ, hΦ, rfl⟩
    have hev := congrArg (fun p => Polynomial.eval 0 p) hq0
    rw [eval_lineSlice, Polynomial.eval_zero] at hev
    have hupd : Function.update y (idx0 hn) (y (idx0 hn) + 0) = y := by
      simp [Function.update_eq_self]
    rw [hupd] at hev
    exact hnz_eval Φ hΦ hev
  rcases exists_avoid_roots qs hqs_ne with ⟨t, ht0, ht_avoid⟩
  let y' : Fin n → ℂ := Function.update y (idx0 hn) (y (idx0 hn) + t)
  have hsame_all : ∀ Φ ∈ allTests,
      MvPolynomial.eval (Sum.elim x y') Φ = 0 ↔ MvPolynomial.eval (Sum.elim x y) Φ = 0 := by
    intro Φ hΦ
    by_cases h0 : Φ = 0
    · subst h0
      simp
    · have hΦnz : Φ ∈ nzTests := List.mem_filter.mpr ⟨hΦ, decide_eq_true h0⟩
      have hqmem : lineSlice hn x y Φ ∈ qs := List.mem_map.mpr ⟨Φ, hΦnz, rfl⟩
      have hne1 : MvPolynomial.eval (Sum.elim x y') Φ ≠ 0 := by
        rw [← eval_lineSlice]
        exact ht_avoid _ hqmem
      have hne2 : MvPolynomial.eval (Sum.elim x y) Φ ≠ 0 := hnz_eval Φ hΦnz
      simp [hne1, hne2]
  let xp : Fin n → ComplexPair := fun i => complexToPair (x i)
  let yp : Fin n → ComplexPair := fun i => complexToPair (y i)
  let yp' : Fin n → ComplexPair := fun i => complexToPair (y' i)
  have hprob : acceptProbC dist xp yp' = acceptProbC dist xp yp := by
    unfold acceptProbC
    congr 2
    refine List.filter_congr fun p hp => ?_
    have hrun := runProtoC_eq_of_same_zero p.2 x y x y' Fin.elim0 fun Φ hΦ =>
      hsame_all Φ (List.mem_flatten.mpr ⟨collectTestsC p.2 Fin.elim0,
        List.mem_map.mpr ⟨p, hp, rfl⟩, hΦ⟩)
    have helim1 : (fun k : Fin 0 => complexToPair (MvPolynomial.eval (Sum.elim x y') (Fin.elim0 k))) =
        Fin.elim0 := funext fun k => k.elim0
    have helim2 : (fun k : Fin 0 => complexToPair (MvPolynomial.eval (Sum.elim x y) (Fin.elim0 k))) =
        Fin.elim0 := funext fun k => k.elim0
    rw [helim1, helim2] at hrun
    exact hrun
  have hV_iff : ∀ u v : Fin n → ℂ,
      ComplexIPVariety n (fun i => complexToPair (u i)) (fun i => complexToPair (v i)) ↔
        (∑ i : Fin n, u i * v i) = 0 := by
    intro u v
    unfold ComplexIPVariety
    rw [← pairToComplex_eq_zero_iff, pairToComplex_cSum, List.map_map]
    have hmap : (List.map (pairToComplex ∘ fun i => cMul (complexToPair (u i)) (complexToPair (v i)))
        (List.finRange n)) = List.map (fun i => u i * v i) (List.finRange n) := by
      refine List.map_congr_left fun i _ => ?_
      simp [pairToComplex_cMul, pairToComplex_complexToPair]
    rw [hmap, ← Fin.sum_univ_def]
  have hV_yes : ComplexIPVariety n xp yp := (hV_iff x y).mpr hip0
  have hV_no : ¬ ComplexIPVariety n xp yp' := by
    rw [hV_iff x y']
    have hip' : ∑ i : Fin n, x i * y' i = x (idx0 hn) * t := by
      have hdiff : (∑ i : Fin n, x i * y' i) - (∑ i : Fin n, x i * y i) = x (idx0 hn) * t := by
        rw [← Finset.sum_sub_distrib, Finset.sum_eq_single (idx0 hn)]
        · simp [y', Function.update_self]
          ring
        · intro i _ hi
          simp [y', Function.update_of_ne hi]
        · intro h
          exact absurd (Finset.mem_univ _) h
      have hsub := eq_add_of_sub_eq hdiff
      rw [hip0, add_zero] at hsub
      exact hsub
    rw [hip']
    exact mul_ne_zero hx0 ht0
  have hge := (hvalid.2.2 xp yp).1 hV_yes
  have hle := (hvalid.2.2 xp yp').2 hV_no
  rw [hprob] at hle
  linarith

end ComplexCase

end ProtocolLowerBounds

end BR.CPLX0362

theorem BR.solution : Boundless.Problems.Curated.AlgebraicCommunicationInnerProduct.Goal := by
  intro n hn
  have hn2 : 2 ≤ n := by omega
  exact ⟨BR.CPLX0362.real_lower_bound n hn2, BR.CPLX0362.complex_lower_bound n hn2⟩
