import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Data.Set.Card
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# FM584: Function-Field Cilleruelo Conjecture for the LCM of Polynomial Values

Primary source:
  Alexei Entin and Sean Landsberg,
  "The Least Common Multiple of Polynomial Values over Function Fields",
  Acta Arithmetica 217 (2025), arXiv:2310.04164v4 [math.NT] (04 Jan 2025),
  Abstract & Section 1.1 (Conjecture 1.1).
  URL: https://arxiv.org/abs/2310.04164

Verbatim open quote (arXiv:2310.04164v4, Abstract & Section 1.1):
  "We state an analog of Cilleruelo's conjecture in this setting: denoting by
  L_f(n) := lcm(f(Q) : Q in F_q[T] monic, deg Q = n) we conjecture that
  deg L_f(n) ~ c_f (d - 1) n q^n, n -> infinity"
  (Conjecture 1.1: "Let f in F_q[T][X] be a fixed irreducible polynomial with
  deg_X f = d >= 2. Then deg L_f(n) ~ c_f (d - 1) n q^n, n -> infinity.")

Formalization notes:
  - Re-formalized from scratch against arXiv:2310.04164v4 (replacing the free-field
    `FunctionFieldLCMData` stub in Batch 194 `Mod05_Foundational_Math.lean`).
  - Uses Mathlib's `Polynomial K` over a finite field `K` (`q = Fintype.card K`),
    explicit finite set `monicPolys K n` of monic polynomials of degree `n`, exact
    monic least common multiple `IsPolyLcm f n L` in `K[T]`, and the exact additive
    translation-invariance subspace `V_f = { g in K[T] | f(X + g) = f(X) }` with
    `c_f = 1 / |V_f|`.
  - Sanity theorems prove `mkMonic_natDegree`, `mkMonic_monic`, `monicPolys_card`,
    `isPolyLcm_unique`, and `zero_mem_invariantShifts`.
-/

namespace DriveCurated.Batch194.FM584

open Polynomial BigOperators Filter

/-- Construct the monic polynomial `T^n + ∑_{i < n} c_i T^i` in `K[T]` from its lower
    coefficients `c : Fin n → K`. -/
noncomputable def mkMonic {K : Type} [CommSemiring K] {n : ℕ} (c : Fin n → K) : Polynomial K :=
  X ^ n + ∑ i : Fin n, C (c i) * X ^ (i : ℕ)

/-- The finite set `M_n = { Q ∈ K[T] | Q monic, deg Q = n }` of monic polynomials of degree `n`. -/
noncomputable def monicPolys (K : Type) [CommSemiring K] [Fintype K] [DecidableEq K] (n : ℕ) :
    Finset (Polynomial K) :=
  Finset.univ.image (mkMonic (K := K) (n := n))

/-- `L ∈ K[T]` is the unique monic least common multiple `L_f(n) = lcm { f(Q) | Q ∈ M_n }`
    in the Euclidean domain `K[T]`. -/
def IsPolyLcm {K : Type} [Field K] [Fintype K] [DecidableEq K]
    (f : Polynomial (Polynomial K)) (n : ℕ) (L : Polynomial K) : Prop :=
  L.Monic ∧
  (∀ Q ∈ monicPolys K n, f.eval Q ∣ L) ∧
  (∀ M : Polynomial K, (∀ Q ∈ monicPolys K n, f.eval Q ∣ M) → L ∣ M)

/-- The additive translation-invariance space `V_f = { g ∈ K[T] | f(X + g) = f(X) }`
    (Entin & Landsberg, Section 1.1 & Lemma 2.1). -/
def invariantShifts {K : Type} [CommSemiring K] (f : Polynomial (Polynomial K)) :
    Set (Polynomial K) :=
  { g : Polynomial K | f.comp (X + C g) = f }

/-- **FM584 (Entin & Landsberg 2025, Conjecture 1.1)**:
    For every finite field `K` of order `q` and every irreducible polynomial `f ∈ K[T][X]`
    of `X`-degree `d ≥ 2`, letting `c_f = 1 / |V_f|`, the monic least common multiple
    `L_f(n) = lcm_{Q ∈ M_n} f(Q)` satisfies
    `deg L_f(n) / ((d - 1) * n * q^n) → c_f` as `n → ∞`. -/
def FunctionFieldCillerueloConjecture : Prop :=
  ∀ (K : Type) [Field K] [Fintype K] [DecidableEq K]
    (f : Polynomial (Polynomial K)),
    Irreducible f → 2 ≤ f.natDegree →
    ∀ (L : ℕ → Polynomial K), (∀ n : ℕ, IsPolyLcm f n (L n)) →
      let q : ℝ := (Fintype.card K : ℝ)
      let d : ℝ := (f.natDegree : ℝ)
      let cf : ℝ := (1 : ℝ) / ((invariantShifts f).ncard : ℝ)
      Tendsto
        (fun n : ℕ => ((L n).natDegree : ℝ) / ((d - 1) * (n : ℝ) * q ^ n))
        atTop
        (nhds cf)

/-! ### Sanity Theorems -/

private lemma lowerSum_coeff {K : Type} [CommSemiring K] {n : ℕ} (c : Fin n → K) (k : ℕ) :
    (∑ i : Fin n, C (c i) * X ^ (i : ℕ)).coeff k =
      if hk : k < n then c ⟨k, hk⟩ else 0 := by
  change (lcoeff K k) (∑ i : Fin n, C (c i) * X ^ (i : ℕ)) = _
  rw [map_sum]
  simp only [lcoeff_apply, coeff_C_mul, coeff_X_pow]
  split_ifs with hk
  · rw [Finset.sum_eq_single ⟨k, hk⟩]
    · simp
    · intro b _ hb
      have hne : k ≠ (b : ℕ) := by
        intro h
        exact hb (Fin.ext h.symm)
      simp [hne]
    · intro hmem
      exact (hmem (Finset.mem_univ _)).elim
  · apply Finset.sum_eq_zero
    intro b _
    have hne : k ≠ (b : ℕ) := by omega
    simp [hne]

/-- Sanity theorem 1: `mkMonic c` has exact `natDegree = n` (for nontrivial `K`). -/
theorem mkMonic_natDegree {K : Type} [CommSemiring K] [Nontrivial K] {n : ℕ} (c : Fin n → K) :
    (mkMonic c).natDegree = n := by
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · refine natDegree_add_le_of_degree_le (natDegree_X_pow_le n) ?_
    refine natDegree_sum_le_of_forall_le _ _ ?_
    intro i _
    calc (C (c i) * X ^ (i : ℕ)).natDegree
        ≤ (C (c i)).natDegree + (X ^ (i : ℕ)).natDegree := natDegree_mul_le
      _ ≤ 0 + (i : ℕ) := Nat.add_le_add (natDegree_C (c i)).le (natDegree_X_pow_le _)
      _ ≤ n := by omega
  · rw [mkMonic, coeff_add, coeff_X_pow_self, lowerSum_coeff]
    simp

/-- Sanity theorem 2: `mkMonic c` is monic. -/
theorem mkMonic_monic {K : Type} [CommSemiring K] [Nontrivial K] {n : ℕ} (c : Fin n → K) :
    (mkMonic c).Monic := by
  rw [Monic, leadingCoeff, mkMonic_natDegree, mkMonic, coeff_add, coeff_X_pow_self, lowerSum_coeff]
  simp

/-- Sanity theorem 3: `monicPolys K n` has exact cardinality `(Fintype.card K) ^ n`. -/
theorem monicPolys_card (K : Type) [Field K] [Fintype K] [DecidableEq K] (n : ℕ) :
    (monicPolys K n).card = (Fintype.card K) ^ n := by
  rw [monicPolys, Finset.card_image_of_injective]
  · simp [Fintype.card_fin]
  · intro c₁ c₂ h
    funext i
    have hc := congrArg (fun p : Polynomial K => p.coeff (i : ℕ)) h
    simp only [mkMonic, coeff_add, coeff_X_pow, lowerSum_coeff, i.isLt, dite_true] at hc
    have hne : (i : ℕ) ≠ n := Nat.ne_of_lt i.isLt
    simpa [hne] using hc

/-- Sanity theorem 4: `IsPolyLcm` uniquely determines the monic LCM polynomial `L_f(n)`. -/
theorem isPolyLcm_unique {K : Type} [Field K] [Fintype K] [DecidableEq K]
    {f : Polynomial (Polynomial K)} {n : ℕ} {L₁ L₂ : Polynomial K}
    (h₁ : IsPolyLcm f n L₁) (h₂ : IsPolyLcm f n L₂) : L₁ = L₂ :=
  eq_of_monic_of_associated h₁.1 h₂.1 (associated_of_dvd_dvd (h₁.2.2 L₂ h₂.2.1) (h₂.2.2 L₁ h₁.2.1))

/-- Sanity theorem 5: `0 ∈ V_f` for every polynomial `f`, so `V_f` is nonempty. -/
theorem zero_mem_invariantShifts {K : Type} [CommSemiring K] (f : Polynomial (Polynomial K)) :
    (0 : Polynomial K) ∈ invariantShifts f := by
  simp [invariantShifts]

end DriveCurated.Batch194.FM584
