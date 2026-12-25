import Boundless.Problems.Curated.TheCampbellShankWehlauConjectureIsTheRi
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.CharP.Frobenius
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.MvPolynomial.Basic

noncomputable section

namespace CampbellShankWehlauProof

open MvPolynomial Matrix
open Boundless.Problems.Curated.ElementaryAbelianThreeDimInvariantsCI

/- Section 1: Linear Algebra, Conjugation Invariance, and Upper-Unitriangularization -/

section LinearAlgebra

variable {F : Type} [Field F]

lemma linSubst_X (A : Matrix (Fin 3) (Fin 3) F) (i : Fin 3) :
    linSubst A (MvPolynomial.X i) = ∑ j : Fin 3, MvPolynomial.C (A i j) * MvPolynomial.X j := by
  simp [linSubst]

lemma linSubst_one :
    linSubst (1 : Matrix (Fin 3) (Fin 3) F) = AlgHom.id F (MvPolynomial (Fin 3) F) := by
  apply MvPolynomial.algHom_ext
  intro i
  simp [linSubst, Matrix.one_apply]

lemma linSubst_mul (A B : Matrix (Fin 3) (Fin 3) F) :
    linSubst (B * A) = (linSubst A).comp (linSubst B) := by
  apply MvPolynomial.algHom_ext
  intro i
  simp only [AlgHom.comp_apply, linSubst, MvPolynomial.aeval_X, map_sum, map_mul,
    MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq, Matrix.mul_apply]
  trans ∑ j : Fin 3, ∑ k : Fin 3,
      MvPolynomial.C (B i j) * (MvPolynomial.C (A j k) * MvPolynomial.X k)
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_assoc]
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]

def linSubstEquiv (P : GL (Fin 3) F) :
    MvPolynomial (Fin 3) F ≃ₐ[F] MvPolynomial (Fin 3) F :=
  AlgEquiv.ofAlgHom
    (linSubst (P : Matrix (Fin 3) (Fin 3) F))
    (linSubst ((P⁻¹ : GL (Fin 3) F) : Matrix (Fin 3) (Fin 3) F))
    (by
      rw [← linSubst_mul]
      have h : ((P⁻¹ : GL (Fin 3) F) : Matrix (Fin 3) (Fin 3) F) *
          (P : Matrix (Fin 3) (Fin 3) F) = 1 := P.inv_mul
      rw [h, linSubst_one])
    (by
      rw [← linSubst_mul]
      have h : (P : Matrix (Fin 3) (Fin 3) F) *
          ((P⁻¹ : GL (Fin 3) F) : Matrix (Fin 3) (Fin 3) F) = 1 := P.mul_inv
      rw [h, linSubst_one])

lemma mem_invariants_iff (G : Subgroup (GL (Fin 3) F)) (f : MvPolynomial (Fin 3) F) :
    f ∈ invariants G ↔
      ∀ g ∈ G, linSubst ((g : GL (Fin 3) F) : Matrix (Fin 3) (Fin 3) F) f = f := by
  let S : G → Subalgebra F (MvPolynomial (Fin 3) F) := fun g =>
    AlgHom.equalizer (linSubst ((g : GL (Fin 3) F) : Matrix (Fin 3) (Fin 3) F))
      (AlgHom.id F (MvPolynomial (Fin 3) F))
  change f ∈ (⨅ g : G, S g) ↔ ∀ g ∈ G, linSubst ((g : GL (Fin 3) F) : Matrix (Fin 3) (Fin 3) F) f = f
  constructor
  · intro hf g hg
    have hle : (⨅ g : G, S g) ≤ S ⟨g, hg⟩ := iInf_le S ⟨g, hg⟩
    exact hle hf
  · intro h
    have hle : Algebra.adjoin F ({f} : Set (MvPolynomial (Fin 3) F)) ≤ ⨅ g : G, S g := by
      refine le_iInf fun g => ?_
      rw [Algebra.adjoin_le_iff]
      rintro _ rfl
      exact h g.1 g.2
    exact hle (Algebra.subset_adjoin rfl)

lemma isCompleteIntersection3_of_algEquiv {R S : Subalgebra F (MvPolynomial (Fin 3) F)}
    (e : R ≃ₐ[F] S) (hR : IsCompleteIntersection3 R) : IsCompleteIntersection3 S := by
  rcases hR with ⟨m, φ, s, hsurj, hker, hcard⟩
  refine ⟨m, e.toAlgHom.comp φ, s, e.surjective.comp hsurj, ?_, hcard⟩
  have hker' : RingHom.ker (e.toAlgHom.comp φ) = RingHom.ker φ := by
    ext x
    simp only [RingHom.mem_ker, AlgHom.coe_comp, Function.comp_apply, AlgEquiv.coe_toAlgHom]
    exact map_eq_zero_iff e e.injective
  exact hker'.trans hker

def conjSubgroup (P : GL (Fin 3) F) (G : Subgroup (GL (Fin 3) F)) : Subgroup (GL (Fin 3) F) :=
  G.comap (MulAut.conj P).toMonoidHom

lemma isFiniteElemAbelian_conj (p : ℕ) (P : GL (Fin 3) F) (G : Subgroup (GL (Fin 3) F))
    (hG : IsFiniteElemAbelian p G) : IsFiniteElemAbelian p (conjSubgroup P G) := by
  rcases hG with ⟨hfin, hcomm, hexp⟩
  have heq : conjSubgroup P G ≃ G :=
    { toFun := fun x => ⟨P * x.1 * P⁻¹, x.2⟩
      invFun := fun y => ⟨P⁻¹ * y.1 * P, by
        change P * (P⁻¹ * y.1 * P) * P⁻¹ ∈ G
        have : P * (P⁻¹ * y.1 * P) * P⁻¹ = y.1 := by simp [mul_assoc]
        rw [this]; exact y.2⟩
      left_inv := fun x => by ext; simp [mul_assoc]
      right_inv := fun y => by ext; simp [mul_assoc] }
  refine ⟨Finite.of_equiv G heq.symm, ?_, ?_⟩
  · intro g hg h hh
    have hc := hcomm (P * g * P⁻¹) hg (P * h * P⁻¹) hh
    have h1 : P * (g * h) * P⁻¹ = P * (h * g) * P⁻¹ := by
      calc P * (g * h) * P⁻¹ = (P * g * P⁻¹) * (P * h * P⁻¹) := by simp [mul_assoc]
        _ = (P * h * P⁻¹) * (P * g * P⁻¹) := hc
        _ = P * (h * g) * P⁻¹ := by simp [mul_assoc]
    exact mul_left_cancel (mul_right_cancel h1)
  · intro g hg
    have he := hexp (P * g * P⁻¹) hg
    have h1 : P * g ^ p * P⁻¹ = 1 := by
      rw [← conj_pow, he]
    calc g ^ p = P⁻¹ * (P * g ^ p * P⁻¹) * P := by simp [mul_assoc]
      _ = P⁻¹ * 1 * P := by rw [h1]
      _ = 1 := by simp

lemma invariants_conj_equiv (P : GL (Fin 3) F) (G : Subgroup (GL (Fin 3) F)) :
    Nonempty (invariants (conjSubgroup P G) ≃ₐ[F] invariants G) := by
  let Pmat : Matrix (Fin 3) (Fin 3) F := (P : Matrix (Fin 3) (Fin 3) F)
  let Pimat : Matrix (Fin 3) (Fin 3) F := ((P⁻¹ : GL (Fin 3) F) : Matrix (Fin 3) (Fin 3) F)
  have hPinv : Pimat * Pmat = 1 := P.inv_mul
  have hPmul : Pmat * Pimat = 1 := P.mul_inv
  let fwd : invariants (conjSubgroup P G) →ₐ[F] invariants G :=
    ((linSubst Pimat).comp (invariants (conjSubgroup P G)).val).codRestrict (invariants G) fun x => by
      rw [mem_invariants_iff]
      intro g hg
      have hconj_mem : P⁻¹ * g * P ∈ conjSubgroup P G := by
        change P * (P⁻¹ * g * P) * P⁻¹ ∈ G
        have : P * (P⁻¹ * g * P) * P⁻¹ = g := by simp [mul_assoc]
        rw [this]; exact hg
      have hx := (mem_invariants_iff (conjSubgroup P G) x.1).mp x.2 (P⁻¹ * g * P) hconj_mem
      have hmat : Pimat * (g : Matrix (Fin 3) (Fin 3) F) =
          ((P⁻¹ * g * P : GL (Fin 3) F) : Matrix (Fin 3) (Fin 3) F) * Pimat := by
        simp [Pimat, Units.val_mul, mul_assoc]
      simp only [AlgHom.comp_apply, Subalgebra.coe_val]
      calc linSubst (g : Matrix (Fin 3) (Fin 3) F) (linSubst Pimat x.1)
          = linSubst (Pimat * (g : Matrix (Fin 3) (Fin 3) F)) x.1 := by
              rw [linSubst_mul]; rfl
        _ = linSubst (((P⁻¹ * g * P : GL (Fin 3) F) : Matrix (Fin 3) (Fin 3) F) * Pimat) x.1 := by
              rw [hmat]
        _ = linSubst Pimat (linSubst ((P⁻¹ * g * P : GL (Fin 3) F) : Matrix (Fin 3) (Fin 3) F) x.1) := by
              rw [linSubst_mul]; rfl
        _ = linSubst Pimat x.1 := by rw [hx]
  let bwd : invariants G →ₐ[F] invariants (conjSubgroup P G) :=
    ((linSubst Pmat).comp (invariants G).val).codRestrict (invariants (conjSubgroup P G)) fun x => by
      rw [mem_invariants_iff]
      intro g hg
      have hx := (mem_invariants_iff G x.1).mp x.2 (P * g * P⁻¹) hg
      have hmat : Pmat * (g : Matrix (Fin 3) (Fin 3) F) =
          ((P * g * P⁻¹ : GL (Fin 3) F) : Matrix (Fin 3) (Fin 3) F) * Pmat := by
        simp [Pmat, Units.val_mul, mul_assoc]
      simp only [AlgHom.comp_apply, Subalgebra.coe_val]
      calc linSubst (g : Matrix (Fin 3) (Fin 3) F) (linSubst Pmat x.1)
          = linSubst (Pmat * (g : Matrix (Fin 3) (Fin 3) F)) x.1 := by
              rw [linSubst_mul]; rfl
        _ = linSubst (((P * g * P⁻¹ : GL (Fin 3) F) : Matrix (Fin 3) (Fin 3) F) * Pmat) x.1 := by
              rw [hmat]
        _ = linSubst Pmat (linSubst ((P * g * P⁻¹ : GL (Fin 3) F) : Matrix (Fin 3) (Fin 3) F) x.1) := by
              rw [linSubst_mul]; rfl
        _ = linSubst Pmat x.1 := by rw [hx]
  refine ⟨AlgEquiv.ofAlgHom fwd bwd ?_ ?_⟩
  · apply AlgHom.ext; intro x
    apply Subtype.ext
    change linSubst Pimat (linSubst Pmat x.1) = x.1
    rw [← AlgHom.comp_apply, ← linSubst_mul, hPmul, linSubst_one, AlgHom.id_apply]
  · apply AlgHom.ext; intro x
    apply Subtype.ext
    change linSubst Pmat (linSubst Pimat x.1) = x.1
    rw [← AlgHom.comp_apply, ← linSubst_mul, hPinv, linSubst_one, AlgHom.id_apply]

/-- Any commuting family of unipotent linear maps on a nontrivial finite-dimensional
    vector space has a nonzero common fixed vector. -/
lemma exists_common_fixed_vec_aux :
    ∀ (n : ℕ) {W : Type} [AddCommGroup W] [Module F W] [FiniteDimensional F W],
      Module.finrank F W = n → 0 < n →
      ∀ (p : ℕ) (S : Set (Module.End F W)),
        (∀ T₁ ∈ S, ∀ T₂ ∈ S, T₁ * T₂ = T₂ * T₁) →
        (∀ T ∈ S, (T - 1) ^ p = 0) →
        ∃ v : W, v ≠ 0 ∧ ∀ T ∈ S, T v = v := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro W _ _ _ hdim hpos p S hcomm hunip
    by_cases hall : ∀ T ∈ S, T = 1
    · have hne : Nontrivial W := by
        rw [← Module.finrank_pos_iff (R := F)]
        omega
      obtain ⟨v, hv⟩ := exists_ne (0 : W)
      exact ⟨v, hv, fun T hT => by rw [hall T hT]; rfl⟩
    · push Not at hall
      rcases hall with ⟨T₀, hT₀S, hT₀ne⟩
      let K : Submodule F W := LinearMap.ker (T₀ - 1)
      have hK_ne_bot : K ≠ ⊥ := by
        have hpow : (T₀ - 1) ^ p = 0 := hunip T₀ hT₀S
        have hex : ∃ k : ℕ, (T₀ - 1) ^ k = 0 := ⟨p, hpow⟩
        classical
        let k := Nat.find hex
        have hk0 : (T₀ - 1) ^ k = 0 := Nat.find_spec hex
        have hk_pos : 0 < k := by
          by_contra hk
          have hk' : k = 0 := by omega
          rw [hk', pow_zero] at hk0
          have h10 : (1 : Module.End F W) = 0 := hk0
          have hne : Nontrivial W := by
            rw [← Module.finrank_pos_iff (R := F)]; omega
          obtain ⟨v, hv⟩ := exists_ne (0 : W)
          have := congrArg (fun f : Module.End F W => f v) h10
          simp at this
          exact hv this
        have hprev : (T₀ - 1) ^ (k - 1) ≠ 0 :=
          Nat.find_min hex (by omega)
        have hexv : ∃ w : W, ((T₀ - 1) ^ (k - 1)) w ≠ 0 := by
          by_contra h
          push Not at h
          apply hprev
          apply LinearMap.ext
          intro w
          exact h w
        rcases hexv with ⟨w, hw⟩
        intro hbot
        have hmem : ((T₀ - 1) ^ (k - 1)) w ∈ K := by
          rw [LinearMap.mem_ker]
          change ((T₀ - 1) * (T₀ - 1) ^ (k - 1)) w = 0
          rw [← pow_succ', Nat.sub_add_cancel hk_pos, hk0]
          rfl
        rw [hbot, Submodule.mem_bot] at hmem
        exact hw hmem
      have hK_lt_top : K < ⊤ := by
        rw [lt_top_iff_ne_top]
        intro htop
        apply hT₀ne
        apply LinearMap.ext
        intro w
        have hw : w ∈ K := by rw [htop]; trivial
        rw [LinearMap.mem_ker] at hw
        change T₀ w - w = 0 at hw
        exact sub_eq_zero.mp hw
      have hK_lt : Module.finrank F K < n := by
        have hq := Submodule.finrank_quotient_add_finrank K
        have hqpos : 0 < Module.finrank F (W ⧸ K) := by
          rw [Module.finrank_pos_iff]
          have hex : ∃ w : W, w ∉ K := by
            by_contra h
            push Not at h
            apply hK_lt_top.ne
            rw [eq_top_iff]
            intro w _; exact h w
          rcases hex with ⟨w, hw⟩
          exact ⟨⟨Submodule.Quotient.mk w, 0,
            fun heq => hw ((Submodule.Quotient.mk_eq_zero K).mp heq)⟩⟩
        omega
      have hK_pos : 0 < Module.finrank F K := by
        rw [Module.finrank_pos_iff]
        have : ∃ v : W, v ∈ K ∧ v ≠ 0 := by
          by_contra h
          push Not at h
          apply hK_ne_bot
          rw [Submodule.eq_bot_iff]
          intro v hv
          by_contra hv0
          exact hv0 (h v hv)
        rcases this with ⟨v, hvK, hv0⟩
        exact ⟨⟨⟨v, hvK⟩, 0, fun heq => hv0 (congrArg Subtype.val heq)⟩⟩
      have hK_inv : ∀ T ∈ S, ∀ v ∈ K, T v ∈ K := by
        intro T hT v hv
        rw [LinearMap.mem_ker] at hv ⊢
        have hc : (T₀ - 1) * T = T * (T₀ - 1) := by
          rw [sub_mul, mul_sub, one_mul, mul_one, hcomm T₀ hT₀S T hT]
        change ((T₀ - 1) * T) v = 0
        rw [hc]
        change T ((T₀ - 1) v) = 0
        rw [hv, map_zero]
      let restrict : ∀ T : Module.End F W, (∀ v ∈ K, T v ∈ K) → Module.End F K :=
        fun T hT => LinearMap.restrict T hT
      let S' : Set (Module.End F K) :=
        { f | ∃ T, ∃ hT : T ∈ S, f = restrict T (hK_inv T hT) }
      have hS'_comm : ∀ f₁ ∈ S', ∀ f₂ ∈ S', f₁ * f₂ = f₂ * f₁ := by
        rintro _ ⟨T₁, hT₁, rfl⟩ _ ⟨T₂, hT₂, rfl⟩
        apply LinearMap.ext
        rintro ⟨v, hv⟩
        apply Subtype.ext
        change (T₁ * T₂) v = (T₂ * T₁) v
        rw [hcomm T₁ hT₁ T₂ hT₂]
      have hS'_unip : ∀ f ∈ S', (f - 1) ^ p = 0 := by
        rintro _ ⟨T, hT, rfl⟩
        have hpow_apply : ∀ m (x : K),
            ((((restrict T (hK_inv T hT) - 1 : Module.End F K) ^ m) x) : W) =
              (((T - 1 : Module.End F W) ^ m) (x : W)) := by
          intro m
          induction m with
          | zero => intro x; rfl
          | succ m ihm =>
            intro x
            rw [pow_succ', pow_succ']
            change ((restrict T (hK_inv T hT) - 1)
              (((restrict T (hK_inv T hT) - 1 : Module.End F K) ^ m) x) : W) = _
            change (T - 1) ((((restrict T (hK_inv T hT) - 1 : Module.End F K) ^ m) x) : W) = _
            rw [ihm x]
            rfl
        apply LinearMap.ext
        intro x
        apply Subtype.ext
        change ((((restrict T (hK_inv T hT) - 1 : Module.End F K) ^ p) x) : W) = 0
        rw [hpow_apply p x, hunip T hT]
        rfl
      obtain ⟨⟨v, hvK⟩, hvne, hvfix⟩ :=
        ih (Module.finrank F K) hK_lt rfl hK_pos p S' hS'_comm hS'_unip
      refine ⟨v, fun h0 => hvne (Subtype.ext h0), fun T hT => ?_⟩
      have hfx := hvfix (restrict T (hK_inv T hT)) ⟨T, hT, rfl⟩
      exact congrArg Subtype.val hfx

/-- A matrix is upper-unitriangular: diagonal entries `1` and strictly lower entries `0`. -/
def IsUpperUnitriangular (A : Matrix (Fin 3) (Fin 3) F) : Prop :=
  A 0 0 = 1 ∧ A 1 1 = 1 ∧ A 2 2 = 1 ∧ A 1 0 = 0 ∧ A 2 0 = 0 ∧ A 2 1 = 0

lemma sub_one_pow_char_algebra (F : Type) [Field F] {A : Type*} [Ring A] [Algebra F A]
    (p : ℕ) (hp : p.Prime) [CharP F p] (a : A) : (a - 1) ^ p = a ^ p - 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have hpoly : (Polynomial.X - 1 : Polynomial F) ^ p = Polynomial.X ^ p - 1 := by
    rw [sub_eq_add_neg, add_pow_char]
    by_cases hp2 : p = 2
    · subst hp2
      have hneg1 : (-1 : Polynomial F) = 1 := CharTwo.neg_eq 1
      rw [hneg1, one_pow, sub_eq_add_neg, hneg1]
    · rw [(hp.odd_of_ne_two hp2).neg_pow, one_pow, ← sub_eq_add_neg]
  have h := congrArg (Polynomial.aeval a) hpoly
  simpa using h

lemma exists_upperUnitriangular_conj (p : ℕ) (hp : p.Prime) [CharP F p]
    (G : Subgroup (GL (Fin 3) F)) (hG : IsFiniteElemAbelian p G) :
    ∃ P : GL (Fin 3) F, ∀ g ∈ conjSubgroup P G,
      IsUpperUnitriangular ((g : GL (Fin 3) F) : Matrix (Fin 3) (Fin 3) F) := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  rcases hG with ⟨hfinG, hcomm, hexp⟩
  let toEnd : GL (Fin 3) F → Module.End F (Fin 3 → F) :=
    fun g => Matrix.toLin' (((g : GL (Fin 3) F) : Matrix (Fin 3) (Fin 3) F)ᵀ)
  let S : Set (Module.End F (Fin 3 → F)) := toEnd '' (G : Set (GL (Fin 3) F))
  have hS_comm : ∀ T₁ ∈ S, ∀ T₂ ∈ S, T₁ * T₂ = T₂ * T₁ := by
    rintro _ ⟨g₁, hg₁, rfl⟩ _ ⟨g₂, hg₂, rfl⟩
    show Matrix.toLin' ((g₁ : Matrix (Fin 3) (Fin 3) F)ᵀ) ∘ₗ
        Matrix.toLin' ((g₂ : Matrix (Fin 3) (Fin 3) F)ᵀ) =
      Matrix.toLin' ((g₂ : Matrix (Fin 3) (Fin 3) F)ᵀ) ∘ₗ
        Matrix.toLin' ((g₁ : Matrix (Fin 3) (Fin 3) F)ᵀ)
    rw [← Matrix.toLin'_mul, ← Matrix.toLin'_mul, ← Matrix.transpose_mul, ← Matrix.transpose_mul]
    congr 2
    have h := congrArg Units.val (hcomm g₂ hg₂ g₁ hg₁)
    simpa [Units.val_mul] using h
  have hS_unip : ∀ T ∈ S, (T - 1) ^ p = 0 := by
    rintro _ ⟨g, hg, rfl⟩
    have hpow : (toEnd g) ^ p = 1 := by
      have hgen : ∀ k, (toEnd g) ^ k =
          Matrix.toLin' (((g ^ k : GL (Fin 3) F) : Matrix (Fin 3) (Fin 3) F)ᵀ) := by
        intro k
        induction k with
        | zero =>
          simp only [pow_zero, Units.val_one, Matrix.transpose_one, Matrix.toLin'_one]
          rfl
        | succ k ihk =>
          rw [pow_succ, ihk]
          show Matrix.toLin' (((g ^ k : GL (Fin 3) F) : Matrix (Fin 3) (Fin 3) F)ᵀ) ∘ₗ
              Matrix.toLin' ((g : Matrix (Fin 3) (Fin 3) F)ᵀ) = _
          rw [← Matrix.toLin'_mul, ← Matrix.transpose_mul]
          congr 2
          have : g * g ^ k = g ^ (k + 1) := by rw [pow_succ']
          simpa [Units.val_mul] using congrArg Units.val this
      rw [hgen p, hexp g hg]
      simp only [Units.val_one, Matrix.transpose_one, Matrix.toLin'_one]
      rfl
    rw [sub_one_pow_char_algebra F p hp (toEnd g), hpow, sub_self]
  -- Step 1: common fixed vector v₂ ≠ 0
  have hdim3 : Module.finrank F (Fin 3 → F) = 3 := Module.finrank_fin_fun F
  obtain ⟨v₂, hv₂ne, hv₂fix⟩ :=
    exists_common_fixed_vec_aux 3 hdim3 (by omega) p S hS_comm hS_unip
  let L₂ : Submodule F (Fin 3 → F) := F ∙ v₂
  have hL₂_inv : ∀ T ∈ S, ∀ v ∈ L₂, T v ∈ L₂ := by
    intro T hT v hv
    rcases Submodule.mem_span_singleton.mp hv with ⟨c, rfl⟩
    rw [map_smul, hv₂fix T hT]
    exact Submodule.smul_mem _ c (Submodule.subset_span rfl)
  -- Step 2: common fixed vector in quotient (Fin 3 → F) ⧸ L₂
  let Q := (Fin 3 → F) ⧸ L₂
  have hdimL₂ : Module.finrank F L₂ = 1 := finrank_span_singleton hv₂ne
  have hdimQ : Module.finrank F Q = 2 := by
    have h := Submodule.finrank_quotient_add_finrank L₂
    change Module.finrank F Q + Module.finrank F L₂ = Module.finrank F (Fin 3 → F) at h
    rw [hdimL₂, hdim3] at h
    omega
  let toQ : ∀ T : Module.End F (Fin 3 → F), (∀ v ∈ L₂, T v ∈ L₂) → Module.End F Q :=
    fun T hT => Submodule.mapQ L₂ L₂ T (fun v hv => hT v hv)
  let SQ : Set (Module.End F Q) := { f | ∃ T, ∃ hT : T ∈ S, f = toQ T (hL₂_inv T hT) }
  have hSQ_comm : ∀ f₁ ∈ SQ, ∀ f₂ ∈ SQ, f₁ * f₂ = f₂ * f₁ := by
    rintro _ ⟨T₁, hT₁, rfl⟩ _ ⟨T₂, hT₂, rfl⟩
    apply Submodule.linearMap_qext L₂
    apply LinearMap.ext
    intro v
    change Submodule.Quotient.mk ((T₁ * T₂) v) = Submodule.Quotient.mk ((T₂ * T₁) v)
    rw [hS_comm T₁ hT₁ T₂ hT₂]
  have hSQ_unip : ∀ f ∈ SQ, (f - 1) ^ p = 0 := by
    rintro _ ⟨T, hT, rfl⟩
    have hpow_q : ∀ m (v : Fin 3 → F),
        (((toQ T (hL₂_inv T hT) - 1 : Module.End F Q) ^ m) (Submodule.Quotient.mk v)) =
          Submodule.Quotient.mk (((T - 1 : Module.End F (Fin 3 → F)) ^ m) v) := by
      intro m
      induction m with
      | zero => intro v; rfl
      | succ m ihm =>
        intro v
        rw [pow_succ', pow_succ']
        change (toQ T (hL₂_inv T hT) - 1)
          (((toQ T (hL₂_inv T hT) - 1 : Module.End F Q) ^ m) (Submodule.Quotient.mk v)) = _
        rw [ihm v]
        rfl
    apply Submodule.linearMap_qext L₂
    apply LinearMap.ext
    intro v
    change (((toQ T (hL₂_inv T hT) - 1 : Module.End F Q) ^ p) (Submodule.Quotient.mk v)) = 0
    rw [hpow_q p v, hS_unip T hT]
    rfl
  obtain ⟨q₁, hq₁ne, hq₁fix⟩ :=
    exists_common_fixed_vec_aux 2 hdimQ (by omega) p SQ hSQ_comm hSQ_unip
  obtain ⟨v₁, rfl⟩ := Submodule.Quotient.mk_surjective L₂ q₁
  have hv₁_not_mem : v₁ ∉ L₂ := by
    intro hmem
    apply hq₁ne
    exact (Submodule.Quotient.mk_eq_zero L₂).mpr hmem
  have hv₁_fix : ∀ T ∈ S, T v₁ - v₁ ∈ L₂ := by
    intro T hT
    have h := hq₁fix (toQ T (hL₂_inv T hT)) ⟨T, hT, rfl⟩
    change Submodule.Quotient.mk (T v₁) = Submodule.Quotient.mk v₁ at h
    rw [← sub_eq_zero, ← Submodule.Quotient.mk_sub, Submodule.Quotient.mk_eq_zero] at h
    exact h
  -- Step 3: pick v₀ not in span {v₁, v₂}
  let L₁₂ : Submodule F (Fin 3 → F) := Submodule.span F ({v₁, v₂} : Set (Fin 3 → F))
  have hL₁₂_lt : L₁₂ < ⊤ := by
    have hle : Module.finrank F L₁₂ ≤ 2 := by
      have hcard : ({v₁, v₂} : Finset (Fin 3 → F)).card ≤ 2 := Finset.card_le_two
      have hsp : L₁₂ = Submodule.span F (({v₁, v₂} : Finset (Fin 3 → F)) : Set (Fin 3 → F)) := by
        simp [L₁₂]
      rw [hsp]
      have h := finrank_span_le_card (R := F) (({v₁, v₂} : Finset (Fin 3 → F)) : Set (Fin 3 → F))
      have htf : (({v₁, v₂} : Finset (Fin 3 → F)) : Set (Fin 3 → F)).toFinset = {v₁, v₂} := by
        ext x; simp
      rw [htf] at h
      exact h.trans hcard
    rw [lt_top_iff_ne_top]
    intro htop
    have : Module.finrank F L₁₂ = 3 := by rw [htop, finrank_top, hdim3]
    omega
  obtain ⟨v₀, hv₀_not_mem⟩ : ∃ v₀ : Fin 3 → F, v₀ ∉ L₁₂ := by
    by_contra h
    push Not at h
    apply hL₁₂_lt.ne
    rw [eq_top_iff]
    intro x _
    exact h x
  -- Matrix M with columns v₀, v₁, v₂ is invertible via injective = bijective
  let M : Matrix (Fin 3) (Fin 3) F := Matrix.of fun i j =>
    match j with
    | ⟨0, _⟩ => v₀ i
    | ⟨1, _⟩ => v₁ i
    | ⟨2, _⟩ => v₂ i
  have hM_cols : M.mulVec (Pi.single 0 1) = v₀ ∧
      M.mulVec (Pi.single 1 1) = v₁ ∧ M.mulVec (Pi.single 2 1) = v₂ := by
    refine ⟨?_, ?_, ?_⟩ <;> (ext i; simp [M, Matrix.mulVec, dotProduct, Fin.sum_univ_three])
  have hM_ker : ∀ c : Fin 3 → F, M.mulVec c = 0 → c = 0 := by
    intro c hc
    have hcomb : c 0 • v₀ + c 1 • v₁ + c 2 • v₂ = 0 := by
      ext i
      have hi := congrFun hc i
      simp only [M, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.of_apply,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi ⊢
      calc c 0 * v₀ i + c 1 * v₁ i + c 2 * v₂ i
          = v₀ i * c 0 + v₁ i * c 1 + v₂ i * c 2 := by ring
        _ = 0 := hi
    have hc0 : c 0 = 0 := by
      by_contra h0
      apply hv₀_not_mem
      have hv0_eq : v₀ = (-(c 0)⁻¹ * c 1) • v₁ + (-(c 0)⁻¹ * c 2) • v₂ := by
        have h1 : c 0 • v₀ = -(c 1 • v₁ + c 2 • v₂) := eq_neg_of_add_eq_zero_left (by
          rw [← add_assoc]; exact hcomb)
        calc v₀ = (c 0)⁻¹ • (c 0 • v₀) := by rw [inv_smul_smul₀ h0]
          _ = (c 0)⁻¹ • (-(c 1 • v₁ + c 2 • v₂)) := by rw [h1]
          _ = (-(c 0)⁻¹ * c 1) • v₁ + (-(c 0)⁻¹ * c 2) • v₂ := by
            rw [smul_neg, smul_add, neg_add, smul_smul, smul_smul, ← neg_smul, ← neg_smul,
              neg_mul, neg_mul]
      rw [hv0_eq]
      exact Submodule.add_mem _
        (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
        (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
    have hcomb12 : c 1 • v₁ + c 2 • v₂ = 0 := by
      simpa [hc0] using hcomb
    have hc1 : c 1 = 0 := by
      by_contra h1
      apply hv₁_not_mem
      have hv1_eq : v₁ = (-(c 1)⁻¹ * c 2) • v₂ := by
        have h2 : c 1 • v₁ = -(c 2 • v₂) := eq_neg_of_add_eq_zero_left hcomb12
        calc v₁ = (c 1)⁻¹ • (c 1 • v₁) := by rw [inv_smul_smul₀ h1]
          _ = (c 1)⁻¹ • (-(c 2 • v₂)) := by rw [h2]
          _ = (-(c 1)⁻¹ * c 2) • v₂ := by rw [smul_neg, smul_smul, ← neg_smul, neg_mul]
      rw [hv1_eq]
      exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
    have hc2 : c 2 = 0 := by
      have h2 : c 2 • v₂ = 0 := by simpa [hc1] using hcomb12
      exact (smul_eq_zero.mp h2).resolve_right hv₂ne
    ext i
    fin_cases i <;> assumption
  have hM_inj : Function.Injective (Matrix.toLin' M) := by
    intro x y hxy
    have hsub : M.mulVec (x - y) = 0 := by
      rw [Matrix.mulVec_sub]
      exact sub_eq_zero.mpr hxy
    exact sub_eq_zero.mp (hM_ker (x - y) hsub)
  have hM_bij : Function.Bijective (Matrix.toLin' M) :=
    ⟨hM_inj, LinearMap.injective_iff_surjective.mp hM_inj⟩
  let eM : (Fin 3 → F) ≃ₗ[F] (Fin 3 → F) := LinearEquiv.ofBijective (Matrix.toLin' M) hM_bij
  let Minv : Matrix (Fin 3) (Fin 3) F := LinearMap.toMatrix' eM.symm.toLinearMap
  have hM_Minv : M * Minv = 1 := by
    apply Matrix.toLin'.injective
    rw [Matrix.toLin'_mul, Matrix.toLin'_one, Matrix.toLin'_toMatrix']
    apply LinearMap.ext; intro x
    exact eM.apply_symm_apply x
  have hMinv_M : Minv * M = 1 := by
    apply Matrix.toLin'.injective
    rw [Matrix.toLin'_mul, Matrix.toLin'_one, Matrix.toLin'_toMatrix']
    apply LinearMap.ext; intro x
    exact eM.symm_apply_apply x
  let P : GL (Fin 3) F :=
    { val := Minvᵀ
      inv := Mᵀ
      val_inv := by rw [← Matrix.transpose_mul, hM_Minv, Matrix.transpose_one]
      inv_val := by rw [← Matrix.transpose_mul, hMinv_M, Matrix.transpose_one] }
  refine ⟨P, fun g hg => ?_⟩
  let g₀ : GL (Fin 3) F := P * g * P⁻¹
  have hg₀G : g₀ ∈ G := hg
  have hgT_eq : M * ((g : Matrix (Fin 3) (Fin 3) F)ᵀ) =
      ((g₀ : Matrix (Fin 3) (Fin 3) F)ᵀ) * M := by
    have h1 : (P : Matrix (Fin 3) (Fin 3) F) * (g : Matrix (Fin 3) (Fin 3) F) =
        (g₀ : Matrix (Fin 3) (Fin 3) F) * (P : Matrix (Fin 3) (Fin 3) F) := by
      have : P * g = g₀ * P := by dsimp [g₀]; simp [mul_assoc]
      simpa [Units.val_mul] using congrArg Units.val this
    have h2 : ((g : Matrix (Fin 3) (Fin 3) F)ᵀ) * Minv =
        Minv * ((g₀ : Matrix (Fin 3) (Fin 3) F)ᵀ) := by
      have ht := congrArg Matrix.transpose h1
      simpa [P, Matrix.transpose_mul] using ht
    calc M * ((g : Matrix (Fin 3) (Fin 3) F)ᵀ)
        = M * ((g : Matrix (Fin 3) (Fin 3) F)ᵀ) * (Minv * M) := by rw [hMinv_M, Matrix.mul_one]
      _ = M * (((g : Matrix (Fin 3) (Fin 3) F)ᵀ) * Minv) * M := by simp only [Matrix.mul_assoc]
      _ = M * (Minv * ((g₀ : Matrix (Fin 3) (Fin 3) F)ᵀ)) * M := by rw [h2]
      _ = (M * Minv) * (((g₀ : Matrix (Fin 3) (Fin 3) F)ᵀ) * M) := by simp only [Matrix.mul_assoc]
      _ = ((g₀ : Matrix (Fin 3) (Fin 3) F)ᵀ) * M := by rw [hM_Minv, Matrix.one_mul]
  let A : Matrix (Fin 3) (Fin 3) F := (g : Matrix (Fin 3) (Fin 3) F)
  -- Column 2 of A^T
  have hcol2 : A.transpose.mulVec (Pi.single 2 1) = Pi.single 2 1 := by
    apply sub_eq_zero.mp
    apply hM_ker
    rw [Matrix.mulVec_sub, sub_eq_zero, Matrix.mulVec_mulVec, hgT_eq, ← Matrix.mulVec_mulVec,
      hM_cols.2.2]
    exact hv₂fix (toEnd g₀) ⟨g₀, hg₀G, rfl⟩
  have hA20 : A 2 0 = 0 := by
    have h := congrFun hcol2 0
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three] using h
  have hA21 : A 2 1 = 0 := by
    have h := congrFun hcol2 1
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three] using h
  have hA22 : A 2 2 = 1 := by
    have h := congrFun hcol2 2
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three] using h
  -- Column 1 of A^T
  rcases Submodule.mem_span_singleton.mp (hv₁_fix (toEnd g₀) ⟨g₀, hg₀G, rfl⟩) with ⟨b, hb⟩
  have hcol1 : A.transpose.mulVec (Pi.single 1 1) = Pi.single 1 1 + b • Pi.single 2 1 := by
    apply sub_eq_zero.mp
    apply hM_ker
    rw [Matrix.mulVec_sub, sub_eq_zero, Matrix.mulVec_mulVec, hgT_eq, ← Matrix.mulVec_mulVec,
      hM_cols.2.1, Matrix.mulVec_add, Matrix.mulVec_smul, hM_cols.2.1, hM_cols.2.2]
    change (toEnd g₀) v₁ = v₁ + b • v₂
    calc (toEnd g₀) v₁ = v₁ + ((toEnd g₀) v₁ - v₁) := by abel
      _ = v₁ + b • v₂ := by rw [hb]
  have hA10 : A 1 0 = 0 := by
    have h := congrFun hcol1 0
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three] using h
  have hA11 : A 1 1 = 1 := by
    have h := congrFun hcol1 1
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three] using h
  -- Diagonal entry A 0 0
  have hAp : A ^ p = 1 := by
    have h := (isFiniteElemAbelian_conj p P G ⟨hfinG, hcomm, hexp⟩).2.2 g hg
    simpa [A, Units.val_pow_eq_pow_val] using congrArg Units.val h
  have hA00_pow : ∀ k, (A ^ k) 0 0 = (A 0 0) ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ihk =>
      rw [pow_succ, Matrix.mul_apply, Fin.sum_univ_three, hA10, hA20, ihk]
      ring
  have hA00_p : (A 0 0) ^ p = 1 := by
    rw [← hA00_pow p, hAp]; simp
  have hA00 : A 0 0 = 1 := by
    have h1 : (A 0 0 - 1) ^ p = 0 := by
      rw [sub_one_pow_char_algebra F p hp (A 0 0), hA00_p, sub_self]
    exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero h1)
  exact ⟨hA00, hA11, hA22, hA10, hA20, hA21⟩

end LinearAlgebra





/- Section 2: Additive p-Polynomials, Moore Interpolation, Power-Sum Identity, Univariate Invariants -/

section AdditivePolys

variable {F : Type} [Field F]

lemma coeff_finset_sum {R ι : Type*} [Semiring R] (s : Finset ι) (f : ι → Polynomial R) (n : ℕ) :
    (∑ i ∈ s, f i).coeff n = ∑ i ∈ s, (f i).coeff n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Polynomial.coeff_add, ih]

lemma eval_finset_sum {R ι : Type*} [CommSemiring R] (s : Finset ι) (f : ι → Polynomial R) (x : R) :
    (∑ i ∈ s, f i).eval x = ∑ i ∈ s, (f i).eval x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Polynomial.eval_add, ih]

lemma natDegree_finset_sum_le {R ι : Type*} [Semiring R] (s : Finset ι) (f : ι → Polynomial R)
    (d : ℕ) (h : ∀ i ∈ s, (f i).natDegree ≤ d) : (∑ i ∈ s, f i).natDegree ≤ d := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
    · exact h a (Finset.mem_insert_self a s)
    · exact ih fun i hi => h i (Finset.mem_insert_of_mem hi)

lemma aeval_eq_map_comp {R : Type*} [CommRing R] [Algebra F R] (g : Polynomial F)
    (u : Polynomial R) :
    Polynomial.aeval u g = (g.map (algebraMap F R)).comp u := by
  induction g using Polynomial.induction_on' with
  | add p₁ p₂ ih₁ ih₂ =>
    rw [map_add, Polynomial.map_add, Polynomial.add_comp, ih₁, ih₂]
  | monomial n a =>
    rw [Polynomial.aeval_monomial, Polynomial.map_monomial, ← Polynomial.C_mul_X_pow_eq_monomial,
      Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp]
    rfl

lemma aeval_poly_eq_comp (g u : Polynomial F) : Polynomial.aeval u g = g.comp u := by
  have h := aeval_eq_map_comp (R := F) g u
  simpa [Polynomial.map_id] using h

lemma aeval_C_eq_C_eval_alg {R : Type*} [CommRing R] [Algebra F R] (g : Polynomial F) (w : F) :
    Polynomial.aeval (Polynomial.C (algebraMap F R w)) g =
      Polynomial.C (algebraMap F R (g.eval w)) := by
  induction g using Polynomial.induction_on' with
  | add p₁ p₂ ih₁ ih₂ =>
    rw [map_add, Polynomial.eval_add, map_add, map_add, ih₁, ih₂]
  | monomial n a =>
    rw [Polynomial.aeval_monomial, Polynomial.eval_monomial, map_mul, map_pow, map_mul, map_pow]
    rfl

/-- `IsAddPoly p f` holds when `f` is an F-linear combination of `X^(p^i)`. -/
def IsAddPoly (p : ℕ) (f : Polynomial F) : Prop :=
  ∃ d : ℕ, ∃ c : ℕ → F,
    f = ∑ i ∈ Finset.range (d + 1), Polynomial.C (c i) * Polynomial.X ^ (p ^ i)

lemma IsAddPoly.zero (p : ℕ) : IsAddPoly p (0 : Polynomial F) :=
  ⟨0, fun _ => 0, by simp⟩

lemma IsAddPoly.X (p : ℕ) : IsAddPoly p (Polynomial.X : Polynomial F) :=
  ⟨0, fun _ => 1, by simp⟩

lemma IsAddPoly.smul {p : ℕ} {f : Polynomial F} (r : F) (hf : IsAddPoly p f) :
    IsAddPoly p (Polynomial.C r * f) := by
  rcases hf with ⟨d, c, rfl⟩
  refine ⟨d, fun i => r * c i, ?_⟩
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, mul_assoc]

lemma IsAddPoly.add {p : ℕ} {f g : Polynomial F} (hf : IsAddPoly p f) (hg : IsAddPoly p g) :
    IsAddPoly p (f + g) := by
  rcases hf with ⟨d₁, c₁, rfl⟩
  rcases hg with ⟨d₂, c₂, rfl⟩
  let d := max d₁ d₂
  let c₁' : ℕ → F := fun i => if i ≤ d₁ then c₁ i else 0
  let c₂' : ℕ → F := fun i => if i ≤ d₂ then c₂ i else 0
  have h1 : ∑ i ∈ Finset.range (d₁ + 1), Polynomial.C (c₁ i) * Polynomial.X ^ (p ^ i) =
      ∑ i ∈ Finset.range (d + 1), Polynomial.C (c₁' i) * Polynomial.X ^ (p ^ i) := by
    symm
    rw [← Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ (le_max_left d₁ d₂)))]
    · refine Finset.sum_congr rfl fun i hi => ?_
      have hle : i ≤ d₁ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      simp [c₁', hle]
    · intro i _ hi
      have hgt : ¬ i ≤ d₁ := fun hle => hi (Finset.mem_range.mpr (Nat.lt_succ_iff.mpr hle))
      simp [c₁', hgt]
  have h2 : ∑ i ∈ Finset.range (d₂ + 1), Polynomial.C (c₂ i) * Polynomial.X ^ (p ^ i) =
      ∑ i ∈ Finset.range (d + 1), Polynomial.C (c₂' i) * Polynomial.X ^ (p ^ i) := by
    symm
    rw [← Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ (le_max_right d₁ d₂)))]
    · refine Finset.sum_congr rfl fun i hi => ?_
      have hle : i ≤ d₂ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      simp [c₂', hle]
    · intro i _ hi
      have hgt : ¬ i ≤ d₂ := fun hle => hi (Finset.mem_range.mpr (Nat.lt_succ_iff.mpr hle))
      simp [c₂', hgt]
  refine ⟨d, fun i => c₁' i + c₂' i, ?_⟩
  rw [h1, h2, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_add, add_mul]

lemma IsAddPoly.neg {p : ℕ} {f : Polynomial F} (hf : IsAddPoly p f) :
    IsAddPoly p (-f) := by
  have h := hf.smul (-1 : F)
  simpa using h

lemma IsAddPoly.sub {p : ℕ} {f g : Polynomial F} (hf : IsAddPoly p f) (hg : IsAddPoly p g) :
    IsAddPoly p (f - g) := by
  rw [sub_eq_add_neg]
  exact hf.add hg.neg

lemma add_pow_char_alg (F : Type) [Field F] {A : Type*} [CommRing A] [Algebra F A]
    (p : ℕ) (hp : p.Prime) [CharP F p] (a b : A) :
    (a + b) ^ p = a ^ p + b ^ p := by
  have : Fact p.Prime := ⟨hp⟩
  have hmv : (MvPolynomial.X (0 : Fin 2) + MvPolynomial.X 1 : MvPolynomial (Fin 2) F) ^ p =
      MvPolynomial.X 0 ^ p + MvPolynomial.X 1 ^ p := add_pow_char _ _ p
  have h := congrArg (MvPolynomial.aeval (fun i : Fin 2 => if i = 0 then a else b)) hmv
  simpa using h

lemma add_pow_char_pow_alg (F : Type) [Field F] {A : Type*} [CommRing A] [Algebra F A]
    (p : ℕ) (hp : p.Prime) [CharP F p] (a b : A) (k : ℕ) :
    (a + b) ^ (p ^ k) = a ^ (p ^ k) + b ^ (p ^ k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, pow_mul, pow_mul, pow_mul, ih]
    exact add_pow_char_alg F p hp _ _

lemma sum_pow_char_alg (F : Type) [Field F] {A : Type*} [CommRing A] [Algebra F A]
    {ι : Type*} (p : ℕ) (hp : p.Prime) [CharP F p] (s : Finset ι) (f : ι → A) :
    (∑ i ∈ s, f i) ^ p = ∑ i ∈ s, f i ^ p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [zero_pow hp.ne_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, add_pow_char_alg F p hp, ih]

lemma IsAddPoly.pow_p {p : ℕ} (hp : p.Prime) [CharP F p] {f : Polynomial F}
    (hf : IsAddPoly p f) : IsAddPoly p (f ^ p) := by
  rcases hf with ⟨d, c, rfl⟩
  let c' : ℕ → F := fun j => match j with | 0 => 0 | i + 1 => (c i) ^ p
  refine ⟨d + 1, c', ?_⟩
  rw [sum_pow_char_alg F p hp]
  rw [Finset.sum_range_succ' (fun j => Polynomial.C (c' j) * Polynomial.X ^ (p ^ j)) (d + 1)]
  simp only [c', map_zero, zero_mul, add_zero]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_pow, ← map_pow, ← pow_mul, ← pow_succ]

lemma IsAddPoly.pow_p_pow {p : ℕ} (hp : p.Prime) [CharP F p] {f : Polynomial F}
    (hf : IsAddPoly p f) : ∀ k : ℕ, IsAddPoly p (f ^ (p ^ k))
  | 0 => by rw [pow_zero, pow_one]; exact hf
  | k + 1 => by
    rw [pow_succ, pow_mul]
    exact (hf.pow_p_pow hp k).pow_p hp

lemma IsAddPoly.comp {p : ℕ} (hp : p.Prime) [CharP F p] {f g : Polynomial F}
    (hf : IsAddPoly p f) (hg : IsAddPoly p g) : IsAddPoly p (f.comp g) := by
  rcases hf with ⟨d, c, rfl⟩
  induction d with
  | zero =>
    rw [Nat.zero_add, Finset.sum_range_one, pow_zero, pow_one, Polynomial.mul_comp,
      Polynomial.C_comp, Polynomial.X_comp]
    exact hg.smul (c 0)
  | succ d ih =>
    rw [Finset.sum_range_succ, Polynomial.add_comp]
    refine ih.add ?_
    rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp]
    exact (hg.pow_p_pow hp (d + 1)).smul (c (d + 1))

lemma IsAddPoly.aeval_add {A : Type*} [CommRing A] [Algebra F A]
    {p : ℕ} (hp : p.Prime) [CharP F p] {f : Polynomial F} (hf : IsAddPoly p f) (a b : A) :
    Polynomial.aeval (a + b) f = Polynomial.aeval a f + Polynomial.aeval b f := by
  rcases hf with ⟨d, c, rfl⟩
  simp only [map_sum, map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [add_pow_char_pow_alg F p hp a b i, mul_add]

lemma IsAddPoly.aeval_zero {A : Type*} [CommRing A] [Algebra F A]
    {p : ℕ} (hp : p.Prime) {f : Polynomial F} (hf : IsAddPoly p f) :
    Polynomial.aeval (0 : A) f = 0 := by
  rcases hf with ⟨d, c, rfl⟩
  simp only [map_sum, map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X]
  refine Finset.sum_eq_zero fun i _ => ?_
  have hne : p ^ i ≠ 0 := pow_ne_zero i hp.ne_zero
  rw [zero_pow hne, mul_zero]

lemma IsAddPoly.aeval_sub {A : Type*} [CommRing A] [Algebra F A]
    {p : ℕ} (hp : p.Prime) [CharP F p] {f : Polynomial F} (hf : IsAddPoly p f) (a b : A) :
    Polynomial.aeval (a - b) f = Polynomial.aeval a f - Polynomial.aeval b f := by
  have h := hf.aeval_add hp (a - b) b
  rw [sub_add_cancel] at h
  exact eq_sub_of_add_eq h.symm

lemma IsAddPoly.eval_add {p : ℕ} (hp : p.Prime) [CharP F p] {f : Polynomial F}
    (hf : IsAddPoly p f) (a b : F) : f.eval (a + b) = f.eval a + f.eval b := by
  simpa [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, Polynomial.map_id] using
    hf.aeval_add hp a b

lemma IsAddPoly.eval_zero {p : ℕ} (hp : p.Prime) {f : Polynomial F} (hf : IsAddPoly p f) :
    f.eval 0 = 0 := by
  simpa [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, Polynomial.map_id] using
    hf.aeval_zero (A := F) hp

lemma IsAddPoly.eval_sub {p : ℕ} (hp : p.Prime) [CharP F p] {f : Polynomial F}
    (hf : IsAddPoly p f) (a b : F) : f.eval (a - b) = f.eval a - f.eval b := by
  simpa [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, Polynomial.map_id] using
    hf.aeval_sub hp a b

lemma IsAddPoly.eval_natCast_mul {p : ℕ} (hp : p.Prime) [CharP F p] {f : Polynomial F}
    (hf : IsAddPoly p f) (n : ℕ) (a : F) : f.eval ((n : F) * a) = (n : F) * f.eval a := by
  induction n with
  | zero => simp [hf.eval_zero hp]
  | succ n ih =>
    rw [Nat.cast_succ, add_mul, one_mul, hf.eval_add hp, ih, add_mul, one_mul]

lemma IsAddPoly.derivative_eq {p : ℕ} (hp : p.Prime) [CharP F p] {f : Polynomial F}
    (hf : IsAddPoly p f) : Polynomial.derivative f = Polynomial.C (f.coeff 1) := by
  rcases hf with ⟨d, c, rfl⟩
  have hcoeff1 : (∑ i ∈ Finset.range (d + 1), Polynomial.C (c i) * Polynomial.X ^ (p ^ i)).coeff 1 =
      c 0 := by
    rw [coeff_finset_sum, Finset.sum_range_succ']
    simp only [pow_zero, pow_one, Polynomial.coeff_C_mul, Polynomial.coeff_X_one, mul_one]
    have h0 : ∑ k ∈ Finset.range d,
        c (k + 1) * (Polynomial.X ^ (p ^ (k + 1))).coeff 1 = 0 := by
      refine Finset.sum_eq_zero fun k _ => ?_
      rw [Polynomial.coeff_X_pow]
      have hne : 1 ≠ p ^ (k + 1) := by
        have h2 : 2 ≤ p := hp.two_le
        have hpow : p ≤ p ^ (k + 1) := Nat.le_self_pow (Nat.succ_ne_zero k) p
        omega
      simp [hne]
    rw [h0, zero_add]
  rw [hcoeff1, map_sum, Finset.sum_range_succ']
  simp only [pow_zero, pow_one, Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul,
    Polynomial.derivative_X, mul_one, zero_add]
  have h0 : ∑ k ∈ Finset.range d,
      Polynomial.C (c (k + 1)) * Polynomial.derivative (Polynomial.X ^ (p ^ (k + 1))) = 0 := by
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [Polynomial.derivative_X_pow]
    have hp0 : ((p ^ (k + 1) : ℕ) : F) = 0 := by
      rw [Nat.cast_pow, CharP.cast_eq_zero, zero_pow (Nat.succ_ne_zero k)]
    rw [hp0, map_zero, zero_mul, mul_zero]
  rw [h0, zero_add]

/-- A finite additive subgroup of `F`, stored as a `Finset F`. -/
def IsFinAddSubgroup (W : Finset F) : Prop :=
  (0 : F) ∈ W ∧ ∀ a ∈ W, ∀ b ∈ W, a + b ∈ W

lemma IsFinAddSubgroup.nsmul_mem {W : Finset F} (hW : IsFinAddSubgroup W) :
    ∀ (n : ℕ) {a : F}, a ∈ W → (n : F) * a ∈ W
  | 0, _, _ => by simpa using hW.1
  | n + 1, a, ha => by
    rw [Nat.cast_succ, add_mul, one_mul]
    exact hW.2 _ (hW.nsmul_mem n ha) _ ha

lemma IsFinAddSubgroup.neg_mem {p : ℕ} (hp : p.Prime) [CharP F p] {W : Finset F}
    (hW : IsFinAddSubgroup W) {a : F} (ha : a ∈ W) : -a ∈ W := by
  have h : -a = ((p - 1 : ℕ) : F) * a := by
    have hsum : ((p - 1 : ℕ) : F) * a + a = 0 := by
      have hpcast : ((p - 1 : ℕ) : F) + (1 : F) = (p : F) := by
        rw [← Nat.cast_one (R := F), ← Nat.cast_add, Nat.sub_add_cancel hp.one_le]
      calc ((p - 1 : ℕ) : F) * a + a = (((p - 1 : ℕ) : F) + 1) * a := by ring
        _ = (p : F) * a := by rw [hpcast]
        _ = 0 := by rw [CharP.cast_eq_zero, zero_mul]
    exact (eq_neg_of_add_eq_zero_left hsum).symm
  rw [h]
  exact hW.nsmul_mem (p - 1) ha

lemma IsFinAddSubgroup.sub_mem {p : ℕ} (hp : p.Prime) [CharP F p] {W : Finset F}
    (hW : IsFinAddSubgroup W) {a b : F} (ha : a ∈ W) (hb : b ∈ W) : a - b ∈ W := by
  rw [sub_eq_add_neg]
  exact hW.2 a ha (-b) (hW.neg_mem hp hb)

/-- The monic separable vanishing polynomial `∏_{w ∈ W} (X - w)` of a finite set `W ⊆ F`. -/
def addPoly (W : Finset F) : Polynomial F :=
  ∏ w ∈ W, (Polynomial.X - Polynomial.C w)

lemma addPoly_monic (W : Finset F) : (addPoly W).Monic :=
  Polynomial.monic_prod_of_monic _ _ fun w _ => Polynomial.monic_X_sub_C w

lemma addPoly_natDegree (W : Finset F) : (addPoly W).natDegree = W.card := by
  rw [addPoly, Polynomial.natDegree_prod_of_monic _ _ (fun w _ => Polynomial.monic_X_sub_C w)]
  simp

lemma addPoly_eval_eq_zero_iff (W : Finset F) (x : F) :
    (addPoly W).eval x = 0 ↔ x ∈ W := by
  rw [addPoly, Polynomial.eval_prod, Finset.prod_eq_zero_iff]
  simp [sub_eq_zero]

/-- Two polynomials of degree `< s.card` agreeing on `s` are equal. -/
lemma poly_eq_zero_of_eval_eq_zero_on_finset {R : Type*} [CommRing R] [IsDomain R]
    (s : Finset R) (P : Polynomial R) (hdeg : P.natDegree < s.card)
    (heval : ∀ a ∈ s, P.eval a = 0) : P = 0 := by
  by_contra hP
  have hsub : s.val ⊆ P.roots := by
    intro a ha
    rw [Polynomial.mem_roots hP]
    exact heval a ha
  have hle : s.card ≤ P.roots.card := by
    have hnd : s.val.Nodup := s.nodup
    exact Multiset.card_le_card (Multiset.le_iff_subset hnd |>.mpr hsub)
  have hrt : P.roots.card ≤ P.natDegree := Polynomial.card_roots' P
  omega

/-- Elementary degree-`p` additive polynomial `X^p - w₀^(p-1) X` vanishing on `𝔽_p · w₀`. -/
def elemAddPoly (p : ℕ) (w₀ : F) : Polynomial F :=
  Polynomial.X ^ p - Polynomial.C (w₀ ^ (p - 1)) * Polynomial.X

lemma elemAddPoly_isAddPoly (p : ℕ) (w₀ : F) : IsAddPoly p (elemAddPoly p w₀) := by
  have h1 : IsAddPoly p (Polynomial.X ^ p : Polynomial F) :=
    ⟨1, fun i => if i = 1 then 1 else 0, by
      rw [Finset.sum_range_succ, Finset.sum_range_one]
      simp⟩
  have h2 : IsAddPoly p (Polynomial.C (w₀ ^ (p - 1)) * Polynomial.X) :=
    (IsAddPoly.X p).smul (w₀ ^ (p - 1))
  exact h1.sub h2

lemma elemAddPoly_monic {p : ℕ} (hp : p.Prime) (w₀ : F) : (elemAddPoly p w₀).Monic := by
  rw [elemAddPoly]
  have hlt : (Polynomial.C (w₀ ^ (p - 1)) * Polynomial.X).degree <
      (Polynomial.X ^ p : Polynomial F).degree := by
    have h1 : (Polynomial.C (w₀ ^ (p - 1)) * Polynomial.X).degree ≤ 1 := by
      calc (Polynomial.C (w₀ ^ (p - 1)) * Polynomial.X).degree
          ≤ (Polynomial.C (w₀ ^ (p - 1))).degree + Polynomial.X.degree := Polynomial.degree_mul_le _ _
        _ ≤ 0 + 1 := add_le_add Polynomial.degree_C_le (by rw [Polynomial.degree_X])
        _ = 1 := zero_add 1
    rw [Polynomial.degree_X_pow]
    have h2 : (2 : WithBot ℕ) ≤ (p : WithBot ℕ) := by exact_mod_cast hp.two_le
    exact lt_of_le_of_lt h1 (lt_of_lt_of_le (by decide) h2)
  exact (Polynomial.monic_X_pow p).sub_of_left hlt

lemma elemAddPoly_natDegree {p : ℕ} (hp : p.Prime) (w₀ : F) :
    (elemAddPoly p w₀).natDegree = p := by
  rw [elemAddPoly]
  have hlt : (Polynomial.C (w₀ ^ (p - 1)) * Polynomial.X).natDegree <
      (Polynomial.X ^ p : Polynomial F).natDegree := by
    have h1 : (Polynomial.C (w₀ ^ (p - 1)) * Polynomial.X).natDegree ≤ 1 :=
      (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
    rw [Polynomial.natDegree_X_pow]
    have := hp.two_le
    omega
  rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt hlt, Polynomial.natDegree_X_pow]

lemma elemAddPoly_eval_natCast_mul {p : ℕ} (hp : p.Prime) [CharP F p] (w₀ : F) (k : ℕ) :
    (elemAddPoly p w₀).eval ((k : F) * w₀) = 0 := by
  have : Fact p.Prime := ⟨hp⟩
  rw [elemAddPoly, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_X, mul_pow]
  have hk : (k : F) ^ p = (k : F) := by
    induction k with
    | zero => simp [zero_pow hp.ne_zero]
    | succ k ih =>
      rw [Nat.cast_succ, add_pow_char, ih, one_pow]
  rw [hk, ← mul_assoc, mul_comm (w₀ ^ (p - 1)) (k : F), mul_assoc, ← pow_succ,
    Nat.sub_add_cancel hp.one_le, sub_self]

lemma natCast_inj_on_range {p : ℕ} [CharP F p] {a b : ℕ} (ha : a < p) (hb : b < p)
    (heq : (a : F) = (b : F)) : a = b := by
  have hch := CharP.cast_eq_zero_iff F p
  by_cases hle : a ≤ b
  · have hd : p ∣ b - a := by rw [← hch, Nat.cast_sub hle, heq, sub_self]
    have : b - a = 0 := Nat.eq_zero_of_dvd_of_lt hd (by omega)
    omega
  · have hle' : b ≤ a := by omega
    have hd : p ∣ a - b := by rw [← hch, Nat.cast_sub hle', heq, sub_self]
    have : a - b = 0 := Nat.eq_zero_of_dvd_of_lt hd (by omega)
    omega

lemma elemAddPoly_eq_prod {p : ℕ} (hp : p.Prime) [CharP F p] (w₀ : F) (hw₀ : w₀ ≠ 0) :
    elemAddPoly p w₀ =
      ∏ k ∈ Finset.range p, (Polynomial.X - Polynomial.C ((k : F) * w₀)) := by
  classical
  let s : Finset F := (Finset.range p).image (fun k : ℕ => (k : F) * w₀)
  have hinj : Set.InjOn (fun k : ℕ => (k : F) * w₀) (Finset.range p : Set ℕ) := by
    intro a ha b hb hab
    dsimp only at hab
    have hsub : ((a : F) - (b : F)) * w₀ = 0 := by rw [sub_mul, hab, sub_self]
    have heq : (a : F) = (b : F) := sub_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_right hw₀)
    exact natCast_inj_on_range (Finset.mem_range.mp ha) (Finset.mem_range.mp hb) heq
  have hscard : s.card = p := by
    rw [Finset.card_image_of_injOn hinj, Finset.card_range]
  have hprod_eq : ∏ k ∈ Finset.range p, (Polynomial.X - Polynomial.C ((k : F) * w₀)) =
      addPoly s := by
    rw [addPoly, Finset.prod_image hinj]
  rw [hprod_eq]
  have hdiff_deg : (elemAddPoly p w₀ - addPoly s).natDegree < s.card := by
    rw [hscard]
    by_cases h0 : elemAddPoly p w₀ - addPoly s = 0
    · rw [h0, Polynomial.natDegree_zero]; exact hp.pos
    · have hle : (elemAddPoly p w₀ - addPoly s).natDegree ≤ p := by
        refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
        · rw [elemAddPoly_natDegree hp w₀]
        · rw [addPoly_natDegree, hscard]
      have hne : (elemAddPoly p w₀ - addPoly s).natDegree ≠ p := by
        intro heq
        have hlc : (elemAddPoly p w₀ - addPoly s).leadingCoeff = 0 := by
          rw [Polynomial.leadingCoeff, heq, Polynomial.coeff_sub]
          have h1 : (elemAddPoly p w₀).coeff p = 1 := by
            simpa [Polynomial.leadingCoeff, elemAddPoly_natDegree hp w₀] using
              (elemAddPoly_monic hp w₀).leadingCoeff
          have h2 : (addPoly s).coeff p = 1 := by
            simpa [Polynomial.leadingCoeff, addPoly_natDegree, hscard] using
              (addPoly_monic s).leadingCoeff
          rw [h1, h2, sub_self]
        exact Polynomial.leadingCoeff_ne_zero.mpr h0 hlc
      omega
  have hdiff_eval : ∀ a ∈ s, (elemAddPoly p w₀ - addPoly s).eval a = 0 := by
    intro a ha
    rw [Polynomial.eval_sub, (addPoly_eval_eq_zero_iff s a).mpr ha, sub_zero]
    rcases Finset.mem_image.mp ha with ⟨k, _, rfl⟩
    exact elemAddPoly_eval_natCast_mul hp w₀ k
  exact sub_eq_zero.mp (poly_eq_zero_of_eval_eq_zero_on_finset s _ hdiff_deg hdiff_eval)

lemma elemAddPoly_eval_eq_zero_iff {p : ℕ} (hp : p.Prime) [CharP F p] (w₀ : F) (hw₀ : w₀ ≠ 0)
    (x : F) : (elemAddPoly p w₀).eval x = 0 ↔ ∃ k < p, x = (k : F) * w₀ := by
  rw [elemAddPoly_eq_prod hp w₀ hw₀, Polynomial.eval_prod, Finset.prod_eq_zero_iff]
  simp only [Finset.mem_range, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
    sub_eq_zero]

/-- Quotienting a finite additive subgroup `W` by `𝔽_p · w₀` via `elemAddPoly p w₀`. -/
lemma addPoly_spec_aux (p : ℕ) (hp : p.Prime) [CharP F p] :
    ∀ (n : ℕ) (W : Finset F), W.card = n → IsFinAddSubgroup W →
      IsAddPoly p (addPoly W) ∧ ∃ d : ℕ, W.card = p ^ d := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro W hcard hW
    by_cases h1 : W.card ≤ 1
    · have hW0 : W = {0} := by
        apply Finset.eq_singleton_iff_unique_mem.mpr
        refine ⟨hW.1, fun x hx => ?_⟩
        by_contra hx0
        have hsub : ({0, x} : Finset F) ⊆ W := by
          intro y hy
          simp only [Finset.mem_insert, Finset.mem_singleton] at hy
          rcases hy with rfl | rfl
          · exact hW.1
          · exact hx
        have hc2 : 2 ≤ W.card := by
          have := Finset.card_le_card hsub
          rw [Finset.card_pair (Ne.symm hx0)] at this
          exact this
        omega
      rw [hW0]
      refine ⟨?_, 0, by simp⟩
      simp [addPoly, IsAddPoly.X]
    · have hex : ∃ w₀ ∈ W, w₀ ≠ 0 := by
        by_contra h
        push Not at h
        have hsub : W ⊆ {0} := fun x hx => Finset.mem_singleton.mpr (h x hx)
        have := Finset.card_le_card hsub
        simp at this
        omega
      rcases hex with ⟨w₀, hw₀W, hw₀ne⟩
      let ψ : Polynomial F := elemAddPoly p w₀
      have hψ_add : IsAddPoly p ψ := elemAddPoly_isAddPoly p w₀
      let W' : Finset F := W.image (fun w => ψ.eval w)
      have hW'_sub : IsFinAddSubgroup W' := by
        refine ⟨Finset.mem_image.mpr ⟨0, hW.1, hψ_add.eval_zero hp⟩, ?_⟩
        intro a ha b hb
        rcases Finset.mem_image.mp ha with ⟨wa, hwa, rfl⟩
        rcases Finset.mem_image.mp hb with ⟨wb, hwb, rfl⟩
        exact Finset.mem_image.mpr ⟨wa + wb, hW.2 wa hwa wb hwb, hψ_add.eval_add hp wa wb⟩
      have hfiber : ∀ u ∈ W', ∃ w ∈ W, ψ.eval w = u ∧
          W.filter (fun x => ψ.eval x = u) =
            (Finset.range p).image (fun k : ℕ => w + (k : F) * w₀) := by
        intro u hu
        rcases Finset.mem_image.mp hu with ⟨w, hwW, rfl⟩
        refine ⟨w, hwW, rfl, ?_⟩
        ext x
        simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_range]
        constructor
        · rintro ⟨hxW, hxψ⟩
          have h0 : ψ.eval (x - w) = 0 := by
            rw [hψ_add.eval_sub hp, hxψ, sub_self]
          rcases (elemAddPoly_eval_eq_zero_iff hp w₀ hw₀ne (x - w)).mp h0 with ⟨k, hkp, hkw⟩
          refine ⟨k, hkp, ?_⟩
          rw [← hkw, add_sub_cancel]
        · rintro ⟨k, hkp, rfl⟩
          refine ⟨hW.2 w hwW _ (hW.nsmul_mem k hw₀W), ?_⟩
          rw [hψ_add.eval_add hp, elemAddPoly_eval_natCast_mul hp w₀ k, add_zero]
      have hshift_inj : ∀ w : F,
          Set.InjOn (fun k : ℕ => w + (k : F) * w₀) (Finset.range p : Set ℕ) := by
        intro w a ha b hb hab
        dsimp only at hab
        have hab' : (a : F) * w₀ = (b : F) * w₀ := add_left_cancel hab
        have hsub : ((a : F) - (b : F)) * w₀ = 0 := by rw [sub_mul, hab', sub_self]
        have heq : (a : F) = (b : F) := sub_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_right hw₀ne)
        exact natCast_inj_on_range (Finset.mem_range.mp ha) (Finset.mem_range.mp hb) heq
      have hcard_fiber : ∀ u ∈ W', (W.filter (fun x => ψ.eval x = u)).card = p := by
        intro u hu
        rcases hfiber u hu with ⟨w, _, _, hfeq⟩
        rw [hfeq, Finset.card_image_of_injOn (hshift_inj w), Finset.card_range]
      have hcard_mul : W.card = p * W'.card := by
        have hpart := Finset.card_eq_sum_card_fiberwise (f := fun x => ψ.eval x) (s := W) (t := W')
          (fun x hx => Finset.mem_image_of_mem _ hx)
        rw [hpart, Finset.sum_congr rfl (fun u hu => hcard_fiber u hu), Finset.sum_const,
          smul_eq_mul, mul_comm]
      have hW'_lt : W'.card < n := by
        have hp2 := hp.two_le
        have hW'_pos : 0 < W'.card := Finset.card_pos.mpr ⟨0, hW'_sub.1⟩
        nlinarith
      obtain ⟨hadd', d', hd'⟩ := ih W'.card hW'_lt W' rfl hW'_sub
      have hcomp_eq : addPoly W = (addPoly W').comp ψ := by
        rw [addPoly, ← Finset.prod_fiberwise_of_maps_to (g := fun x => ψ.eval x) (t := W')
          (fun x hx => Finset.mem_image_of_mem _ hx)]
        rw [addPoly, Polynomial.prod_comp]
        refine Finset.prod_congr rfl fun u hu => ?_
        rcases hfiber u hu with ⟨w, _, rfl, hfeq⟩
        rw [hfeq, Finset.prod_image (hshift_inj w)]
        rw [Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp]
        have hshift : ψ.comp (Polynomial.X - Polynomial.C w) = ψ - Polynomial.C (ψ.eval w) := by
          have h1 := hψ_add.aeval_sub hp (Polynomial.X : Polynomial F) (Polynomial.C w)
          have haC : Polynomial.aeval (Polynomial.C w) ψ = Polynomial.C (ψ.eval w) := by
            simpa using aeval_C_eq_C_eval_alg (R := F) ψ w
          rw [aeval_poly_eq_comp, aeval_poly_eq_comp, Polynomial.comp_X, haC] at h1
          exact h1
        rw [← hshift]
        change ∏ k ∈ Finset.range p, (Polynomial.X - Polynomial.C (w + (k : F) * w₀)) =
          (elemAddPoly p w₀).comp (Polynomial.X - Polynomial.C w)
        rw [elemAddPoly_eq_prod hp w₀ hw₀ne, Polynomial.prod_comp]
        refine Finset.prod_congr rfl fun k _ => ?_
        rw [Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp, map_add, sub_add_eq_sub_sub]
      refine ⟨?_, d' + 1, ?_⟩
      · rw [hcomp_eq]
        exact hadd'.comp hp hψ_add
      · rw [hcard_mul, hd', pow_succ']

lemma addPoly_isAddPoly {p : ℕ} (hp : p.Prime) [CharP F p] {W : Finset F}
    (hW : IsFinAddSubgroup W) : IsAddPoly p (addPoly W) :=
  (addPoly_spec_aux p hp W.card W rfl hW).1

lemma card_finAddSubgroup_eq_pow {p : ℕ} (hp : p.Prime) [CharP F p] {W : Finset F}
    (hW : IsFinAddSubgroup W) : ∃ d : ℕ, W.card = p ^ d :=
  (addPoly_spec_aux p hp W.card W rfl hW).2

lemma addPoly_coeff_one_ne_zero {p : ℕ} (hp : p.Prime) [CharP F p] {W : Finset F}
    (hW : IsFinAddSubgroup W) : (addPoly W).coeff 1 ≠ 0 := by
  classical
  have hfact : addPoly W = Polynomial.X * ∏ w ∈ W.erase 0, (Polynomial.X - Polynomial.C w) := by
    rw [addPoly, ← Finset.mul_prod_erase W _ hW.1]
    simp
  have hderiv := congrArg Polynomial.derivative hfact
  rw [(addPoly_isAddPoly hp hW).derivative_eq hp, Polynomial.derivative_mul,
    Polynomial.derivative_X, one_mul] at hderiv
  have hev := congrArg (Polynomial.eval 0) hderiv
  simp only [Polynomial.eval_C, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X,
    zero_mul, add_zero, Polynomial.eval_prod, Polynomial.eval_sub, zero_sub] at hev
  rw [hev]
  exact Finset.prod_ne_zero_iff.mpr fun w hw => neg_ne_zero.mpr (Finset.ne_of_mem_erase hw)

/-- Moore interpolation: any additive map on a finite additive subgroup `W ⊆ F` is interpolated
    by an additive `p`-polynomial of degree `< W.card`. -/
lemma exists_moore_interp_aux (p : ℕ) (hp : p.Prime) [CharP F p] :
    ∀ (n : ℕ) (W : Finset F), W.card = n → IsFinAddSubgroup W →
      ∀ (φ : F → F), (∀ a ∈ W, ∀ b ∈ W, φ (a + b) = φ a + φ b) →
        ∃ q : Polynomial F, IsAddPoly p q ∧ (q = 0 ∨ q.natDegree < W.card) ∧
          ∀ w ∈ W, q.eval w = φ w := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro W hcard hW φ hφ
    have hφ0 : φ 0 = 0 := by
      have h := hφ 0 hW.1 0 hW.1
      rw [add_zero] at h
      calc φ 0 = φ 0 + φ 0 - φ 0 := by ring
        _ = φ 0 - φ 0 := by rw [← h]
        _ = 0 := sub_self _
    by_cases h1 : W.card ≤ 1
    · have hW0 : W = {0} := by
        apply Finset.eq_singleton_iff_unique_mem.mpr
        refine ⟨hW.1, fun x hx => ?_⟩
        by_contra hx0
        have hsub : ({0, x} : Finset F) ⊆ W := by
          intro y hy
          simp only [Finset.mem_insert, Finset.mem_singleton] at hy
          rcases hy with rfl | rfl
          · exact hW.1
          · exact hx
        have hc2 : 2 ≤ W.card := by
          have := Finset.card_le_card hsub
          rw [Finset.card_pair (Ne.symm hx0)] at this
          exact this
        omega
      refine ⟨0, IsAddPoly.zero p, Or.inl rfl, fun w hw => ?_⟩
      rw [hW0, Finset.mem_singleton] at hw
      rw [hw, Polynomial.eval_zero, hφ0]
    · have hex : ∃ w₀ ∈ W, w₀ ≠ 0 := by
        by_contra h
        push Not at h
        have hsub : W ⊆ {0} := fun x hx => Finset.mem_singleton.mpr (h x hx)
        have := Finset.card_le_card hsub
        simp at this
        omega
      rcases hex with ⟨w₀, hw₀W, hw₀ne⟩
      let c : F := φ w₀ * w₀⁻¹
      let φ₁ : F → F := fun w => φ w - c * w
      have hφ₁_add : ∀ a ∈ W, ∀ b ∈ W, φ₁ (a + b) = φ₁ a + φ₁ b := by
        intro a ha b hb
        simp only [φ₁, hφ a ha b hb]
        ring
      have hφ₁_w0 : φ₁ w₀ = 0 := by
        simp only [φ₁, c, mul_assoc, inv_mul_cancel₀ hw₀ne, mul_one, sub_self]
      have hφ₁_nsmul : ∀ k : ℕ, φ₁ ((k : F) * w₀) = 0 := by
        intro k
        induction k with
        | zero => simp [φ₁, hφ0]
        | succ k ihk =>
          rw [Nat.cast_succ, add_mul, one_mul,
            hφ₁_add _ (hW.nsmul_mem k hw₀W) _ hw₀W, ihk, hφ₁_w0, add_zero]
      let ψ : Polynomial F := elemAddPoly p w₀
      have hψ_add : IsAddPoly p ψ := elemAddPoly_isAddPoly p w₀
      let W' : Finset F := W.image (fun w => ψ.eval w)
      have hW'_sub : IsFinAddSubgroup W' := by
        refine ⟨Finset.mem_image.mpr ⟨0, hW.1, hψ_add.eval_zero hp⟩, ?_⟩
        intro a ha b hb
        rcases Finset.mem_image.mp ha with ⟨wa, hwa, rfl⟩
        rcases Finset.mem_image.mp hb with ⟨wb, hwb, rfl⟩
        exact Finset.mem_image.mpr ⟨wa + wb, hW.2 wa hwa wb hwb, hψ_add.eval_add hp wa wb⟩
      have hφ₁_well : ∀ x ∈ W, ∀ y ∈ W, ψ.eval x = ψ.eval y → φ₁ x = φ₁ y := by
        intro x hx y hy hxy
        have h0 : ψ.eval (x - y) = 0 := by rw [hψ_add.eval_sub hp, hxy, sub_self]
        rcases (elemAddPoly_eval_eq_zero_iff hp w₀ hw₀ne (x - y)).mp h0 with ⟨k, _, hkw⟩
        have hxeq : x = y + (k : F) * w₀ := by rw [← hkw, add_sub_cancel]
        rw [hxeq, hφ₁_add y hy _ (hW.nsmul_mem k hw₀W), hφ₁_nsmul k, add_zero]
      let φ' : F → F := fun u =>
        if hu : u ∈ W' then φ₁ (Classical.choose (Finset.mem_image.mp hu)) else 0
      have hφ'_eval : ∀ w ∈ W, φ' (ψ.eval w) = φ₁ w := by
        intro w hw
        have hu : ψ.eval w ∈ W' := Finset.mem_image_of_mem _ hw
        simp only [φ', hu, ↓reduceDIte]
        have hspec := Classical.choose_spec (Finset.mem_image.mp hu)
        exact hφ₁_well _ hspec.1 w hw hspec.2
      have hφ'_add : ∀ a ∈ W', ∀ b ∈ W', φ' (a + b) = φ' a + φ' b := by
        intro a ha b hb
        rcases Finset.mem_image.mp ha with ⟨wa, hwa, rfl⟩
        rcases Finset.mem_image.mp hb with ⟨wb, hwb, rfl⟩
        rw [← hψ_add.eval_add hp wa wb, hφ'_eval _ (hW.2 wa hwa wb hwb),
          hφ'_eval wa hwa, hφ'_eval wb hwb, hφ₁_add wa hwa wb hwb]
      have hcard_mul : W.card = p * W'.card := by
        have hfiber : ∀ u ∈ W', (W.filter (fun x => ψ.eval x = u)).card = p := by
          intro u hu
          rcases Finset.mem_image.mp hu with ⟨w, hwW, rfl⟩
          have hfeq : W.filter (fun x => ψ.eval x = ψ.eval w) =
              (Finset.range p).image (fun k : ℕ => w + (k : F) * w₀) := by
            ext x
            simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_range]
            constructor
            · rintro ⟨hxW, hxψ⟩
              have h0 : ψ.eval (x - w) = 0 := by rw [hψ_add.eval_sub hp, hxψ, sub_self]
              rcases (elemAddPoly_eval_eq_zero_iff hp w₀ hw₀ne (x - w)).mp h0 with ⟨k, hkp, hkw⟩
              exact ⟨k, hkp, by rw [← hkw, add_sub_cancel]⟩
            · rintro ⟨k, _, rfl⟩
              refine ⟨hW.2 w hwW _ (hW.nsmul_mem k hw₀W), ?_⟩
              rw [hψ_add.eval_add hp, elemAddPoly_eval_natCast_mul hp w₀ k, add_zero]
          rw [hfeq, Finset.card_image_of_injOn, Finset.card_range]
          intro a ha b hb hab
          dsimp only at hab
          have hab' : (a : F) * w₀ = (b : F) * w₀ := add_left_cancel hab
          have hsub : ((a : F) - (b : F)) * w₀ = 0 := by rw [sub_mul, hab', sub_self]
          have heq : (a : F) = (b : F) := sub_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_right hw₀ne)
          exact natCast_inj_on_range (Finset.mem_range.mp ha) (Finset.mem_range.mp hb) heq
        have hpart := Finset.card_eq_sum_card_fiberwise (f := fun x => ψ.eval x) (s := W) (t := W')
          (fun x hx => Finset.mem_image_of_mem _ hx)
        rw [hpart, Finset.sum_congr rfl (fun u hu => hfiber u hu), Finset.sum_const,
          smul_eq_mul, mul_comm]
      have hW'_pos : 0 < W'.card := Finset.card_pos.mpr ⟨0, hW'_sub.1⟩
      have hW'_lt : W'.card < n := by
        have hp2 := hp.two_le
        nlinarith
      obtain ⟨q', hq'_add, hq'_deg, hq'_eval⟩ :=
        ih W'.card hW'_lt W' rfl hW'_sub φ' hφ'_add
      let q : Polynomial F := q'.comp ψ + Polynomial.C c * Polynomial.X
      refine ⟨q, (hq'_add.comp hp hψ_add).add ((IsAddPoly.X p).smul c), ?_, ?_⟩
      · right
        have hdeg_lin : (Polynomial.C c * Polynomial.X).natDegree < W.card := by
          have hle : (Polynomial.C c * Polynomial.X).natDegree ≤ 1 :=
            (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
          have hp2 := hp.two_le
          nlinarith
        have hdeg_comp : (q'.comp ψ).natDegree < W.card := by
          rcases hq'_deg with rfl | hlt
          · simp only [Polynomial.zero_comp, Polynomial.natDegree_zero]
            have := hp.pos
            nlinarith
          · rw [Polynomial.natDegree_comp, elemAddPoly_natDegree hp w₀, hcard_mul]
            have hle : q'.natDegree + 1 ≤ W'.card := hlt
            have hp_pos := hp.pos
            nlinarith
        exact (Polynomial.natDegree_add_le _ _).trans_lt (max_lt hdeg_comp hdeg_lin)
      · intro w hw
        simp only [q, Polynomial.eval_add, Polynomial.eval_comp, Polynomial.eval_mul,
          Polynomial.eval_C, Polynomial.eval_X]
        rw [hq'_eval _ (Finset.mem_image_of_mem _ hw), hφ'_eval w hw]
        simp only [φ₁]
        ring

lemma exists_moore_interp {p : ℕ} (hp : p.Prime) [CharP F p] {W : Finset F}
    (hW : IsFinAddSubgroup W) (φ : F → F) (hφ : ∀ a ∈ W, ∀ b ∈ W, φ (a + b) = φ a + φ b) :
    ∃ q : Polynomial F, IsAddPoly p q ∧ (q = 0 ∨ q.natDegree < W.card) ∧
      ∀ w ∈ W, q.eval w = φ w :=
  exists_moore_interp_aux p hp W.card W rfl hW φ hφ

/-- Power-sum identity over a finite additive subgroup `W ⊆ F`:
    `∑_{w ∈ W} (x + w)^{|W| - 1} = (addPoly W).coeff 1` in any commutative `F`-algebra. -/
lemma sum_pow_card_sub_one_eq_coeff_one {p : ℕ} (hp : p.Prime) [CharP F p] {W : Finset F}
    (hW : IsFinAddSubgroup W) :
    ∑ w ∈ W, w ^ (W.card - 1) = (addPoly W).coeff 1 := by
  classical
  let a₀ : F := (addPoly W).coeff 1
  have ha₀ : a₀ ≠ 0 := addPoly_coeff_one_ne_zero hp hW
  let g : F → Polynomial F := fun w => ∏ u ∈ W.erase w, (Polynomial.X - Polynomial.C u)
  have hg_eval_self : ∀ w ∈ W, (g w).eval w = a₀ := by
    intro w hw
    have hfact : addPoly W = (Polynomial.X - Polynomial.C w) * g w := by
      rw [addPoly, ← Finset.mul_prod_erase W _ hw]
    have hderiv := congrArg Polynomial.derivative hfact
    rw [(addPoly_isAddPoly hp hW).derivative_eq hp, Polynomial.derivative_mul,
      Polynomial.derivative_sub, Polynomial.derivative_X, Polynomial.derivative_C,
      sub_zero, one_mul] at hderiv
    have hev := congrArg (Polynomial.eval w) hderiv
    simp only [Polynomial.eval_C, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub,
      Polynomial.eval_X, sub_self, zero_mul, add_zero] at hev
    exact hev.symm
  have hg_eval_ne : ∀ w ∈ W, ∀ u ∈ W, u ≠ w → (g w).eval u = 0 := by
    intro w _ u hu hne
    rw [Polynomial.eval_prod, Finset.prod_eq_zero_iff]
    exact ⟨u, Finset.mem_erase.mpr ⟨hne, hu⟩, by simp⟩
  have hg_monic : ∀ w ∈ W, (g w).Monic := fun w _ =>
    Polynomial.monic_prod_of_monic _ _ fun u _ => Polynomial.monic_X_sub_C u
  have hg_deg : ∀ w ∈ W, (g w).natDegree = W.card - 1 := by
    intro w hw
    rw [Polynomial.natDegree_prod_of_monic _ _ (fun u _ => Polynomial.monic_X_sub_C u)]
    simp [Finset.card_erase_of_mem hw]
  let L : Polynomial F := ∑ w ∈ W, Polynomial.C (w ^ (W.card - 1) * a₀⁻¹) * g w
  have hL_deg : L.natDegree < W.card := by
    have hWpos : 0 < W.card := Finset.card_pos.mpr ⟨0, hW.1⟩
    have hle : L.natDegree ≤ W.card - 1 := by
      refine natDegree_finset_sum_le W _ (W.card - 1) fun w hw => ?_
      exact (Polynomial.natDegree_C_mul_le _ _).trans (by rw [hg_deg w hw])
    omega
  have hX_deg : (Polynomial.X ^ (W.card - 1) : Polynomial F).natDegree < W.card := by
    rw [Polynomial.natDegree_X_pow]
    have hWpos : 0 < W.card := Finset.card_pos.mpr ⟨0, hW.1⟩
    omega
  have hdiff_eq : Polynomial.X ^ (W.card - 1) - L = 0 := by
    apply poly_eq_zero_of_eval_eq_zero_on_finset W
    · exact (Polynomial.natDegree_sub_le _ _).trans_lt (max_lt hX_deg hL_deg)
    · intro u hu
      rw [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, eval_finset_sum]
      rw [Finset.sum_eq_single u]
      · rw [Polynomial.eval_mul, Polynomial.eval_C, hg_eval_self u hu, mul_assoc,
          inv_mul_cancel₀ ha₀, mul_one, sub_self]
      · intro w hw hne
        rw [Polynomial.eval_mul, Polynomial.eval_C, hg_eval_ne w hw u hu (Ne.symm hne), mul_zero]
      · intro hnu; exact absurd hu hnu
  have hLeq : L = Polynomial.X ^ (W.card - 1) := (sub_eq_zero.mp hdiff_eq).symm
  have hcoeff := congrArg (fun P : Polynomial F => P.coeff (W.card - 1)) hLeq
  rw [Polynomial.coeff_X_pow_self, coeff_finset_sum] at hcoeff
  have hsum : ∑ w ∈ W, (Polynomial.C (w ^ (W.card - 1) * a₀⁻¹) * g w).coeff (W.card - 1) =
      (∑ w ∈ W, w ^ (W.card - 1)) * a₀⁻¹ := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun w hw => ?_
    rw [Polynomial.coeff_C_mul, ← hg_deg w hw, ← Polynomial.leadingCoeff,
      (hg_monic w hw).leadingCoeff, mul_one]
  rw [hsum] at hcoeff
  calc ∑ w ∈ W, w ^ (W.card - 1)
      = ((∑ w ∈ W, w ^ (W.card - 1)) * a₀⁻¹) * a₀ := by
          rw [mul_assoc, inv_mul_cancel₀ ha₀, mul_one]
    _ = 1 * a₀ := by rw [hcoeff]
    _ = a₀ := one_mul a₀

lemma sum_add_pow_card_sub_one_poly {p : ℕ} (hp : p.Prime) [CharP F p] {W : Finset F}
    (hW : IsFinAddSubgroup W) :
    ∑ w ∈ W, (Polynomial.X + Polynomial.C w) ^ (W.card - 1) =
      Polynomial.C ((addPoly W).coeff 1) := by
  let S : Polynomial F := ∑ w ∈ W, (Polynomial.X + Polynomial.C w) ^ (W.card - 1)
  have hWpos : 0 < W.card := Finset.card_pos.mpr ⟨0, hW.1⟩
  have hS_deg : S.natDegree < W.card := by
    have hle : S.natDegree ≤ W.card - 1 := by
      refine natDegree_finset_sum_le W _ (W.card - 1) fun w _ => ?_
      refine (Polynomial.natDegree_pow_le).trans ?_
      have h1 : (Polynomial.X + Polynomial.C w).natDegree ≤ 1 :=
        (Polynomial.natDegree_add_le _ _).trans (by simp)
      nlinarith
    omega
  have hdiff : S - Polynomial.C ((addPoly W).coeff 1) = 0 := by
    apply poly_eq_zero_of_eval_eq_zero_on_finset W
    · refine (Polynomial.natDegree_sub_le _ _).trans_lt (max_lt hS_deg ?_)
      rw [Polynomial.natDegree_C]; exact hWpos
    · intro u hu
      rw [Polynomial.eval_sub, Polynomial.eval_C, eval_finset_sum]
      have hbij : ∑ w ∈ W, ((Polynomial.X + Polynomial.C w) ^ (W.card - 1)).eval u =
          ∑ w ∈ W, w ^ (W.card - 1) := by
        refine Finset.sum_bij (fun w _ => u + w) ?_ ?_ ?_ ?_
        · intro w hw; exact hW.2 u hu w hw
        · intro a _ b _ hab; exact add_left_cancel hab
        · intro b hb
          refine ⟨b - u, hW.sub_mem hp hb hu, add_sub_cancel u b⟩
        · intro w _
          simp only [Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
      rw [hbij, sum_pow_card_sub_one_eq_coeff_one hp hW, sub_self]
  exact sub_eq_zero.mp hdiff

lemma sum_add_pow_card_sub_one_alg {A : Type*} [CommRing A] [Algebra F A]
    {p : ℕ} (hp : p.Prime) [CharP F p] {W : Finset F} (hW : IsFinAddSubgroup W) (x : A) :
    ∑ w ∈ W, (x + algebraMap F A w) ^ (W.card - 1) =
      algebraMap F A ((addPoly W).coeff 1) := by
  have h := congrArg (Polynomial.aeval x) (sum_add_pow_card_sub_one_poly hp hW)
  simpa using h

/-- Univariate invariant ring under additive translations `X ↦ X + w` (`w ∈ W`) over any
    integral domain `F`-algebra `R`: every invariant polynomial is a polynomial in `addPoly W`. -/
lemma univar_invariants_of_finAddSubgroup {R : Type*} [CommRing R] [IsDomain R] [Algebra F R]
    {p : ℕ} (hp : p.Prime) [CharP F p] {W : Finset F} (hW : IsFinAddSubgroup W) :
    ∀ (n : ℕ) (P : Polynomial R), P.natDegree ≤ n →
      (∀ w ∈ W, P.comp (Polynomial.X + Polynomial.C (algebraMap F R w)) = P) →
      ∃ Q : Polynomial R, P = Q.comp ((addPoly W).map (algebraMap F R)) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro P hPn hPinv
    let fR : Polynomial R := (addPoly W).map (algebraMap F R)
    have hfR_monic : fR.Monic := (addPoly_monic W).map (algebraMap F R)
    have hfR_deg : fR.natDegree = W.card := by
      rw [Polynomial.natDegree_map_eq_of_injective (RingHom.injective (algebraMap F R)),
        addPoly_natDegree]
    have hfR_inv : ∀ w ∈ W, fR.comp (Polynomial.X + Polynomial.C (algebraMap F R w)) = fR := by
      intro w hw
      have hadd := addPoly_isAddPoly hp hW
      have h1 := hadd.aeval_add hp (Polynomial.X : Polynomial R) (Polynomial.C (algebraMap F R w))
      rw [aeval_eq_map_comp, aeval_eq_map_comp, Polynomial.comp_X,
        aeval_C_eq_C_eval_alg, (addPoly_eval_eq_zero_iff W w).mpr hw,
        map_zero, map_zero, add_zero] at h1
      exact h1
    let r : Polynomial R := P %ₘ fR
    let q : Polynomial R := P /ₘ fR
    have hdiv : r + fR * q = P := Polynomial.modByMonic_add_div P fR
    have hr_deg : r.degree < fR.degree := Polynomial.degree_modByMonic_lt P hfR_monic
    have hshift_deg : ∀ (A : Polynomial R) (c : R),
        (A.comp (Polynomial.X + Polynomial.C c)).degree ≤ A.degree := by
      intro A c
      by_cases hA : A = 0
      · simp [hA]
      · rw [Polynomial.degree_eq_natDegree hA]
        have hle : (A.comp (Polynomial.X + Polynomial.C c)).natDegree ≤ A.natDegree := by
          rw [Polynomial.natDegree_comp]
          have h1 : (Polynomial.X + Polynomial.C c).natDegree ≤ 1 :=
            (Polynomial.natDegree_add_le _ _).trans (by simp)
          nlinarith
        exact Polynomial.degree_le_natDegree.trans (WithBot.coe_le_coe.mpr hle)
    have hqr_inv : ∀ w ∈ W,
        r.comp (Polynomial.X + Polynomial.C (algebraMap F R w)) = r ∧
        q.comp (Polynomial.X + Polynomial.C (algebraMap F R w)) = q := by
      intro w hw
      have hP' := hPinv w hw
      rw [← hdiv, Polynomial.add_comp, Polynomial.mul_comp, hfR_inv w hw] at hP'
      have hsub : r.comp (Polynomial.X + Polynomial.C (algebraMap F R w)) - r =
          fR * (q - q.comp (Polynomial.X + Polynomial.C (algebraMap F R w))) := by
        calc r.comp (Polynomial.X + Polynomial.C (algebraMap F R w)) - r
            = (r.comp (Polynomial.X + Polynomial.C (algebraMap F R w)) +
                fR * q.comp (Polynomial.X + Polynomial.C (algebraMap F R w))) - r -
                fR * q.comp (Polynomial.X + Polynomial.C (algebraMap F R w)) := by ring
          _ = (r + fR * q) - r -
                fR * q.comp (Polynomial.X + Polynomial.C (algebraMap F R w)) := by rw [hP']
          _ = fR * (q - q.comp (Polynomial.X + Polynomial.C (algebraMap F R w))) := by ring
      have hdeg_lhs : (r.comp (Polynomial.X + Polynomial.C (algebraMap F R w)) - r).degree <
          fR.degree := by
        refine (Polynomial.degree_sub_le _ _).trans_lt (max_lt ?_ hr_deg)
        exact (hshift_deg r _).trans_lt hr_deg
      have hqeq : q - q.comp (Polynomial.X + Polynomial.C (algebraMap F R w)) = 0 := by
        by_contra hne
        have hdeg_rhs : fR.degree ≤
            (fR * (q - q.comp (Polynomial.X + Polynomial.C (algebraMap F R w)))).degree := by
          rw [Polynomial.degree_mul]
          have h0 : (0 : WithBot ℕ) ≤
              (q - q.comp (Polynomial.X + Polynomial.C (algebraMap F R w))).degree :=
            Polynomial.zero_le_degree_iff.mpr hne
          calc fR.degree = fR.degree + 0 := (add_zero _).symm
            _ ≤ fR.degree + _ := add_le_add le_rfl h0
        rw [← hsub] at hdeg_rhs
        exact not_lt_of_ge hdeg_rhs hdeg_lhs
      have hq' : q.comp (Polynomial.X + Polynomial.C (algebraMap F R w)) = q :=
        (sub_eq_zero.mp hqeq).symm
      rw [hqeq, mul_zero] at hsub
      exact ⟨sub_eq_zero.mp hsub, hq'⟩
    have hr_const : r = Polynomial.C (r.eval 0) := by
      classical
      let sR : Finset R := W.image (algebraMap F R)
      have hsR_card : sR.card = W.card :=
        Finset.card_image_of_injective W (RingHom.injective (algebraMap F R))
      have hr_natDeg : r.natDegree < sR.card := by
        rw [hsR_card, ← hfR_deg]
        by_cases hr0 : r = 0
        · rw [hr0, Polynomial.natDegree_zero, hfR_deg]
          exact Finset.card_pos.mpr ⟨0, hW.1⟩
        · have hfR0 : fR ≠ 0 := hfR_monic.ne_zero
          rw [Polynomial.degree_eq_natDegree hr0, Polynomial.degree_eq_natDegree hfR0] at hr_deg
          exact WithBot.coe_lt_coe.mp hr_deg
      have hdiff : r - Polynomial.C (r.eval 0) = 0 := by
        apply poly_eq_zero_of_eval_eq_zero_on_finset sR
        · refine (Polynomial.natDegree_sub_le _ _).trans_lt (max_lt hr_natDeg ?_)
          rw [Polynomial.natDegree_C, hsR_card]
          exact Finset.card_pos.mpr ⟨0, hW.1⟩
        · intro a ha
          rcases Finset.mem_image.mp ha with ⟨w, hw, rfl⟩
          rw [Polynomial.eval_sub, Polynomial.eval_C]
          have h := congrArg (Polynomial.eval 0) (hqr_inv w hw).1
          simp only [Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X,
            Polynomial.eval_C, zero_add] at h
          rw [h, sub_self]
      exact sub_eq_zero.mp hdiff
    by_cases hq0 : q = 0
    · refine ⟨Polynomial.C (r.eval 0), ?_⟩
      rw [Polynomial.C_comp, ← hr_const, ← hdiv, hq0, mul_zero, add_zero]
    · have hWpos : 0 < W.card := Finset.card_pos.mpr ⟨0, hW.1⟩
      have hP_deg : P.natDegree = W.card + q.natDegree := by
        rw [← hdiv]
        have hlt : r.degree < (fR * q).degree := by
          have h0 : (0 : WithBot ℕ) ≤ q.degree := Polynomial.zero_le_degree_iff.mpr hq0
          calc r.degree < fR.degree := hr_deg
            _ = fR.degree + 0 := (add_zero _).symm
            _ ≤ fR.degree + q.degree := add_le_add le_rfl h0
            _ = (fR * q).degree := (Polynomial.degree_mul).symm
        have hne : fR * q ≠ 0 := mul_ne_zero hfR_monic.ne_zero hq0
        have hr_lt_nat : r.natDegree < (fR * q).natDegree := by
          by_cases hr0 : r = 0
          · rw [hr0, Polynomial.natDegree_zero, hfR_monic.natDegree_mul' hq0, hfR_deg]
            omega
          · rw [Polynomial.degree_eq_natDegree hr0, Polynomial.degree_eq_natDegree hne] at hlt
            exact WithBot.coe_lt_coe.mp hlt
        rw [Polynomial.natDegree_add_eq_right_of_natDegree_lt hr_lt_nat,
          hfR_monic.natDegree_mul' hq0, hfR_deg]
      have hq_lt : q.natDegree < n := by omega
      obtain ⟨Q₁, hQ₁⟩ := ih q.natDegree hq_lt q le_rfl (fun w hw => (hqr_inv w hw).2)
      refine ⟨Polynomial.C (r.eval 0) + Polynomial.X * Q₁, ?_⟩
      rw [Polynomial.add_comp, Polynomial.C_comp, Polynomial.mul_comp, Polynomial.X_comp,
        ← hQ₁, ← hr_const]
      exact hdiv.symm

end AdditivePolys


/- Section 3: Homogenization, Dehomogenization, Case 2, Case 1 (Popov Form), and Case 3 Reduction -/

section HomogenizationAndCases

variable {F : Type} [Field F]

/-! Part 3A: Polynomial ring equivalences and Homogenization / Dehomogenization -/

def polyCompAlgHom {R : Type*} [CommRing R] [Algebra F R] (f : R →ₐ[F] R)
    (q : Polynomial R) : Polynomial R →ₐ[F] Polynomial R :=
  { toRingHom := Polynomial.eval₂RingHom (Polynomial.C.comp f.toRingHom) q
    commutes' := fun r => by
      change Polynomial.eval₂ (Polynomial.C.comp f.toRingHom) q (Polynomial.C (algebraMap F R r)) =
        Polynomial.C (algebraMap F R r)
      rw [Polynomial.eval₂_C, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        f.commutes] }

lemma polyCompAlgHom_X {R : Type*} [CommRing R] [Algebra F R] (f : R →ₐ[F] R) (q : Polynomial R) :
    polyCompAlgHom f q Polynomial.X = q :=
  Polynomial.eval₂_X _ _

lemma polyCompAlgHom_C {R : Type*} [CommRing R] [Algebra F R] (f : R →ₐ[F] R) (q : Polynomial R)
    (r : R) : polyCompAlgHom f q (Polynomial.C r) = Polynomial.C (f r) :=
  Polynomial.eval₂_C _ _

lemma polyCompAlgHom_apply {R : Type*} [CommRing R] [Algebra F R] (f : R →ₐ[F] R)
    (q P : Polynomial R) : polyCompAlgHom f q P = (P.map f.toRingHom).comp q := by
  induction P using Polynomial.induction_on' with
  | add p₁ p₂ ih₁ ih₂ =>
    rw [map_add, Polynomial.map_add, Polynomial.add_comp, ih₁, ih₂]
  | monomial n c =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, polyCompAlgHom_C, polyCompAlgHom_X,
      Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X,
      Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp]
    rfl

lemma polyCompAlgHom_id_apply {R : Type*} [CommRing R] [Algebra F R] (q P : Polynomial R) :
    polyCompAlgHom (AlgHom.id F R) q P = P.comp q := by
  rw [polyCompAlgHom_apply]
  change (P.map (RingHom.id R)).comp q = P.comp q
  rw [Polynomial.map_id]

def mv3ToPolyMv2 : MvPolynomial (Fin 3) F ≃ₐ[F] Polynomial (MvPolynomial (Fin 2) F) :=
  AlgEquiv.ofAlgHom
    (MvPolynomial.aeval fun i : Fin 3 =>
      match i with
      | ⟨0, _⟩ => Polynomial.X
      | ⟨1, _⟩ => Polynomial.C (MvPolynomial.X 0)
      | ⟨2, _⟩ => Polynomial.C (MvPolynomial.X 1))
    { toRingHom := Polynomial.eval₂RingHom
        ((MvPolynomial.aeval fun i : Fin 2 =>
          match i with
          | ⟨0, _⟩ => (MvPolynomial.X 1 : MvPolynomial (Fin 3) F)
          | ⟨1, _⟩ => MvPolynomial.X 2).toRingHom)
        (MvPolynomial.X 0)
      commutes' := fun r => by
        change Polynomial.eval₂ _ _ (Polynomial.C (MvPolynomial.C r)) = MvPolynomial.C r
        simp }
    (by
      apply Polynomial.algHom_ext'
      · apply MvPolynomial.algHom_ext
        intro i
        fin_cases i <;> simp [AlgHom.comp_apply]
      · simp [AlgHom.comp_apply])
    (by
      apply MvPolynomial.algHom_ext
      intro i
      fin_cases i <;> simp [AlgHom.comp_apply])

def mv2ToPolyPoly : MvPolynomial (Fin 2) F ≃ₐ[F] Polynomial (Polynomial F) :=
  AlgEquiv.ofAlgHom
    (MvPolynomial.aeval fun i : Fin 2 =>
      match i with
      | ⟨0, _⟩ => Polynomial.X
      | ⟨1, _⟩ => Polynomial.C Polynomial.X)
    { toRingHom := Polynomial.eval₂RingHom
        ((Polynomial.aeval (MvPolynomial.X 1 : MvPolynomial (Fin 2) F)).toRingHom)
        (MvPolynomial.X 0)
      commutes' := fun r => by
        change Polynomial.eval₂ _ _ (Polynomial.C (Polynomial.C r)) = MvPolynomial.C r
        simp }
    (by
      apply Polynomial.algHom_ext'
      · apply Polynomial.algHom_ext
        simp [AlgHom.comp_apply]
      · simp [AlgHom.comp_apply])
    (by
      apply MvPolynomial.algHom_ext
      intro i
      fin_cases i <;> simp [AlgHom.comp_apply])

lemma mv3ToPolyMv2_C (r : F) : mv3ToPolyMv2 (MvPolynomial.C r : MvPolynomial (Fin 3) F) =
    Polynomial.C (MvPolynomial.C r) := by
  simp [mv3ToPolyMv2]

lemma mv3ToPolyMv2_X0 : mv3ToPolyMv2 (MvPolynomial.X 0 : MvPolynomial (Fin 3) F) = Polynomial.X := by
  simp [mv3ToPolyMv2]

lemma mv3ToPolyMv2_X1 : mv3ToPolyMv2 (MvPolynomial.X 1 : MvPolynomial (Fin 3) F) =
    Polynomial.C (MvPolynomial.X 0) := by
  simp [mv3ToPolyMv2]

lemma mv3ToPolyMv2_X2 : mv3ToPolyMv2 (MvPolynomial.X 2 : MvPolynomial (Fin 3) F) =
    Polynomial.C (MvPolynomial.X 1) := by
  simp [mv3ToPolyMv2]

lemma mv2ToPolyPoly_X0 : mv2ToPolyPoly (MvPolynomial.X 0 : MvPolynomial (Fin 2) F) = Polynomial.X := by
  simp [mv2ToPolyPoly]

lemma mv2ToPolyPoly_X1 : mv2ToPolyPoly (MvPolynomial.X 1 : MvPolynomial (Fin 2) F) =
    Polynomial.C Polynomial.X := by
  simp [mv2ToPolyPoly]

lemma mv2ToPolyPoly_symm_X :
    mv2ToPolyPoly.symm (Polynomial.X : Polynomial (Polynomial F)) = MvPolynomial.X 0 := by
  apply mv2ToPolyPoly.injective
  rw [mv2ToPolyPoly.apply_symm_apply, mv2ToPolyPoly_X0]

lemma mv2ToPolyPoly_symm_C_X :
    mv2ToPolyPoly.symm (Polynomial.C Polynomial.X : Polynomial (Polynomial F)) = MvPolynomial.X 1 := by
  apply mv2ToPolyPoly.injective
  rw [mv2ToPolyPoly.apply_symm_apply, mv2ToPolyPoly_X1]

lemma mv2ToPolyPoly_aeval_X0 (L : Polynomial F) :
    mv2ToPolyPoly (Polynomial.aeval (MvPolynomial.X (0 : Fin 2)) L) =
      L.map (algebraMap F (Polynomial F)) := by
  rw [← Polynomial.aeval_algHom_apply, mv2ToPolyPoly_X0, aeval_eq_map_comp, Polynomial.comp_X]

lemma mv2ToPolyPoly_aeval_X1 (L : Polynomial F) :
    mv2ToPolyPoly (Polynomial.aeval (MvPolynomial.X (1 : Fin 2)) L) = Polynomial.C L := by
  rw [← Polynomial.aeval_algHom_apply, mv2ToPolyPoly_X1]
  induction L using Polynomial.induction_on' with
  | add a b iha ihb => rw [map_add, map_add, iha, ihb]
  | monomial n c =>
    rw [Polynomial.aeval_monomial, ← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow]
    rfl

def dehomog : MvPolynomial (Fin 3) F →ₐ[F] MvPolynomial (Fin 2) F :=
  MvPolynomial.aeval fun i : Fin 3 =>
    match i with
    | ⟨0, _⟩ => MvPolynomial.X 0
    | ⟨1, _⟩ => MvPolynomial.X 1
    | ⟨2, _⟩ => 1

def evalX2Zero : MvPolynomial (Fin 3) F →ₐ[F] MvPolynomial (Fin 2) F :=
  MvPolynomial.aeval fun i : Fin 3 =>
    match i with
    | ⟨0, _⟩ => MvPolynomial.X 0
    | ⟨1, _⟩ => MvPolynomial.X 1
    | ⟨2, _⟩ => 0

def liftDeg (D : ℕ) (d : Fin 2 →₀ ℕ) : Fin 3 →₀ ℕ :=
  Finsupp.single 0 (d 0) + Finsupp.single 1 (d 1) + Finsupp.single 2 (D - (d 0 + d 1))

def proj2 (e : Fin 3 →₀ ℕ) : Fin 2 →₀ ℕ :=
  Finsupp.single 0 (e 0) + Finsupp.single 1 (e 1)

lemma liftDeg_apply_0 (D : ℕ) (d : Fin 2 →₀ ℕ) : liftDeg D d 0 = d 0 := by
  simp [liftDeg]

lemma liftDeg_apply_1 (D : ℕ) (d : Fin 2 →₀ ℕ) : liftDeg D d 1 = d 1 := by
  simp [liftDeg]

lemma liftDeg_apply_2 (D : ℕ) (d : Fin 2 →₀ ℕ) : liftDeg D d 2 = D - (d 0 + d 1) := by
  simp [liftDeg]

lemma proj2_apply_0 (e : Fin 3 →₀ ℕ) : proj2 e 0 = e 0 := by
  simp [proj2]

lemma proj2_apply_1 (e : Fin 3 →₀ ℕ) : proj2 e 1 = e 1 := by
  simp [proj2]

lemma proj2_liftDeg (D : ℕ) (d : Fin 2 →₀ ℕ) : proj2 (liftDeg D d) = d := by
  ext i
  fin_cases i
  · change proj2 (liftDeg D d) 0 = d 0; rw [proj2_apply_0, liftDeg_apply_0]
  · change proj2 (liftDeg D d) 1 = d 1; rw [proj2_apply_1, liftDeg_apply_1]

lemma liftDeg_proj2 {D : ℕ} {e : Fin 3 →₀ ℕ} (he : e 0 + e 1 + e 2 = D) :
    liftDeg D (proj2 e) = e := by
  ext i
  fin_cases i
  · change liftDeg D (proj2 e) 0 = e 0; rw [liftDeg_apply_0, proj2_apply_0]
  · change liftDeg D (proj2 e) 1 = e 1; rw [liftDeg_apply_1, proj2_apply_1]
  · change liftDeg D (proj2 e) 2 = e 2
    rw [liftDeg_apply_2, proj2_apply_0, proj2_apply_1]
    omega

lemma finsupp_sum_fin2 (d : Fin 2 →₀ ℕ) : d.sum (fun _ k => k) = d 0 + d 1 := by
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two]

lemma finsupp_sum_fin3 (e : Fin 3 →₀ ℕ) : e.sum (fun _ k => k) = e 0 + e 1 + e 2 := by
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_three]

lemma finsupp_weight_one_eq_sum {σ : Type*} (e : σ →₀ ℕ) :
    Finsupp.weight (1 : σ → ℕ) e = e.sum (fun _ k => k) := by
  simp [Finsupp.weight_apply]

lemma mv_coeff_add {σ : Type*} (p q : MvPolynomial σ F) (m : σ →₀ ℕ) :
    (p + q).coeff m = p.coeff m + q.coeff m := rfl

lemma mv_coeff_zero {σ : Type*} (m : σ →₀ ℕ) :
    (0 : MvPolynomial σ F).coeff m = 0 := rfl

lemma finsupp_weight_fin2 (w : Fin 2 → ℕ) (d : Fin 2 →₀ ℕ) :
    Finsupp.weight w d = d 0 * w 0 + d 1 * w 1 := by
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun i => by simp), Fin.sum_univ_two]
  simp

lemma finsupp_weight_fin3 (w : Fin 3 → ℕ) (e : Fin 3 →₀ ℕ) :
    Finsupp.weight w e = e 0 * w 0 + e 1 * w 1 + e 2 * w 2 := by
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun i => by simp), Fin.sum_univ_three]
  simp

lemma finsupp_degree_eq_sum {σ : Type*} (e : σ →₀ ℕ) :
    Finsupp.degree e = e.sum (fun _ k => k) := rfl

lemma homogComp_eq_self_of_isHomog {σ : Type*} {n : ℕ} {φ : MvPolynomial σ F}
    (h : φ.IsHomogeneous n) : MvPolynomial.homogeneousComponent n φ = φ := by
  ext d
  rw [MvPolynomial.coeff_homogeneousComponent]
  by_cases hd : Finsupp.degree d = n
  · simp [hd]
  · simp only [hd, ↓reduceIte]
    symm
    by_contra hne
    have hw := h hne
    rw [finsupp_weight_one_eq_sum, ← finsupp_degree_eq_sum] at hw
    exact hd hw

lemma homogComp_eq_zero_of_isHomog_ne {σ : Type*} {m n : ℕ} {φ : MvPolynomial σ F}
    (h : φ.IsHomogeneous m) (hne : m ≠ n) : MvPolynomial.homogeneousComponent n φ = 0 := by
  ext d
  rw [MvPolynomial.coeff_homogeneousComponent]
  change (if Finsupp.degree d = n then φ.coeff d else 0) = 0
  by_cases hd : Finsupp.degree d = n
  · simp only [hd, ↓reduceIte]
    by_contra hc
    have hw := h hc
    rw [finsupp_weight_one_eq_sum, ← finsupp_degree_eq_sum, hd] at hw
    exact hne hw.symm
  · simp [hd]

lemma totalDegree_finset_sum_le {σ ι : Type*} (s : Finset ι) (f : ι → MvPolynomial σ F)
    (d : ℕ) (h : ∀ i ∈ s, (f i).totalDegree ≤ d) : (∑ i ∈ s, f i).totalDegree ≤ d := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (MvPolynomial.totalDegree_add _ _).trans
      (max_le (h a (Finset.mem_insert_self a s)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))

lemma aeval_C_mv {σ : Type*} (g : Polynomial F) (w : F) :
    Polynomial.aeval (MvPolynomial.C w : MvPolynomial σ F) g = MvPolynomial.C (g.eval w) := by
  induction g using Polynomial.induction_on' with
  | add p₁ p₂ ih₁ ih₂ => rw [map_add, Polynomial.eval_add, map_add, ih₁, ih₂]
  | monomial n a =>
    rw [Polynomial.aeval_monomial, Polynomial.eval_monomial, MvPolynomial.algebraMap_eq,
      map_mul, map_pow]

lemma liftDeg_sum {D : ℕ} {d : Fin 2 →₀ ℕ} (hd : d 0 + d 1 ≤ D) :
    (liftDeg D d).sum (fun _ k => k) = D := by
  rw [finsupp_sum_fin3, liftDeg_apply_0, liftDeg_apply_1, liftDeg_apply_2]
  omega

lemma coeff_sum_fin2 {P : MvPolynomial (Fin 2) F} {d : Fin 2 →₀ ℕ} (hd : d ∈ P.support) :
    d 0 + d 1 ≤ P.totalDegree := by
  rw [← finsupp_sum_fin2]
  exact Finset.le_sup (f := fun s : Fin 2 →₀ ℕ => s.sum fun _ e => e) hd

def homog (D : ℕ) (P : MvPolynomial (Fin 2) F) : MvPolynomial (Fin 3) F :=
  ∑ d ∈ P.support, MvPolynomial.monomial (liftDeg D d) (P.coeff d)

lemma homog_isHomogeneous {D : ℕ} {P : MvPolynomial (Fin 2) F} (hP : P.totalDegree ≤ D) :
    (homog D P).IsHomogeneous D := by
  classical
  rw [homog]
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun d hd => ?_
  intro e he
  rw [MvPolynomial.coeff_monomial] at he
  split_ifs at he with heq
  · subst heq
    rw [finsupp_weight_one_eq_sum]
    exact liftDeg_sum ((coeff_sum_fin2 hd).trans hP)
  · exact absurd rfl he

lemma dehomog_monomial (e : Fin 3 →₀ ℕ) (c : F) :
    dehomog (MvPolynomial.monomial e c) = MvPolynomial.monomial (proj2 e) c := by
  rw [dehomog, MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq]
  rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_three, one_pow, mul_one]
  rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two,
    proj2_apply_0, proj2_apply_1]

lemma evalX2Zero_monomial (e : Fin 3 →₀ ℕ) (c : F) :
    evalX2Zero (MvPolynomial.monomial e c) =
      if e 2 = 0 then MvPolynomial.monomial (proj2 e) c else 0 := by
  rw [evalX2Zero, MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq]
  rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_three]
  by_cases h2 : e 2 = 0
  · simp only [h2, ↓reduceIte, pow_zero, mul_one]
    rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two,
      proj2_apply_0, proj2_apply_1]
  · simp only [h2, ↓reduceIte, zero_pow h2, mul_zero]

lemma dehomog_homog {D : ℕ} {P : MvPolynomial (Fin 2) F} :
    dehomog (homog D P) = P := by
  rw [homog, map_sum]
  conv_rhs => rw [MvPolynomial.as_sum P]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [dehomog_monomial, proj2_liftDeg]

lemma coeff_homog {D : ℕ} {P : MvPolynomial (Fin 2) F} (hP : P.totalDegree ≤ D) (e : Fin 3 →₀ ℕ) :
    (homog D P).coeff e = if e 0 + e 1 + e 2 = D then P.coeff (proj2 e) else 0 := by
  classical
  rw [homog, MvPolynomial.coeff_sum]
  by_cases he : e 0 + e 1 + e 2 = D
  · simp only [he, ↓reduceIte]
    by_cases hmem : proj2 e ∈ P.support
    · rw [Finset.sum_eq_single (proj2 e)]
      · rw [liftDeg_proj2 he, MvPolynomial.coeff_monomial]; simp
      · intro d _ hne
        rw [MvPolynomial.coeff_monomial]
        have hneq : liftDeg D d ≠ e := fun heq => hne (by rw [← heq, proj2_liftDeg])
        simp [hneq]
      · intro hnot; exact absurd hmem hnot
    · have h0 : P.coeff (proj2 e) = 0 := MvPolynomial.notMem_support_iff.mp hmem
      rw [h0]
      refine Finset.sum_eq_zero fun d hd => ?_
      rw [MvPolynomial.coeff_monomial]
      have hneq : liftDeg D d ≠ e := fun heq => hmem (by rw [← heq, proj2_liftDeg]; exact hd)
      simp [hneq]
  · simp only [he, ↓reduceIte]
    refine Finset.sum_eq_zero fun d hd => ?_
    rw [MvPolynomial.coeff_monomial]
    have hneq : liftDeg D d ≠ e := fun heq => by
      apply he
      have hsum := liftDeg_sum ((coeff_sum_fin2 hd).trans hP)
      rw [heq, finsupp_sum_fin3] at hsum
      exact hsum
    simp [hneq]

lemma coeff_dehomog_of_isHomogeneous {D : ℕ} {H : MvPolynomial (Fin 3) F}
    (hH : H.IsHomogeneous D) (d : Fin 2 →₀ ℕ) :
    (dehomog H).coeff d = if d 0 + d 1 ≤ D then H.coeff (liftDeg D d) else 0 := by
  classical
  have hH_sum : ∀ e : Fin 3 →₀ ℕ, H.coeff e ≠ 0 → e 0 + e 1 + e 2 = D := by
    intro e he
    have hw := hH he
    rw [finsupp_weight_one_eq_sum, finsupp_sum_fin3] at hw
    exact hw
  conv_lhs => rw [MvPolynomial.as_sum H]
  rw [map_sum, MvPolynomial.coeff_sum]
  by_cases hd : d 0 + d 1 ≤ D
  · simp only [hd, ↓reduceIte]
    by_cases hmem : liftDeg D d ∈ H.support
    · rw [Finset.sum_eq_single (liftDeg D d)]
      · rw [dehomog_monomial, proj2_liftDeg, MvPolynomial.coeff_monomial]; simp
      · intro e heS hne
        rw [dehomog_monomial, MvPolynomial.coeff_monomial]
        have hneq : proj2 e ≠ d := fun hpe => by
          apply hne
          have hes := hH_sum e (MvPolynomial.mem_support_iff.mp heS)
          rw [← liftDeg_proj2 hes, hpe]
        simp [hneq]
      · intro hnot; exact absurd hmem hnot
    · have h0 : H.coeff (liftDeg D d) = 0 := MvPolynomial.notMem_support_iff.mp hmem
      rw [h0]
      refine Finset.sum_eq_zero fun e heS => ?_
      rw [dehomog_monomial, MvPolynomial.coeff_monomial]
      have hneq : proj2 e ≠ d := fun hpe => by
        apply hmem
        have hes := hH_sum e (MvPolynomial.mem_support_iff.mp heS)
        rw [← hpe, liftDeg_proj2 hes]
        exact heS
      simp [hneq]
  · simp only [hd, ↓reduceIte]
    refine Finset.sum_eq_zero fun e heS => ?_
    rw [dehomog_monomial, MvPolynomial.coeff_monomial]
    have hneq : proj2 e ≠ d := fun hpe => by
      have hes := hH_sum e (MvPolynomial.mem_support_iff.mp heS)
      have h0 : d 0 = e 0 := by rw [← hpe, proj2_apply_0]
      have h1 : d 1 = e 1 := by rw [← hpe, proj2_apply_1]
      omega
    simp [hneq]

lemma totalDegree_dehomog_le {D : ℕ} {H : MvPolynomial (Fin 3) F} (hH : H.IsHomogeneous D) :
    (dehomog H).totalDegree ≤ D := by
  rw [MvPolynomial.totalDegree, Finset.sup_le_iff]
  intro d hd
  have hne : (dehomog H).coeff d ≠ 0 := MvPolynomial.mem_support_iff.mp hd
  rw [coeff_dehomog_of_isHomogeneous hH] at hne
  by_contra hgt
  rw [finsupp_sum_fin2] at hgt
  have hnot : ¬ d 0 + d 1 ≤ D := by omega
  simp [hnot] at hne

lemma homog_dehomog {D : ℕ} {H : MvPolynomial (Fin 3) F} (hH : H.IsHomogeneous D) :
    homog D (dehomog H) = H := by
  ext e
  rw [coeff_homog (totalDegree_dehomog_le hH)]
  by_cases he : e 0 + e 1 + e 2 = D
  · simp only [he, ↓reduceIte]
    rw [coeff_dehomog_of_isHomogeneous hH]
    have hle : proj2 e 0 + proj2 e 1 ≤ D := by
      rw [proj2_apply_0, proj2_apply_1]; omega
    simp only [hle, ↓reduceIte, liftDeg_proj2 he]
  · simp only [he, ↓reduceIte]
    symm
    by_contra hne
    have hes : e 0 + e 1 + e 2 = D := by
      have hw := hH hne
      rw [finsupp_weight_one_eq_sum, finsupp_sum_fin3] at hw
      exact hw
    exact he hes

lemma homog_eq_of_isHomogeneous {D : ℕ} {H₁ H₂ : MvPolynomial (Fin 3) F}
    (h₁ : H₁.IsHomogeneous D) (h₂ : H₂.IsHomogeneous D) (hde : dehomog H₁ = dehomog H₂) :
    H₁ = H₂ := by
  rw [← homog_dehomog h₁, ← homog_dehomog h₂, hde]

lemma homog_mul {D₁ D₂ : ℕ} {P Q : MvPolynomial (Fin 2) F}
    (hP : P.totalDegree ≤ D₁) (hQ : Q.totalDegree ≤ D₂) :
    homog (D₁ + D₂) (P * Q) = homog D₁ P * homog D₂ Q := by
  have hPQ : (P * Q).totalDegree ≤ D₁ + D₂ :=
    (MvPolynomial.totalDegree_mul P Q).trans (add_le_add hP hQ)
  refine homog_eq_of_isHomogeneous (homog_isHomogeneous hPQ)
    ((homog_isHomogeneous hP).mul (homog_isHomogeneous hQ)) ?_
  rw [dehomog_homog, map_mul, dehomog_homog, dehomog_homog]

lemma homog_add_eq_X2_pow_mul {D k : ℕ} {P : MvPolynomial (Fin 2) F} (hP : P.totalDegree ≤ D) :
    homog (D + k) P = MvPolynomial.X 2 ^ k * homog D P := by
  have hP' : P.totalDegree ≤ D + k := hP.trans (Nat.le_add_right D k)
  have hX : (MvPolynomial.X (2 : Fin 3) ^ k : MvPolynomial (Fin 3) F).IsHomogeneous k := by
    have h := (MvPolynomial.isHomogeneous_X F (2 : Fin 3)).pow k
    simpa [one_mul] using h
  refine homog_eq_of_isHomogeneous (homog_isHomogeneous hP')
    (by simpa [add_comm] using hX.mul (homog_isHomogeneous hP)) ?_
  rw [dehomog_homog, map_mul, map_pow, dehomog_homog]
  simp [dehomog]

lemma evalX2Zero_homog {D : ℕ} {P : MvPolynomial (Fin 2) F} (hP : P.totalDegree ≤ D) :
    evalX2Zero (homog D P) = MvPolynomial.homogeneousComponent D P := by
  classical
  ext d
  rw [MvPolynomial.coeff_homogeneousComponent, finsupp_degree_eq_sum]
  rw [homog, map_sum, MvPolynomial.coeff_sum]
  by_cases hd : d.sum (fun _ k => k) = D
  · simp only [hd, ↓reduceIte]
    have hd2 : d 0 + d 1 = D := by rw [← finsupp_sum_fin2]; exact hd
    by_cases hmem : d ∈ P.support
    · rw [Finset.sum_eq_single d]
      · rw [evalX2Zero_monomial, liftDeg_apply_2, hd2, Nat.sub_self]
        simp [proj2_liftDeg]
      · intro d' _ hne
        rw [evalX2Zero_monomial]
        split_ifs
        · rw [proj2_liftDeg, MvPolynomial.coeff_monomial]; simp [hne]
        · rfl
      · intro hnot; exact absurd hmem hnot
    · have h0 : P.coeff d = 0 := MvPolynomial.notMem_support_iff.mp hmem
      rw [h0]
      refine Finset.sum_eq_zero fun d' hd' => ?_
      rw [evalX2Zero_monomial]
      split_ifs
      · rw [proj2_liftDeg, MvPolynomial.coeff_monomial]
        have hneq : d' ≠ d := fun heq => hmem (heq ▸ hd')
        simp [hneq]
      · rfl
  · simp only [hd, ↓reduceIte]
    refine Finset.sum_eq_zero fun d' hd' => ?_
    rw [evalX2Zero_monomial, liftDeg_apply_2]
    split_ifs with hsub
    · rw [proj2_liftDeg, MvPolynomial.coeff_monomial]
      have hneq : d' ≠ d := fun heq => by
        apply hd
        rw [← heq, finsupp_sum_fin2]
        have hle := (coeff_sum_fin2 hd').trans hP
        omega
      simp [hneq]
    · rfl

lemma exists_X2_mul_of_evalX2Zero_eq_zero {D : ℕ} {H : MvPolynomial (Fin 3) F}
    (hH : H.IsHomogeneous D) (hz : evalX2Zero H = 0) :
    (D = 0 ∧ H = 0) ∨
      ∃ (D' : ℕ) (H' : MvPolynomial (Fin 3) F),
        D = D' + 1 ∧ H'.IsHomogeneous D' ∧ H = MvPolynomial.X 2 * H' := by
  have hP := totalDegree_dehomog_le hH
  have htop : MvPolynomial.homogeneousComponent D (dehomog H) = 0 := by
    rw [← evalX2Zero_homog hP, homog_dehomog hH, hz]
  cases D with
  | zero =>
    left
    refine ⟨rfl, ?_⟩
    have hde0 : dehomog H = 0 := by
      have hs := MvPolynomial.sum_homogeneousComponent (dehomog H)
      have hd0 : (dehomog H).totalDegree = 0 := Nat.eq_zero_of_le_zero hP
      rw [hd0, Nat.zero_add, Finset.sum_range_one, htop] at hs
      exact hs.symm
    rw [← homog_dehomog hH, hde0, homog]
    simp
  | succ D' =>
    right
    have hle' : (dehomog H).totalDegree ≤ D' := by
      rw [MvPolynomial.totalDegree, Finset.sup_le_iff]
      intro d hd
      have hle := Finset.le_sup (f := fun s : Fin 2 →₀ ℕ => s.sum fun _ e => e) hd
      have hleS : d.sum (fun _ e => e) ≤ D' + 1 := hle.trans hP
      have hne : d.sum (fun _ e => e) ≠ D' + 1 := by
        intro heq
        have hc := congrArg (fun q : MvPolynomial (Fin 2) F => q.coeff d) htop
        rw [MvPolynomial.coeff_homogeneousComponent, finsupp_degree_eq_sum] at hc
        change (if d.sum (fun _ e => e) = D' + 1 then (dehomog H).coeff d else 0) = 0 at hc
        simp only [heq, ↓reduceIte] at hc
        exact MvPolynomial.mem_support_iff.mp hd hc
      omega
    refine ⟨D', homog D' (dehomog H), rfl, homog_isHomogeneous hle', ?_⟩
    have h1 := homog_add_eq_X2_pow_mul (k := 1) hle'
    rw [pow_one, homog_dehomog hH] at h1
    exact h1

/-! Part 3B: Upper-unitriangular action and dehomogenized affine action -/

def affSubst (A : Matrix (Fin 3) (Fin 3) F) :
    MvPolynomial (Fin 2) F →ₐ[F] MvPolynomial (Fin 2) F :=
  MvPolynomial.aeval fun i : Fin 2 =>
    match i with
    | ⟨0, _⟩ => MvPolynomial.X 0 + MvPolynomial.C (A 0 1) * MvPolynomial.X 1 + MvPolynomial.C (A 0 2)
    | ⟨1, _⟩ => MvPolynomial.X 1 + MvPolynomial.C (A 1 2)

lemma linSubst_isHomogeneous (A : Matrix (Fin 3) (Fin 3) F) {D : ℕ}
    {H : MvPolynomial (Fin 3) F} (hH : H.IsHomogeneous D) :
    (linSubst A H).IsHomogeneous D := by
  have hg : ∀ i : Fin 3, (∑ j : Fin 3, MvPolynomial.C (A i j) * MvPolynomial.X j).IsHomogeneous 1 := by
    intro i
    refine MvPolynomial.IsHomogeneous.sum _ _ _ fun j _ => ?_
    simpa [zero_add] using (MvPolynomial.isHomogeneous_C (Fin 3) (A i j)).mul
      (MvPolynomial.isHomogeneous_X F j)
  simpa [one_mul, linSubst] using hH.aeval _ hg

lemma linSubst_homogeneousComponent (A : Matrix (Fin 3) (Fin 3) F) (H : MvPolynomial (Fin 3) F)
    (D : ℕ) :
    linSubst A (MvPolynomial.homogeneousComponent D H) =
      MvPolynomial.homogeneousComponent D (linSubst A H) := by
  have hsum : linSubst A H =
      ∑ i ∈ Finset.range (H.totalDegree + 1), linSubst A (MvPolynomial.homogeneousComponent i H) := by
    conv_lhs => rw [← MvPolynomial.sum_homogeneousComponent H]
    rw [map_sum]
  rw [hsum, map_sum]
  by_cases hD : D < H.totalDegree + 1
  · rw [Finset.sum_eq_single D]
    · exact (homogComp_eq_self_of_isHomog
        (linSubst_isHomogeneous A (MvPolynomial.homogeneousComponent_isHomogeneous D H))).symm
    · intro i _ hne
      exact homogComp_eq_zero_of_isHomog_ne
        (linSubst_isHomogeneous A (MvPolynomial.homogeneousComponent_isHomogeneous i H)) hne
    · intro hnot; exact absurd (Finset.mem_range.mpr hD) hnot
  · have hzero : MvPolynomial.homogeneousComponent D H = 0 :=
      MvPolynomial.homogeneousComponent_eq_zero D H (by omega)
    rw [hzero, map_zero]
    symm
    refine Finset.sum_eq_zero fun i hi => ?_
    have hi' : i < H.totalDegree + 1 := Finset.mem_range.mp hi
    exact homogComp_eq_zero_of_isHomog_ne
      (linSubst_isHomogeneous A (MvPolynomial.homogeneousComponent_isHomogeneous i H)) (by omega)

lemma homogeneousComponent_mem_invariants (G : Subgroup (GL (Fin 3) F))
    {H : MvPolynomial (Fin 3) F} (hH : H ∈ invariants G) (D : ℕ) :
    MvPolynomial.homogeneousComponent D H ∈ invariants G := by
  rw [mem_invariants_iff] at hH ⊢
  intro g hg
  rw [linSubst_homogeneousComponent, hH g hg]

lemma dehomog_linSubst {A : Matrix (Fin 3) (Fin 3) F} (hA : IsUpperUnitriangular A)
    (H : MvPolynomial (Fin 3) F) :
    dehomog (linSubst A H) = affSubst A (dehomog H) := by
  have heq : dehomog.comp (linSubst A) = (affSubst A).comp dehomog := by
    apply MvPolynomial.algHom_ext
    intro i
    rcases hA with ⟨h00, h11, h22, h10, h20, h21⟩
    fin_cases i
    · simp [dehomog, linSubst, affSubst, Fin.sum_univ_three, h00]
    · simp [dehomog, linSubst, affSubst, Fin.sum_univ_three, h10, h11]
    · simp [dehomog, linSubst, affSubst, Fin.sum_univ_three, h20, h21, h22]
  exact AlgHom.congr_fun heq H

lemma homog_mem_invariants {G : Subgroup (GL (Fin 3) F)}
    (hU : ∀ g ∈ G, IsUpperUnitriangular ((g : GL (Fin 3) F) : Matrix (Fin 3) (Fin 3) F))
    {D : ℕ} {P : MvPolynomial (Fin 2) F} (hP : P.totalDegree ≤ D)
    (hinv : ∀ g ∈ G, affSubst ((g : GL (Fin 3) F) : Matrix (Fin 3) (Fin 3) F) P = P) :
    homog D P ∈ invariants G := by
  rw [mem_invariants_iff]
  intro g hg
  refine homog_eq_of_isHomogeneous
    (linSubst_isHomogeneous _ (homog_isHomogeneous hP))
    (homog_isHomogeneous hP) ?_
  rw [dehomog_linSubst (hU g hg), dehomog_homog, hinv g hg]

lemma X2_mem_invariants {G : Subgroup (GL (Fin 3) F)}
    (hU : ∀ g ∈ G, IsUpperUnitriangular ((g : GL (Fin 3) F) : Matrix (Fin 3) (Fin 3) F)) :
    (MvPolynomial.X 2 : MvPolynomial (Fin 3) F) ∈ invariants G := by
  rw [mem_invariants_iff]
  intro g hg
  rcases hU g hg with ⟨_, _, h22, _, h20, h21⟩
  simp [linSubst, Fin.sum_univ_three, h20, h21, h22]

/-! Part 3C: Case 2 (b = 0 for all g ∈ G) -/

lemma case2_isCompleteIntersection3 {G : Subgroup (GL (Fin 3) F)}
    (hfin : Finite G)
    (hU : ∀ g ∈ G, IsUpperUnitriangular ((g : GL (Fin 3) F) : Matrix (Fin 3) (Fin 3) F))
    (hb0 : ∀ g ∈ G, ((g : GL (Fin 3) F) : Matrix (Fin 3) (Fin 3) F) 1 2 = 0) :
    IsCompleteIntersection3 (invariants G) := by
  classical
  have : Fintype G := Fintype.ofFinite G
  let R := MvPolynomial (Fin 2) F
  let linForm : G → R := fun g =>
    MvPolynomial.C (((g.1 : GL (Fin 3) F) : Matrix (Fin 3) (Fin 3) F) 0 1) * MvPolynomial.X 0 +
    MvPolynomial.C (((g.1 : GL (Fin 3) F) : Matrix (Fin 3) (Fin 3) F) 0 2) * MvPolynomial.X 1
  have hlin_inj : Function.Injective linForm := by
    intro g₁ g₂ h
    apply Subtype.ext
    apply Units.ext
    ext i j
    rcases hU g₁.1 g₁.2 with ⟨h100, h111, h122, h110, h120, h121⟩
    rcases hU g₂.1 g₂.2 with ⟨h200, h211, h222, h210, h220, h221⟩
    have hb1 := hb0 g₁.1 g₁.2
    have hb2 := hb0 g₂.1 g₂.2
    have ha : ((g₁.1 : GL (Fin 3) F) : Matrix (Fin 3) (Fin 3) F) 0 1 =
        ((g₂.1 : GL (Fin 3) F) : Matrix (Fin 3) (Fin 3) F) 0 1 := by
      have hc := congrArg (fun p : MvPolynomial (Fin 2) F => p.coeff (Finsupp.single 0 1)) h
      have hne10 : Finsupp.single (1 : Fin 2) 1 ≠ Finsupp.single 0 1 := by
        intro heq; have := congrFun (congrArg DFunLike.coe heq) 0; simp at this
      dsimp only [linForm] at hc
      rw [mv_coeff_add, mv_coeff_add, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_C_mul,
        MvPolynomial.coeff_C_mul, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X,
        MvPolynomial.coeff_X] at hc
      simpa [hne10] using hc
    have hc : ((g₁.1 : GL (Fin 3) F) : Matrix (Fin 3) (Fin 3) F) 0 2 =
        ((g₂.1 : GL (Fin 3) F) : Matrix (Fin 3) (Fin 3) F) 0 2 := by
      have hc' := congrArg (fun p : MvPolynomial (Fin 2) F => p.coeff (Finsupp.single 1 1)) h
      have hne01 : Finsupp.single (0 : Fin 2) 1 ≠ Finsupp.single 1 1 := by
        intro heq; have := congrFun (congrArg DFunLike.coe heq) 0; simp at this
      dsimp only [linForm] at hc'
      rw [mv_coeff_add, mv_coeff_add, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_C_mul,
        MvPolynomial.coeff_C_mul, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X,
        MvPolynomial.coeff_X] at hc'
      simpa [hne01] using hc'
    fin_cases i <;> fin_cases j <;> simp_all
  have hlin_mul : ∀ g₁ g₂ : G, linForm (g₁ * g₂) = linForm g₁ + linForm g₂ := by
    intro g₁ g₂
    rcases hU g₁.1 g₁.2 with ⟨h100, h111, h122, h110, h120, h121⟩
    rcases hU g₂.1 g₂.2 with ⟨h200, h211, h222, h210, h220, h221⟩
    have hb1 := hb0 g₁.1 g₁.2
    have hb2 := hb0 g₂.1 g₂.2
    have h01 : (((g₁ * g₂ : G).1 : GL (Fin 3) F) : Matrix (Fin 3) (Fin 3) F) 0 1 =
        ((g₁.1 : GL (Fin 3) F) : Matrix (Fin 3) (Fin 3) F) 0 1 +
        ((g₂.1 : GL (Fin 3) F) : Matrix (Fin 3) (Fin 3) F) 0 1 := by
      change (((g₁.1 : Matrix (Fin 3) (Fin 3) F) * (g₂.1 : Matrix (Fin 3) (Fin 3) F)) 0 1) = _
      rw [Matrix.mul_apply, Fin.sum_univ_three, h100, h211, h221]
      ring
    have h02 : (((g₁ * g₂ : G).1 : GL (Fin 3) F) : Matrix (Fin 3) (Fin 3) F) 0 2 =
        ((g₁.1 : GL (Fin 3) F) : Matrix (Fin 3) (Fin 3) F) 0 2 +
        ((g₂.1 : GL (Fin 3) F) : Matrix (Fin 3) (Fin 3) F) 0 2 := by
      change (((g₁.1 : Matrix (Fin 3) (Fin 3) F) * (g₂.1 : Matrix (Fin 3) (Fin 3) F)) 0 2) = _
      rw [Matrix.mul_apply, Fin.sum_univ_three, h100, hb2, h222]
      ring
    simp only [linForm, h01, h02, map_add]
    ring
  -- Action of g ∈ G on Polynomial R via mv3ToPolyMv2
  have hact_poly : ∀ (g : G) (f : MvPolynomial (Fin 3) F),
      mv3ToPolyMv2 (linSubst ((g.1 : GL (Fin 3) F) : Matrix (Fin 3) (Fin 3) F) f) =
        (mv3ToPolyMv2 f).comp (Polynomial.X + Polynomial.C (linForm g)) := by
    intro g f
    have hcomp : (mv3ToPolyMv2.toAlgHom.comp
        (linSubst ((g.1 : GL (Fin 3) F) : Matrix (Fin 3) (Fin 3) F))) =
        (polyCompAlgHom (AlgHom.id F R) (Polynomial.X + Polynomial.C (linForm g))).comp
          mv3ToPolyMv2.toAlgHom := by
      apply MvPolynomial.algHom_ext
      intro i
      rcases hU g.1 g.2 with ⟨h00, h11, h22, h10, h20, h21⟩
      have hbg := hb0 g.1 g.2
      match i with
      | 0 =>
        simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, mv3ToPolyMv2_X0, polyCompAlgHom_X,
          linSubst, MvPolynomial.aeval_X, Fin.sum_univ_three, h00, map_one, one_mul,
          map_add, map_mul, mv3ToPolyMv2_C, mv3ToPolyMv2_X1, mv3ToPolyMv2_X2]
        rw [← Polynomial.C_mul, ← Polynomial.C_mul, add_assoc, ← Polynomial.C_add]
      | 1 =>
        simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, mv3ToPolyMv2_X1, polyCompAlgHom_C,
          AlgHom.id_apply, linSubst, MvPolynomial.aeval_X, Fin.sum_univ_three, h10, h11, hbg,
          map_zero, zero_mul, map_one, one_mul, zero_add, add_zero]
      | 2 =>
        simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, mv3ToPolyMv2_X2, polyCompAlgHom_C,
          AlgHom.id_apply, linSubst, MvPolynomial.aeval_X, Fin.sum_univ_three, h20, h21, h22,
          map_zero, zero_mul, map_one, one_mul, zero_add]
    have h := AlgHom.congr_fun hcomp f
    simpa [polyCompAlgHom_id_apply] using h
  let N₀ : Polynomial R := ∏ g : G, (Polynomial.X + Polynomial.C (linForm g))
  have hN₀_monic : N₀.Monic :=
    Polynomial.monic_prod_of_monic _ _ fun g _ => Polynomial.monic_X_add_C (linForm g)
  have hN₀_deg : N₀.natDegree = Fintype.card G := by
    rw [Polynomial.natDegree_prod_of_monic _ _ (fun g _ => Polynomial.monic_X_add_C (linForm g))]
    simp
  have hN₀_inv : ∀ g : G, N₀.comp (Polynomial.X + Polynomial.C (linForm g)) = N₀ := by
    intro g
    rw [Polynomial.prod_comp]
    refine Finset.prod_bij (fun h _ => h * g) (fun _ _ => Finset.mem_univ _)
      (fun a _ b _ hab => mul_right_cancel hab)
      (fun b _ => ⟨b * g⁻¹, Finset.mem_univ _, by simp⟩) fun h _ => ?_
    rw [Polynomial.add_comp, Polynomial.X_comp, Polynomial.C_comp, hlin_mul, add_assoc,
      ← Polynomial.C_add, add_comm (linForm g)]
  have hN₀_mem : mv3ToPolyMv2.symm N₀ ∈ invariants G := by
    rw [mem_invariants_iff]
    intro g hg
    apply mv3ToPolyMv2.injective
    rw [hact_poly ⟨g, hg⟩, mv3ToPolyMv2.apply_symm_apply, hN₀_inv ⟨g, hg⟩]
  have hX1_mem : (MvPolynomial.X 1 : MvPolynomial (Fin 3) F) ∈ invariants G := by
    rw [mem_invariants_iff]
    intro g hg
    rcases hU g hg with ⟨_, h11, _, h10, _, _⟩
    have hbg := hb0 g hg
    simp [linSubst, Fin.sum_univ_three, h10, h11, hbg]
  have hX2_mem : (MvPolynomial.X 2 : MvPolynomial (Fin 3) F) ∈ invariants G :=
    X2_mem_invariants hU
  -- Every invariant polynomial in Polynomial R is Q.comp N₀
  have hsurj_poly : ∀ (n : ℕ) (P : Polynomial R), P.natDegree ≤ n →
      (∀ g : G, P.comp (Polynomial.X + Polynomial.C (linForm g)) = P) →
      ∃ Q : Polynomial R, P = Q.comp N₀ := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro P hPn hPinv
      let r : Polynomial R := P %ₘ N₀
      let q : Polynomial R := P /ₘ N₀
      have hdiv : r + N₀ * q = P := Polynomial.modByMonic_add_div P N₀
      have hr_deg : r.degree < N₀.degree := Polynomial.degree_modByMonic_lt P hN₀_monic
      have hshift_deg : ∀ (A : Polynomial R) (c : R),
          (A.comp (Polynomial.X + Polynomial.C c)).degree ≤ A.degree := by
        intro A c
        by_cases hA : A = 0
        · simp [hA]
        · rw [Polynomial.degree_eq_natDegree hA]
          have hle : (A.comp (Polynomial.X + Polynomial.C c)).natDegree ≤ A.natDegree := by
            rw [Polynomial.natDegree_comp]
            have h1 : (Polynomial.X + Polynomial.C c).natDegree ≤ 1 :=
              (Polynomial.natDegree_add_le _ _).trans (by simp)
            nlinarith
          exact Polynomial.degree_le_natDegree.trans (WithBot.coe_le_coe.mpr hle)
      have hqr_inv : ∀ g : G,
          r.comp (Polynomial.X + Polynomial.C (linForm g)) = r ∧
          q.comp (Polynomial.X + Polynomial.C (linForm g)) = q := by
        intro g
        have hP' := hPinv g
        rw [← hdiv, Polynomial.add_comp, Polynomial.mul_comp, hN₀_inv g] at hP'
        have hsub : r.comp (Polynomial.X + Polynomial.C (linForm g)) - r =
            N₀ * (q - q.comp (Polynomial.X + Polynomial.C (linForm g))) := by
          calc r.comp (Polynomial.X + Polynomial.C (linForm g)) - r
              = (r.comp (Polynomial.X + Polynomial.C (linForm g)) +
                  N₀ * q.comp (Polynomial.X + Polynomial.C (linForm g))) - r -
                  N₀ * q.comp (Polynomial.X + Polynomial.C (linForm g)) := by ring
            _ = (r + N₀ * q) - r - N₀ * q.comp (Polynomial.X + Polynomial.C (linForm g)) := by
                  rw [hP']
            _ = N₀ * (q - q.comp (Polynomial.X + Polynomial.C (linForm g))) := by ring
        have hdeg_lhs : (r.comp (Polynomial.X + Polynomial.C (linForm g)) - r).degree <
            N₀.degree := by
          refine (Polynomial.degree_sub_le _ _).trans_lt (max_lt ?_ hr_deg)
          exact (hshift_deg r _).trans_lt hr_deg
        have hqeq : q - q.comp (Polynomial.X + Polynomial.C (linForm g)) = 0 := by
          by_contra hne
          have hdeg_rhs : N₀.degree ≤
              (N₀ * (q - q.comp (Polynomial.X + Polynomial.C (linForm g)))).degree := by
            rw [Polynomial.degree_mul]
            have h0 : (0 : WithBot ℕ) ≤
                (q - q.comp (Polynomial.X + Polynomial.C (linForm g))).degree :=
              Polynomial.zero_le_degree_iff.mpr hne
            calc N₀.degree = N₀.degree + 0 := (add_zero _).symm
              _ ≤ N₀.degree + _ := add_le_add le_rfl h0
          rw [← hsub] at hdeg_rhs
          exact not_lt_of_ge hdeg_rhs hdeg_lhs
        have hq' : q.comp (Polynomial.X + Polynomial.C (linForm g)) = q :=
          (sub_eq_zero.mp hqeq).symm
        rw [hqeq, mul_zero] at hsub
        exact ⟨sub_eq_zero.mp hsub, hq'⟩
      have hr_const : r = Polynomial.C (r.eval 0) := by
        let sR : Finset R := Finset.univ.image linForm
        have hsR_card : sR.card = Fintype.card G := by
          rw [Finset.card_image_of_injective _ hlin_inj, Finset.card_univ]
        have hGpos : 0 < Fintype.card G := Fintype.card_pos_iff.mpr ⟨1⟩
        have hr_natDeg : r.natDegree < sR.card := by
          rw [hsR_card, ← hN₀_deg]
          by_cases hr0 : r = 0
          · rw [hr0, Polynomial.natDegree_zero, hN₀_deg]; exact hGpos
          · rw [Polynomial.degree_eq_natDegree hr0,
              Polynomial.degree_eq_natDegree hN₀_monic.ne_zero] at hr_deg
            exact WithBot.coe_lt_coe.mp hr_deg
        have hdiff : r - Polynomial.C (r.eval 0) = 0 := by
          apply poly_eq_zero_of_eval_eq_zero_on_finset sR
          · refine (Polynomial.natDegree_sub_le _ _).trans_lt (max_lt hr_natDeg ?_)
            rw [Polynomial.natDegree_C, hsR_card]; exact hGpos
          · intro a ha
            rcases Finset.mem_image.mp ha with ⟨g, _, rfl⟩
            rw [Polynomial.eval_sub, Polynomial.eval_C]
            have h := congrArg (Polynomial.eval 0) (hqr_inv g).1
            simp only [Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X,
              Polynomial.eval_C, zero_add] at h
            rw [h, sub_self]
        exact sub_eq_zero.mp hdiff
      by_cases hq0 : q = 0
      · refine ⟨Polynomial.C (r.eval 0), ?_⟩
        rw [Polynomial.C_comp, ← hr_const, ← hdiv, hq0, mul_zero, add_zero]
      · have hGpos : 0 < Fintype.card G := Fintype.card_pos_iff.mpr ⟨1⟩
        have hP_deg : P.natDegree = Fintype.card G + q.natDegree := by
          rw [← hdiv]
          have hlt : r.degree < (N₀ * q).degree := by
            have h0 : (0 : WithBot ℕ) ≤ q.degree := Polynomial.zero_le_degree_iff.mpr hq0
            calc r.degree < N₀.degree := hr_deg
              _ = N₀.degree + 0 := (add_zero _).symm
              _ ≤ N₀.degree + q.degree := add_le_add le_rfl h0
              _ = (N₀ * q).degree := (Polynomial.degree_mul).symm
          have hne : N₀ * q ≠ 0 := mul_ne_zero hN₀_monic.ne_zero hq0
          have hr_lt_nat : r.natDegree < (N₀ * q).natDegree := by
            by_cases hr0 : r = 0
            · rw [hr0, Polynomial.natDegree_zero, hN₀_monic.natDegree_mul' hq0, hN₀_deg]
              omega
            · rw [Polynomial.degree_eq_natDegree hr0, Polynomial.degree_eq_natDegree hne] at hlt
              exact WithBot.coe_lt_coe.mp hlt
          rw [Polynomial.natDegree_add_eq_right_of_natDegree_lt hr_lt_nat,
            hN₀_monic.natDegree_mul' hq0, hN₀_deg]
        obtain ⟨Q₁, hQ₁⟩ := ih q.natDegree (by omega) q le_rfl (fun g => (hqr_inv g).2)
        refine ⟨Polynomial.C (r.eval 0) + Polynomial.X * Q₁, ?_⟩
        rw [Polynomial.add_comp, Polynomial.C_comp, Polynomial.mul_comp, Polynomial.X_comp,
          ← hQ₁, ← hr_const]
        exact hdiv.symm
  -- Build the surjective & injective presentation Φ : F[Y₀, Y₁, Y₂] → invariants G
  let Φ : MvPolynomial (Fin 3) F →ₐ[F] invariants G :=
    MvPolynomial.aeval fun i : Fin 3 =>
      match i with
      | ⟨0, _⟩ => ⟨mv3ToPolyMv2.symm N₀, hN₀_mem⟩
      | ⟨1, _⟩ => ⟨MvPolynomial.X 1, hX1_mem⟩
      | ⟨2, _⟩ => ⟨MvPolynomial.X 2, hX2_mem⟩
  have hΦ_poly : ∀ f : MvPolynomial (Fin 3) F,
      mv3ToPolyMv2 (Φ f).1 = (mv3ToPolyMv2 f).comp N₀ := by
    intro f
    have hcomp : (mv3ToPolyMv2.toAlgHom.comp ((invariants G).val.comp Φ)) =
        (polyCompAlgHom (AlgHom.id F R) N₀).comp mv3ToPolyMv2.toAlgHom := by
      apply MvPolynomial.algHom_ext
      intro i
      match i with
      | 0 =>
        simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, mv3ToPolyMv2_X0, polyCompAlgHom_X,
          Φ, MvPolynomial.aeval_X, Subalgebra.coe_val, mv3ToPolyMv2.apply_symm_apply]
      | 1 =>
        simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, mv3ToPolyMv2_X1, polyCompAlgHom_C,
          AlgHom.id_apply, Φ, MvPolynomial.aeval_X, Subalgebra.coe_val]
      | 2 =>
        simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, mv3ToPolyMv2_X2, polyCompAlgHom_C,
          AlgHom.id_apply, Φ, MvPolynomial.aeval_X, Subalgebra.coe_val]
    have h := AlgHom.congr_fun hcomp f
    simpa [polyCompAlgHom_id_apply] using h
  refine ⟨3, Φ, ∅, ?_, ?_, by simp⟩
  · rintro ⟨f, hf⟩
    have hPinv : ∀ g : G,
        (mv3ToPolyMv2 f).comp (Polynomial.X + Polynomial.C (linForm g)) = mv3ToPolyMv2 f := by
      intro g
      rw [← hact_poly g f, (mem_invariants_iff G f).mp hf g.1 g.2]
    obtain ⟨Q, hQ⟩ := hsurj_poly (mv3ToPolyMv2 f).natDegree (mv3ToPolyMv2 f) le_rfl hPinv
    refine ⟨mv3ToPolyMv2.symm Q, Subtype.ext ?_⟩
    apply mv3ToPolyMv2.injective
    rw [hΦ_poly, mv3ToPolyMv2.apply_symm_apply, hQ]
  · rw [Finset.coe_empty, Ideal.span_empty]
    ext f
    simp only [RingHom.mem_ker, Ideal.mem_bot]
    constructor
    · intro hf
      have h0 : (mv3ToPolyMv2 f).comp N₀ = 0 := by
        rw [← hΦ_poly f, hf]; simp
      have hN₀_pos : 0 < N₀.natDegree := by
        rw [hN₀_deg]; exact Fintype.card_pos_iff.mpr ⟨1⟩
      have hmf0 : mv3ToPolyMv2 f = 0 := by
        by_contra hne
        have hcomp_ne : (mv3ToPolyMv2 f).comp N₀ ≠ 0 := by
          intro hcz
          have hdeg := congrArg Polynomial.natDegree hcz
          rw [Polynomial.natDegree_comp, Polynomial.natDegree_zero] at hdeg
          have hmf_deg : (mv3ToPolyMv2 f).natDegree = 0 := by
            rcases Nat.mul_eq_zero.mp hdeg with h1 | h2
            · exact h1
            · omega
          rw [Polynomial.eq_C_of_natDegree_eq_zero hmf_deg, Polynomial.C_comp] at hcz
          rw [Polynomial.eq_C_of_natDegree_eq_zero hmf_deg] at hne
          exact hne hcz
        exact hcomp_ne h0
      exact mv3ToPolyMv2.injective (by simpa using hmf0)
    · rintro rfl; exact map_zero Φ

/-! Part 3D: General graded free-3 lemma from top-form algebraic independence -/

lemma isCompleteIntersection3_of_algIndep_top {G : Subgroup (GL (Fin 3) F)}
    (hU : ∀ g ∈ G, IsUpperUnitriangular ((g : GL (Fin 3) F) : Matrix (Fin 3) (Fin 3) F))
    (u v : MvPolynomial (Fin 2) F)
    (hu_inv : ∀ g ∈ G, affSubst ((g : GL (Fin 3) F) : Matrix (Fin 3) (Fin 3) F) u = u)
    (hv_inv : ∀ g ∈ G, affSubst ((g : GL (Fin 3) F) : Matrix (Fin 3) (Fin 3) F) v = v)
    (hgen : ∀ P : MvPolynomial (Fin 2) F,
      (∀ g ∈ G, affSubst ((g : GL (Fin 3) F) : Matrix (Fin 3) (Fin 3) F) P = P) →
      ∃ Q : MvPolynomial (Fin 2) F,
        P = MvPolynomial.aeval (fun i : Fin 2 => if i = 0 then u else v) Q)
    (hindep : Function.Injective (MvPolynomial.aeval (R := F)
      (fun i : Fin 2 =>
        if i = 0 then MvPolynomial.homogeneousComponent u.totalDegree u
        else MvPolynomial.homogeneousComponent v.totalDegree v))) :
    IsCompleteIntersection3 (invariants G) := by
  classical
  let du := u.totalDegree
  let dv := v.totalDegree
  let u_top := MvPolynomial.homogeneousComponent du u
  let v_top := MvPolynomial.homogeneousComponent dv v
  let H₀ : MvPolynomial (Fin 3) F := homog du u
  let H₁ : MvPolynomial (Fin 3) F := homog dv v
  let H₂ : MvPolynomial (Fin 3) F := MvPolynomial.X 2
  have hH₀_mem : H₀ ∈ invariants G := homog_mem_invariants hU le_rfl hu_inv
  have hH₁_mem : H₁ ∈ invariants G := homog_mem_invariants hU le_rfl hv_inv
  have hH₂_mem : H₂ ∈ invariants G := X2_mem_invariants hU
  have hH₀_hom : H₀.IsHomogeneous du := homog_isHomogeneous le_rfl
  have hH₁_hom : H₁.IsHomogeneous dv := homog_isHomogeneous le_rfl
  have hH₂_hom : H₂.IsHomogeneous 1 := MvPolynomial.isHomogeneous_X F 2
  let Φ : MvPolynomial (Fin 3) F →ₐ[F] invariants G :=
    MvPolynomial.aeval fun i : Fin 3 =>
      match i with
      | ⟨0, _⟩ => ⟨H₀, hH₀_mem⟩
      | ⟨1, _⟩ => ⟨H₁, hH₁_mem⟩
      | ⟨2, _⟩ => ⟨H₂, hH₂_mem⟩
  let Φ' : MvPolynomial (Fin 3) F →ₐ[F] MvPolynomial (Fin 3) F :=
    (invariants G).val.comp Φ
  let w : Fin 3 → ℕ := fun i => match i with | ⟨0, _⟩ => du | ⟨1, _⟩ => dv | ⟨2, _⟩ => 1
  have hΦ'_hom : ∀ (W : ℕ) (Q : MvPolynomial (Fin 3) F),
      MvPolynomial.IsWeightedHomogeneous w Q W → (Φ' Q).IsHomogeneous W := by
    intro W Q hQ
    rw [MvPolynomial.as_sum Q, map_sum]
    refine MvPolynomial.IsHomogeneous.sum _ _ _ fun e he => ?_
    have hwe : e 0 * du + e 1 * dv + e 2 = W := by
      have h := hQ (MvPolynomial.mem_support_iff.mp he)
      rw [finsupp_weight_fin3] at h
      simpa [w] using h
    have hΦmon : Φ' (MvPolynomial.monomial e (Q.coeff e)) =
        MvPolynomial.C (Q.coeff e) * (H₀ ^ e 0 * H₁ ^ e 1 * H₂ ^ e 2) := by
      change (Φ (MvPolynomial.monomial e (Q.coeff e))).1 = _
      rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
        Fin.prod_univ_three]
      simp [MvPolynomial.algebraMap_eq]
    rw [hΦmon]
    have h0 : (H₀ ^ e 0).IsHomogeneous (du * e 0) := hH₀_hom.pow (e 0)
    have h1 : (H₁ ^ e 1).IsHomogeneous (dv * e 1) := hH₁_hom.pow (e 1)
    have h2 : (H₂ ^ e 2).IsHomogeneous (1 * e 2) := hH₂_hom.pow (e 2)
    have hW_eq : du * e 0 + dv * e 1 + 1 * e 2 = W := by linarith
    have hprod : (H₀ ^ e 0 * H₁ ^ e 1 * H₂ ^ e 2).IsHomogeneous W := hW_eq ▸ ((h0.mul h1).mul h2)
    simpa [zero_add] using (MvPolynomial.isHomogeneous_C (Fin 3) (Q.coeff e)).mul hprod
  -- Weighted degree bound on 2-var evaluation
  let w2 : Fin 2 → ℕ := fun i => if i = 0 then du else dv
  have htop_eval : ∀ (W : ℕ) (Q : MvPolynomial (Fin 2) F),
      MvPolynomial.IsWeightedHomogeneous w2 Q W →
      (MvPolynomial.aeval (fun i : Fin 2 => if i = 0 then u else v) Q).totalDegree ≤ W ∧
      MvPolynomial.homogeneousComponent W
        (MvPolynomial.aeval (fun i : Fin 2 => if i = 0 then u else v) Q) =
        MvPolynomial.aeval (fun i : Fin 2 => if i = 0 then u_top else v_top) Q := by
    intro W Q hQ
    let Q3 : MvPolynomial (Fin 3) F :=
      MvPolynomial.aeval (fun i : Fin 2 => if i = 0 then MvPolynomial.X 0 else MvPolynomial.X 1) Q
    have hQ3_eq : Q3 = ∑ d ∈ Q.support, MvPolynomial.monomial
        (Finsupp.single (0 : Fin 3) (d 0) + Finsupp.single 1 (d 1)) (Q.coeff d) := by
      dsimp [Q3]
      conv_lhs => rw [MvPolynomial.as_sum Q]
      rw [map_sum]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq,
        Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two,
        MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
        Fin.prod_univ_three]
      simp
    have hQ3_w : MvPolynomial.IsWeightedHomogeneous w Q3 W := by
      intro e he
      rw [hQ3_eq, MvPolynomial.coeff_sum] at he
      obtain ⟨d, hdS, hdne⟩ := Finset.exists_ne_zero_of_sum_ne_zero he
      rw [MvPolynomial.coeff_monomial] at hdne
      split_ifs at hdne with heq
      · subst heq
        have hwd := hQ (MvPolynomial.mem_support_iff.mp hdS)
        rw [finsupp_weight_fin2] at hwd
        rw [finsupp_weight_fin3]
        simpa [w, w2] using hwd
      · exact absurd rfl hdne
    have hΦ'Q3_hom : (Φ' Q3).IsHomogeneous W := hΦ'_hom W Q3 hQ3_w
    have hde_eq : dehomog (Φ' Q3) =
        MvPolynomial.aeval (fun i : Fin 2 => if i = 0 then u else v) Q := by
      have hc : (dehomog.comp (Φ'.comp (MvPolynomial.aeval
          (fun i : Fin 2 => if i = 0 then (MvPolynomial.X 0 : MvPolynomial (Fin 3) F)
            else MvPolynomial.X 1)))) =
          MvPolynomial.aeval (fun i : Fin 2 => if i = 0 then u else v) := by
        apply MvPolynomial.algHom_ext
        intro i
        fin_cases i
        · simp [Φ', Φ, H₀, dehomog_homog]
        · simp [Φ', Φ, H₁, dehomog_homog]
      exact AlgHom.congr_fun hc Q
    have hev0_eq : evalX2Zero (Φ' Q3) =
        MvPolynomial.aeval (fun i : Fin 2 => if i = 0 then u_top else v_top) Q := by
      have hc : (evalX2Zero.comp (Φ'.comp (MvPolynomial.aeval
          (fun i : Fin 2 => if i = 0 then (MvPolynomial.X 0 : MvPolynomial (Fin 3) F)
            else MvPolynomial.X 1)))) =
          MvPolynomial.aeval (fun i : Fin 2 => if i = 0 then u_top else v_top) := by
        have h10 : (1 : Fin 2) ≠ 0 := by decide
        apply MvPolynomial.algHom_ext
        intro i
        match i with
        | 0 =>
          simp only [AlgHom.comp_apply, MvPolynomial.aeval_X, ↓reduceIte, Φ', Φ, Subalgebra.coe_val]
          exact evalX2Zero_homog (le_rfl : u.totalDegree ≤ du)
        | 1 =>
          simp only [AlgHom.comp_apply, MvPolynomial.aeval_X, h10, ↓reduceIte, Φ', Φ,
            Subalgebra.coe_val]
          exact evalX2Zero_homog (le_rfl : v.totalDegree ≤ dv)
      exact AlgHom.congr_fun hc Q
    refine ⟨?_, ?_⟩
    · rw [← hde_eq]; exact totalDegree_dehomog_le hΦ'Q3_hom
    · rw [← hde_eq, ← evalX2Zero_homog (totalDegree_dehomog_le hΦ'Q3_hom),
        homog_dehomog hΦ'Q3_hom, hev0_eq]
  -- Injectivity of Φ on w-homogeneous elements by strong induction on W
  have hΦ_inj_hom : ∀ (W : ℕ) (Q : MvPolynomial (Fin 3) F),
      MvPolynomial.IsWeightedHomogeneous w Q W → Φ' Q = 0 → Q = 0 := by
    intro W
    induction W using Nat.strong_induction_on with
    | ind W ih =>
      intro Q hQw hQ0
      let Q0 : MvPolynomial (Fin 2) F :=
        MvPolynomial.aeval (fun i : Fin 3 =>
          match i with
          | ⟨0, _⟩ => MvPolynomial.X 0
          | ⟨1, _⟩ => MvPolynomial.X 1
          | ⟨2, _⟩ => 0) Q
      have hQ0_eval : MvPolynomial.aeval (fun i : Fin 2 => if i = 0 then u_top else v_top) Q0 =
          evalX2Zero (Φ' Q) := by
        have hc : ((MvPolynomial.aeval (fun i : Fin 2 => if i = 0 then u_top else v_top)).comp
            (MvPolynomial.aeval fun i : Fin 3 =>
              match i with
              | ⟨0, _⟩ => MvPolynomial.X 0
              | ⟨1, _⟩ => MvPolynomial.X 1
              | ⟨2, _⟩ => 0)) = evalX2Zero.comp Φ' := by
          have h10 : (1 : Fin 2) ≠ 0 := by decide
          apply MvPolynomial.algHom_ext
          intro i
          match i with
          | 0 =>
            simp only [AlgHom.comp_apply, MvPolynomial.aeval_X, ↓reduceIte, Φ', Φ, Subalgebra.coe_val]
            exact (evalX2Zero_homog (le_rfl : u.totalDegree ≤ du)).symm
          | 1 =>
            simp only [AlgHom.comp_apply, MvPolynomial.aeval_X, h10, ↓reduceIte, Φ', Φ,
              Subalgebra.coe_val]
            exact (evalX2Zero_homog (le_rfl : v.totalDegree ≤ dv)).symm
          | 2 =>
            simp only [AlgHom.comp_apply, MvPolynomial.aeval_X, map_zero, Φ', Φ, Subalgebra.coe_val,
              H₂, evalX2Zero]
        exact AlgHom.congr_fun hc Q
      rw [hQ0, map_zero] at hQ0_eval
      have hQ0_zero : Q0 = 0 := hindep (by rw [hQ0_eval, map_zero])
      -- Every monomial of Q with e 2 = 0 has coefficient 0
      have he2_pos : ∀ e ∈ Q.support, 0 < e 2 := by
        intro e heS
        by_contra h0
        have he2 : e 2 = 0 := by omega
        have hc0 : Q0.coeff (proj2 e) = 0 := by rw [hQ0_zero]; rfl
        have hQ0_eq : Q0 = ∑ e' ∈ Q.support,
            if e' 2 = 0 then MvPolynomial.monomial (proj2 e') (Q.coeff e') else 0 := by
          dsimp [Q0]
          conv_lhs => rw [MvPolynomial.as_sum Q]
          rw [map_sum]
          refine Finset.sum_congr rfl fun e' _ => ?_
          rw [MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq,
            Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_three]
          by_cases h2 : e' 2 = 0
          · simp only [h2, ↓reduceIte, pow_zero, mul_one]
            rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
              Fin.prod_univ_two, proj2_apply_0, proj2_apply_1]
          · simp only [h2, ↓reduceIte, zero_pow h2, mul_zero]
        rw [hQ0_eq, MvPolynomial.coeff_sum] at hc0
        have hsum_eq : (∑ e' ∈ Q.support,
            (if e' 2 = 0 then MvPolynomial.monomial (proj2 e') (Q.coeff e') else 0).coeff (proj2 e)) =
            Q.coeff e := by
          rw [Finset.sum_eq_single e]
          · simp [he2]
          · intro e' _ hne
            split_ifs with h2'
            · rw [MvPolynomial.coeff_monomial]
              have hneq : proj2 e' ≠ proj2 e := fun hpe => by
                apply hne
                ext i
                fin_cases i
                · change e' 0 = e 0
                  simpa [proj2_apply_0] using congrFun (congrArg DFunLike.coe hpe) 0
                · change e' 1 = e 1
                  simpa [proj2_apply_1] using congrFun (congrArg DFunLike.coe hpe) 1
                · change e' 2 = e 2; rw [h2', he2]
              simp [hneq]
            · rfl
          · intro hnot; exact absurd heS hnot
        rw [hsum_eq] at hc0
        exact MvPolynomial.mem_support_iff.mp heS hc0
      cases W with
      | zero =>
        by_contra hne
        obtain ⟨e, heS⟩ := MvPolynomial.support_nonempty.mpr hne
        have hpos := he2_pos e heS
        have hwe := hQw (MvPolynomial.mem_support_iff.mp heS)
        rw [finsupp_weight_fin3] at hwe
        simp only [w, mul_one] at hwe
        omega
      | succ W' =>
        let Q1 : MvPolynomial (Fin 3) F :=
          ∑ e ∈ Q.support, MvPolynomial.monomial
            (Finsupp.single 0 (e 0) + Finsupp.single 1 (e 1) + Finsupp.single 2 (e 2 - 1))
            (Q.coeff e)
        have hQ_eq : Q = MvPolynomial.X 2 * Q1 := by
          conv_lhs => rw [MvPolynomial.as_sum Q]
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun e heS => ?_
          have hpos := he2_pos e heS
          rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul]
          have hexp : Finsupp.single (2 : Fin 3) 1 +
              (Finsupp.single 0 (e 0) + Finsupp.single 1 (e 1) + Finsupp.single 2 (e 2 - 1)) = e := by
            ext i
            fin_cases i
            · simp
            · simp
            · simp; omega
          rw [hexp]
        have hQ1_w : MvPolynomial.IsWeightedHomogeneous w Q1 W' := by
          intro e' he'
          rw [MvPolynomial.coeff_sum] at he'
          obtain ⟨e, heS, hdne⟩ := Finset.exists_ne_zero_of_sum_ne_zero he'
          rw [MvPolynomial.coeff_monomial] at hdne
          split_ifs at hdne with heq
          · subst heq
            have hpos := he2_pos e heS
            have hwe := hQw (MvPolynomial.mem_support_iff.mp heS)
            rw [finsupp_weight_fin3] at hwe ⊢
            simp only [w, mul_one, Finsupp.add_apply, Finsupp.single_apply] at hwe ⊢
            norm_num at hwe ⊢
            omega
          · exact absurd rfl hdne
        have hΦQ1 : Φ' Q1 = 0 := by
          have hmul : H₂ * Φ' Q1 = 0 := by
            have := hQ0
            rw [hQ_eq, map_mul] at this
            simpa [Φ', Φ, H₂] using this
          exact (mul_eq_zero.mp hmul).resolve_left (MvPolynomial.X_ne_zero 2)
        have hQ1_zero : Q1 = 0 := ih W' (Nat.lt_succ_self W') Q1 hQ1_w hΦQ1
        rw [hQ_eq, hQ1_zero, mul_zero]
  refine ⟨3, Φ, ∅, ?_, ?_, by simp⟩
  · -- Surjectivity of Φ
    rintro ⟨H, hH⟩
    have hH_sum := (MvPolynomial.sum_homogeneousComponent H).symm
    suffices ∀ D : ℕ, ∀ H_D : MvPolynomial (Fin 3) F,
        H_D.IsHomogeneous D → (hmem : H_D ∈ invariants G) →
        ∃ Q : MvPolynomial (Fin 3) F, Φ' Q = H_D by
      have hex : ∀ i ∈ Finset.range (H.totalDegree + 1),
          ∃ Q : MvPolynomial (Fin 3) F, Φ' Q = MvPolynomial.homogeneousComponent i H := fun i _ =>
        this i (MvPolynomial.homogeneousComponent i H)
          (MvPolynomial.homogeneousComponent_isHomogeneous i H)
          (homogeneousComponent_mem_invariants G hH i)
      choose Q_fn hQ_fn using hex
      refine ⟨∑ i ∈ Finset.range (H.totalDegree + 1),
        if hi : i ∈ Finset.range (H.totalDegree + 1) then Q_fn i hi else 0, Subtype.ext ?_⟩
      change Φ' _ = H
      rw [map_sum]
      conv_rhs => rw [hH_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      simp only [hi, ↓reduceDIte]
      exact hQ_fn i hi
    intro D H_D hHD_hom hHD_mem
    have hde_inv : ∀ g ∈ G,
        affSubst ((g : GL (Fin 3) F) : Matrix (Fin 3) (Fin 3) F) (dehomog H_D) = dehomog H_D := by
      intro g hg
      rw [← dehomog_linSubst (hU g hg), (mem_invariants_iff G H_D).mp hHD_mem g hg]
    obtain ⟨P, hP_eq⟩ := hgen (dehomog H_D) hde_inv
    by_cases hP0 : P = 0
    · refine ⟨0, ?_⟩
      rw [map_zero]
      have hde0 : dehomog H_D = 0 := by rw [hP_eq, hP0, map_zero]
      exact (homog_eq_of_isHomogeneous hHD_hom (MvPolynomial.isHomogeneous_zero _ _ D)
        (by rw [hde0, map_zero])).symm
    · -- Let W be the maximum w2-weight of any monomial in P.support
      have hneS : P.support.Nonempty := MvPolynomial.support_nonempty.mpr hP0
      let wFun : (Fin 2 →₀ ℕ) → ℕ := fun d => d 0 * du + d 1 * dv
      let W : ℕ := P.support.sup wFun
      have hW_le : W ≤ D := by
        have hPW_ne : MvPolynomial.weightedHomogeneousComponent w2 W P ≠ 0 := by
          obtain ⟨d₀, hd₀S, hd₀W⟩ := Finset.exists_mem_eq_sup P.support hneS wFun
          intro hzero
          have hc := congrArg (fun p : MvPolynomial (Fin 2) F => p.coeff d₀) hzero
          rw [MvPolynomial.coeff_weightedHomogeneousComponent] at hc
          change (if Finsupp.weight w2 d₀ = W then P.coeff d₀ else 0) = 0 at hc
          have hwt : Finsupp.weight w2 d₀ = W := by
            rw [finsupp_weight_fin2]; simpa [w2, wFun] using hd₀W.symm
          simp only [hwt, ↓reduceIte] at hc
          exact MvPolynomial.mem_support_iff.mp hd₀S hc
        -- Sum over k ∈ range (W + 1) of weightedHomogeneousComponent w2 k P equals P
        have hP_decomp : ∑ k ∈ Finset.range (W + 1),
            MvPolynomial.weightedHomogeneousComponent w2 k P = P := by
          ext d
          rw [MvPolynomial.coeff_sum]
          by_cases hdS : d ∈ P.support
          · have hwd_le : Finsupp.weight w2 d ≤ W := by
              have hle : wFun d ≤ W := Finset.le_sup (f := wFun) hdS
              rw [finsupp_weight_fin2]
              simpa [w2, wFun] using hle
            rw [Finset.sum_eq_single (Finsupp.weight w2 d)]
            · rw [MvPolynomial.coeff_weightedHomogeneousComponent]; simp
            · intro k _ hne
              rw [MvPolynomial.coeff_weightedHomogeneousComponent]
              simp [Ne.symm hne]
            · intro hnot
              exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hwd_le)) hnot
          · have hc0 : P.coeff d = 0 := MvPolynomial.notMem_support_iff.mp hdS
            rw [hc0]
            refine Finset.sum_eq_zero fun k _ => ?_
            rw [MvPolynomial.coeff_weightedHomogeneousComponent]
            split_ifs <;> simp [hc0]
        have hcompW : MvPolynomial.homogeneousComponent W (dehomog H_D) =
            MvPolynomial.aeval (fun i : Fin 2 => if i = 0 then u_top else v_top)
              (MvPolynomial.weightedHomogeneousComponent w2 W P) := by
          rw [hP_eq]
          conv_lhs => rw [← hP_decomp]
          rw [map_sum, map_sum, Finset.sum_range_succ]
          have hlt0 : ∑ k ∈ Finset.range W, MvPolynomial.homogeneousComponent W
              (MvPolynomial.aeval (fun i : Fin 2 => if i = 0 then u else v)
                (MvPolynomial.weightedHomogeneousComponent w2 k P)) = 0 := by
            refine Finset.sum_eq_zero fun k hk => ?_
            have hdeg := (htop_eval k (MvPolynomial.weightedHomogeneousComponent w2 k P)
              (MvPolynomial.weightedHomogeneousComponent_isWeightedHomogeneous k P)).1
            exact MvPolynomial.homogeneousComponent_eq_zero W _
              (hdeg.trans_lt (Finset.mem_range.mp hk))
          rw [hlt0, zero_add]
          exact (htop_eval W (MvPolynomial.weightedHomogeneousComponent w2 W P)
            (MvPolynomial.weightedHomogeneousComponent_isWeightedHomogeneous W P)).2
        have hcompW_ne : MvPolynomial.homogeneousComponent W (dehomog H_D) ≠ 0 := by
          rw [hcompW]
          intro h0
          exact hPW_ne (hindep (by rw [h0, map_zero]))
        by_contra hgt
        have hlt : (dehomog H_D).totalDegree < W :=
          (totalDegree_dehomog_le hHD_hom).trans_lt (by omega)
        exact hcompW_ne (MvPolynomial.homogeneousComponent_eq_zero W _ hlt)
      -- Construct Q lifting P to degree D using X 2
      let Q : MvPolynomial (Fin 3) F :=
        ∑ d ∈ P.support, MvPolynomial.C (P.coeff d) *
          MvPolynomial.X 0 ^ d 0 * MvPolynomial.X 1 ^ d 1 *
          MvPolynomial.X 2 ^ (D - (d 0 * du + d 1 * dv))
      refine ⟨Q, ?_⟩
      have hQ_hom : (Φ' Q).IsHomogeneous D := by
        rw [map_sum]
        refine MvPolynomial.IsHomogeneous.sum _ _ _ fun d hdS => ?_
        have hle : d 0 * du + d 1 * dv ≤ D := (Finset.le_sup (f := wFun) hdS).trans hW_le
        simp only [map_mul, map_pow, Φ', Φ, AlgHom.comp_apply, MvPolynomial.aeval_C,
          MvPolynomial.aeval_X, Subalgebra.coe_val, Subalgebra.coe_algebraMap,
          MvPolynomial.algebraMap_eq]
        have h0 : (MvPolynomial.C (P.coeff d) * H₀ ^ d 0).IsHomogeneous (du * d 0) := by
          simpa [zero_add] using (MvPolynomial.isHomogeneous_C (Fin 3) (P.coeff d)).mul
            (hH₀_hom.pow (d 0))
        have h1 : (H₁ ^ d 1).IsHomogeneous (dv * d 1) := hH₁_hom.pow (d 1)
        have h2 : (H₂ ^ (D - (d 0 * du + d 1 * dv))).IsHomogeneous (1 * (D - (d 0 * du + d 1 * dv))) :=
          hH₂_hom.pow _
        have hmul_hom := (h0.mul h1).mul h2
        have hsum : du * d 0 + dv * d 1 + 1 * (D - (d 0 * du + d 1 * dv)) = D := by
          have : du * d 0 = d 0 * du := mul_comm _ _
          have : dv * d 1 = d 1 * dv := mul_comm _ _
          omega
        rw [hsum] at hmul_hom
        exact hmul_hom
      refine homog_eq_of_isHomogeneous hQ_hom hHD_hom ?_
      rw [hP_eq, MvPolynomial.as_sum P, map_sum, map_sum, map_sum]
      refine Finset.sum_congr rfl fun d _ => ?_
      simp only [map_mul, map_pow, Φ', Φ, AlgHom.comp_apply, MvPolynomial.aeval_C,
        MvPolynomial.aeval_X, Subalgebra.coe_val, Subalgebra.coe_algebraMap,
        MvPolynomial.algebraMap_eq, H₀, H₁, H₂, dehomog_homog]
      rw [show dehomog (MvPolynomial.X 2 : MvPolynomial (Fin 3) F) = 1 by simp [dehomog],
        one_pow, mul_one, MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq,
        Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two]
      simp [mul_assoc]
  · -- Kernel of Φ is 0
    rw [Finset.coe_empty, Ideal.span_empty]
    ext Q
    simp only [RingHom.mem_ker, Ideal.mem_bot]
    constructor
    · intro hQ
      have hQ' : Φ' Q = 0 := by
        change (Φ Q).1 = 0
        rw [hQ]; rfl
      -- Decompose Q into w-homogeneous pieces using a finite range
      let wFun3 : (Fin 3 →₀ ℕ) → ℕ := fun e => e 0 * du + e 1 * dv + e 2
      let M : ℕ := Q.support.sup wFun3
      have hQ_decomp : ∑ k ∈ Finset.range (M + 1),
          MvPolynomial.weightedHomogeneousComponent w k Q = Q := by
        ext e
        rw [MvPolynomial.coeff_sum]
        by_cases heS : e ∈ Q.support
        · have hwe_le : Finsupp.weight w e ≤ M := by
            have hle : wFun3 e ≤ M := Finset.le_sup (f := wFun3) heS
            rw [finsupp_weight_fin3]
            simpa [w, wFun3] using hle
          rw [Finset.sum_eq_single (Finsupp.weight w e)]
          · rw [MvPolynomial.coeff_weightedHomogeneousComponent]; simp
          · intro k _ hne
            rw [MvPolynomial.coeff_weightedHomogeneousComponent]
            simp [Ne.symm hne]
          · intro hnot
            exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hwe_le)) hnot
        · have hc0 : Q.coeff e = 0 := MvPolynomial.notMem_support_iff.mp heS
          rw [hc0]
          refine Finset.sum_eq_zero fun k _ => ?_
          rw [MvPolynomial.coeff_weightedHomogeneousComponent]
          split_ifs <;> simp [hc0]
      rw [← hQ_decomp]
      refine Finset.sum_eq_zero fun k hk => ?_
      refine hΦ_inj_hom k _ (MvPolynomial.weightedHomogeneousComponent_isWeightedHomogeneous k Q) ?_
      have hcomp := congrArg (MvPolynomial.homogeneousComponent k) hQ'
      rw [map_zero, ← hQ_decomp, map_sum, map_sum] at hcomp
      rw [Finset.sum_eq_single k] at hcomp
      · rw [homogComp_eq_self_of_isHomog
          (hΦ'_hom k _ (MvPolynomial.weightedHomogeneousComponent_isWeightedHomogeneous k Q))] at hcomp
        exact hcomp
      · intro j _ hne
        exact homogComp_eq_zero_of_isHomog_ne
          (hΦ'_hom j _ (MvPolynomial.weightedHomogeneousComponent_isWeightedHomogeneous j Q)) hne
      · intro hnot; exact absurd hk hnot
    · rintro rfl; exact map_zero Φ

/-! Part 3E: Case 1 (a = 0 for all g ∈ G) via Popov Reduction -/

/-- Algebraic independence of `α x₀^(p^a) + β x₁^(p^a)` and `γ x₀^(p^b) + δ x₁^(p^b)`
    over ANY field `F` of characteristic `p` whenever `a ≥ b` and `α δ^(p^(a-b)) ≠ β γ^(p^(a-b))`. -/
lemma algIndep_addTop {p : ℕ} (hp : p.Prime) [CharP F p]
    (a b : ℕ) (hab : b ≤ a) (α β γ δ : F)
    (hdet : α * δ ^ (p ^ (a - b)) ≠ β * γ ^ (p ^ (a - b))) :
    Function.Injective (MvPolynomial.aeval (R := F) (fun i : Fin 2 =>
      if i = 0 then MvPolynomial.C α * MvPolynomial.X (0 : Fin 2) ^ (p ^ a) +
          MvPolynomial.C β * MvPolynomial.X (1 : Fin 2) ^ (p ^ a)
      else MvPolynomial.C γ * MvPolynomial.X (0 : Fin 2) ^ (p ^ b) +
          MvPolynomial.C δ * MvPolynomial.X (1 : Fin 2) ^ (p ^ b))) := by
  let uTop : MvPolynomial (Fin 2) F :=
    MvPolynomial.C α * MvPolynomial.X 0 ^ (p ^ a) + MvPolynomial.C β * MvPolynomial.X 1 ^ (p ^ a)
  let vTop : MvPolynomial (Fin 2) F :=
    MvPolynomial.C γ * MvPolynomial.X 0 ^ (p ^ b) + MvPolynomial.C δ * MvPolynomial.X 1 ^ (p ^ b)
  -- Helper assuming γ ≠ 0
  have hmain : ∀ (α' β' γ' δ' : F), γ' ≠ 0 →
      α' * δ' ^ (p ^ (a - b)) ≠ β' * γ' ^ (p ^ (a - b)) →
      Function.Injective (MvPolynomial.aeval (R := F) (fun i : Fin 2 =>
        if i = 0 then MvPolynomial.C α' * MvPolynomial.X (0 : Fin 2) ^ (p ^ a) +
            MvPolynomial.C β' * MvPolynomial.X (1 : Fin 2) ^ (p ^ a)
        else MvPolynomial.C γ' * MvPolynomial.X (0 : Fin 2) ^ (p ^ b) +
            MvPolynomial.C δ' * MvPolynomial.X (1 : Fin 2) ^ (p ^ b))) := by
    intro α' β' γ' δ' hγ' hdet'
    let U' : MvPolynomial (Fin 2) F :=
      MvPolynomial.C α' * MvPolynomial.X 0 ^ (p ^ a) + MvPolynomial.C β' * MvPolynomial.X 1 ^ (p ^ a)
    let V' : MvPolynomial (Fin 2) F :=
      MvPolynomial.C γ' * MvPolynomial.X 0 ^ (p ^ b) + MvPolynomial.C δ' * MvPolynomial.X 1 ^ (p ^ b)
    let q := p ^ (a - b)
    have hq_mul : p ^ b * q = p ^ a := by
      dsimp [q]
      rw [← pow_add, Nat.add_sub_of_le hab]
    let lam : F := α' * (γ' ^ q)⁻¹
    let Δ : F := β' - lam * δ' ^ q
    have hγq : γ' ^ q ≠ 0 := pow_ne_zero q hγ'
    have hΔ : Δ ≠ 0 := by
      intro h0
      apply hdet'
      have hβ' : β' = lam * δ' ^ q := sub_eq_zero.mp h0
      rw [hβ']
      dsimp [lam]
      calc α' * δ' ^ q = α' * ((γ' ^ q)⁻¹ * γ' ^ q) * δ' ^ q := by
            rw [inv_mul_cancel₀ hγq, mul_one]
        _ = α' * (γ' ^ q)⁻¹ * δ' ^ q * γ' ^ q := by ring
    have hU'_eq : U' = MvPolynomial.C lam * V' ^ q + MvPolynomial.C Δ * MvPolynomial.X 1 ^ (p ^ a) := by
      have hVq : V' ^ q = MvPolynomial.C (γ' ^ q) * MvPolynomial.X 0 ^ (p ^ a) +
          MvPolynomial.C (δ' ^ q) * MvPolynomial.X 1 ^ (p ^ a) := by
        dsimp [V', q]
        rw [add_pow_char_pow_alg F p hp, mul_pow, mul_pow, ← map_pow, ← map_pow,
          ← pow_mul, ← pow_mul, hq_mul]
      rw [hVq]
      dsimp [U', lam, Δ]
      have h1 : (MvPolynomial.C (α' * (γ' ^ q)⁻¹) : MvPolynomial (Fin 2) F) * MvPolynomial.C (γ' ^ q) =
          MvPolynomial.C α' := by
        rw [← map_mul, mul_assoc, inv_mul_cancel₀ hγq, mul_one]
      have h2 : (MvPolynomial.C (α' * (γ' ^ q)⁻¹) : MvPolynomial (Fin 2) F) * MvPolynomial.C (δ' ^ q) +
          MvPolynomial.C (β' - α' * (γ' ^ q)⁻¹ * δ' ^ q) = MvPolynomial.C β' := by
        rw [← map_mul, ← map_add]
        congr 1; ring
      calc (MvPolynomial.C α' : MvPolynomial (Fin 2) F) * MvPolynomial.X 0 ^ p ^ a +
            MvPolynomial.C β' * MvPolynomial.X 1 ^ p ^ a
          = (MvPolynomial.C (α' * (γ' ^ q)⁻¹) * MvPolynomial.C (γ' ^ q)) * MvPolynomial.X 0 ^ p ^ a +
            (MvPolynomial.C (α' * (γ' ^ q)⁻¹) * MvPolynomial.C (δ' ^ q) +
              MvPolynomial.C (β' - α' * (γ' ^ q)⁻¹ * δ' ^ q)) * MvPolynomial.X 1 ^ p ^ a := by
            rw [h1, h2]
        _ = MvPolynomial.C (α' * (γ' ^ q)⁻¹) *
              (MvPolynomial.C (γ' ^ q) * MvPolynomial.X 0 ^ p ^ a +
               MvPolynomial.C (δ' ^ q) * MvPolynomial.X 1 ^ p ^ a) +
            MvPolynomial.C (β' - α' * (γ' ^ q)⁻¹ * δ' ^ q) * MvPolynomial.X 1 ^ p ^ a := by ring
    -- Invertible automorphism τ : (U, V) ↦ (lam * V^q + Δ * U, V)
    let τ : MvPolynomial (Fin 2) F ≃ₐ[F] MvPolynomial (Fin 2) F :=
      AlgEquiv.ofAlgHom
        (MvPolynomial.aeval fun i : Fin 2 =>
          if i = 0 then MvPolynomial.C lam * MvPolynomial.X 1 ^ q + MvPolynomial.C Δ * MvPolynomial.X 0
          else MvPolynomial.X 1)
        (MvPolynomial.aeval fun i : Fin 2 =>
          if i = 0 then MvPolynomial.C Δ⁻¹ * (MvPolynomial.X 0 - MvPolynomial.C lam * MvPolynomial.X 1 ^ q)
          else MvPolynomial.X 1)
        (by
          have h10 : (1 : Fin 2) ≠ 0 := by decide
          apply MvPolynomial.algHom_ext; intro i
          match i with
          | 0 =>
            simp only [AlgHom.comp_apply, AlgHom.id_apply, MvPolynomial.aeval_X,
              ↓reduceIte, map_mul, map_sub, map_pow,
              MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq, h10]
            have hinv : (MvPolynomial.C Δ⁻¹ : MvPolynomial (Fin 2) F) * MvPolynomial.C Δ = 1 := by
              rw [← map_mul, inv_mul_cancel₀ hΔ, map_one]
            calc (MvPolynomial.C Δ⁻¹ : MvPolynomial (Fin 2) F) * (MvPolynomial.C lam * MvPolynomial.X 1 ^ q +
                  MvPolynomial.C Δ * MvPolynomial.X 0 - MvPolynomial.C lam * MvPolynomial.X 1 ^ q)
                = (MvPolynomial.C Δ⁻¹ * MvPolynomial.C Δ) * MvPolynomial.X 0 := by ring
              _ = MvPolynomial.X 0 := by rw [hinv, one_mul]
          | 1 => simp)
        (by
          have h10 : (1 : Fin 2) ≠ 0 := by decide
          apply MvPolynomial.algHom_ext; intro i
          match i with
          | 0 =>
            simp only [AlgHom.comp_apply, AlgHom.id_apply, MvPolynomial.aeval_X,
              ↓reduceIte, map_add, map_mul, map_pow,
              MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq, h10]
            have hinv : (MvPolynomial.C Δ : MvPolynomial (Fin 2) F) * MvPolynomial.C Δ⁻¹ = 1 := by
              rw [← map_mul, mul_inv_cancel₀ hΔ, map_one]
            calc (MvPolynomial.C lam : MvPolynomial (Fin 2) F) * MvPolynomial.X 1 ^ q +
                  MvPolynomial.C Δ * (MvPolynomial.C Δ⁻¹ *
                    (MvPolynomial.X 0 - MvPolynomial.C lam * MvPolynomial.X 1 ^ q))
                = MvPolynomial.C lam * MvPolynomial.X 1 ^ q +
                  (MvPolynomial.C Δ * MvPolynomial.C Δ⁻¹) *
                    (MvPolynomial.X 0 - MvPolynomial.C lam * MvPolynomial.X 1 ^ q) := by ring
              _ = MvPolynomial.X 0 := by rw [hinv]; ring
          | 1 => simp)
    -- Show aeval ![X₁^(p^a), V'] is injective via mv2ToPolyPoly
    have hcomp_eq : (MvPolynomial.aeval (fun i : Fin 2 => if i = 0 then U' else V')) =
        (MvPolynomial.aeval (fun i : Fin 2 =>
          if i = 0 then MvPolynomial.X 1 ^ (p ^ a) else V')).comp τ.toAlgHom := by
      apply MvPolynomial.algHom_ext; intro i; fin_cases i
      · simp [τ, hU'_eq]
      · simp [τ]
    rw [hcomp_eq, AlgHom.coe_comp]
    refine Function.Injective.comp ?_ τ.injective
    -- Injectivity of aeval ![X₁^(p^a), V']
    rw [injective_iff_map_eq_zero]
    intro P hP0
    -- Write P as polynomial in X 1 (the V'-variable) with coefficients in F[X 0]
    let swap2 : MvPolynomial (Fin 2) F ≃ₐ[F] MvPolynomial (Fin 2) F :=
      AlgEquiv.ofAlgHom
        (MvPolynomial.aeval fun i : Fin 2 => if i = 0 then MvPolynomial.X 1 else MvPolynomial.X 0)
        (MvPolynomial.aeval fun i : Fin 2 => if i = 0 then MvPolynomial.X 1 else MvPolynomial.X 0)
        (by apply MvPolynomial.algHom_ext; intro i; fin_cases i <;> simp)
        (by apply MvPolynomial.algHom_ext; intro i; fin_cases i <;> simp)
    let Q : Polynomial (Polynomial F) := mv2ToPolyPoly (swap2 P)
    -- Map Q via (coeff poly c ↦ c.comp (X^(p^a))) and X ↦ mv2ToPolyPoly V'
    let Vpoly : Polynomial (Polynomial F) :=
      Polynomial.C (Polynomial.C γ') * Polynomial.X ^ (p ^ b) +
      Polynomial.C (Polynomial.C δ' * Polynomial.X ^ (p ^ b))
    have hVpoly : mv2ToPolyPoly V' = Vpoly := by
      simp [V', Vpoly, mv2ToPolyPoly]
    have hVpoly_deg : Vpoly.natDegree = p ^ b := by
      have h1 : (Polynomial.C (Polynomial.C γ') * Polynomial.X ^ (p ^ b) :
          Polynomial (Polynomial F)).natDegree = p ^ b := by
        rw [Polynomial.natDegree_C_mul (Polynomial.C_ne_zero.mpr hγ'), Polynomial.natDegree_X_pow]
      have h2 : (Polynomial.C (Polynomial.C δ' * Polynomial.X ^ (p ^ b)) :
          Polynomial (Polynomial F)).natDegree = 0 := Polynomial.natDegree_C _
      have hpos : 0 < p ^ b := pow_pos hp.pos b
      rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (by omega), h1]
    have hQ_eval : (Q.map (Polynomial.compRingHom (Polynomial.X ^ (p ^ a)))).comp Vpoly = 0 := by
      have hbridge : ∀ R : MvPolynomial (Fin 2) F,
          mv2ToPolyPoly (MvPolynomial.aeval (fun i : Fin 2 =>
            if i = 0 then MvPolynomial.X 1 ^ (p ^ a) else V') R) =
          ((mv2ToPolyPoly (swap2 R)).map
            (Polynomial.compRingHom (Polynomial.X ^ (p ^ a)))).comp Vpoly := by
        intro R
        let lhs : MvPolynomial (Fin 2) F →ₐ[F] Polynomial (Polynomial F) :=
          mv2ToPolyPoly.toAlgHom.comp (MvPolynomial.aeval (fun i : Fin 2 =>
            if i = 0 then MvPolynomial.X 1 ^ (p ^ a) else V'))
        let compAlg : Polynomial F →ₐ[F] Polynomial F :=
          Polynomial.aeval (Polynomial.X ^ (p ^ a) : Polynomial F)
        let evalV : Polynomial (Polynomial F) →ₐ[F] Polynomial (Polynomial F) :=
          polyCompAlgHom compAlg Vpoly
        have hsw0 : swap2 (MvPolynomial.X 0) = MvPolynomial.X 1 := by simp [swap2]
        have hsw1 : swap2 (MvPolynomial.X 1) = MvPolynomial.X 0 := by simp [swap2]
        have h10 : (1 : Fin 2) ≠ 0 := by decide
        have hcomp_eq' : lhs = evalV.comp (mv2ToPolyPoly.toAlgHom.comp swap2.toAlgHom) := by
          apply MvPolynomial.algHom_ext; intro i
          match i with
          | 0 =>
            simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, lhs, MvPolynomial.aeval_X,
              ↓reduceIte, map_pow, hsw0, mv2ToPolyPoly_X1, evalV, polyCompAlgHom_C, compAlg,
              Polynomial.aeval_X]
          | 1 =>
            simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, lhs, MvPolynomial.aeval_X,
              h10, ↓reduceIte, hVpoly, hsw1, mv2ToPolyPoly_X0, evalV, polyCompAlgHom_X]
        have hcompAlg_eq : compAlg.toRingHom = Polynomial.compRingHom (Polynomial.X ^ (p ^ a)) := by
          ext c
          · simp [compAlg]
          · simp [compAlg]
        have h := AlgHom.congr_fun hcomp_eq' R
        simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, lhs, evalV, polyCompAlgHom_apply] at h
        rw [hcompAlg_eq] at h
        exact h
      rw [← hbridge P, hP0, map_zero]
    -- Since Vpoly has positive degree p^b over domain Polynomial F, comp Vpoly = 0 ⇒ map = 0
    have hQmap0 : Q.map (Polynomial.compRingHom (Polynomial.X ^ (p ^ a))) = 0 := by
      by_contra hne
      have hdeg := congrArg Polynomial.natDegree hQ_eval
      rw [Polynomial.natDegree_comp, hVpoly_deg, Polynomial.natDegree_zero] at hdeg
      have hpos : 0 < p ^ b := pow_pos hp.pos b
      have hd0 : (Q.map (Polynomial.compRingHom (Polynomial.X ^ (p ^ a)))).natDegree = 0 := by
        rcases Nat.mul_eq_zero.mp hdeg with h1 | h2
        · exact h1
        · omega
      rw [Polynomial.eq_C_of_natDegree_eq_zero hd0, Polynomial.C_comp] at hQ_eval
      rw [Polynomial.eq_C_of_natDegree_eq_zero hd0] at hne
      exact hne hQ_eval
    -- compRingHom (X^(p^a)) is injective on Polynomial F
    have hcomp_inj : Function.Injective (Polynomial.compRingHom (Polynomial.X ^ (p ^ a) : Polynomial F)) := by
      rw [injective_iff_map_eq_zero]
      intro c hc
      change c.comp (Polynomial.X ^ (p ^ a)) = 0 at hc
      by_contra hne
      have hdeg := congrArg Polynomial.natDegree hc
      rw [Polynomial.natDegree_comp, Polynomial.natDegree_X_pow, Polynomial.natDegree_zero] at hdeg
      have hpos : 0 < p ^ a := pow_pos hp.pos a
      have hd0 : c.natDegree = 0 := by
        rcases Nat.mul_eq_zero.mp hdeg with h1 | h2
        · exact h1
        · omega
      rw [Polynomial.eq_C_of_natDegree_eq_zero hd0, Polynomial.C_comp] at hc
      rw [Polynomial.eq_C_of_natDegree_eq_zero hd0] at hne
      exact hne hc
    have hQ0 : Q = 0 := by
      rw [Polynomial.as_sum_range Q]
      refine Finset.sum_eq_zero fun n _ => ?_
      have hcn : Q.coeff n = 0 := by
        apply hcomp_inj
        have := congrArg (fun T : Polynomial (Polynomial F) => T.coeff n) hQmap0
        simpa [Polynomial.coeff_map] using this
      simp [hcn]
    exact swap2.injective (mv2ToPolyPoly.injective (by simpa [Q] using hQ0))
  by_cases hγ : γ ≠ 0
  · exact hmain α β γ δ hγ hdet
  · push Not at hγ
    have hδ : δ ≠ 0 := by
      intro h0
      apply hdet
      rw [hγ, h0, zero_pow (pow_ne_zero _ hp.ne_zero), mul_zero, mul_zero]
    -- Swap x₀ and x₁ in codomain via swap2
    let swap2 : MvPolynomial (Fin 2) F ≃ₐ[F] MvPolynomial (Fin 2) F :=
      AlgEquiv.ofAlgHom
        (MvPolynomial.aeval fun i : Fin 2 => if i = 0 then MvPolynomial.X 1 else MvPolynomial.X 0)
        (MvPolynomial.aeval fun i : Fin 2 => if i = 0 then MvPolynomial.X 1 else MvPolynomial.X 0)
        (by apply MvPolynomial.algHom_ext; intro i; fin_cases i <;> simp)
        (by apply MvPolynomial.algHom_ext; intro i; fin_cases i <;> simp)
    have hcomp : swap2.toAlgHom.comp (MvPolynomial.aeval (fun i : Fin 2 =>
        if i = 0 then uTop else vTop)) =
        MvPolynomial.aeval (fun i : Fin 2 =>
          if i = 0 then MvPolynomial.C β * MvPolynomial.X 0 ^ (p ^ a) +
              MvPolynomial.C α * MvPolynomial.X 1 ^ (p ^ a)
          else MvPolynomial.C δ * MvPolynomial.X 0 ^ (p ^ b) +
              MvPolynomial.C γ * MvPolynomial.X 1 ^ (p ^ b)) := by
      apply MvPolynomial.algHom_ext; intro i; fin_cases i
      · simp [swap2, uTop, add_comm]
      · simp [swap2, vTop, add_comm]
    have hinj := hmain β α δ γ hδ (Ne.symm hdet)
    intro P₁ P₂ hEq
    apply hinj
    rw [← hcomp]
    exact congrArg swap2 hEq

/-- Representation of an additive bivariate polynomial `A(x₀) + B(x₁)` with `A, B : IsAddPoly p`. -/
def IsAddBiPoly (p : ℕ) (f : MvPolynomial (Fin 2) F) : Prop :=
  ∃ A B : Polynomial F, IsAddPoly p A ∧ IsAddPoly p B ∧
    f = Polynomial.aeval (MvPolynomial.X 0) A + Polynomial.aeval (MvPolynomial.X 1) B

lemma IsAddBiPoly.pow_p_pow {p : ℕ} (hp : p.Prime) [CharP F p] {f : MvPolynomial (Fin 2) F}
    (hf : IsAddBiPoly p f) (k : ℕ) : IsAddBiPoly p (f ^ (p ^ k)) := by
  rcases hf with ⟨A, B, hA, hB, rfl⟩
  refine ⟨A ^ (p ^ k), B ^ (p ^ k), hA.pow_p_pow hp k, hB.pow_p_pow hp k, ?_⟩
  rw [add_pow_char_pow_alg F p hp, map_pow, map_pow]

lemma IsAddBiPoly.sub_smul {p : ℕ} {f g : MvPolynomial (Fin 2) F}
    (hf : IsAddBiPoly p f) (hg : IsAddBiPoly p g) (r : F) :
    IsAddBiPoly p (f - MvPolynomial.C r * g) := by
  rcases hf with ⟨A₁, B₁, hA₁, hB₁, rfl⟩
  rcases hg with ⟨A₂, B₂, hA₂, hB₂, rfl⟩
  refine ⟨A₁ - Polynomial.C r * A₂, B₁ - Polynomial.C r * B₂,
    hA₁.sub (hA₂.smul r), hB₁.sub (hB₂.smul r), ?_⟩
  simp only [map_sub, map_mul, Polynomial.aeval_C, MvPolynomial.algebraMap_eq]
  ring

lemma isAddBiPoly_top_form {p : ℕ} (hp : p.Prime) {f : MvPolynomial (Fin 2) F}
    (hf : IsAddBiPoly p f) (hf0 : f ≠ 0) :
    ∃ (e : ℕ) (α β : F),
      f.totalDegree = p ^ e ∧
      (α ≠ 0 ∨ β ≠ 0) ∧
      MvPolynomial.homogeneousComponent (p ^ e) f =
        MvPolynomial.C α * MvPolynomial.X 0 ^ (p ^ e) +
        MvPolynomial.C β * MvPolynomial.X 1 ^ (p ^ e) := by
  classical
  rcases hf with ⟨A, B, ⟨dA, cA, rfl⟩, ⟨dB, cB, rfl⟩, rfl⟩
  let d := max dA dB
  let a : ℕ → F := fun i => if i ≤ dA then cA i else 0
  let b : ℕ → F := fun i => if i ≤ dB then cB i else 0
  have hf_eq : Polynomial.aeval (MvPolynomial.X (0 : Fin 2))
        (∑ i ∈ Finset.range (dA + 1), Polynomial.C (cA i) * Polynomial.X ^ (p ^ i)) +
      Polynomial.aeval (MvPolynomial.X (1 : Fin 2))
        (∑ i ∈ Finset.range (dB + 1), Polynomial.C (cB i) * Polynomial.X ^ (p ^ i)) =
      ∑ i ∈ Finset.range (d + 1),
        (MvPolynomial.C (a i) * MvPolynomial.X 0 ^ (p ^ i) +
         MvPolynomial.C (b i) * MvPolynomial.X 1 ^ (p ^ i)) := by
    rw [Finset.sum_add_distrib, map_sum, map_sum]
    congr 1
    · symm
      rw [← Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ (le_max_left dA dB)))]
      · refine Finset.sum_congr rfl fun i hi => ?_
        have hle : i ≤ dA := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        simp [a, hle, MvPolynomial.algebraMap_eq]
      · intro i _ hi
        have hgt : ¬ i ≤ dA := fun hle => hi (Finset.mem_range.mpr (Nat.lt_succ_iff.mpr hle))
        simp [a, hgt]
    · symm
      rw [← Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ (le_max_right dA dB)))]
      · refine Finset.sum_congr rfl fun i hi => ?_
        have hle : i ≤ dB := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        simp [b, hle, MvPolynomial.algebraMap_eq]
      · intro i _ hi
        have hgt : ¬ i ≤ dB := fun hle => hi (Finset.mem_range.mpr (Nat.lt_succ_iff.mpr hle))
        simp [b, hgt]
  rw [hf_eq] at hf0 ⊢
  let nz : Finset ℕ := (Finset.range (d + 1)).filter (fun i => a i ≠ 0 ∨ b i ≠ 0)
  have hnz_ne : nz.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    apply hf0
    refine Finset.sum_eq_zero fun i hi => ?_
    have hnot : ¬ (a i ≠ 0 ∨ b i ≠ 0) := fun h => by
      have : i ∈ nz := Finset.mem_filter.mpr ⟨hi, h⟩
      rw [hempty] at this; exact Finset.notMem_empty i this
    push Not at hnot
    simp [hnot.1, hnot.2]
  let e := nz.max' hnz_ne
  have he_mem : e ∈ nz := Finset.max'_mem nz hnz_ne
  have he_range : e ∈ Finset.range (d + 1) := (Finset.mem_filter.mp he_mem).1
  have he_nz : a e ≠ 0 ∨ b e ≠ 0 := (Finset.mem_filter.mp he_mem).2
  -- Homogeneity of each i-th summand
  have hterm_hom : ∀ i : ℕ,
      (MvPolynomial.C (a i) * MvPolynomial.X 0 ^ (p ^ i) +
       MvPolynomial.C (b i) * MvPolynomial.X 1 ^ (p ^ i) : MvPolynomial (Fin 2) F).IsHomogeneous
      (p ^ i) := by
    intro i
    refine MvPolynomial.IsHomogeneous.add ?_ ?_
    · simpa [zero_add, one_mul] using
        (MvPolynomial.isHomogeneous_C (Fin 2) (a i)).mul
          ((MvPolynomial.isHomogeneous_X F (0 : Fin 2)).pow (p ^ i))
    · simpa [zero_add, one_mul] using
        (MvPolynomial.isHomogeneous_C (Fin 2) (b i)).mul
          ((MvPolynomial.isHomogeneous_X F (1 : Fin 2)).pow (p ^ i))
  have htop_eq : MvPolynomial.homogeneousComponent (p ^ e)
      (∑ i ∈ Finset.range (d + 1),
        (MvPolynomial.C (a i) * MvPolynomial.X (0 : Fin 2) ^ (p ^ i) +
         MvPolynomial.C (b i) * MvPolynomial.X (1 : Fin 2) ^ (p ^ i))) =
      MvPolynomial.C (a e) * MvPolynomial.X (0 : Fin 2) ^ (p ^ e) +
      MvPolynomial.C (b e) * MvPolynomial.X (1 : Fin 2) ^ (p ^ e) := by
    rw [map_sum, Finset.sum_eq_single e]
    · exact homogComp_eq_self_of_isHomog (hterm_hom e)
    · intro i _ hne
      have hpow_ne : p ^ i ≠ p ^ e := fun heq => hne (Nat.pow_right_injective hp.two_le heq)
      exact homogComp_eq_zero_of_isHomog_ne (hterm_hom i) hpow_ne
    · intro hnot; exact absurd he_range hnot
  have htop_ne : MvPolynomial.C (a e) * MvPolynomial.X (0 : Fin 2) ^ (p ^ e) +
      MvPolynomial.C (b e) * MvPolynomial.X (1 : Fin 2) ^ (p ^ e) ≠ 0 := by
    intro h0
    have hpe_ne : p ^ e ≠ 0 := pow_ne_zero e hp.ne_zero
    have hne10 : Finsupp.single (1 : Fin 2) (p ^ e) ≠ Finsupp.single 0 (p ^ e) := by
      intro heq
      have h := congrFun (congrArg DFunLike.coe heq) 0
      simp at h
      exact hpe_ne h.symm
    have hne01 : Finsupp.single (0 : Fin 2) (p ^ e) ≠ Finsupp.single 1 (p ^ e) := Ne.symm hne10
    rcases he_nz with hae | hbe
    · have hc := congrArg (fun q : MvPolynomial (Fin 2) F => q.coeff (Finsupp.single 0 (p ^ e))) h0
      rw [mv_coeff_add, mv_coeff_zero, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_C_mul,
        MvPolynomial.coeff_X_pow, MvPolynomial.coeff_X_pow] at hc
      simp only [ite_true, hne10, ite_false, mul_one, mul_zero, add_zero] at hc
      exact hae hc
    · have hc := congrArg (fun q : MvPolynomial (Fin 2) F => q.coeff (Finsupp.single 1 (p ^ e))) h0
      rw [mv_coeff_add, mv_coeff_zero, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_C_mul,
        MvPolynomial.coeff_X_pow, MvPolynomial.coeff_X_pow] at hc
      simp only [ite_true, hne01, ite_false, mul_one, mul_zero, zero_add] at hc
      exact hbe hc
  have hdeg_le : (∑ i ∈ Finset.range (d + 1),
      (MvPolynomial.C (a i) * MvPolynomial.X (0 : Fin 2) ^ (p ^ i) +
       MvPolynomial.C (b i) * MvPolynomial.X (1 : Fin 2) ^ (p ^ i))).totalDegree ≤ p ^ e := by
    refine totalDegree_finset_sum_le _ _ (p ^ e) fun i hi => ?_
    by_cases hzero : a i = 0 ∧ b i = 0
    · simp [hzero.1, hzero.2]
    · have hinz : i ∈ nz := by
        refine Finset.mem_filter.mpr ⟨hi, ?_⟩
        by_contra h; push Not at h; exact hzero h
      have hle_e : i ≤ e := Finset.le_max' nz i hinz
      have hdeg_i : (MvPolynomial.C (a i) * MvPolynomial.X (0 : Fin 2) ^ (p ^ i) +
          MvPolynomial.C (b i) * MvPolynomial.X (1 : Fin 2) ^ (p ^ i)).totalDegree ≤ p ^ i :=
        (hterm_hom i).totalDegree_le
      exact hdeg_i.trans (Nat.pow_le_pow_right hp.pos hle_e)
  have hdeg_ge : p ^ e ≤ (∑ i ∈ Finset.range (d + 1),
      (MvPolynomial.C (a i) * MvPolynomial.X (0 : Fin 2) ^ (p ^ i) +
       MvPolynomial.C (b i) * MvPolynomial.X (1 : Fin 2) ^ (p ^ i))).totalDegree := by
    by_contra hlt
    push Not at hlt
    have h0 := MvPolynomial.homogeneousComponent_eq_zero (p ^ e) _ hlt
    rw [htop_eq] at h0
    exact htop_ne h0
  exact ⟨e, a e, b e, le_antisymm hdeg_le hdeg_ge, he_nz, htop_eq⟩

lemma case1_isCompleteIntersection3 {p : ℕ} (hp : p.Prime) [CharP F p]
    {G : Subgroup (GL (Fin 3) F)} (hfin : Finite G)
    (hU : ∀ g ∈ G, IsUpperUnitriangular ((g : GL (Fin 3) F) : Matrix (Fin 3) (Fin 3) F))
    (ha0 : ∀ g ∈ G, ((g : GL (Fin 3) F) : Matrix (Fin 3) (Fin 3) F) 0 1 = 0) :
    IsCompleteIntersection3 (invariants G) := by
  classical
  have : Fintype G := Fintype.ofFinite G
  let cOf : G → F := fun g => ((g.1 : GL (Fin 3) F) : Matrix (Fin 3) (Fin 3) F) 0 2
  let bOf : G → F := fun g => ((g.1 : GL (Fin 3) F) : Matrix (Fin 3) (Fin 3) F) 1 2
  have hc_mul : ∀ g₁ g₂ : G, cOf (g₁ * g₂) = cOf g₁ + cOf g₂ := by
    intro g₁ g₂
    rcases hU g₁.1 g₁.2 with ⟨h100, _, _, _, _, _⟩
    rcases hU g₂.1 g₂.2 with ⟨_, _, h222, _, _, _⟩
    have ha1 := ha0 g₁.1 g₁.2
    change (((g₁.1 : Matrix (Fin 3) (Fin 3) F) * (g₂.1 : Matrix (Fin 3) (Fin 3) F)) 0 2) = _
    rw [Matrix.mul_apply, Fin.sum_univ_three, h100, ha1, h222]
    ring
  have hb_mul : ∀ g₁ g₂ : G, bOf (g₁ * g₂) = bOf g₁ + bOf g₂ := by
    intro g₁ g₂
    rcases hU g₁.1 g₁.2 with ⟨_, h111, _, h110, _, _⟩
    rcases hU g₂.1 g₂.2 with ⟨_, _, h222, _, _, _⟩
    change (((g₁.1 : Matrix (Fin 3) (Fin 3) F) * (g₂.1 : Matrix (Fin 3) (Fin 3) F)) 1 2) = _
    rw [Matrix.mul_apply, Fin.sum_univ_three, h110, h111, h222]
    ring
  have hc_one : cOf 1 = 0 := by simp [cOf]
  have hb_one : bOf 1 = 0 := by simp [bOf]
  -- W₀ = {c(g) : b(g) = 0}, W₁ = {b(g) : g ∈ G}
  let W₀ : Finset F := (Finset.univ.filter fun g : G => bOf g = 0).image cOf
  let W₁ : Finset F := Finset.univ.image bOf
  have hW₀ : IsFinAddSubgroup W₀ := by
    refine ⟨Finset.mem_image.mpr ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb_one⟩, hc_one⟩, ?_⟩
    intro x hx y hy
    rcases Finset.mem_image.mp hx with ⟨g₁, hg₁, rfl⟩
    rcases Finset.mem_image.mp hy with ⟨g₂, hg₂, rfl⟩
    refine Finset.mem_image.mpr ⟨g₁ * g₂, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hc_mul g₁ g₂⟩
    rw [hb_mul, (Finset.mem_filter.mp hg₁).2, (Finset.mem_filter.mp hg₂).2, add_zero]
  have hW₁ : IsFinAddSubgroup W₁ := by
    refine ⟨Finset.mem_image.mpr ⟨1, Finset.mem_univ _, hb_one⟩, ?_⟩
    intro x hx y hy
    rcases Finset.mem_image.mp hx with ⟨g₁, _, rfl⟩
    rcases Finset.mem_image.mp hy with ⟨g₂, _, rfl⟩
    exact Finset.mem_image.mpr ⟨g₁ * g₂, Finset.mem_univ _, hb_mul g₁ g₂⟩
  let L₀ : Polynomial F := addPoly W₀
  let L₁ : Polynomial F := addPoly W₁
  have hL₀_add : IsAddPoly p L₀ := addPoly_isAddPoly hp hW₀
  have hL₁_add : IsAddPoly p L₁ := addPoly_isAddPoly hp hW₁
  -- Map b(g) ↦ L₀(c(g)) is well-defined and additive on W₁
  have hL₀_well : ∀ g₁ g₂ : G, bOf g₁ = bOf g₂ → L₀.eval (cOf g₁) = L₀.eval (cOf g₂) := by
    intro g₁ g₂ hbe
    have hdiff : cOf g₁ - cOf g₂ ∈ W₀ := by
      have hc_inv : cOf (g₁ * g₂⁻¹) = cOf g₁ - cOf g₂ := by
        have h1 := hc_mul (g₁ * g₂⁻¹) g₂
        rw [inv_mul_cancel_right] at h1
        exact eq_sub_of_add_eq h1.symm
      have hb_inv : bOf (g₁ * g₂⁻¹) = 0 := by
        have h1 := hb_mul (g₁ * g₂⁻¹) g₂
        rw [inv_mul_cancel_right] at h1
        have : bOf (g₁ * g₂⁻¹) + bOf g₂ = 0 + bOf g₂ := by rw [← h1, hbe, zero_add]
        exact add_right_cancel this
      rw [← hc_inv]
      exact Finset.mem_image.mpr ⟨g₁ * g₂⁻¹, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb_inv⟩, rfl⟩
    have h0 : L₀.eval (cOf g₁ - cOf g₂) = 0 := (addPoly_eval_eq_zero_iff W₀ _).mpr hdiff
    rw [hL₀_add.eval_sub hp] at h0
    exact sub_eq_zero.mp h0
  let φ_map : F → F := fun w =>
    if hw : w ∈ W₁ then L₀.eval (cOf (Classical.choose (Finset.mem_image.mp hw))) else 0
  have hφ_eval : ∀ g : G, φ_map (bOf g) = L₀.eval (cOf g) := by
    intro g
    have hw : bOf g ∈ W₁ := Finset.mem_image_of_mem bOf (Finset.mem_univ g)
    simp only [φ_map, hw, ↓reduceDIte]
    have hspec := Classical.choose_spec (Finset.mem_image.mp hw)
    exact hL₀_well _ g hspec.2
  have hφ_add : ∀ x ∈ W₁, ∀ y ∈ W₁, φ_map (x + y) = φ_map x + φ_map y := by
    intro x hx y hy
    rcases Finset.mem_image.mp hx with ⟨g₁, _, rfl⟩
    rcases Finset.mem_image.mp hy with ⟨g₂, _, rfl⟩
    rw [← hb_mul g₁ g₂, hφ_eval (g₁ * g₂), hφ_eval g₁, hφ_eval g₂, hc_mul g₁ g₂,
      hL₀_add.eval_add hp]
  obtain ⟨q, hq_add, _, hq_eval⟩ := exists_moore_interp hp hW₁ φ_map hφ_add
  let f₁ : MvPolynomial (Fin 2) F :=
    Polynomial.aeval (MvPolynomial.X 0) L₀ - Polynomial.aeval (MvPolynomial.X 1) q
  let f₂ : MvPolynomial (Fin 2) F := Polynomial.aeval (MvPolynomial.X 1) L₁
  have hf₁_bi : IsAddBiPoly p f₁ := ⟨L₀, -q, hL₀_add, hq_add.neg, by simp [f₁, sub_eq_add_neg]⟩
  have hf₂_bi : IsAddBiPoly p f₂ := ⟨0, L₁, IsAddPoly.zero p, hL₁_add, by simp [f₂]⟩
  have hf₁_inv : ∀ g ∈ G, affSubst ((g : GL (Fin 3) F) : Matrix (Fin 3) (Fin 3) F) f₁ = f₁ := by
    intro g hg
    have ha := ha0 g hg
    have hX0 : affSubst ((g : GL (Fin 3) F) : Matrix (Fin 3) (Fin 3) F) (MvPolynomial.X 0) =
        MvPolynomial.X 0 + MvPolynomial.C (cOf ⟨g, hg⟩) := by
      simp [affSubst, ha, cOf]
    have hX1 : affSubst ((g : GL (Fin 3) F) : Matrix (Fin 3) (Fin 3) F) (MvPolynomial.X 1) =
        MvPolynomial.X 1 + MvPolynomial.C (bOf ⟨g, hg⟩) := by
      simp [affSubst, bOf]
    dsimp [f₁]
    rw [map_sub, ← Polynomial.aeval_algHom_apply, ← Polynomial.aeval_algHom_apply, hX0, hX1,
      hL₀_add.aeval_add hp, hq_add.aeval_add hp]
    have hC1 : Polynomial.aeval (MvPolynomial.C (cOf ⟨g, hg⟩) : MvPolynomial (Fin 2) F) L₀ =
        MvPolynomial.C (L₀.eval (cOf ⟨g, hg⟩)) := aeval_C_mv L₀ _
    have hC2 : Polynomial.aeval (MvPolynomial.C (bOf ⟨g, hg⟩) : MvPolynomial (Fin 2) F) q =
        MvPolynomial.C (q.eval (bOf ⟨g, hg⟩)) := aeval_C_mv q _
    rw [hC1, hC2, hq_eval _ (Finset.mem_image_of_mem bOf (Finset.mem_univ ⟨g, hg⟩)), hφ_eval ⟨g, hg⟩]
    ring
  have hf₂_inv : ∀ g ∈ G, affSubst ((g : GL (Fin 3) F) : Matrix (Fin 3) (Fin 3) F) f₂ = f₂ := by
    intro g hg
    have hX1 : affSubst ((g : GL (Fin 3) F) : Matrix (Fin 3) (Fin 3) F) (MvPolynomial.X 1) =
        MvPolynomial.X 1 + MvPolynomial.C (bOf ⟨g, hg⟩) := by
      simp [affSubst, bOf]
    dsimp [f₂]
    rw [← Polynomial.aeval_algHom_apply, hX1, hL₁_add.aeval_add hp]
    have hC : Polynomial.aeval (MvPolynomial.C (bOf ⟨g, hg⟩) : MvPolynomial (Fin 2) F) L₁ =
        MvPolynomial.C (L₁.eval (bOf ⟨g, hg⟩)) := aeval_C_mv L₁ _
    rw [hC, (addPoly_eval_eq_zero_iff W₁ _).mpr (Finset.mem_image_of_mem bOf (Finset.mem_univ ⟨g, hg⟩)),
      map_zero, add_zero]
  -- F[x₀, x₁]^G = F[f₁, f₂] by two applications of univar_invariants_of_finAddSubgroup
  have hgen_f12 : ∀ P : MvPolynomial (Fin 2) F,
      (∀ g ∈ G, affSubst ((g : GL (Fin 3) F) : Matrix (Fin 3) (Fin 3) F) P = P) →
      ∃ Q : MvPolynomial (Fin 2) F,
        P = MvPolynomial.aeval (fun i : Fin 2 => if i = 0 then f₁ else f₂) Q := by
    intro P hPinv
    -- Step 1: K = {g : b(g) = 0} acts on Polynomial (Polynomial F) by X ↦ X + C (C c(g))
    have hP_K : ∀ w ∈ W₀, (mv2ToPolyPoly P).comp
        (Polynomial.X + Polynomial.C (algebraMap F (Polynomial F) w)) = mv2ToPolyPoly P := by
      intro w hw
      rcases Finset.mem_image.mp hw with ⟨g, hgK, rfl⟩
      have hbg : bOf g = 0 := (Finset.mem_filter.mp hgK).2
      have hbridge : ∀ R : MvPolynomial (Fin 2) F,
          mv2ToPolyPoly (affSubst ((g.1 : GL (Fin 3) F) : Matrix (Fin 3) (Fin 3) F) R) =
          (mv2ToPolyPoly R).comp
            (Polynomial.X + Polynomial.C (algebraMap F (Polynomial F) (cOf g))) := by
        intro R
        let shiftHom : Polynomial (Polynomial F) →ₐ[F] Polynomial (Polynomial F) :=
          polyCompAlgHom (AlgHom.id F (Polynomial F))
            (Polynomial.X + Polynomial.C (Polynomial.C (cOf g)))
        have hc : mv2ToPolyPoly.toAlgHom.comp
            (affSubst ((g.1 : GL (Fin 3) F) : Matrix (Fin 3) (Fin 3) F)) =
            shiftHom.comp mv2ToPolyPoly.toAlgHom := by
          apply MvPolynomial.algHom_ext; intro i
          match i with
          | 0 =>
            simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, affSubst, MvPolynomial.aeval_X,
              ha0 g.1 g.2, map_zero, zero_mul, add_zero, map_add, mv2ToPolyPoly_X0,
              shiftHom, polyCompAlgHom_X]
            have hC : mv2ToPolyPoly (MvPolynomial.C (cOf g)) = Polynomial.C (Polynomial.C (cOf g)) := by
              change mv2ToPolyPoly (algebraMap F (MvPolynomial (Fin 2) F) (cOf g)) = _
              rw [mv2ToPolyPoly.commutes]; rfl
            rw [show ((g.1 : Matrix (Fin 3) (Fin 3) F) 0 2) = cOf g from rfl, hC]
          | 1 =>
            simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, affSubst, MvPolynomial.aeval_X,
              show ((g.1 : Matrix (Fin 3) (Fin 3) F) 1 2) = 0 from hbg, map_zero, add_zero,
              mv2ToPolyPoly_X1, shiftHom, polyCompAlgHom_C, AlgHom.id_apply]
        have h := AlgHom.congr_fun hc R
        simpa [shiftHom, polyCompAlgHom_id_apply, Polynomial.algebraMap_eq] using h
      rw [← hbridge P, hPinv g.1 g.2]
    obtain ⟨P₁, hP₁⟩ := univar_invariants_of_finAddSubgroup (R := Polynomial F) hp hW₀
      (mv2ToPolyPoly P).natDegree (mv2ToPolyPoly P) le_rfl hP_K
    -- Rewrite P in terms of (f₁, x₁): L₀(x₀) = f₁ + q(x₁)
    let P₂ : Polynomial (Polynomial F) := P₁.comp (Polynomial.X + Polynomial.C q)
    have hP_from_P₂ : P = MvPolynomial.aeval (fun i : Fin 2 =>
        if i = 0 then f₁ else MvPolynomial.X 1) (mv2ToPolyPoly.symm P₂) := by
      -- Map both sides by mv2ToPolyPoly
      apply mv2ToPolyPoly.injective
      have heval_eq : ∀ T : Polynomial (Polynomial F),
          mv2ToPolyPoly (MvPolynomial.aeval (fun i : Fin 2 =>
            if i = 0 then f₁ else MvPolynomial.X 1) (mv2ToPolyPoly.symm T)) =
          T.comp (L₀.map (algebraMap F (Polynomial F)) - Polynomial.C q) := by
        intro T
        let evHom : Polynomial (Polynomial F) →ₐ[F] Polynomial (Polynomial F) :=
          polyCompAlgHom (AlgHom.id F (Polynomial F))
            (L₀.map (algebraMap F (Polynomial F)) - Polynomial.C q)
        have h10 : (1 : Fin 2) ≠ 0 := by decide
        have hc : (mv2ToPolyPoly.toAlgHom.comp (MvPolynomial.aeval (fun i : Fin 2 =>
            if i = 0 then f₁ else MvPolynomial.X 1))) =
            evHom.comp mv2ToPolyPoly.toAlgHom := by
          apply MvPolynomial.algHom_ext; intro i
          match i with
          | 0 =>
            simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, MvPolynomial.aeval_X, ↓reduceIte,
              mv2ToPolyPoly_X0, evHom, polyCompAlgHom_X]
            dsimp [f₁]
            rw [map_sub, mv2ToPolyPoly_aeval_X0, mv2ToPolyPoly_aeval_X1]
            rfl
          | 1 =>
            simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, MvPolynomial.aeval_X,
              h10, ↓reduceIte, mv2ToPolyPoly_X1, evHom, polyCompAlgHom_C, AlgHom.id_apply]
        have h := AlgHom.congr_fun hc (mv2ToPolyPoly.symm T)
        simpa [evHom, polyCompAlgHom_id_apply] using h
      rw [heval_eq P₂, hP₁]
      dsimp [P₂]
      rw [Polynomial.comp_assoc, Polynomial.add_comp, Polynomial.X_comp, Polynomial.C_comp,
        sub_add_cancel]
    -- Step 2: every coefficient of P₂ (in x₁) is W₁-invariant!
    have hP₂_coeff_inv : ∀ n : ℕ, ∀ w ∈ W₁,
        (P₂.coeff n).comp (Polynomial.X + Polynomial.C w) = P₂.coeff n := by
      -- Since f₁ is G-invariant and x₁ ↦ x₁ + b(g), P = aeval (f₁, x₁) P₂ is G-invariant
      -- and f₁ has positive x₀-degree (L₀ monic deg |W₀| ≥ 1), so f₁ is algebraically
      -- independent over F[x₁], forcing P₂(f₁, x₁ + b(g)) = P₂(f₁, x₁) ⇒ P₂.coeff n invariant!
      intro n w hw
      rcases Finset.mem_image.mp hw with ⟨g, _, rfl⟩
      have hshift_P : MvPolynomial.aeval (fun i : Fin 2 =>
          if i = 0 then f₁ else MvPolynomial.X 1 + MvPolynomial.C (bOf g)) (mv2ToPolyPoly.symm P₂) =
          MvPolynomial.aeval (fun i : Fin 2 =>
            if i = 0 then f₁ else MvPolynomial.X 1) (mv2ToPolyPoly.symm P₂) := by
        have hc : (affSubst ((g.1 : GL (Fin 3) F) : Matrix (Fin 3) (Fin 3) F)).comp
            (MvPolynomial.aeval fun i : Fin 2 => if i = 0 then f₁ else MvPolynomial.X 1) =
            MvPolynomial.aeval fun i : Fin 2 =>
              if i = 0 then f₁ else MvPolynomial.X 1 + MvPolynomial.C (bOf g) := by
          apply MvPolynomial.algHom_ext; intro i; fin_cases i
          · simp [hf₁_inv g.1 g.2]
          · simp [affSubst, bOf]
        calc MvPolynomial.aeval (fun i : Fin 2 =>
                if i = 0 then f₁ else MvPolynomial.X 1 + MvPolynomial.C (bOf g))
                (mv2ToPolyPoly.symm P₂)
            = affSubst ((g.1 : GL (Fin 3) F) : Matrix (Fin 3) (Fin 3) F)
                (MvPolynomial.aeval (fun i : Fin 2 => if i = 0 then f₁ else MvPolynomial.X 1)
                  (mv2ToPolyPoly.symm P₂)) := (AlgHom.congr_fun hc (mv2ToPolyPoly.symm P₂)).symm
          _ = affSubst ((g.1 : GL (Fin 3) F) : Matrix (Fin 3) (Fin 3) F) P := by rw [← hP_from_P₂]
          _ = P := hPinv g.1 g.2
          _ = MvPolynomial.aeval (fun i : Fin 2 => if i = 0 then f₁ else MvPolynomial.X 1)
                (mv2ToPolyPoly.symm P₂) := hP_from_P₂
      -- Transfer hshift_P via mv2ToPolyPoly to Polynomial (Polynomial F)
      let f₁poly : Polynomial (Polynomial F) := L₀.map (algebraMap F (Polynomial F)) - Polynomial.C q
      have hf₁poly_deg : f₁poly.natDegree = W₀.card := by
        have hL₀deg : (L₀.map (algebraMap F (Polynomial F))).natDegree = W₀.card := by
          rw [Polynomial.natDegree_map_eq_of_injective (RingHom.injective (algebraMap F (Polynomial F))),
            addPoly_natDegree]
        have hpos : 0 < W₀.card := Finset.card_pos.mpr ⟨0, hW₀.1⟩
        rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt (by rw [Polynomial.natDegree_C, hL₀deg]; exact hpos),
          hL₀deg]
      let shiftX1Alg : Polynomial F →ₐ[F] Polynomial F :=
        Polynomial.aeval (Polynomial.X + Polynomial.C (bOf g) : Polynomial F)
      let shiftX1 : Polynomial F →+* Polynomial F := shiftX1Alg.toRingHom
      have hshiftX1_eq : ∀ c : Polynomial F, shiftX1 c = c.comp (Polynomial.X + Polynomial.C (bOf g)) :=
        fun c => aeval_poly_eq_comp c _
      have hP₂_comp : (P₂.map shiftX1).comp f₁poly = P₂.comp f₁poly := by
        have hL := congrArg mv2ToPolyPoly hshift_P
        have hev : ∀ (s : Polynomial F →ₐ[F] Polynomial F)
            (y : MvPolynomial (Fin 2) F) (hy : mv2ToPolyPoly y = Polynomial.C (s Polynomial.X))
            (T : Polynomial (Polynomial F)),
            mv2ToPolyPoly (MvPolynomial.aeval (fun i : Fin 2 => if i = 0 then f₁ else y)
              (mv2ToPolyPoly.symm T)) = (T.map s.toRingHom).comp f₁poly := by
          intro s y hy T
          let ev : Polynomial (Polynomial F) →ₐ[F] Polynomial (Polynomial F) :=
            polyCompAlgHom s f₁poly
          have h10 : (1 : Fin 2) ≠ 0 := by decide
          have hc : mv2ToPolyPoly.toAlgHom.comp
              (MvPolynomial.aeval fun i : Fin 2 => if i = 0 then f₁ else y) =
              ev.comp mv2ToPolyPoly.toAlgHom := by
            apply MvPolynomial.algHom_ext; intro i
            match i with
            | 0 =>
              simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, MvPolynomial.aeval_X,
                ↓reduceIte, mv2ToPolyPoly_X0, ev, polyCompAlgHom_X]
              dsimp [f₁, f₁poly]
              rw [map_sub, mv2ToPolyPoly_aeval_X0, mv2ToPolyPoly_aeval_X1]
              rfl
            | 1 =>
              simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, MvPolynomial.aeval_X,
                h10, ↓reduceIte, mv2ToPolyPoly_X1, ev, polyCompAlgHom_C]
              exact hy
          have h := AlgHom.congr_fun hc (mv2ToPolyPoly.symm T)
          simpa [ev, polyCompAlgHom_apply] using h
        have h1 := hev shiftX1Alg
          (MvPolynomial.X 1 + MvPolynomial.C (bOf g))
          (by rw [map_add, mv2ToPolyPoly_X1]
              have hC : mv2ToPolyPoly (MvPolynomial.C (bOf g)) =
                  Polynomial.C (Polynomial.C (bOf g)) := by
                change mv2ToPolyPoly (algebraMap F (MvPolynomial (Fin 2) F) (bOf g)) = _
                rw [mv2ToPolyPoly.commutes]; rfl
              rw [hC, ← Polynomial.C_add]
              simp [shiftX1Alg]) P₂
        have h2 := hev (AlgHom.id F (Polynomial F))
          (MvPolynomial.X 1) (by rw [mv2ToPolyPoly_X1]; rfl) P₂
        rw [h1, h2] at hL
        simpa [shiftX1] using hL
      have hdiff0 : (P₂.map shiftX1 - P₂).comp f₁poly = 0 := by
        rw [Polynomial.sub_comp, hP₂_comp, sub_self]
      have hP₂_eq : P₂.map shiftX1 = P₂ := by
        apply sub_eq_zero.mp
        by_contra hne
        have hdeg := congrArg Polynomial.natDegree hdiff0
        rw [Polynomial.natDegree_comp, hf₁poly_deg, Polynomial.natDegree_zero] at hdeg
        have hpos : 0 < W₀.card := Finset.card_pos.mpr ⟨0, hW₀.1⟩
        have hd0 : (P₂.map shiftX1 - P₂).natDegree = 0 := by
          rcases Nat.mul_eq_zero.mp hdeg with h1 | h2
          · exact h1
          · omega
        rw [Polynomial.eq_C_of_natDegree_eq_zero hd0, Polynomial.C_comp] at hdiff0
        rw [Polynomial.eq_C_of_natDegree_eq_zero hd0] at hne
        exact hne hdiff0
      have hc := congrArg (fun T : Polynomial (Polynomial F) => T.coeff n) hP₂_eq
      rw [Polynomial.coeff_map, hshiftX1_eq] at hc
      exact hc
    -- Express every coefficient of P₂ as a polynomial in L₁
    have hcoeff_L1 : ∀ n : ℕ, ∃ c : Polynomial F, P₂.coeff n = c.comp L₁ := by
      intro n
      have h := univar_invariants_of_finAddSubgroup (R := F) hp hW₁
        (P₂.coeff n).natDegree (P₂.coeff n) le_rfl (by simpa using hP₂_coeff_inv n)
      simpa [Polynomial.map_id] using h
    choose c_fn hc_fn using hcoeff_L1
    let Qpoly : Polynomial (Polynomial F) :=
      ∑ n ∈ Finset.range (P₂.natDegree + 1), Polynomial.C (c_fn n) * Polynomial.X ^ n
    refine ⟨mv2ToPolyPoly.symm Qpoly, ?_⟩
    rw [hP_from_P₂]
    -- Show aeval ![f₁, f₂] (mv2ToPolyPoly.symm Qpoly) = aeval ![f₁, X 1] (mv2ToPolyPoly.symm P₂)
    have hP₂_sum : P₂ = ∑ n ∈ Finset.range (P₂.natDegree + 1),
        Polynomial.C ((c_fn n).comp L₁) * Polynomial.X ^ n := by
      conv_lhs => rw [Polynomial.as_sum_range P₂]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [← Polynomial.C_mul_X_pow_eq_monomial, hc_fn n]
    have hQ_eval : ∀ (T : Polynomial (Polynomial F)) (x y : MvPolynomial (Fin 2) F),
        MvPolynomial.aeval (fun i : Fin 2 => if i = 0 then x else y) (mv2ToPolyPoly.symm T) =
        ∑ n ∈ Finset.range (T.natDegree + 1), Polynomial.aeval y (T.coeff n) * x ^ n := by
      intro T x y
      conv_lhs => rw [Polynomial.as_sum_range T]
      rw [map_sum, map_sum]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, map_mul, map_pow]
      congr 1
      · have hC : ∀ c : Polynomial F,
            MvPolynomial.aeval (fun i : Fin 2 => if i = 0 then x else y)
              (mv2ToPolyPoly.symm (Polynomial.C c)) = Polynomial.aeval y c := by
          intro c
          induction c using Polynomial.induction_on' with
          | add a b iha ihb => simp [iha, ihb]
          | monomial m r =>
            rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, map_mul, map_pow,
              map_mul, map_pow]
            have h1 : mv2ToPolyPoly.symm (Polynomial.C (Polynomial.C r)) = MvPolynomial.C r := by
              change mv2ToPolyPoly.symm (algebraMap F (Polynomial (Polynomial F)) r) =
                algebraMap F (MvPolynomial (Fin 2) F) r
              exact mv2ToPolyPoly.symm.commutes r
            rw [h1, mv2ToPolyPoly_symm_C_X]
            simp
        exact hC (T.coeff n)
      · rw [mv2ToPolyPoly_symm_X]; simp
    rw [hQ_eval P₂ f₁ (MvPolynomial.X 1)]
    have hQ_lhs : MvPolynomial.aeval (fun i : Fin 2 => if i = 0 then f₁ else f₂)
        (mv2ToPolyPoly.symm Qpoly) =
        ∑ n ∈ Finset.range (P₂.natDegree + 1), Polynomial.aeval f₂ (c_fn n) * f₁ ^ n := by
      dsimp [Qpoly]
      rw [map_sum, map_sum]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [map_mul, map_pow, map_mul, map_pow]
      congr 1
      · induction c_fn n using Polynomial.induction_on' with
        | add a b iha ihb => simp [iha, ihb]
        | monomial m r =>
          rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, map_mul, map_pow,
            map_mul, map_pow]
          have h1 : mv2ToPolyPoly.symm (Polynomial.C (Polynomial.C r)) = MvPolynomial.C r := by
            change mv2ToPolyPoly.symm (algebraMap F (Polynomial (Polynomial F)) r) =
              algebraMap F (MvPolynomial (Fin 2) F) r
            exact mv2ToPolyPoly.symm.commutes r
          rw [h1, mv2ToPolyPoly_symm_C_X]; simp
      · rw [mv2ToPolyPoly_symm_X]; simp
    rw [hQ_lhs]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [hc_fn n]
    congr 1
    -- aeval (X 1) (c.comp L₁) = aeval (aeval (X 1) L₁) c
    dsimp [f₂]
    induction c_fn n using Polynomial.induction_on' with
    | add a b iha ihb =>
      rw [Polynomial.add_comp, map_add, map_add, iha, ihb]
    | monomial m r =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.mul_comp, Polynomial.C_comp,
        Polynomial.pow_comp, Polynomial.X_comp, map_mul, map_pow, map_mul, map_pow,
        Polynomial.aeval_C, Polynomial.aeval_C, Polynomial.aeval_X]
  -- Popov reduction on pairs (u, v) generating the same subalgebra F[f₁, f₂]
  have hf12_indep : ∀ (u v : MvPolynomial (Fin 2) F),
      (∀ P : MvPolynomial (Fin 2) F,
        (∃ Q : MvPolynomial (Fin 2) F, P = MvPolynomial.aeval (fun i : Fin 2 => if i = 0 then f₁ else f₂) Q) →
        ∃ Q : MvPolynomial (Fin 2) F, P = MvPolynomial.aeval (fun i : Fin 2 => if i = 0 then u else v) Q) →
      u ≠ 0 ∧ v ≠ 0 := by
    intro u v hspan
    -- First show f₁ ∉ F[x₁] (since L₀ has degree |W₀| ≥ 1) and f₂ ∈ F[x₁] is non-constant
    have hf₁_x0deg : (mv2ToPolyPoly f₁).natDegree = W₀.card := by
      have hmf1 : mv2ToPolyPoly f₁ = L₀.map (algebraMap F (Polynomial F)) - Polynomial.C q := by
        dsimp [f₁]; rw [map_sub, mv2ToPolyPoly_aeval_X0, mv2ToPolyPoly_aeval_X1]; rfl
      rw [hmf1]
      have hL₀deg : (L₀.map (algebraMap F (Polynomial F))).natDegree = W₀.card := by
        rw [Polynomial.natDegree_map_eq_of_injective (RingHom.injective (algebraMap F (Polynomial F))),
          addPoly_natDegree]
      have hpos : 0 < W₀.card := Finset.card_pos.mpr ⟨0, hW₀.1⟩
      rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt (by rw [Polynomial.natDegree_C, hL₀deg]; exact hpos),
        hL₀deg]
    have hf₂_eq : mv2ToPolyPoly f₂ = Polynomial.C L₁ := mv2ToPolyPoly_aeval_X1 L₁
    have hnot_one_gen : ∀ w : MvPolynomial (Fin 2) F,
        ¬ ((∃ Q : Polynomial F, f₁ = Polynomial.aeval w Q) ∧
           (∃ Q : Polynomial F, f₂ = Polynomial.aeval w Q)) := by
      rintro w ⟨⟨Q₁, hQ₁⟩, ⟨Q₂, hQ₂⟩⟩
      have h1 := congrArg mv2ToPolyPoly hQ₁
      have h2 := congrArg mv2ToPolyPoly hQ₂
      have hmap_aeval : ∀ (Q : Polynomial F),
          mv2ToPolyPoly (Polynomial.aeval w Q) =
            (Q.map (algebraMap F (Polynomial F))).comp (mv2ToPolyPoly w) := by
        intro Q
        rw [← Polynomial.aeval_algHom_apply, aeval_eq_map_comp]
      rw [hmap_aeval] at h1 h2
      rw [hf₂_eq] at h2
      have hQ₂_ne : Q₂.natDegree ≠ 0 := by
        intro hd0
        rw [Polynomial.eq_C_of_natDegree_eq_zero hd0, Polynomial.map_C, Polynomial.C_comp] at h2
        have hc := congrArg (fun T : Polynomial (Polynomial F) => T.coeff 0) h2
        simp only [Polynomial.coeff_C_zero] at hc
        have hdL1 := congrArg Polynomial.natDegree hc
        rw [addPoly_natDegree, Polynomial.algebraMap_eq, Polynomial.natDegree_C] at hdL1
        have hpos : 0 < W₁.card := Finset.card_pos.mpr ⟨0, hW₁.1⟩
        omega
      have hw_deg : (mv2ToPolyPoly w).natDegree = 0 := by
        have hd := congrArg Polynomial.natDegree h2
        rw [Polynomial.natDegree_C, Polynomial.natDegree_comp,
          Polynomial.natDegree_map_eq_of_injective (RingHom.injective (algebraMap F (Polynomial F)))] at hd
        rcases Nat.mul_eq_zero.mp hd.symm with h | h
        · exact absurd h hQ₂_ne
        · exact h
      have hf1_deg := congrArg Polynomial.natDegree h1
      rw [hf₁_x0deg, Polynomial.natDegree_comp, hw_deg, mul_zero] at hf1_deg
      have hpos : 0 < W₀.card := Finset.card_pos.mpr ⟨0, hW₀.1⟩
      omega
    have hne : ∀ (a b : MvPolynomial (Fin 2) F),
        (∀ P : MvPolynomial (Fin 2) F,
          (∃ Q : MvPolynomial (Fin 2) F, P = MvPolynomial.aeval (fun i : Fin 2 => if i = 0 then f₁ else f₂) Q) →
          ∃ Q : MvPolynomial (Fin 2) F, P = MvPolynomial.aeval (fun i : Fin 2 => if i = 0 then a else b) Q) →
        a ≠ 0 := by
      intro a b hsp ha0'
      subst ha0'
      obtain ⟨Q₁, hQ₁⟩ := hsp f₁ ⟨MvPolynomial.X 0, by simp⟩
      obtain ⟨Q₂, hQ₂⟩ := hsp f₂ ⟨MvPolynomial.X 1, by simp⟩
      have hto1 : ∀ Q : MvPolynomial (Fin 2) F,
          ∃ R : Polynomial F, MvPolynomial.aeval (fun i : Fin 2 => if i = 0 then 0 else b) Q =
            Polynomial.aeval b R := by
        intro Q
        let R : Polynomial F := MvPolynomial.aeval (fun i : Fin 2 => if i = 0 then 0 else Polynomial.X) Q
        refine ⟨R, ?_⟩
        have hc : (Polynomial.aeval b).comp
            (MvPolynomial.aeval fun i : Fin 2 => if i = 0 then (0 : Polynomial F) else Polynomial.X) =
            MvPolynomial.aeval fun i : Fin 2 => if i = 0 then 0 else b := by
          apply MvPolynomial.algHom_ext; intro i; fin_cases i <;> simp
        exact (AlgHom.congr_fun hc Q).symm
      obtain ⟨R₁, hR₁⟩ := hto1 Q₁
      obtain ⟨R₂, hR₂⟩ := hto1 Q₂
      exact hnot_one_gen b ⟨⟨R₁, hQ₁.trans hR₁⟩, ⟨R₂, hQ₂.trans hR₂⟩⟩
    refine ⟨hne u v hspan, hne v u fun P hP => ?_⟩
    obtain ⟨Q, hQ⟩ := hspan P hP
    refine ⟨MvPolynomial.aeval (fun i : Fin 2 => if i = 0 then MvPolynomial.X 1 else MvPolynomial.X 0) Q, ?_⟩
    rw [hQ]
    have hc : (MvPolynomial.aeval fun i : Fin 2 => if i = 0 then v else u).comp
        (MvPolynomial.aeval fun i : Fin 2 =>
          if i = 0 then (MvPolynomial.X 1 : MvPolynomial (Fin 2) F) else MvPolynomial.X 0) =
        MvPolynomial.aeval fun i : Fin 2 => if i = 0 then u else v := by
      apply MvPolynomial.algHom_ext; intro i; fin_cases i <;> simp
    exact (AlgHom.congr_fun hc Q).symm
  -- Strong induction on u.totalDegree + v.totalDegree for Popov form
  have hpopov : ∀ (N : ℕ) (u v : MvPolynomial (Fin 2) F),
      u.totalDegree + v.totalDegree = N →
      IsAddBiPoly p u → IsAddBiPoly p v →
      (∀ g ∈ G, affSubst ((g : GL (Fin 3) F) : Matrix (Fin 3) (Fin 3) F) u = u) →
      (∀ g ∈ G, affSubst ((g : GL (Fin 3) F) : Matrix (Fin 3) (Fin 3) F) v = v) →
      (∀ P : MvPolynomial (Fin 2) F,
        (∃ Q : MvPolynomial (Fin 2) F, P = MvPolynomial.aeval (fun i : Fin 2 => if i = 0 then f₁ else f₂) Q) →
        ∃ Q : MvPolynomial (Fin 2) F, P = MvPolynomial.aeval (fun i : Fin 2 => if i = 0 then u else v) Q) →
      ∃ u' v' : MvPolynomial (Fin 2) F,
        (∀ g ∈ G, affSubst ((g : GL (Fin 3) F) : Matrix (Fin 3) (Fin 3) F) u' = u') ∧
        (∀ g ∈ G, affSubst ((g : GL (Fin 3) F) : Matrix (Fin 3) (Fin 3) F) v' = v') ∧
        (∀ P : MvPolynomial (Fin 2) F,
          (∃ Q : MvPolynomial (Fin 2) F, P = MvPolynomial.aeval (fun i : Fin 2 => if i = 0 then f₁ else f₂) Q) →
          ∃ Q : MvPolynomial (Fin 2) F, P = MvPolynomial.aeval (fun i : Fin 2 => if i = 0 then u' else v') Q) ∧
        Function.Injective (MvPolynomial.aeval (R := F) (fun i : Fin 2 =>
          if i = 0 then MvPolynomial.homogeneousComponent u'.totalDegree u'
          else MvPolynomial.homogeneousComponent v'.totalDegree v')) := by
    intro N
    induction N using Nat.strong_induction_on with
    | ind N ih =>
      intro u v hN hu_bi hv_bi hu_inv hv_inv hspan
      have ⟨hu0, hv0⟩ := hf12_indep u v hspan
      obtain ⟨a, α, β, hua, hαβ, hu_top⟩ := isAddBiPoly_top_form hp hu_bi hu0
      obtain ⟨b, γ, δ, hvb, hγδ, hv_top⟩ := isAddBiPoly_top_form hp hv_bi hv0
      -- Helper when a ≥ b
      have hstep : ∀ (u₁ v₁ : MvPolynomial (Fin 2) F) (a₁ b₁ : ℕ) (α₁ β₁ γ₁ δ₁ : F),
          b₁ ≤ a₁ →
          u₁.totalDegree + v₁.totalDegree = N →
          IsAddBiPoly p u₁ → IsAddBiPoly p v₁ →
          (∀ g ∈ G, affSubst ((g : GL (Fin 3) F) : Matrix (Fin 3) (Fin 3) F) u₁ = u₁) →
          (∀ g ∈ G, affSubst ((g : GL (Fin 3) F) : Matrix (Fin 3) (Fin 3) F) v₁ = v₁) →
          (∀ P : MvPolynomial (Fin 2) F,
            (∃ Q : MvPolynomial (Fin 2) F, P = MvPolynomial.aeval (fun i : Fin 2 => if i = 0 then f₁ else f₂) Q) →
            ∃ Q : MvPolynomial (Fin 2) F, P = MvPolynomial.aeval (fun i : Fin 2 => if i = 0 then u₁ else v₁) Q) →
          u₁.totalDegree = p ^ a₁ → v₁.totalDegree = p ^ b₁ →
          (γ₁ ≠ 0 ∨ δ₁ ≠ 0) →
          MvPolynomial.homogeneousComponent (p ^ a₁) u₁ =
            MvPolynomial.C α₁ * MvPolynomial.X 0 ^ (p ^ a₁) +
            MvPolynomial.C β₁ * MvPolynomial.X 1 ^ (p ^ a₁) →
          MvPolynomial.homogeneousComponent (p ^ b₁) v₁ =
            MvPolynomial.C γ₁ * MvPolynomial.X 0 ^ (p ^ b₁) +
            MvPolynomial.C δ₁ * MvPolynomial.X 1 ^ (p ^ b₁) →
          ∃ u' v' : MvPolynomial (Fin 2) F,
            (∀ g ∈ G, affSubst ((g : GL (Fin 3) F) : Matrix (Fin 3) (Fin 3) F) u' = u') ∧
            (∀ g ∈ G, affSubst ((g : GL (Fin 3) F) : Matrix (Fin 3) (Fin 3) F) v' = v') ∧
            (∀ P : MvPolynomial (Fin 2) F,
              (∃ Q : MvPolynomial (Fin 2) F, P = MvPolynomial.aeval (fun i : Fin 2 => if i = 0 then f₁ else f₂) Q) →
              ∃ Q : MvPolynomial (Fin 2) F, P = MvPolynomial.aeval (fun i : Fin 2 => if i = 0 then u' else v') Q) ∧
            Function.Injective (MvPolynomial.aeval (R := F) (fun i : Fin 2 =>
              if i = 0 then MvPolynomial.homogeneousComponent u'.totalDegree u'
              else MvPolynomial.homogeneousComponent v'.totalDegree v')) := by
        intro u₁ v₁ a₁ b₁ α₁ β₁ γ₁ δ₁ hba₁ hN₁ hu₁_bi hv₁_bi hu₁_inv hv₁_inv hspan₁
          hu₁_deg hv₁_deg hγδ₁ hu₁_top hv₁_top
        by_cases hdet : α₁ * δ₁ ^ (p ^ (a₁ - b₁)) ≠ β₁ * γ₁ ^ (p ^ (a₁ - b₁))
        · refine ⟨u₁, v₁, hu₁_inv, hv₁_inv, hspan₁, ?_⟩
          have hinj := algIndep_addTop hp a₁ b₁ hba₁ α₁ β₁ γ₁ δ₁ hdet
          convert hinj using 2
          ext i
          match i with
          | 0 => simp [hu₁_deg, hu₁_top]
          | 1 => simp [hv₁_deg, hv₁_top]
        · push Not at hdet
          let q := p ^ (a₁ - b₁)
          let lam : F := if γ₁ ≠ 0 then α₁ * (γ₁ ^ q)⁻¹ else β₁ * (δ₁ ^ q)⁻¹
          have hlam_eq : α₁ = lam * γ₁ ^ q ∧ β₁ = lam * δ₁ ^ q := by
            by_cases hγ1 : γ₁ ≠ 0
            · have hγq : γ₁ ^ q ≠ 0 := pow_ne_zero q hγ1
              have hlam_val : lam = α₁ * (γ₁ ^ q)⁻¹ := by simp [lam, hγ1]
              rw [hlam_val]
              refine ⟨by rw [mul_assoc, inv_mul_cancel₀ hγq, mul_one], ?_⟩
              calc β₁ = (β₁ * γ₁ ^ q) * (γ₁ ^ q)⁻¹ := by
                    rw [mul_assoc, mul_inv_cancel₀ hγq, mul_one]
                _ = (α₁ * δ₁ ^ q) * (γ₁ ^ q)⁻¹ := by rw [← hdet]
                _ = α₁ * (γ₁ ^ q)⁻¹ * δ₁ ^ q := by ring
            · have hγ1' : γ₁ = 0 := not_not.mp hγ1
              have hδ1 : δ₁ ≠ 0 := hγδ₁.resolve_left hγ1
              have hδq : δ₁ ^ q ≠ 0 := pow_ne_zero q hδ1
              have hγq0 : γ₁ ^ q = 0 := by rw [hγ1', zero_pow (pow_ne_zero _ hp.ne_zero)]
              have hlam_val : lam = β₁ * (δ₁ ^ q)⁻¹ := by simp [lam, hγ1]
              have hα1 : α₁ = 0 := by
                have h := hdet
                rw [hγq0, mul_zero] at h
                exact (mul_eq_zero.mp h).resolve_right hδq
              rw [hlam_val]
              refine ⟨by rw [hα1, hγq0, mul_zero], by rw [mul_assoc, inv_mul_cancel₀ hδq, mul_one]⟩
          let u₂ : MvPolynomial (Fin 2) F := u₁ - MvPolynomial.C lam * v₁ ^ q
          have hu₂_bi : IsAddBiPoly p u₂ := hu₁_bi.sub_smul (hv₁_bi.pow_p_pow hp (a₁ - b₁)) lam
          have hu₂_inv : ∀ g ∈ G, affSubst ((g : GL (Fin 3) F) : Matrix (Fin 3) (Fin 3) F) u₂ = u₂ := by
            intro g hg
            dsimp only [u₂]
            rw [map_sub, map_mul, map_pow, hu₁_inv g hg, hv₁_inv g hg]
            have hC : affSubst ((g : GL (Fin 3) F) : Matrix (Fin 3) (Fin 3) F) (MvPolynomial.C lam) =
                MvPolynomial.C lam := by simp [affSubst]
            rw [hC]
          have hspan₂ : ∀ P : MvPolynomial (Fin 2) F,
              (∃ Q : MvPolynomial (Fin 2) F, P = MvPolynomial.aeval (fun i : Fin 2 => if i = 0 then f₁ else f₂) Q) →
              ∃ Q : MvPolynomial (Fin 2) F, P = MvPolynomial.aeval (fun i : Fin 2 => if i = 0 then u₂ else v₁) Q := by
            intro P hP
            obtain ⟨Q, hQ⟩ := hspan₁ P hP
            refine ⟨MvPolynomial.aeval (fun i : Fin 2 =>
              if i = 0 then MvPolynomial.X 0 + MvPolynomial.C lam * MvPolynomial.X 1 ^ q
              else MvPolynomial.X 1) Q, ?_⟩
            rw [hQ]
            have hc : (MvPolynomial.aeval fun i : Fin 2 => if i = 0 then u₂ else v₁).comp
                (MvPolynomial.aeval fun i : Fin 2 =>
                  if i = 0 then MvPolynomial.X 0 + MvPolynomial.C lam * MvPolynomial.X 1 ^ q
                  else MvPolynomial.X 1) =
                MvPolynomial.aeval fun i : Fin 2 => if i = 0 then u₁ else v₁ := by
              apply MvPolynomial.algHom_ext; intro i; fin_cases i
              · simp [u₂]
              · simp
            exact (AlgHom.congr_fun hc Q).symm
          -- Show u₂.totalDegree < u₁.totalDegree (top degree p^a₁ cancels!)
          have hu₂_deg_lt : u₂.totalDegree < u₁.totalDegree := by
            have hq_mul : p ^ b₁ * q = p ^ a₁ := by
              dsimp [q]; rw [← pow_add, Nat.add_sub_of_le hba₁]
            have hvq_le : (v₁ ^ q).totalDegree ≤ p ^ a₁ := by
              calc (v₁ ^ q).totalDegree ≤ q * v₁.totalDegree := MvPolynomial.totalDegree_pow v₁ q
                _ = p ^ a₁ := by rw [hv₁_deg, mul_comm, hq_mul]
            have hu₂_le : u₂.totalDegree ≤ p ^ a₁ := by
              dsimp [u₂]
              rw [sub_eq_add_neg]
              refine (MvPolynomial.totalDegree_add _ _).trans (max_le (by rw [hu₁_deg]) ?_)
              rw [← neg_one_mul]
              have hneg1 : (-1 : MvPolynomial (Fin 2) F) = MvPolynomial.C (-1 : F) := by simp
              rw [hneg1]
              exact (MvPolynomial.totalDegree_mul _ _).trans (by
                rw [MvPolynomial.totalDegree_C, zero_add]
                exact (MvPolynomial.totalDegree_mul _ _).trans (by simpa using hvq_le))
            -- Compute homogeneousComponent (p^a₁) (v₁ ^ q) using Frobenius on sum_homogeneousComponent!
            have hvq_top : MvPolynomial.homogeneousComponent (p ^ a₁) (v₁ ^ q) =
                (MvPolynomial.homogeneousComponent (p ^ b₁) v₁) ^ q := by
              have hdecomp : v₁ = ∑ i ∈ Finset.range (p ^ b₁ + 1),
                  MvPolynomial.homogeneousComponent i v₁ := by
                rw [← hv₁_deg]; exact (MvPolynomial.sum_homogeneousComponent v₁).symm
              have hpow_sum : v₁ ^ q = ∑ i ∈ Finset.range (p ^ b₁ + 1),
                  (MvPolynomial.homogeneousComponent i v₁) ^ q := by
                conv_lhs => rw [hdecomp]
                -- (∑ x_i)^(p^k) = ∑ x_i^(p^k)
                have hfp : ∀ k : ℕ, ∀ (s : Finset ℕ) (g : ℕ → MvPolynomial (Fin 2) F),
                    (∑ i ∈ s, g i) ^ (p ^ k) = ∑ i ∈ s, g i ^ (p ^ k) := by
                  intro k
                  induction k with
                  | zero => intro s g; simp
                  | succ k ihk =>
                    intro s g
                    rw [pow_succ, pow_mul, ihk, sum_pow_char_alg F p hp]
                    refine Finset.sum_congr rfl fun i _ => ?_
                    rw [← pow_mul, ← pow_succ]
                exact hfp (a₁ - b₁) _ _
              rw [hpow_sum, map_sum, Finset.sum_range_succ]
              have hlt0 : ∑ i ∈ Finset.range (p ^ b₁), MvPolynomial.homogeneousComponent (p ^ a₁)
                  ((MvPolynomial.homogeneousComponent i v₁) ^ q) = 0 := by
                refine Finset.sum_eq_zero fun i hi => ?_
                have hhom := (MvPolynomial.homogeneousComponent_isHomogeneous i v₁).pow q
                have hne : i * q ≠ p ^ a₁ := by
                  have hlt : i < p ^ b₁ := Finset.mem_range.mp hi
                  have hqpos : 0 < q := pow_pos hp.pos _
                  nlinarith
                exact homogComp_eq_zero_of_isHomog_ne hhom hne
              rw [hlt0, zero_add]
              have hhom := (MvPolynomial.homogeneousComponent_isHomogeneous (p ^ b₁) v₁).pow q
              rw [hq_mul] at hhom
              exact homogComp_eq_self_of_isHomog hhom
            have hu₂_top0 : MvPolynomial.homogeneousComponent (p ^ a₁) u₂ = 0 := by
              dsimp [u₂]
              rw [map_sub, show MvPolynomial.homogeneousComponent (p ^ a₁) (MvPolynomial.C lam * v₁ ^ q) =
                MvPolynomial.C lam * MvPolynomial.homogeneousComponent (p ^ a₁) (v₁ ^ q) by simp]
              rw [hu₁_top, hvq_top, hv₁_top]
              dsimp [q]
              rw [add_pow_char_pow_alg F p hp, mul_pow, mul_pow, ← map_pow, ← map_pow,
                ← pow_mul, ← pow_mul, hq_mul]
              rw [mul_add, ← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul,
                ← hlam_eq.1, ← hlam_eq.2, sub_self]
            rw [hu₁_deg]
            have hne : u₂.totalDegree ≠ p ^ a₁ := by
              intro heq
              have ⟨hu₂0, _⟩ := hf12_indep u₂ v₁ hspan₂
              obtain ⟨e', α', β', he'deg, hnz', he'top⟩ := isAddBiPoly_top_form hp hu₂_bi hu₂0
              rw [heq] at he'deg
              rw [he'deg] at hu₂_top0
              rw [he'top] at hu₂_top0
              have hpe_pos : 0 < p ^ e' := pow_pos hp.pos e'
              have hpe_ne : p ^ e' ≠ 0 := pow_ne_zero e' hp.ne_zero
              have hne10 : Finsupp.single (1 : Fin 2) (p ^ e') ≠ Finsupp.single 0 (p ^ e') := by
                intro h; have h0 := congrFun (congrArg DFunLike.coe h) 0
                simp at h0; exact hpe_ne h0.symm
              have hne01 : Finsupp.single (0 : Fin 2) (p ^ e') ≠ Finsupp.single 1 (p ^ e') :=
                Ne.symm hne10
              rcases hnz' with hα' | hβ'
              · have hc := congrArg (fun q : MvPolynomial (Fin 2) F =>
                    q.coeff (Finsupp.single 0 (p ^ e'))) hu₂_top0
                rw [mv_coeff_add, mv_coeff_zero, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_C_mul,
                  MvPolynomial.coeff_X_pow, MvPolynomial.coeff_X_pow] at hc
                simp only [ite_true, hne10, ite_false, mul_one, mul_zero, add_zero] at hc
                exact hα' hc
              · have hc := congrArg (fun q : MvPolynomial (Fin 2) F =>
                    q.coeff (Finsupp.single 1 (p ^ e'))) hu₂_top0
                rw [mv_coeff_add, mv_coeff_zero, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_C_mul,
                  MvPolynomial.coeff_X_pow, MvPolynomial.coeff_X_pow] at hc
                simp only [ite_true, hne01, ite_false, mul_one, mul_zero, zero_add] at hc
                exact hβ' hc
            omega
          exact ih (u₂.totalDegree + v₁.totalDegree) (by omega) u₂ v₁ rfl hu₂_bi hv₁_bi
            hu₂_inv hv₁_inv hspan₂
      by_cases hba : b ≤ a
      · exact hstep u v a b α β γ δ hba hN hu_bi hv_bi hu_inv hv_inv hspan hua hvb hγδ hu_top hv_top
      · have hab : a ≤ b := by omega
        have hspan_sw : ∀ P : MvPolynomial (Fin 2) F,
            (∃ Q : MvPolynomial (Fin 2) F, P = MvPolynomial.aeval (fun i : Fin 2 => if i = 0 then f₁ else f₂) Q) →
            ∃ Q : MvPolynomial (Fin 2) F, P = MvPolynomial.aeval (fun i : Fin 2 => if i = 0 then v else u) Q := by
          intro P hP
          obtain ⟨Q, hQ⟩ := hspan P hP
          refine ⟨MvPolynomial.aeval (fun i : Fin 2 =>
            if i = 0 then (MvPolynomial.X 1 : MvPolynomial (Fin 2) F) else MvPolynomial.X 0) Q, ?_⟩
          rw [hQ]
          have hc : (MvPolynomial.aeval fun i : Fin 2 => if i = 0 then v else u).comp
              (MvPolynomial.aeval fun i : Fin 2 =>
                if i = 0 then (MvPolynomial.X 1 : MvPolynomial (Fin 2) F) else MvPolynomial.X 0) =
              MvPolynomial.aeval fun i : Fin 2 => if i = 0 then u else v := by
            apply MvPolynomial.algHom_ext; intro i; fin_cases i <;> simp
          exact (AlgHom.congr_fun hc Q).symm
        exact hstep v u b a γ δ α β hab (by omega) hv_bi hu_bi hv_inv hu_inv hspan_sw
          hvb hua hαβ hv_top hu_top
  obtain ⟨u', v', hu'_inv, hv'_inv, hspan', hindep'⟩ :=
    hpopov (f₁.totalDegree + f₂.totalDegree) f₁ f₂ rfl hf₁_bi hf₂_bi hf₁_inv hf₂_inv (fun P hP => hP)
  refine isCompleteIntersection3_of_algIndep_top hU u' v' hu'_inv hv'_inv
    (fun P hP => hspan' P (hgen_f12 P hP)) hindep'

/-! Part 3F: Commutativity relation, p = 2 reduction, and Case 3 diagonal rescaling -/

lemma upperUnitriangular_comm_rel {A B : Matrix (Fin 3) (Fin 3) F}
    (hA : IsUpperUnitriangular A) (hB : IsUpperUnitriangular B) (hcomm : A * B = B * A) :
    A 0 1 * B 1 2 = B 0 1 * A 1 2 := by
  rcases hA with ⟨hA00, hA11, hA22, hA10, hA20, hA21⟩
  rcases hB with ⟨hB00, hB11, hB22, hB10, hB20, hB21⟩
  have h := congrFun (congrFun hcomm 0) 2
  simp only [Matrix.mul_apply, Fin.sum_univ_three, hA00, hA22, hB00, hB22, one_mul, mul_one] at h
  calc A 0 1 * B 1 2 = (B 0 2 + A 0 1 * B 1 2 + A 0 2) - B 0 2 - A 0 2 := by ring
    _ = (A 0 2 + B 0 1 * A 1 2 + B 0 2) - B 0 2 - A 0 2 := by rw [h]
    _ = B 0 1 * A 1 2 := by ring

lemma charTwo_case1_or_case2 [CharP F 2] {G : Subgroup (GL (Fin 3) F)}
    (hG : IsFiniteElemAbelian 2 G)
    (hU : ∀ g ∈ G, IsUpperUnitriangular ((g : GL (Fin 3) F) : Matrix (Fin 3) (Fin 3) F)) :
    (∀ g ∈ G, ((g : GL (Fin 3) F) : Matrix (Fin 3) (Fin 3) F) 0 1 = 0) ∨
    (∀ g ∈ G, ((g : GL (Fin 3) F) : Matrix (Fin 3) (Fin 3) F) 1 2 = 0) := by
  rcases hG with ⟨_, hcomm, hexp⟩
  have hsq : ∀ g ∈ G, ((g : GL (Fin 3) F) : Matrix (Fin 3) (Fin 3) F) 0 1 *
      ((g : GL (Fin 3) F) : Matrix (Fin 3) (Fin 3) F) 1 2 = 0 := by
    intro g hg
    let A : Matrix (Fin 3) (Fin 3) F := (g : Matrix (Fin 3) (Fin 3) F)
    rcases hU g hg with ⟨h00, h11, h22, h10, h20, h21⟩
    have hA2 : A * A = 1 := by
      have h := congrArg Units.val (hexp g hg)
      simpa [A, pow_two] using h
    have h02 := congrFun (congrFun hA2 0) 2
    simp only [A, Matrix.mul_apply, Fin.sum_univ_three, h00, h22, one_mul, mul_one,
      Matrix.one_apply_ne (show (0 : Fin 3) ≠ 2 by decide)] at h02
    have h2c : A 0 2 + A 0 2 = 0 := CharTwo.add_self_eq_zero (A 0 2)
    calc A 0 1 * A 1 2 = (A 0 2 + A 0 1 * A 1 2 + A 0 2) - (A 0 2 + A 0 2) := by ring
      _ = 0 - 0 := by rw [h02, h2c]
      _ = 0 := sub_self 0
  by_cases ha : ∀ g ∈ G, ((g : GL (Fin 3) F) : Matrix (Fin 3) (Fin 3) F) 0 1 = 0
  · exact Or.inl ha
  · right
    push Not at ha
    rcases ha with ⟨g₀, hg₀, ha₀⟩
    have hb₀ : ((g₀ : GL (Fin 3) F) : Matrix (Fin 3) (Fin 3) F) 1 2 = 0 :=
      (mul_eq_zero.mp (hsq g₀ hg₀)).resolve_left ha₀
    intro g hg
    have hrel := upperUnitriangular_comm_rel (hU g₀ hg₀) (hU g hg) (by
      have := congrArg Units.val (hcomm g₀ hg₀ g hg)
      simpa [Units.val_mul] using this)
    rw [hb₀, mul_zero] at hrel
    exact (mul_eq_zero.mp hrel).resolve_left ha₀

/-- In Case 3 (`∃ g₀, a(g₀) ≠ 0` and `∃ g₁, b(g₁) ≠ 0`), diagonal conjugation scales `a(g) = b(g)`. -/
lemma exists_case3_rescaled_conj {G : Subgroup (GL (Fin 3) F)}
    (hcomm : ∀ g ∈ G, ∀ h ∈ G, g * h = h * g)
    (hU : ∀ g ∈ G, IsUpperUnitriangular ((g : GL (Fin 3) F) : Matrix (Fin 3) (Fin 3) F))
    (ha_ne : ∃ g₀ ∈ G, ((g₀ : GL (Fin 3) F) : Matrix (Fin 3) (Fin 3) F) 0 1 ≠ 0)
    (hb_ne : ∃ g₁ ∈ G, ((g₁ : GL (Fin 3) F) : Matrix (Fin 3) (Fin 3) F) 1 2 ≠ 0) :
    ∃ P : GL (Fin 3) F,
      (∀ g ∈ conjSubgroup P G, IsUpperUnitriangular ((g : GL (Fin 3) F) : Matrix (Fin 3) (Fin 3) F)) ∧
      (∀ g ∈ conjSubgroup P G,
        ((g : GL (Fin 3) F) : Matrix (Fin 3) (Fin 3) F) 0 1 =
        ((g : GL (Fin 3) F) : Matrix (Fin 3) (Fin 3) F) 1 2) ∧
      (∃ g ∈ conjSubgroup P G, ((g : GL (Fin 3) F) : Matrix (Fin 3) (Fin 3) F) 0 1 ≠ 0) := by
  rcases ha_ne with ⟨g₀, hg₀, ha₀⟩
  rcases hb_ne with ⟨g₁, hg₁, hb₁⟩
  -- By commutativity a(g₀)*b(g₁) = a(g₁)*b(g₀), so b(g₀) ≠ 0 (since lhs ≠ 0)
  have hb₀ : ((g₀ : GL (Fin 3) F) : Matrix (Fin 3) (Fin 3) F) 1 2 ≠ 0 := by
    intro hb0
    have hrel := upperUnitriangular_comm_rel (hU g₀ hg₀) (hU g₁ hg₁) (by
      have := congrArg Units.val (hcomm g₀ hg₀ g₁ hg₁)
      simpa [Units.val_mul] using this)
    rw [hb0, mul_zero] at hrel
    exact mul_ne_zero ha₀ hb₁ hrel
  let r : F := ((g₀ : GL (Fin 3) F) : Matrix (Fin 3) (Fin 3) F) 0 1 *
    (((g₀ : GL (Fin 3) F) : Matrix (Fin 3) (Fin 3) F) 1 2)⁻¹
  have hr : r ≠ 0 := mul_ne_zero ha₀ (inv_ne_zero hb₀)
  let D : Matrix (Fin 3) (Fin 3) F := Matrix.diagonal ![r, 1, 1]
  let Dinv : Matrix (Fin 3) (Fin 3) F := Matrix.diagonal ![r⁻¹, 1, 1]
  let P : GL (Fin 3) F :=
    { val := D
      inv := Dinv
      val_inv := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [D, Dinv, Matrix.mul_apply, Fin.sum_univ_three, hr]
      inv_val := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [D, Dinv, Matrix.mul_apply, Fin.sum_univ_three, hr] }
  have hconj_entry : ∀ g ∈ conjSubgroup P G,
      let g' : GL (Fin 3) F := P * g * P⁻¹
      let A : Matrix (Fin 3) (Fin 3) F := (g : Matrix (Fin 3) (Fin 3) F)
      let B : Matrix (Fin 3) (Fin 3) F := (g' : Matrix (Fin 3) (Fin 3) F)
      IsUpperUnitriangular A ∧ A 0 1 = r⁻¹ * B 0 1 ∧ A 1 2 = B 1 2 := by
    intro g hg
    let g' : GL (Fin 3) F := P * g * P⁻¹
    have hg'G : g' ∈ G := hg
    have hAeq : (g : Matrix (Fin 3) (Fin 3) F) = Dinv * (g' : Matrix (Fin 3) (Fin 3) F) * D := by
      have hgl : g = P⁻¹ * g' * P := by dsimp [g']; simp [mul_assoc]
      simpa [P, Units.val_mul] using congrArg Units.val hgl
    rcases hU g' hg'G with ⟨h00, h11, h22, h10, h20, h21⟩
    have hentry : ∀ i j : Fin 3, (g : Matrix (Fin 3) (Fin 3) F) i j =
        (![r⁻¹, 1, 1] i) * (g' : Matrix (Fin 3) (Fin 3) F) i j * (![r, 1, 1] j) := by
      intro i j
      rw [hAeq]
      simp [D, Dinv, Matrix.mul_diagonal, Matrix.diagonal_mul, mul_assoc]
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
    · rw [hentry 0 0]; simp [h00, inv_mul_cancel₀ hr]
    · rw [hentry 1 1]; simp [h11]
    · rw [hentry 2 2]; simp [h22]
    · rw [hentry 1 0]; simp [h10]
    · rw [hentry 2 0]; simp [h20]
    · rw [hentry 2 1]; simp [h21]
    · rw [hentry 0 1]; simp [g']
    · rw [hentry 1 2]; simp [g']
  refine ⟨P, fun g hg => (hconj_entry g hg).1, fun g hg => ?_, ?_⟩
  · rcases hconj_entry g hg with ⟨_, h01, h12⟩
    let g' : GL (Fin 3) F := P * g * P⁻¹
    have hrel := upperUnitriangular_comm_rel (hU g₀ hg₀) (hU g' hg) (by
      have := congrArg Units.val (hcomm g₀ hg₀ g' hg)
      simpa [Units.val_mul] using this)
    rw [h01, h12]
    dsimp [r]
    rw [mul_inv, inv_inv]
    calc ((g₀ : Matrix (Fin 3) (Fin 3) F) 0 1)⁻¹ * (g₀ : Matrix (Fin 3) (Fin 3) F) 1 2 *
          (g' : Matrix (Fin 3) (Fin 3) F) 0 1
        = ((g₀ : Matrix (Fin 3) (Fin 3) F) 0 1)⁻¹ *
          ((g' : Matrix (Fin 3) (Fin 3) F) 0 1 * (g₀ : Matrix (Fin 3) (Fin 3) F) 1 2) := by ring
      _ = ((g₀ : Matrix (Fin 3) (Fin 3) F) 0 1)⁻¹ *
          ((g₀ : Matrix (Fin 3) (Fin 3) F) 0 1 * (g' : Matrix (Fin 3) (Fin 3) F) 1 2) := by
            rw [← hrel]
      _ = (g' : Matrix (Fin 3) (Fin 3) F) 1 2 := by
            rw [← mul_assoc, inv_mul_cancel₀ ha₀, one_mul]
  · refine ⟨P⁻¹ * g₀ * P, ?_, ?_⟩
    · change P * (P⁻¹ * g₀ * P) * P⁻¹ ∈ G
      have : P * (P⁻¹ * g₀ * P) * P⁻¹ = g₀ := by simp [mul_assoc]
      rw [this]; exact hg₀
    · have hmem : P⁻¹ * g₀ * P ∈ conjSubgroup P G := by
        change P * (P⁻¹ * g₀ * P) * P⁻¹ ∈ G
        have : P * (P⁻¹ * g₀ * P) * P⁻¹ = g₀ := by simp [mul_assoc]
        rw [this]; exact hg₀
      rcases hconj_entry (P⁻¹ * g₀ * P) hmem with ⟨_, _, h12⟩
      have hrel := (hconj_entry (P⁻¹ * g₀ * P) hmem).2.1
      have hsimp : P * (P⁻¹ * g₀ * P) * P⁻¹ = g₀ := by simp [mul_assoc]
      rw [hrel, hsimp]
      exact mul_ne_zero (inv_ne_zero hr) ha₀

end HomogenizationAndCases


/- Section 4: Case 3 Setup, Weighted Degree, Norm N₁ Exact Sequence, Lower & Trace Upper Bounds -/

section Case3Core

variable {F : Type} [Field F]

structure Case3Setup (F : Type) [Field F] (p : ℕ) where
  hp : p.Prime
  hp2 : p ≠ 2
  U_H : Finset F
  V : Finset F
  hU_H : IsFinAddSubgroup U_H
  hV : IsFinAddSubgroup V
  k : ℕ
  m : ℕ
  hUk : U_H.card = p ^ k
  hVm : V.card = p ^ m
  hm : 1 ≤ m
  q : Polynomial F
  hq : IsAddPoly p q

namespace Case3Setup

variable {p : ℕ} (K : Case3Setup F p)

lemma two_ne_zero [CharP F p] (K : Case3Setup F p) : (2 : F) ≠ 0 := by
  intro h
  have hd : p ∣ 2 := (CharP.cast_eq_zero_iff F p 2).mp (by simpa using h)
  have hle : p ≤ 2 := Nat.le_of_dvd (by decide) hd
  have hge : 2 ≤ p := K.hp.two_le
  exact K.hp2 (le_antisymm hle hge)

def L_H : Polynomial F := addPoly K.U_H
def f : Polynomial F := addPoly K.V
def a₀ : F := K.f.coeff 1
def h : Polynomial F := K.L_H.comp (Polynomial.X ^ 2) - K.q
def rv (v : F) : Polynomial F := K.h.comp (Polynomial.X + Polynomial.C v) - K.h

lemma L_H_monic : K.L_H.Monic := addPoly_monic K.U_H
lemma L_H_natDegree : K.L_H.natDegree = p ^ K.k := by rw [L_H, addPoly_natDegree, K.hUk]
lemma L_H_isAdd [CharP F p] : IsAddPoly p K.L_H := addPoly_isAddPoly K.hp K.hU_H
lemma f_monic : K.f.Monic := addPoly_monic K.V
lemma f_natDegree : K.f.natDegree = p ^ K.m := by rw [f, addPoly_natDegree, K.hVm]
lemma f_isAdd [CharP F p] : IsAddPoly p K.f := addPoly_isAddPoly K.hp K.hV
lemma a₀_ne_zero [CharP F p] : K.a₀ ≠ 0 := addPoly_coeff_one_ne_zero K.hp K.hV

lemma rv_eq [CharP F p] (v : F) :
    K.rv v = K.L_H.comp (Polynomial.C (2 * v) * Polynomial.X) +
      Polynomial.C (K.L_H.eval (v ^ 2) - K.q.eval v) := by
  dsimp [rv, h]
  rw [Polynomial.sub_comp, Polynomial.comp_assoc, Polynomial.pow_comp, Polynomial.X_comp]
  have hLsub : K.L_H.comp ((Polynomial.X + Polynomial.C v) ^ 2) - K.L_H.comp (Polynomial.X ^ 2) =
      K.L_H.comp (Polynomial.C (2 * v) * Polynomial.X) + Polynomial.C (K.L_H.eval (v ^ 2)) := by
    have h1 := K.L_H_isAdd.aeval_sub K.hp ((Polynomial.X + Polynomial.C v) ^ 2 : Polynomial F)
      (Polynomial.X ^ 2)
    rw [aeval_poly_eq_comp, aeval_poly_eq_comp, aeval_poly_eq_comp] at h1
    have hdiff : (Polynomial.X + Polynomial.C v) ^ 2 - Polynomial.X ^ 2 =
        Polynomial.C (2 * v) * Polynomial.X + Polynomial.C (v ^ 2) := by
      simp only [map_mul, map_pow, map_ofNat]
      ring
    rw [hdiff] at h1
    have h2 := K.L_H_isAdd.aeval_add K.hp (Polynomial.C (2 * v) * Polynomial.X) (Polynomial.C (v ^ 2))
    rw [aeval_poly_eq_comp, aeval_poly_eq_comp, aeval_poly_eq_comp, Polynomial.comp_C] at h2
    exact h1.symm.trans h2
  have hqsub : K.q.comp (Polynomial.X + Polynomial.C v) - K.q = Polynomial.C (K.q.eval v) := by
    have h1 := K.hq.aeval_add K.hp (Polynomial.X : Polynomial F) (Polynomial.C v)
    rw [aeval_poly_eq_comp, aeval_poly_eq_comp, aeval_poly_eq_comp, Polynomial.comp_X,
      Polynomial.comp_C] at h1
    rw [h1, add_sub_cancel_left]
  calc K.L_H.comp ((Polynomial.X + Polynomial.C v) ^ 2) - K.q.comp (Polynomial.X + Polynomial.C v) -
        (K.L_H.comp (Polynomial.X ^ 2) - K.q)
      = (K.L_H.comp ((Polynomial.X + Polynomial.C v) ^ 2) - K.L_H.comp (Polynomial.X ^ 2)) -
        (K.q.comp (Polynomial.X + Polynomial.C v) - K.q) := by ring
    _ = (K.L_H.comp (Polynomial.C (2 * v) * Polynomial.X) + Polynomial.C (K.L_H.eval (v ^ 2))) -
        Polynomial.C (K.q.eval v) := by rw [hLsub, hqsub]
    _ = K.L_H.comp (Polynomial.C (2 * v) * Polynomial.X) +
        Polynomial.C (K.L_H.eval (v ^ 2) - K.q.eval v) := by rw [map_sub]; ring

lemma rv_zero : K.rv 0 = 0 := by
  simp [rv]

lemma rv_natDegree_le [CharP F p] (v : F) : (K.rv v).natDegree ≤ p ^ K.k := by
  rw [K.rv_eq v]
  refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ (by simp))
  rw [Polynomial.natDegree_comp, K.L_H_natDegree]
  have h1 : (Polynomial.C (2 * v) * Polynomial.X).natDegree ≤ 1 :=
    (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
  simpa using Nat.mul_le_mul_left (p ^ K.k) h1

lemma rv_natDegree_of_ne_zero [CharP F p] {v : F} (hv : v ≠ 0) :
    (K.rv v).natDegree = p ^ K.k ∧ (K.rv v).leadingCoeff = (2 * v) ^ (p ^ K.k) := by
  have h2v : (2 * v : F) ≠ 0 := mul_ne_zero K.two_ne_zero hv
  have hlin_deg : (Polynomial.C (2 * v) * Polynomial.X).natDegree = 1 := by
    rw [Polynomial.natDegree_C_mul h2v, Polynomial.natDegree_X]
  have hlin_lc : (Polynomial.C (2 * v) * Polynomial.X).leadingCoeff = 2 * v := by
    rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, Polynomial.leadingCoeff_X, mul_one]
  have hcomp_deg : (K.L_H.comp (Polynomial.C (2 * v) * Polynomial.X)).natDegree = p ^ K.k := by
    rw [Polynomial.natDegree_comp, K.L_H_natDegree, hlin_deg, mul_one]
  have hcomp_lc : (K.L_H.comp (Polynomial.C (2 * v) * Polynomial.X)).leadingCoeff =
      (2 * v) ^ (p ^ K.k) := by
    rw [Polynomial.leadingCoeff_comp (by rw [hlin_deg]; decide), K.L_H_monic.leadingCoeff,
      one_mul, hlin_lc, K.L_H_natDegree]
  have hpos : 0 < p ^ K.k := pow_pos K.hp.pos K.k
  rw [K.rv_eq v]
  have hlt : (Polynomial.C (K.L_H.eval (v ^ 2) - K.q.eval v)).natDegree <
      (K.L_H.comp (Polynomial.C (2 * v) * Polynomial.X)).natDegree := by
    rw [Polynomial.natDegree_C, hcomp_deg]; exact hpos
  refine ⟨?_, ?_⟩
  · rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt, hcomp_deg]
  · rw [add_comm, Polynomial.leadingCoeff_add_of_degree_lt
      (Polynomial.degree_lt_degree hlt), hcomp_lc]

lemma rv_injective [CharP F p] : Function.Injective K.rv := by
  intro v₁ v₂ heq
  by_contra hne
  have hsub : K.rv v₁ - K.rv v₂ = 0 := sub_eq_zero.mpr heq
  have hdiff : K.rv v₁ - K.rv v₂ =
      K.L_H.comp (Polynomial.C (2 * (v₁ - v₂)) * Polynomial.X) +
      Polynomial.C ((K.L_H.eval (v₁ ^ 2) - K.q.eval v₁) - (K.L_H.eval (v₂ ^ 2) - K.q.eval v₂)) := by
    rw [K.rv_eq v₁, K.rv_eq v₂]
    have hLsub : K.L_H.comp (Polynomial.C (2 * v₁) * Polynomial.X) -
        K.L_H.comp (Polynomial.C (2 * v₂) * Polynomial.X) =
        K.L_H.comp (Polynomial.C (2 * (v₁ - v₂)) * Polynomial.X) := by
      have h1 := K.L_H_isAdd.aeval_sub K.hp (Polynomial.C (2 * v₁) * Polynomial.X)
        (Polynomial.C (2 * v₂) * Polynomial.X)
      rw [aeval_poly_eq_comp, aeval_poly_eq_comp, aeval_poly_eq_comp] at h1
      have h2 : Polynomial.C (2 * v₁) * Polynomial.X - Polynomial.C (2 * v₂) * Polynomial.X =
          Polynomial.C (2 * (v₁ - v₂)) * Polynomial.X := by
        rw [← sub_mul, ← map_sub]; congr 2; ring
      rw [h2] at h1
      exact h1.symm
    calc (K.L_H.comp (Polynomial.C (2 * v₁) * Polynomial.X) +
            Polynomial.C (K.L_H.eval (v₁ ^ 2) - K.q.eval v₁)) -
          (K.L_H.comp (Polynomial.C (2 * v₂) * Polynomial.X) +
            Polynomial.C (K.L_H.eval (v₂ ^ 2) - K.q.eval v₂))
        = (K.L_H.comp (Polynomial.C (2 * v₁) * Polynomial.X) -
            K.L_H.comp (Polynomial.C (2 * v₂) * Polynomial.X)) +
          (Polynomial.C (K.L_H.eval (v₁ ^ 2) - K.q.eval v₁) -
            Polynomial.C (K.L_H.eval (v₂ ^ 2) - K.q.eval v₂)) := by ring
      _ = K.L_H.comp (Polynomial.C (2 * (v₁ - v₂)) * Polynomial.X) +
          Polynomial.C ((K.L_H.eval (v₁ ^ 2) - K.q.eval v₁) -
            (K.L_H.eval (v₂ ^ 2) - K.q.eval v₂)) := by rw [hLsub, ← map_sub]
  have h2d : (2 * (v₁ - v₂) : F) ≠ 0 := mul_ne_zero K.two_ne_zero (sub_ne_zero.mpr hne)
  have hdeg : (K.L_H.comp (Polynomial.C (2 * (v₁ - v₂)) * Polynomial.X)).natDegree = p ^ K.k := by
    rw [Polynomial.natDegree_comp, K.L_H_natDegree, Polynomial.natDegree_C_mul h2d,
      Polynomial.natDegree_X, mul_one]
  have hpos : 0 < p ^ K.k := pow_pos K.hp.pos K.k
  have hlt : (Polynomial.C ((K.L_H.eval (v₁ ^ 2) - K.q.eval v₁) -
      (K.L_H.eval (v₂ ^ 2) - K.q.eval v₂))).natDegree <
      (K.L_H.comp (Polynomial.C (2 * (v₁ - v₂)) * Polynomial.X)).natDegree := by
    rw [Polynomial.natDegree_C, hdeg]; exact hpos
  have hdeg0 := congrArg Polynomial.natDegree (hdiff.symm.trans hsub)
  rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt, hdeg, Polynomial.natDegree_zero] at hdeg0
  omega

lemma rv_cocycle (v w : F) :
    K.rv v + (K.rv w).comp (Polynomial.X + Polynomial.C v) = K.rv (v + w) := by
  dsimp [rv]
  rw [Polynomial.sub_comp, Polynomial.comp_assoc, Polynomial.add_comp, Polynomial.X_comp,
    Polynomial.C_comp, add_assoc, ← map_add, add_comm v w]
  ring

/-- Action `σ v` of `v ∈ V` on `Polynomial (Polynomial F)` (variable `Z`, inner variable `x₁`). -/
def σ (v : F) : Polynomial (Polynomial F) →ₐ[F] Polynomial (Polynomial F) :=
  polyCompAlgHom (Polynomial.aeval (Polynomial.X + Polynomial.C v))
    (Polynomial.X - Polynomial.C (K.rv v))

lemma σ_X (v : F) : K.σ v Polynomial.X = Polynomial.X - Polynomial.C (K.rv v) :=
  polyCompAlgHom_X _ _

lemma σ_C (v : F) (r : Polynomial F) :
    K.σ v (Polynomial.C r) = Polynomial.C (r.comp (Polynomial.X + Polynomial.C v)) := by
  rw [σ, polyCompAlgHom_C, aeval_poly_eq_comp]

lemma σ_X_sub_rv (v w : F) :
    K.σ v (Polynomial.X - Polynomial.C (K.rv w)) = Polynomial.X - Polynomial.C (K.rv (v + w)) := by
  rw [map_sub, K.σ_X, K.σ_C, ← K.rv_cocycle v w, Polynomial.C_add]
  ring

def IsInv (A : Polynomial (Polynomial F)) : Prop :=
  ∀ v ∈ K.V, K.σ v A = A

lemma isInv_zero : K.IsInv 0 := fun _ _ => map_zero _
lemma isInv_one : K.IsInv 1 := fun _ _ => map_one _
lemma isInv_add {A B : Polynomial (Polynomial F)} (hA : K.IsInv A) (hB : K.IsInv B) :
    K.IsInv (A + B) := fun v hv => by rw [map_add, hA v hv, hB v hv]
lemma isInv_sub {A B : Polynomial (Polynomial F)} (hA : K.IsInv A) (hB : K.IsInv B) :
    K.IsInv (A - B) := fun v hv => by rw [map_sub, hA v hv, hB v hv]
lemma isInv_mul {A B : Polynomial (Polynomial F)} (hA : K.IsInv A) (hB : K.IsInv B) :
    K.IsInv (A * B) := fun v hv => by rw [map_mul, hA v hv, hB v hv]
lemma isInv_pow {A : Polynomial (Polynomial F)} (hA : K.IsInv A) (n : ℕ) :
    K.IsInv (A ^ n) := fun v hv => by rw [map_pow, hA v hv]
lemma isInv_C_C (c : F) : K.IsInv (Polynomial.C (Polynomial.C c)) := fun v _ => by
  rw [K.σ_C, Polynomial.C_comp]
lemma isInv_finset_sum {ι : Type*} (s : Finset ι) (g : ι → Polynomial (Polynomial F))
    (hg : ∀ i ∈ s, K.IsInv (g i)) : K.IsInv (∑ i ∈ s, g i) := fun v hv => by
  rw [map_sum]
  exact Finset.sum_congr rfl fun i hi => hg i hi v hv

def φ_Z : Polynomial (Polynomial F) := Polynomial.C K.f
def ψ_Z : Polynomial (Polynomial F) := Polynomial.X + Polynomial.C K.h
def N₁ : Polynomial (Polynomial F) := ∏ v ∈ K.V, (Polynomial.X - Polynomial.C (K.rv v))

lemma φ_Z_isInv [CharP F p] : K.IsInv K.φ_Z := by
  intro v hv
  dsimp [φ_Z]
  rw [K.σ_C]
  congr 1
  have h1 := K.f_isAdd.aeval_add K.hp (Polynomial.X : Polynomial F) (Polynomial.C v)
  rw [aeval_poly_eq_comp, aeval_poly_eq_comp, aeval_poly_eq_comp, Polynomial.comp_X,
    Polynomial.comp_C] at h1
  have hev : K.f.eval v = 0 := (addPoly_eval_eq_zero_iff K.V v).mpr hv
  rw [hev, map_zero, add_zero] at h1
  exact h1

lemma ψ_Z_isInv : K.IsInv K.ψ_Z := by
  intro v _
  dsimp [ψ_Z]
  rw [map_add, K.σ_X, K.σ_C]
  dsimp [rv]
  rw [Polynomial.C_sub]
  ring

lemma N₁_monic : K.N₁.Monic :=
  Polynomial.monic_prod_of_monic _ _ fun v _ => Polynomial.monic_X_sub_C (K.rv v)

lemma N₁_natDegree : K.N₁.natDegree = p ^ K.m := by
  rw [N₁, Polynomial.natDegree_prod_of_monic _ _ (fun v _ => Polynomial.monic_X_sub_C (K.rv v))]
  simp [K.hVm]

lemma N₁_coeff_zero : K.N₁.coeff 0 = 0 := by
  classical
  have hfact : K.N₁ = Polynomial.X * ∏ v ∈ K.V.erase 0, (Polynomial.X - Polynomial.C (K.rv v)) := by
    rw [N₁, ← Finset.mul_prod_erase K.V _ K.hV.1, K.rv_zero, map_zero, sub_zero]
  rw [hfact, Polynomial.mul_coeff_zero, Polynomial.coeff_X_zero, zero_mul]

lemma N₁_isInv [CharP F p] : K.IsInv K.N₁ := by
  intro v hv
  dsimp [N₁]
  rw [map_prod]
  refine Finset.prod_bij (fun w _ => v + w) (fun w hw => K.hV.2 v hv w hw)
    (fun a _ b _ hab => add_left_cancel hab)
    (fun b hb => ⟨b - v, K.hV.sub_mem K.hp hb hv, add_sub_cancel v b⟩)
    (fun w _ => K.σ_X_sub_rv v w)

/-- Exact sequence lemma: if `A` is `V`-invariant and `A.coeff 0 = 0`, then `N₁ ∣ A` with
    `V`-invariant quotient `Q`. -/
lemma N₁_dvd_of_coeff_zero [CharP F p] {A : Polynomial (Polynomial F)} (hA : K.IsInv A)
    (h0 : A.coeff 0 = 0) : ∃ Q : Polynomial (Polynomial F), K.IsInv Q ∧ A = K.N₁ * Q := by
  classical
  have hroot : ∀ v ∈ K.V, A.eval (K.rv v) = 0 := by
    intro v hv
    have hσA := hA v hv
    -- Evaluate σ v A at rv v: every (X - C (rv v))^j vanishes for j ≥ 1, leaving (A.coeff 0).comp _
    have heval_σ : ∀ T : Polynomial (Polynomial F),
        (K.σ v T).eval (K.rv v) = (T.coeff 0).comp (Polynomial.X + Polynomial.C v) := by
      intro T
      by_cases hT0 : T = 0
      · simp [hT0]
      · conv_lhs => rw [Polynomial.as_sum_range T]
        rw [map_sum, eval_finset_sum, Finset.sum_eq_single 0]
        · simp [K.σ_C]
        · intro j _ hj0
          rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, K.σ_C, K.σ_X,
            Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X,
            Polynomial.eval_C, Polynomial.eval_C, sub_self, zero_pow hj0, mul_zero]
        · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.succ_pos _)) hnot
    rw [← hσA, heval_σ A, h0, Polynomial.zero_comp]
  have hdvd : K.N₁ ∣ A := by
    -- Induction on finite subsets S ⊆ K.V
    have hsub : ∀ S : Finset F, S ⊆ K.V →
        (∏ v ∈ S, (Polynomial.X - Polynomial.C (K.rv v))) ∣ A := by
      intro S
      induction S using Finset.induction_on with
      | empty => intro _; simp
      | insert a S ha ih =>
        intro hSV
        have hSsub : S ⊆ K.V := fun x hx => hSV (Finset.mem_insert_of_mem hx)
        rcases ih hSsub with ⟨Q₁, hQ₁⟩
        have haV : a ∈ K.V := hSV (Finset.mem_insert_self a S)
        have hprod_ne : (∏ v ∈ S, (Polynomial.X - Polynomial.C (K.rv v))).eval (K.rv a) ≠ 0 := by
          rw [Polynomial.eval_prod, Finset.prod_ne_zero_iff]
          intro v hvS
          rw [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
          exact sub_ne_zero.mpr fun heq => ha (K.rv_injective heq ▸ hvS)
        have hQ₁_root : Q₁.eval (K.rv a) = 0 := by
          have hev := congrArg (Polynomial.eval (K.rv a)) hQ₁
          rw [hroot a haV, Polynomial.eval_mul] at hev
          exact (mul_eq_zero.mp hev.symm).resolve_left hprod_ne
        rcases Polynomial.dvd_iff_isRoot.mpr hQ₁_root with ⟨Q₂, hQ₂⟩
        refine ⟨Q₂, ?_⟩
        rw [Finset.prod_insert ha, hQ₁, hQ₂]
        ring
    exact hsub K.V (Finset.Subset.refl K.V)
  rcases hdvd with ⟨Q, hQ⟩
  refine ⟨Q, fun v hv => ?_, hQ⟩
  have hmul : K.N₁ * K.σ v Q = K.N₁ * Q := by
    calc K.N₁ * K.σ v Q = K.σ v K.N₁ * K.σ v Q := by rw [K.N₁_isInv v hv]
      _ = K.σ v (K.N₁ * Q) := (map_mul (K.σ v) _ _).symm
      _ = K.σ v A := by rw [← hQ]
      _ = A := hA v hv
      _ = K.N₁ * Q := hQ
  exact mul_left_cancel₀ K.N₁_monic.ne_zero hmul

/-- Leading `Z`-coefficient of a `V`-invariant polynomial is a polynomial in `f`. -/
lemma leadingCoeff_eq_comp_f [CharP F p] {A : Polynomial (Polynomial F)} (hA : K.IsInv A) :
    ∃ c : Polynomial F, A.leadingCoeff = c.comp K.f := by
  have hinv : ∀ v ∈ K.V, A.leadingCoeff.comp (Polynomial.X + Polynomial.C v) = A.leadingCoeff := by
    intro v hv
    by_cases hA0 : A = 0
    · simp [hA0]
    · have hσ := hA v hv
      have hcoeff := congrArg (fun T : Polynomial (Polynomial F) => T.coeff A.natDegree) hσ
      -- Compute (K.σ v A).coeff A.natDegree = (A.coeff A.natDegree).comp (X + C v)
      have htop : (K.σ v A).coeff A.natDegree =
          (A.coeff A.natDegree).comp (Polynomial.X + Polynomial.C v) := by
        let d := A.natDegree
        have hA_eq : A = ∑ j ∈ Finset.range (d + 1), Polynomial.monomial j (A.coeff j) :=
          Polynomial.as_sum_range A
        have hlt0 : ∑ j ∈ Finset.range d,
            (K.σ v (Polynomial.monomial j (A.coeff j))).coeff d = 0 := by
          refine Finset.sum_eq_zero fun j hj => ?_
          rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, K.σ_C, K.σ_X]
          apply Polynomial.coeff_eq_zero_of_natDegree_lt
          refine (Polynomial.natDegree_C_mul_le _ _).trans_lt ?_
          refine (Polynomial.natDegree_pow_le).trans_lt ?_
          rw [Polynomial.natDegree_X_sub_C, mul_one]
          exact Finset.mem_range.mp hj
        change (K.σ v A).coeff d = (A.coeff d).comp (Polynomial.X + Polynomial.C v)
        conv_lhs => rw [hA_eq]
        rw [map_sum, coeff_finset_sum, Finset.sum_range_succ, hlt0, zero_add,
          ← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, K.σ_C, K.σ_X,
          Polynomial.coeff_C_mul]
        have hmon : ((Polynomial.X - Polynomial.C (K.rv v)) ^ d).coeff d = 1 := by
          have hm : ((Polynomial.X - Polynomial.C (K.rv v)) ^ d).Monic :=
            (Polynomial.monic_X_sub_C _).pow _
          have hd : ((Polynomial.X - Polynomial.C (K.rv v)) ^ d).natDegree = d := by
            rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]
          simpa [Polynomial.leadingCoeff, hd] using hm.leadingCoeff
        rw [hmon, mul_one]
      rw [htop] at hcoeff
      exact hcoeff
  have h := univar_invariants_of_finAddSubgroup (R := F) K.hp K.hV
    A.leadingCoeff.natDegree A.leadingCoeff le_rfl (by simpa using hinv)
  simpa [f, Polynomial.map_id] using h

/-- Weighted degree `wdeg A = max_{j ∈ A.support} (j * p^k + deg(A.coeff j))`. -/
def wdeg (A : Polynomial (Polynomial F)) : ℕ :=
  A.support.sup fun j => j * p ^ K.k + (A.coeff j).natDegree

lemma wdeg_zero : K.wdeg 0 = 0 := by simp [wdeg]

lemma wdeg_le_iff (A : Polynomial (Polynomial F)) (D : ℕ) :
    K.wdeg A ≤ D ↔ ∀ j ∈ A.support, j * p ^ K.k + (A.coeff j).natDegree ≤ D :=
  Finset.sup_le_iff

lemma wdeg_term_le (A : Polynomial (Polynomial F)) (j : ℕ) (hj : A.coeff j ≠ 0) :
    j * p ^ K.k + (A.coeff j).natDegree ≤ K.wdeg A :=
  Finset.le_sup (f := fun j => j * p ^ K.k + (A.coeff j).natDegree)
    (Polynomial.mem_support_iff.mpr hj)

lemma coeff_zero_natDegree_le_wdeg (A : Polynomial (Polynomial F)) :
    (A.coeff 0).natDegree ≤ K.wdeg A := by
  by_cases h0 : A.coeff 0 = 0
  · simp [h0]
  · simpa using K.wdeg_term_le A 0 h0

lemma wdeg_C (r : Polynomial F) : K.wdeg (Polynomial.C r) = r.natDegree := by
  by_cases hr : r = 0
  · simp [hr, wdeg]
  · rw [wdeg, Polynomial.support_C hr]
    simp

lemma wdeg_add_le (A B : Polynomial (Polynomial F)) :
    K.wdeg (A + B) ≤ max (K.wdeg A) (K.wdeg B) := by
  rw [K.wdeg_le_iff]
  intro j hj
  have hne : A.coeff j + B.coeff j ≠ 0 := by
    rw [← Polynomial.coeff_add]; exact Polynomial.mem_support_iff.mp hj
  rw [Polynomial.coeff_add]
  by_cases hA : A.coeff j = 0
  · have hB : B.coeff j ≠ 0 := by simpa [hA] using hne
    rw [hA, zero_add]
    exact (K.wdeg_term_le B j hB).trans (le_max_right _ _)
  · by_cases hB : B.coeff j = 0
    · rw [hB, add_zero]
      exact (K.wdeg_term_le A j hA).trans (le_max_left _ _)
    · refine (Nat.add_le_add_left (Polynomial.natDegree_add_le _ _) _).trans ?_
      rw [← Nat.add_max_add_left]
      exact max_le_max (K.wdeg_term_le A j hA) (K.wdeg_term_le B j hB)

lemma wdeg_neg (A : Polynomial (Polynomial F)) : K.wdeg (-A) = K.wdeg A := by
  simp [wdeg]

lemma wdeg_sub_le (A B : Polynomial (Polynomial F)) :
    K.wdeg (A - B) ≤ max (K.wdeg A) (K.wdeg B) := by
  rw [sub_eq_add_neg, ← K.wdeg_neg B]
  exact K.wdeg_add_le A (-B)

lemma wdeg_finset_sum_le {ι : Type*} (s : Finset ι) (g : ι → Polynomial (Polynomial F)) (D : ℕ)
    (hg : ∀ i ∈ s, K.wdeg (g i) ≤ D) : K.wdeg (∑ i ∈ s, g i) ≤ D := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [wdeg_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (K.wdeg_add_le _ _).trans
      (max_le (hg a (Finset.mem_insert_self a s))
        (ih fun i hi => hg i (Finset.mem_insert_of_mem hi)))

lemma wdeg_mul_le (A B : Polynomial (Polynomial F)) :
    K.wdeg (A * B) ≤ K.wdeg A + K.wdeg B := by
  rw [K.wdeg_le_iff]
  intro j hj
  rw [Polynomial.coeff_mul]
  have hsum_deg : (∑ x ∈ Finset.antidiagonal j, A.coeff x.1 * B.coeff x.2).natDegree ≤
      K.wdeg A + K.wdeg B - j * p ^ K.k ∧ j * p ^ K.k ≤ K.wdeg A + K.wdeg B := by
    have hne : ∑ x ∈ Finset.antidiagonal j, A.coeff x.1 * B.coeff x.2 ≠ 0 := by
      rw [← Polynomial.coeff_mul]; exact Polynomial.mem_support_iff.mp hj
    obtain ⟨x₀, hx₀, hx₀ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    have hA0 : A.coeff x₀.1 ≠ 0 := left_ne_zero_of_mul hx₀ne
    have hB0 : B.coeff x₀.2 ≠ 0 := right_ne_zero_of_mul hx₀ne
    have hadd0 : x₀.1 + x₀.2 = j := Finset.mem_antidiagonal.mp hx₀
    have hjle : j * p ^ K.k ≤ K.wdeg A + K.wdeg B := by
      have h1 := K.wdeg_term_le A x₀.1 hA0
      have h2 := K.wdeg_term_le B x₀.2 hB0
      rw [← hadd0, add_mul]
      omega
    refine ⟨?_, hjle⟩
    refine natDegree_finset_sum_le _ _ _ fun x hx => ?_
    by_cases hxz : A.coeff x.1 * B.coeff x.2 = 0
    · simp [hxz]
    · have hAx : A.coeff x.1 ≠ 0 := left_ne_zero_of_mul hxz
      have hBx : B.coeff x.2 ≠ 0 := right_ne_zero_of_mul hxz
      have h1 := K.wdeg_term_le A x.1 hAx
      have h2 := K.wdeg_term_le B x.2 hBx
      have hadd : x.1 + x.2 = j := Finset.mem_antidiagonal.mp hx
      have hmuld := Polynomial.natDegree_mul_le (p := A.coeff x.1) (q := B.coeff x.2)
      rw [← hadd, add_mul]
      omega
  omega

lemma wdeg_one : K.wdeg 1 = 0 := by
  rw [← Polynomial.C_1, K.wdeg_C, Polynomial.natDegree_one]

lemma wdeg_pow_le (A : Polynomial (Polynomial F)) (n : ℕ) :
    K.wdeg (A ^ n) ≤ n * K.wdeg A := by
  induction n with
  | zero => simp [wdeg_one]
  | succ n ih =>
    rw [pow_succ, Nat.succ_mul]
    exact (K.wdeg_mul_le _ _).trans (Nat.add_le_add_right ih _)

lemma wdeg_prod_le {ι : Type*} (s : Finset ι) (g : ι → Polynomial (Polynomial F)) :
    K.wdeg (∏ i ∈ s, g i) ≤ ∑ i ∈ s, K.wdeg (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [wdeg_one]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact (K.wdeg_mul_le _ _).trans (Nat.add_le_add_left ih _)

lemma wdeg_X_sub_rv_le [CharP F p] (v : F) :
    K.wdeg (Polynomial.X - Polynomial.C (K.rv v)) ≤ p ^ K.k := by
  have hX : K.wdeg (Polynomial.X : Polynomial (Polynomial F)) ≤ p ^ K.k := by
    rw [K.wdeg_le_iff]
    intro j hj
    have hj1 : j = 1 := by
      have h := Polynomial.mem_support_iff.mp hj
      by_contra hne
      simp [Polynomial.coeff_X, Ne.symm hne] at h
    subst hj1
    simp
  exact (K.wdeg_sub_le _ _).trans (max_le hX (by rw [K.wdeg_C]; exact K.rv_natDegree_le v))

lemma wdeg_N₁ [CharP F p] : K.wdeg K.N₁ = p ^ (K.k + K.m) := by
  have hle : K.wdeg K.N₁ ≤ p ^ (K.k + K.m) := by
    calc K.wdeg K.N₁ ≤ ∑ _v ∈ K.V, K.wdeg (Polynomial.X - Polynomial.C (K.rv _v)) := K.wdeg_prod_le _ _
      _ ≤ ∑ _v ∈ K.V, p ^ K.k := Finset.sum_le_sum fun v _ => K.wdeg_X_sub_rv_le v
      _ = K.V.card * p ^ K.k := by rw [Finset.sum_const, smul_eq_mul]
      _ = p ^ (K.k + K.m) := by rw [K.hVm, pow_add, mul_comm]
  have hge : p ^ (K.k + K.m) ≤ K.wdeg K.N₁ := by
    have hcoeff : K.N₁.coeff (p ^ K.m) ≠ 0 := by
      rw [← K.N₁_natDegree, ← Polynomial.leadingCoeff, K.N₁_monic.leadingCoeff]
      exact one_ne_zero
    have h := K.wdeg_term_le K.N₁ (p ^ K.m) hcoeff
    rw [pow_add, mul_comm]
    omega
  exact le_antisymm hle hge

/-- Trace Upper Bound: for every `j < p^m`, there exists a monic `V`-invariant polynomial of
    `Z`-degree `j` whose `Z = 0` coefficient has `x₁`-degree `≤ j * p^k + p^m - 1`. -/
lemma trace_upper_bound [CharP F p] (j : ℕ) (hj : j < p ^ K.m) :
    ∃ P : Polynomial (Polynomial F),
      K.IsInv P ∧ P.Monic ∧ P.natDegree = j ∧
      (P.coeff 0).natDegree ≤ j * p ^ K.k + p ^ K.m - 1 := by
  let P : Polynomial (Polynomial F) :=
    Polynomial.C (Polynomial.C K.a₀⁻¹) *
      ∑ v ∈ K.V, (Polynomial.X - Polynomial.C (K.rv v)) ^ j *
        Polynomial.C ((Polynomial.X + Polynomial.C v) ^ (p ^ K.m - 1))
  have hP_inv : K.IsInv P := by
    refine K.isInv_mul (K.isInv_C_C _) fun w hw => ?_
    rw [map_sum]
    refine Finset.sum_bij (fun v _ => w + v) (fun v hv => K.hV.2 w hw v hv)
      (fun a _ b _ hab => add_left_cancel hab)
      (fun b hb => ⟨b - w, K.hV.sub_mem K.hp hb hw, add_sub_cancel w b⟩) fun v _ => ?_
    rw [map_mul, map_pow, K.σ_X_sub_rv, K.σ_C, Polynomial.pow_comp, Polynomial.add_comp,
      Polynomial.X_comp, Polynomial.C_comp, add_assoc, ← map_add, add_comm w v]
  have hP_deg_le : P.natDegree ≤ j := by
    refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
    refine natDegree_finset_sum_le K.V _ j fun v _ => ?_
    refine (Polynomial.natDegree_mul_le).trans ?_
    rw [Polynomial.natDegree_C, add_zero]
    refine (Polynomial.natDegree_pow_le).trans ?_
    rw [Polynomial.natDegree_X_sub_C, mul_one]
  have hP_coeff_j : P.coeff j = 1 := by
    dsimp [P]
    rw [Polynomial.coeff_C_mul, coeff_finset_sum]
    have hsum : ∑ v ∈ K.V, ((Polynomial.X - Polynomial.C (K.rv v)) ^ j *
        Polynomial.C ((Polynomial.X + Polynomial.C v) ^ (p ^ K.m - 1))).coeff j =
        Polynomial.C K.a₀ := by
      have hterm : ∀ v ∈ K.V, ((Polynomial.X - Polynomial.C (K.rv v)) ^ j *
          Polynomial.C ((Polynomial.X + Polynomial.C v) ^ (p ^ K.m - 1))).coeff j =
          (Polynomial.X + Polynomial.C v) ^ (p ^ K.m - 1) := by
        intro v _
        rw [mul_comm, Polynomial.coeff_C_mul]
        have hmon : ((Polynomial.X - Polynomial.C (K.rv v)) ^ j).Monic :=
          (Polynomial.monic_X_sub_C _).pow j
        have hd : ((Polynomial.X - Polynomial.C (K.rv v)) ^ j).natDegree = j := by
          rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]
        have h1 : ((Polynomial.X - Polynomial.C (K.rv v)) ^ j).coeff j = 1 := by
          simpa [Polynomial.leadingCoeff, hd] using hmon.leadingCoeff
        rw [h1, mul_one]
      rw [Finset.sum_congr rfl hterm]
      simpa [K.hVm, a₀, f] using sum_add_pow_card_sub_one_poly K.hp K.hV
    rw [hsum, ← map_mul, inv_mul_cancel₀ K.a₀_ne_zero, map_one]
  have hP_deg : P.natDegree = j := by
    apply le_antisymm hP_deg_le
    exact Polynomial.le_natDegree_of_ne_zero (by rw [hP_coeff_j]; exact one_ne_zero)
  have hP_monic : P.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff, hP_deg, hP_coeff_j]
  have hP_wdeg : K.wdeg P ≤ j * p ^ K.k + p ^ K.m - 1 := by
    have hpm : 1 ≤ p ^ K.m := Nat.one_le_pow K.m p K.hp.pos
    have hsum_w : K.wdeg (∑ v ∈ K.V, (Polynomial.X - Polynomial.C (K.rv v)) ^ j *
        Polynomial.C ((Polynomial.X + Polynomial.C v) ^ (p ^ K.m - 1))) ≤
        j * p ^ K.k + (p ^ K.m - 1) := by
      refine K.wdeg_finset_sum_le K.V _ _ fun v _ => ?_
      refine (K.wdeg_mul_le _ _).trans (add_le_add ?_ ?_)
      · exact (K.wdeg_pow_le _ j).trans (Nat.mul_le_mul_left j (K.wdeg_X_sub_rv_le v))
      · rw [K.wdeg_C]
        refine (Polynomial.natDegree_pow_le).trans ?_
        have h1 : (Polynomial.X + Polynomial.C v).natDegree ≤ 1 :=
          (Polynomial.natDegree_add_le _ _).trans (by simp)
        nlinarith
    have hC0 : K.wdeg (Polynomial.C (Polynomial.C K.a₀⁻¹)) = 0 := by
      rw [K.wdeg_C, Polynomial.natDegree_C]
    calc K.wdeg P ≤ K.wdeg (Polynomial.C (Polynomial.C K.a₀⁻¹)) +
          K.wdeg (∑ v ∈ K.V, (Polynomial.X - Polynomial.C (K.rv v)) ^ j *
            Polynomial.C ((Polynomial.X + Polynomial.C v) ^ (p ^ K.m - 1))) := K.wdeg_mul_le _ _
      _ ≤ 0 + (j * p ^ K.k + (p ^ K.m - 1)) := by rw [hC0]; exact Nat.add_le_add_left hsum_w 0
      _ = j * p ^ K.k + p ^ K.m - 1 := by omega
  exact ⟨P, hP_inv, hP_monic, hP_deg, (K.coeff_zero_natDegree_le_wdeg P).trans hP_wdeg⟩

/- Embedding `embedZ : Polynomial (Polynomial F) →ₐ[F] MvPolynomial (Fin 2) F` and Lower Bound -/

def Z_mv : MvPolynomial (Fin 2) F :=
  -MvPolynomial.C 2 * Polynomial.aeval (MvPolynomial.X 0) K.L_H

def embedZ : Polynomial (Polynomial F) →ₐ[F] MvPolynomial (Fin 2) F :=
  { toRingHom := Polynomial.eval₂RingHom
      (Polynomial.aeval (MvPolynomial.X 1 : MvPolynomial (Fin 2) F)).toRingHom K.Z_mv
    commutes' := fun r => by
      change Polynomial.eval₂ _ _ (Polynomial.C (Polynomial.C r)) = MvPolynomial.C r
      rw [Polynomial.eval₂_C]
      simp [MvPolynomial.algebraMap_eq] }

lemma embedZ_X : K.embedZ Polynomial.X = K.Z_mv := Polynomial.eval₂_X _ _

lemma embedZ_C (r : Polynomial F) :
    K.embedZ (Polynomial.C r) = Polynomial.aeval (MvPolynomial.X 1) r :=
  Polynomial.eval₂_C _ _

lemma mv2ToPolyPoly_embedZ (A : Polynomial (Polynomial F)) :
    mv2ToPolyPoly (K.embedZ A) =
      A.comp (Polynomial.C (-Polynomial.C 2) * K.L_H.map (algebraMap F (Polynomial F))) := by
  have hZ : mv2ToPolyPoly K.Z_mv =
      Polynomial.C (-Polynomial.C 2) * K.L_H.map (algebraMap F (Polynomial F)) := by
    dsimp [Z_mv]
    rw [map_mul, map_neg, mv2ToPolyPoly_aeval_X0]
    have h2 : mv2ToPolyPoly (MvPolynomial.C (2 : F)) = Polynomial.C (Polynomial.C 2) := by
      change mv2ToPolyPoly (algebraMap F (MvPolynomial (Fin 2) F) 2) = _
      rw [mv2ToPolyPoly.commutes]; rfl
    rw [h2, map_neg]
    rfl
  induction A using Polynomial.induction_on' with
  | add a b iha ihb => rw [map_add, map_add, Polynomial.add_comp, iha, ihb]
  | monomial n r =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, K.embedZ_C, K.embedZ_X,
      map_mul, map_pow, mv2ToPolyPoly_aeval_X1, hZ, Polynomial.mul_comp, Polynomial.C_comp,
      Polynomial.pow_comp, Polynomial.X_comp]

lemma embedZ_injective [CharP F p] : Function.Injective K.embedZ := by
  rw [injective_iff_map_eq_zero]
  intro A hA0
  have h0 : A.comp (Polynomial.C (-Polynomial.C 2) * K.L_H.map (algebraMap F (Polynomial F))) = 0 := by
    rw [← K.mv2ToPolyPoly_embedZ A, hA0, map_zero]
  have hZ_deg : (Polynomial.C (-Polynomial.C 2) * K.L_H.map (algebraMap F (Polynomial F))).natDegree =
      p ^ K.k := by
    have hne : (-Polynomial.C (2 : F)) ≠ 0 := neg_ne_zero.mpr (Polynomial.C_ne_zero.mpr K.two_ne_zero)
    rw [Polynomial.natDegree_C_mul hne,
      Polynomial.natDegree_map_eq_of_injective (RingHom.injective (algebraMap F (Polynomial F))),
      K.L_H_natDegree]
  by_contra hAne
  have hdeg := congrArg Polynomial.natDegree h0
  rw [Polynomial.natDegree_comp, hZ_deg, Polynomial.natDegree_zero] at hdeg
  have hpos : 0 < p ^ K.k := pow_pos K.hp.pos K.k
  have hd0 : A.natDegree = 0 := by
    rcases Nat.mul_eq_zero.mp hdeg with h1 | h2
    · exact h1
    · omega
  rw [Polynomial.eq_C_of_natDegree_eq_zero hd0, Polynomial.C_comp] at h0
  rw [Polynomial.eq_C_of_natDegree_eq_zero hd0] at hAne
  exact hAne h0

lemma totalDegree_aeval_X (i : Fin 2) (r : Polynomial F) :
    (Polynomial.aeval (MvPolynomial.X i) r : MvPolynomial (Fin 2) F).totalDegree = r.natDegree ∧
    (r ≠ 0 → MvPolynomial.homogeneousComponent r.natDegree
      (Polynomial.aeval (MvPolynomial.X i) r : MvPolynomial (Fin 2) F) =
      MvPolynomial.C r.leadingCoeff * MvPolynomial.X i ^ r.natDegree) := by
  have hsum : Polynomial.aeval (MvPolynomial.X i) r =
      ∑ j ∈ Finset.range (r.natDegree + 1), MvPolynomial.C (r.coeff j) * MvPolynomial.X i ^ j := by
    conv_lhs => rw [Polynomial.as_sum_range r]
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, Polynomial.aeval_C,
      Polynomial.aeval_X, MvPolynomial.algebraMap_eq]
  have hhom : ∀ j : ℕ, (MvPolynomial.C (r.coeff j) * MvPolynomial.X i ^ j :
      MvPolynomial (Fin 2) F).IsHomogeneous j := fun j => by
    simpa [zero_add, one_mul] using (MvPolynomial.isHomogeneous_C (Fin 2) (r.coeff j)).mul
      ((MvPolynomial.isHomogeneous_X F i).pow j)
  have htop : MvPolynomial.homogeneousComponent r.natDegree (Polynomial.aeval (MvPolynomial.X i) r) =
      MvPolynomial.C r.leadingCoeff * MvPolynomial.X i ^ r.natDegree := by
    rw [hsum, map_sum, Finset.sum_range_succ]
    have hlt0 : ∑ j ∈ Finset.range r.natDegree,
        MvPolynomial.homogeneousComponent r.natDegree
          (MvPolynomial.C (r.coeff j) * MvPolynomial.X i ^ j) = 0 := by
      refine Finset.sum_eq_zero fun j hj =>
        homogComp_eq_zero_of_isHomog_ne (hhom j) (Nat.ne_of_lt (Finset.mem_range.mp hj))
    rw [hlt0, zero_add]
    exact homogComp_eq_self_of_isHomog (hhom r.natDegree)
  have hle : (Polynomial.aeval (MvPolynomial.X i) r : MvPolynomial (Fin 2) F).totalDegree ≤
      r.natDegree := by
    rw [hsum]
    refine totalDegree_finset_sum_le _ _ r.natDegree fun j hj => ?_
    exact (hhom j).totalDegree_le.trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
  refine ⟨?_, fun _ => htop⟩
  by_cases hr0 : r = 0
  · simp [hr0]
  · refine le_antisymm hle ?_
    by_contra hlt
    push Not at hlt
    have h0 := MvPolynomial.homogeneousComponent_eq_zero r.natDegree
      (Polynomial.aeval (MvPolynomial.X i) r) hlt
    rw [htop] at h0
    have hc := congrArg (fun q : MvPolynomial (Fin 2) F =>
      q.coeff (Finsupp.single i r.natDegree)) h0
    rw [mv_coeff_zero, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X_pow] at hc
    simp only [ite_true, mul_one] at hc
    exact Polynomial.leadingCoeff_ne_zero.mpr hr0 hc

/-- Top homogeneous component of a product equals the product of top homogeneous components. -/
lemma homogeneousComponent_mul_of_le {σ : Type*} {P Q : MvPolynomial σ F} {dP dQ : ℕ}
    (hP : P.totalDegree ≤ dP) (hQ : Q.totalDegree ≤ dQ) :
    MvPolynomial.homogeneousComponent (dP + dQ) (P * Q) =
      MvPolynomial.homogeneousComponent dP P * MvPolynomial.homogeneousComponent dQ Q := by
  have hP_sum : P = ∑ i ∈ Finset.range (dP + 1), MvPolynomial.homogeneousComponent i P := by
    conv_lhs => rw [← MvPolynomial.sum_homogeneousComponent P]
    exact Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hP)) fun i _ hi =>
      MvPolynomial.homogeneousComponent_eq_zero i P
        (by have := Finset.mem_range.not.mp hi; omega)
  have hQ_sum : Q = ∑ j ∈ Finset.range (dQ + 1), MvPolynomial.homogeneousComponent j Q := by
    conv_lhs => rw [← MvPolynomial.sum_homogeneousComponent Q]
    exact Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hQ)) fun j _ hj =>
      MvPolynomial.homogeneousComponent_eq_zero j Q
        (by have := Finset.mem_range.not.mp hj; omega)
  conv_lhs => rw [hP_sum, hQ_sum, Finset.sum_mul]
  rw [map_sum, Finset.sum_range_succ]
  have hltP : ∑ i ∈ Finset.range dP, MvPolynomial.homogeneousComponent (dP + dQ)
      (MvPolynomial.homogeneousComponent i P *
        ∑ j ∈ Finset.range (dQ + 1), MvPolynomial.homogeneousComponent j Q) = 0 := by
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [Finset.mul_sum, map_sum]
    refine Finset.sum_eq_zero fun j hj => ?_
    have hhom := (MvPolynomial.homogeneousComponent_isHomogeneous i P).mul
      (MvPolynomial.homogeneousComponent_isHomogeneous j Q)
    have hne : i + j ≠ dP + dQ := by
      have hi' := Finset.mem_range.mp hi
      have hj' := Finset.mem_range.mp hj
      omega
    exact homogComp_eq_zero_of_isHomog_ne hhom hne
  rw [hltP, zero_add, Finset.mul_sum, map_sum, Finset.sum_range_succ]
  have hltQ : ∑ j ∈ Finset.range dQ, MvPolynomial.homogeneousComponent (dP + dQ)
      (MvPolynomial.homogeneousComponent dP P * MvPolynomial.homogeneousComponent j Q) = 0 := by
    refine Finset.sum_eq_zero fun j hj => ?_
    have hhom := (MvPolynomial.homogeneousComponent_isHomogeneous dP P).mul
      (MvPolynomial.homogeneousComponent_isHomogeneous j Q)
    have hne : dP + j ≠ dP + dQ := by
      have hj' := Finset.mem_range.mp hj; omega
    exact homogComp_eq_zero_of_isHomog_ne hhom hne
  rw [hltQ, zero_add]
  exact homogComp_eq_self_of_isHomog
    ((MvPolynomial.homogeneousComponent_isHomogeneous dP P).mul
     (MvPolynomial.homogeneousComponent_isHomogeneous dQ Q))

lemma homogeneousComponent_pow_of_le {σ : Type*} {P : MvPolynomial σ F} {dP : ℕ}
    (hP : P.totalDegree ≤ dP) : ∀ n : ℕ,
    MvPolynomial.homogeneousComponent (n * dP) (P ^ n) =
      (MvPolynomial.homogeneousComponent dP P) ^ n
  | 0 => by simp [homogComp_eq_self_of_isHomog (MvPolynomial.isHomogeneous_one σ F)]
  | n + 1 => by
    rw [pow_succ, pow_succ, Nat.succ_mul]
    have hPn : (P ^ n).totalDegree ≤ n * dP :=
      (MvPolynomial.totalDegree_pow P n).trans (Nat.mul_le_mul_left n hP)
    rw [homogeneousComponent_mul_of_le hPn hP, homogeneousComponent_pow_of_le hP n]

lemma totalDegree_Z_mv [CharP F p] :
    K.Z_mv.totalDegree = p ^ K.k ∧
    MvPolynomial.homogeneousComponent (p ^ K.k) K.Z_mv =
      MvPolynomial.C (-2 : F) * MvPolynomial.X 0 ^ (p ^ K.k) := by
  have hL := totalDegree_aeval_X (F := F) (0 : Fin 2) K.L_H
  have hL_deg : (Polynomial.aeval (MvPolynomial.X 0) K.L_H : MvPolynomial (Fin 2) F).totalDegree =
      p ^ K.k := by rw [hL.1, K.L_H_natDegree]
  have hL_top : MvPolynomial.homogeneousComponent (p ^ K.k)
      (Polynomial.aeval (MvPolynomial.X 0 : MvPolynomial (Fin 2) F) K.L_H) =
      MvPolynomial.X 0 ^ (p ^ K.k) := by
    have h1 := hL.2 K.L_H_monic.ne_zero
    have hC1 : (MvPolynomial.C (1 : F) : MvPolynomial (Fin 2) F) = 1 := MvPolynomial.C.map_one
    rw [K.L_H_natDegree, K.L_H_monic.leadingCoeff, hC1, one_mul] at h1
    exact h1
  have hZ_eq : K.Z_mv = MvPolynomial.C (-2 : F) * Polynomial.aeval (MvPolynomial.X 0) K.L_H := by
    dsimp [Z_mv]
    rw [map_neg (f := (MvPolynomial.C : F →+* MvPolynomial (Fin 2) F)), neg_mul]
  have hZ_top : MvPolynomial.homogeneousComponent (p ^ K.k) K.Z_mv =
      MvPolynomial.C (-2 : F) * MvPolynomial.X 0 ^ (p ^ K.k) := by
    rw [hZ_eq]
    have h := (MvPolynomial.homogeneousComponent (p ^ K.k)).map_smul (-2 : F)
      (Polynomial.aeval (MvPolynomial.X 0) K.L_H)
    simp [hL_top]
  refine ⟨?_, hZ_top⟩
  have hle : K.Z_mv.totalDegree ≤ p ^ K.k := by
    rw [hZ_eq]
    exact (MvPolynomial.totalDegree_mul _ _).trans
      (by rw [MvPolynomial.totalDegree_C, zero_add, hL_deg])
  refine le_antisymm hle ?_
  by_contra hlt
  push Not at hlt
  have h0 := MvPolynomial.homogeneousComponent_eq_zero (p ^ K.k) K.Z_mv hlt
  rw [hZ_top] at h0
  have hc := congrArg (fun q : MvPolynomial (Fin 2) F =>
    q.coeff (Finsupp.single 0 (p ^ K.k))) h0
  rw [mv_coeff_zero, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X_pow] at hc
  simp only [ite_true, mul_one] at hc
  exact neg_ne_zero.mpr K.two_ne_zero hc

/-- Exact formula for totalDegree and top homogeneous component of `embedZ A`. -/
lemma embedZ_totalDegree_and_top [CharP F p] (A : Polynomial (Polynomial F)) :
    (K.embedZ A).totalDegree = K.wdeg A ∧
    ∀ D : ℕ, K.wdeg A ≤ D →
      MvPolynomial.homogeneousComponent D (K.embedZ A) =
        ∑ j ∈ A.support.filter (fun j => j * p ^ K.k + (A.coeff j).natDegree = D),
          MvPolynomial.C ((A.coeff j).leadingCoeff * (-2 : F) ^ j) *
            MvPolynomial.X 0 ^ (j * p ^ K.k) * MvPolynomial.X 1 ^ (A.coeff j).natDegree := by
  classical
  have hZ := K.totalDegree_Z_mv
  have hA_embed : K.embedZ A =
      ∑ j ∈ A.support, Polynomial.aeval (MvPolynomial.X 1) (A.coeff j) * K.Z_mv ^ j := by
    conv_lhs => rw [Polynomial.as_sum_support A]
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, K.embedZ_C, K.embedZ_X]
  have hterm_deg : ∀ j ∈ A.support,
      (Polynomial.aeval (MvPolynomial.X 1) (A.coeff j) * K.Z_mv ^ j).totalDegree ≤
        j * p ^ K.k + (A.coeff j).natDegree := by
    intro j _
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [(totalDegree_aeval_X (F := F) 1 (A.coeff j)).1]
    have hZj : (K.Z_mv ^ j).totalDegree ≤ j * p ^ K.k :=
      (MvPolynomial.totalDegree_pow _ j).trans (by rw [hZ.1])
    omega
  have hterm_top : ∀ j ∈ A.support,
      MvPolynomial.homogeneousComponent (j * p ^ K.k + (A.coeff j).natDegree)
        (Polynomial.aeval (MvPolynomial.X 1) (A.coeff j) * K.Z_mv ^ j) =
      MvPolynomial.C ((A.coeff j).leadingCoeff * (-2 : F) ^ j) *
        MvPolynomial.X 0 ^ (j * p ^ K.k) * MvPolynomial.X 1 ^ (A.coeff j).natDegree := by
    intro j hj
    have hne : A.coeff j ≠ 0 := Polynomial.mem_support_iff.mp hj
    have h1 := totalDegree_aeval_X (F := F) 1 (A.coeff j)
    have hZj : (K.Z_mv ^ j).totalDegree ≤ j * p ^ K.k :=
      (MvPolynomial.totalDegree_pow _ j).trans (by rw [hZ.1])
    rw [add_comm (j * p ^ K.k), homogeneousComponent_mul_of_le (le_of_eq h1.1) hZj,
      h1.2 hne, homogeneousComponent_pow_of_le (le_of_eq hZ.1) j, hZ.2, mul_pow, ← map_pow,
      ← pow_mul, mul_comm (p ^ K.k) j]
    rw [map_mul]
    ring
  have htop_D : ∀ D : ℕ, K.wdeg A ≤ D →
      MvPolynomial.homogeneousComponent D (K.embedZ A) =
        ∑ j ∈ A.support.filter (fun j => j * p ^ K.k + (A.coeff j).natDegree = D),
          MvPolynomial.C ((A.coeff j).leadingCoeff * (-2 : F) ^ j) *
            MvPolynomial.X 0 ^ (j * p ^ K.k) * MvPolynomial.X 1 ^ (A.coeff j).natDegree := by
    intro D hD
    rw [hA_embed, map_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjle : j * p ^ K.k + (A.coeff j).natDegree ≤ D :=
      (K.wdeg_term_le A j (Polynomial.mem_support_iff.mp hj)).trans hD
    by_cases heq : j * p ^ K.k + (A.coeff j).natDegree = D
    · simp only [heq, ↓reduceIte]
      rw [← heq]
      exact hterm_top j hj
    · simp only [heq, ↓reduceIte]
      exact MvPolynomial.homogeneousComponent_eq_zero D _
        ((hterm_deg j hj).trans_lt (by omega))
  refine ⟨?_, htop_D⟩
  have hle : (K.embedZ A).totalDegree ≤ K.wdeg A := by
    rw [hA_embed]
    refine totalDegree_finset_sum_le A.support _ (K.wdeg A) fun j hj => ?_
    exact (hterm_deg j hj).trans (K.wdeg_term_le A j (Polynomial.mem_support_iff.mp hj))
  by_cases hA0 : A = 0
  · simp [hA0, wdeg_zero]
  · refine le_antisymm hle ?_
    have hneS : A.support.Nonempty := Polynomial.support_nonempty.mpr hA0
    obtain ⟨j₀, hj₀S, hj₀max⟩ := Finset.exists_mem_eq_sup A.support hneS
      (fun j => j * p ^ K.k + (A.coeff j).natDegree)
    change K.wdeg A = j₀ * p ^ K.k + (A.coeff j₀).natDegree at hj₀max
    by_contra hlt
    push Not at hlt
    have h0 := MvPolynomial.homogeneousComponent_eq_zero (K.wdeg A) (K.embedZ A) hlt
    rw [htop_D (K.wdeg A) le_rfl] at h0
    let e₀ : Fin 2 →₀ ℕ := Finsupp.single 0 (j₀ * p ^ K.k) + Finsupp.single 1 (A.coeff j₀).natDegree
    have hc := congrArg (fun q : MvPolynomial (Fin 2) F => q.coeff e₀) h0
    rw [mv_coeff_zero, MvPolynomial.coeff_sum] at hc
    have hmon_eq : ∀ j : ℕ,
        (MvPolynomial.C ((A.coeff j).leadingCoeff * (-2 : F) ^ j) *
          MvPolynomial.X (0 : Fin 2) ^ (j * p ^ K.k) *
          MvPolynomial.X 1 ^ (A.coeff j).natDegree) =
        MvPolynomial.monomial
          (Finsupp.single 0 (j * p ^ K.k) + Finsupp.single 1 (A.coeff j).natDegree)
          ((A.coeff j).leadingCoeff * (-2 : F) ^ j) := by
      intro j
      rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
        Fin.prod_univ_two]
      have h10 : (1 : Fin 2) ≠ 0 := by decide
      have h01 : (0 : Fin 2) ≠ 1 := by decide
      simp only [Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.single_eq_of_ne h10,
        Finsupp.single_eq_of_ne h01, add_zero, zero_add]
      ring
    rw [Finset.sum_eq_single j₀] at hc
    · rw [hmon_eq j₀, MvPolynomial.coeff_monomial] at hc
      dsimp only [e₀] at hc
      simp only [↓reduceIte] at hc
      have hlc : (A.coeff j₀).leadingCoeff ≠ 0 :=
        Polynomial.leadingCoeff_ne_zero.mpr (Polynomial.mem_support_iff.mp hj₀S)
      have h2j : (-2 : F) ^ j₀ ≠ 0 := pow_ne_zero j₀ (neg_ne_zero.mpr K.two_ne_zero)
      exact mul_ne_zero hlc h2j hc
    · intro j _ hne
      rw [hmon_eq j, MvPolynomial.coeff_monomial]
      have hneq : Finsupp.single (0 : Fin 2) (j * p ^ K.k) +
          Finsupp.single 1 (A.coeff j).natDegree ≠ e₀ := by
        intro heq
        have h0' := congrFun (congrArg DFunLike.coe heq) 0
        simp only [e₀, Finsupp.add_apply, Finsupp.single_apply, ite_true,
          show (1 : Fin 2) ≠ 0 by decide, ite_false, add_zero] at h0'
        exact hne (Nat.eq_of_mul_eq_mul_right (pow_pos K.hp.pos K.k) h0')
      split_ifs with heq
      · exact absurd heq hneq
      · rfl
    · intro hnot
      exact absurd (Finset.mem_filter.mpr ⟨hj₀S, hj₀max.symm⟩) hnot

lemma wdeg_mul_eq [CharP F p] {A B : Polynomial (Polynomial F)} (hA : A ≠ 0) (hB : B ≠ 0) :
    K.wdeg (A * B) = K.wdeg A + K.wdeg B := by
  refine le_antisymm (K.wdeg_mul_le A B) ?_
  have htopA : MvPolynomial.homogeneousComponent (K.wdeg A) (K.embedZ A) ≠ 0 := by
    intro h0
    have hdeg := (K.embedZ_totalDegree_and_top A).1
    have hne : K.embedZ A ≠ 0 := fun hz => hA (K.embedZ_injective (hz.trans (map_zero _).symm))
    have hneS : (K.embedZ A).support.Nonempty := MvPolynomial.support_nonempty.mpr hne
    obtain ⟨d, hdS, hdmax⟩ := Finset.exists_mem_eq_sup (K.embedZ A).support hneS
      (fun s : Fin 2 →₀ ℕ => s.sum fun _ e => e)
    have hdg : Finsupp.degree d = K.wdeg A := by
      rw [finsupp_degree_eq_sum, ← hdmax]; exact hdeg
    have hc := congrArg (fun q : MvPolynomial (Fin 2) F => q.coeff d) h0
    rw [MvPolynomial.coeff_homogeneousComponent, mv_coeff_zero, hdg] at hc
    simp only [↓reduceIte] at hc
    exact MvPolynomial.mem_support_iff.mp hdS hc
  have htopB : MvPolynomial.homogeneousComponent (K.wdeg B) (K.embedZ B) ≠ 0 := by
    intro h0
    have hdeg := (K.embedZ_totalDegree_and_top B).1
    have hne : K.embedZ B ≠ 0 := fun hz => hB (K.embedZ_injective (hz.trans (map_zero _).symm))
    have hneS : (K.embedZ B).support.Nonempty := MvPolynomial.support_nonempty.mpr hne
    obtain ⟨d, hdS, hdmax⟩ := Finset.exists_mem_eq_sup (K.embedZ B).support hneS
      (fun s : Fin 2 →₀ ℕ => s.sum fun _ e => e)
    have hdg : Finsupp.degree d = K.wdeg B := by
      rw [finsupp_degree_eq_sum, ← hdmax]; exact hdeg
    have hc := congrArg (fun q : MvPolynomial (Fin 2) F => q.coeff d) h0
    rw [MvPolynomial.coeff_homogeneousComponent, mv_coeff_zero, hdg] at hc
    simp only [↓reduceIte] at hc
    exact MvPolynomial.mem_support_iff.mp hdS hc
  have htopAB : MvPolynomial.homogeneousComponent (K.wdeg A + K.wdeg B) (K.embedZ (A * B)) ≠ 0 := by
    rw [map_mul, homogeneousComponent_mul_of_le (le_of_eq (K.embedZ_totalDegree_and_top A).1)
      (le_of_eq (K.embedZ_totalDegree_and_top B).1)]
    exact mul_ne_zero htopA htopB
  by_contra hlt
  push Not at hlt
  rw [← (K.embedZ_totalDegree_and_top (A * B)).1] at hlt
  exact htopAB (MvPolynomial.homogeneousComponent_eq_zero _ _ hlt)

/-- Top homogeneous form of `embedZ N₁`: monic up to `(-2)^(p^m)` of `x₀`-degree `p^(k+m)`. -/
lemma embedZ_N₁_top [CharP F p] :
    MvPolynomial.homogeneousComponent (p ^ (K.k + K.m)) (K.embedZ K.N₁) =
      ∏ v ∈ K.V, (MvPolynomial.C (-2 : F) * MvPolynomial.X 0 ^ (p ^ K.k) -
        MvPolynomial.C ((2 * v) ^ (p ^ K.k)) * MvPolynomial.X 1 ^ (p ^ K.k)) := by
  have hZ := K.totalDegree_Z_mv
  have hfac : ∀ v ∈ K.V,
      (K.embedZ (Polynomial.X - Polynomial.C (K.rv v))).totalDegree ≤ p ^ K.k ∧
      MvPolynomial.homogeneousComponent (p ^ K.k)
        (K.embedZ (Polynomial.X - Polynomial.C (K.rv v))) =
      MvPolynomial.C (-2 : F) * MvPolynomial.X 0 ^ (p ^ K.k) -
        MvPolynomial.C ((2 * v) ^ (p ^ K.k)) * MvPolynomial.X 1 ^ (p ^ K.k) := by
    intro v _
    refine ⟨by rw [(K.embedZ_totalDegree_and_top _).1]; exact K.wdeg_X_sub_rv_le v, ?_⟩
    rw [map_sub, K.embedZ_X, K.embedZ_C, map_sub, hZ.2]
    congr 1
    by_cases hv : v = 0
    · subst hv
      rw [K.rv_zero, map_zero, map_zero, mul_zero, zero_pow (pow_ne_zero K.k K.hp.ne_zero),
        map_zero, zero_mul]
    · have hrv := K.rv_natDegree_of_ne_zero hv
      have h1 := totalDegree_aeval_X (F := F) 1 (K.rv v)
      have hne : K.rv v ≠ 0 := by
        intro h0; rw [h0, Polynomial.natDegree_zero] at hrv
        exact (pow_ne_zero K.k K.hp.ne_zero) hrv.1.symm
      have ht := h1.2 hne
      rw [hrv.1, hrv.2] at ht
      exact ht
  -- Product of homogeneousComponent over S ⊆ V
  have hprod : ∀ S : Finset F, S ⊆ K.V →
      (K.embedZ (∏ v ∈ S, (Polynomial.X - Polynomial.C (K.rv v)))).totalDegree ≤ S.card * p ^ K.k ∧
      MvPolynomial.homogeneousComponent (S.card * p ^ K.k)
        (K.embedZ (∏ v ∈ S, (Polynomial.X - Polynomial.C (K.rv v)))) =
      ∏ v ∈ S, (MvPolynomial.C (-2 : F) * MvPolynomial.X 0 ^ (p ^ K.k) -
        MvPolynomial.C ((2 * v) ^ (p ^ K.k)) * MvPolynomial.X 1 ^ (p ^ K.k)) := by
    classical
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro _
      simp [homogComp_eq_self_of_isHomog (MvPolynomial.isHomogeneous_one (Fin 2) F)]
    | insert a S ha ih =>
      intro hSV
      have hS := ih (fun x hx => hSV (Finset.mem_insert_of_mem hx))
      have ha' := hfac a (hSV (Finset.mem_insert_self a S))
      rw [Finset.prod_insert ha, map_mul, Finset.card_insert_of_notMem ha, Nat.succ_mul,
        add_comm (S.card * p ^ K.k)]
      refine ⟨(MvPolynomial.totalDegree_mul _ _).trans (add_le_add ha'.1 hS.1), ?_⟩
      rw [homogeneousComponent_mul_of_le ha'.1 hS.1, ha'.2, hS.2, Finset.prod_insert ha]
  have hV' := (hprod K.V (Finset.Subset.refl K.V)).2
  have hexp : K.V.card * p ^ K.k = p ^ (K.k + K.m) := by rw [K.hVm, pow_add, mul_comm]
  rw [hexp] at hV'
  exact hV'

lemma mv2ToPolyPoly_N₁_top_deg [CharP F p] :
    (mv2ToPolyPoly (MvPolynomial.homogeneousComponent (p ^ (K.k + K.m)) (K.embedZ K.N₁))).natDegree =
      p ^ (K.k + K.m) := by
  rw [K.embedZ_N₁_top, map_prod]
  have hfac : ∀ v ∈ K.V,
      (mv2ToPolyPoly (MvPolynomial.C (-2 : F) * MvPolynomial.X 0 ^ (p ^ K.k) -
        MvPolynomial.C ((2 * v) ^ (p ^ K.k)) * MvPolynomial.X 1 ^ (p ^ K.k))).natDegree =
      p ^ K.k ∧
      (mv2ToPolyPoly (MvPolynomial.C (-2 : F) * MvPolynomial.X 0 ^ (p ^ K.k) -
        MvPolynomial.C ((2 * v) ^ (p ^ K.k)) * MvPolynomial.X 1 ^ (p ^ K.k))).leadingCoeff =
      Polynomial.C (-2 : F) := by
    intro v _
    have hmap : mv2ToPolyPoly (MvPolynomial.C (-2 : F) * MvPolynomial.X 0 ^ (p ^ K.k) -
        MvPolynomial.C ((2 * v) ^ (p ^ K.k)) * MvPolynomial.X 1 ^ (p ^ K.k)) =
        Polynomial.C (Polynomial.C (-2 : F)) * Polynomial.X ^ (p ^ K.k) -
        Polynomial.C (Polynomial.C ((2 * v) ^ (p ^ K.k)) * Polynomial.X ^ (p ^ K.k)) := by
      have hC : ∀ r : F, mv2ToPolyPoly (MvPolynomial.C r : MvPolynomial (Fin 2) F) =
          Polynomial.C (Polynomial.C r) := fun r => by
        change mv2ToPolyPoly (algebraMap F (MvPolynomial (Fin 2) F) r) = _
        rw [mv2ToPolyPoly.commutes]; rfl
      rw [map_sub, map_mul, map_mul, hC, hC]
      rw [map_pow mv2ToPolyPoly (MvPolynomial.X 0), map_pow mv2ToPolyPoly (MvPolynomial.X 1),
        mv2ToPolyPoly_X0, mv2ToPolyPoly_X1, ← map_pow, ← map_mul]
    rw [hmap]
    have hne : Polynomial.C (-2 : F) ≠ 0 := Polynomial.C_ne_zero.mpr (neg_ne_zero.mpr K.two_ne_zero)
    have hdeg1 : (Polynomial.C (Polynomial.C (-2 : F)) * Polynomial.X ^ (p ^ K.k) :
        Polynomial (Polynomial F)).natDegree = p ^ K.k := by
      rw [Polynomial.natDegree_C_mul hne, Polynomial.natDegree_X_pow]
    have hpos : 0 < p ^ K.k := pow_pos K.hp.pos K.k
    have hlt : (Polynomial.C (Polynomial.C ((2 * v) ^ (p ^ K.k)) * Polynomial.X ^ (p ^ K.k)) :
        Polynomial (Polynomial F)).natDegree <
        (Polynomial.C (Polynomial.C (-2 : F)) * Polynomial.X ^ (p ^ K.k)).natDegree := by
      rw [Polynomial.natDegree_C, hdeg1]; exact hpos
    refine ⟨by rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt hlt, hdeg1], ?_⟩
    rw [sub_eq_add_neg, add_comm, Polynomial.leadingCoeff_add_of_degree_lt
      (by rw [Polynomial.degree_neg]; exact Polynomial.degree_lt_degree hlt),
      Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, Polynomial.leadingCoeff_X_pow, mul_one]
  have hprod_ne : ∀ v ∈ K.V,
      mv2ToPolyPoly (MvPolynomial.C (-2 : F) * MvPolynomial.X 0 ^ (p ^ K.k) -
        MvPolynomial.C ((2 * v) ^ (p ^ K.k)) * MvPolynomial.X 1 ^ (p ^ K.k)) ≠ 0 := by
    intro v hv h0
    have hl := (hfac v hv).2
    rw [h0, Polynomial.leadingCoeff_zero] at hl
    exact Polynomial.C_ne_zero.mpr (neg_ne_zero.mpr K.two_ne_zero) hl.symm
  rw [Polynomial.natDegree_prod K.V _ hprod_ne,
    Finset.sum_congr rfl (fun v hv => (hfac v hv).1), Finset.sum_const, smul_eq_mul,
    K.hVm, pow_add, mul_comm]

/-- Lower Bound (Part 4): any `V`-invariant `A` with `1 ≤ A.natDegree < p^m` has pure-`x₁` top form,
    `wdeg A = (A.coeff 0).natDegree`, and `A.natDegree * p^k + 1 ≤ (A.coeff 0).natDegree`. -/
lemma lower_bound [CharP F p] {A : Polynomial (Polynomial F)} (hA : K.IsInv A)
    (hge1 : 1 ≤ A.natDegree) (hltm : A.natDegree < p ^ K.m) :
    A.coeff 0 ≠ 0 ∧
    K.wdeg A = (A.coeff 0).natDegree ∧
    A.natDegree * p ^ K.k + 1 ≤ (A.coeff 0).natDegree ∧
    MvPolynomial.homogeneousComponent (K.wdeg A) (K.embedZ A) =
      MvPolynomial.C (A.coeff 0).leadingCoeff * MvPolynomial.X 1 ^ (K.wdeg A) := by
  classical
  let D := K.wdeg A
  let linHomog : F → MvPolynomial (Fin 2) F →ₐ[F] MvPolynomial (Fin 2) F := fun v =>
    MvPolynomial.aeval fun i : Fin 2 =>
      if i = 0 then MvPolynomial.X 0 + MvPolynomial.C v * MvPolynomial.X 1 else MvPolynomial.X 1
  -- Step 1: top homogeneous component of embedZ (σ v A) equals linHomog v of top homogeneous component of embedZ A
  have hlin_top : ∀ v ∈ K.V,
      linHomog v (MvPolynomial.homogeneousComponent D (K.embedZ A)) =
        MvPolynomial.homogeneousComponent D (K.embedZ A) := by
    intro v hv
    have hZ := K.totalDegree_Z_mv
    -- Check top homogeneous component of K.embedZ (K.σ v A) directly term-by-term!
    have hσA_eq : K.embedZ (K.σ v A) =
        ∑ j ∈ A.support,
          Polynomial.aeval (MvPolynomial.X 1 + MvPolynomial.C v) (A.coeff j) *
            (K.Z_mv - Polynomial.aeval (MvPolynomial.X 1) (K.rv v)) ^ j := by
      conv_lhs => rw [Polynomial.as_sum_support A]
      rw [map_sum, map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, K.σ_C, K.σ_X,
        map_mul, map_pow, map_sub, K.embedZ_C, K.embedZ_X, K.embedZ_C]
      congr 1
      -- aeval (X 1) (r.comp (X + C v)) = aeval (X 1 + C v) r
      induction A.coeff j using Polynomial.induction_on' with
      | add a b iha ihb => rw [Polynomial.add_comp, map_add, map_add, iha, ihb]
      | monomial n c =>
        rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.mul_comp, Polynomial.C_comp,
          Polynomial.pow_comp, Polynomial.X_comp, map_mul, map_pow, map_mul, map_pow,
          Polynomial.aeval_C, Polynomial.aeval_C, map_add, Polynomial.aeval_X, Polynomial.aeval_C,
          Polynomial.aeval_X, MvPolynomial.algebraMap_eq]
    -- Top form of Z_mv - aeval (X 1) (rv v) is linHomog v (C (-2) * X 0 ^ p^k)
    have hZsub_deg : (K.Z_mv - Polynomial.aeval (MvPolynomial.X 1) (K.rv v)).totalDegree ≤ p ^ K.k := by
      have h1 : K.embedZ (Polynomial.X - Polynomial.C (K.rv v)) =
          K.Z_mv - Polynomial.aeval (MvPolynomial.X 1) (K.rv v) := by
        rw [map_sub, K.embedZ_X, K.embedZ_C]
      rw [← h1, (K.embedZ_totalDegree_and_top _).1]
      exact K.wdeg_X_sub_rv_le v
    have hZsub_top : MvPolynomial.homogeneousComponent (p ^ K.k)
        (K.Z_mv - Polynomial.aeval (MvPolynomial.X 1) (K.rv v)) =
        linHomog v (MvPolynomial.C (-2 : F) * MvPolynomial.X 0 ^ (p ^ K.k)) := by
      have h2pow : (2 : F) ^ (p ^ K.k) = 2 := by
        have hfp : ∀ n : ℕ, (2 : F) ^ (p ^ n) = 2 := by
          intro n
          induction n with
          | zero => simp
          | succ n ihn =>
            have : Fact p.Prime := ⟨K.hp⟩
            rw [pow_succ, pow_mul, ihn]
            calc (2 : F) ^ p = (1 + 1 : F) ^ p := by norm_num
              _ = 1 ^ p + 1 ^ p := add_pow_char 1 1 p
              _ = 2 := by norm_num
        exact hfp K.k
      have hlin_rhs : linHomog v (MvPolynomial.C (-2 : F) * MvPolynomial.X 0 ^ (p ^ K.k)) =
          MvPolynomial.C (-2 : F) * MvPolynomial.X 0 ^ (p ^ K.k) -
          MvPolynomial.C ((2 * v) ^ (p ^ K.k)) * MvPolynomial.X 1 ^ (p ^ K.k) := by
        simp only [linHomog, map_mul, map_pow, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
          ↓reduceIte, MvPolynomial.algebraMap_eq]
        rw [add_pow_char_pow_alg F p K.hp, mul_pow, mul_pow, mul_add]
        have h2c : (MvPolynomial.C (2 : F) : MvPolynomial (Fin 2) F) ^ p ^ K.k = MvPolynomial.C 2 := by
          rw [← map_pow, h2pow]
        rw [h2c, map_neg]
        ring
      rw [hlin_rhs, map_sub, hZ.2]
      congr 1
      by_cases hv0 : v = 0
      · subst hv0
        rw [K.rv_zero, map_zero, map_zero, mul_zero, zero_pow (pow_ne_zero K.k K.hp.ne_zero),
          map_zero, zero_mul]
      · have hrv := K.rv_natDegree_of_ne_zero hv0
        have h1 := totalDegree_aeval_X (F := F) 1 (K.rv v)
        have hne : K.rv v ≠ 0 := by
          intro h0; rw [h0, Polynomial.natDegree_zero] at hrv
          exact (pow_ne_zero K.k K.hp.ne_zero) hrv.1.symm
        have ht := h1.2 hne
        rw [hrv.1, hrv.2] at ht
        exact ht
    -- Top form of aeval (X 1 + C v) r equals C (r.leadingCoeff) * X 1 ^ r.natDegree
    have hshift_top : ∀ r : Polynomial F, r ≠ 0 →
        (Polynomial.aeval (MvPolynomial.X 1 + MvPolynomial.C v) r : MvPolynomial (Fin 2) F).totalDegree ≤
          r.natDegree ∧
        MvPolynomial.homogeneousComponent r.natDegree
          (Polynomial.aeval (MvPolynomial.X 1 + MvPolynomial.C v) r : MvPolynomial (Fin 2) F) =
        MvPolynomial.C r.leadingCoeff * MvPolynomial.X 1 ^ r.natDegree := by
      intro r hr
      have hcomp : (Polynomial.aeval (MvPolynomial.X 1 + MvPolynomial.C v) r :
          MvPolynomial (Fin 2) F) =
          Polynomial.aeval (MvPolynomial.X 1) (r.comp (Polynomial.X + Polynomial.C v)) := by
        rw [Polynomial.aeval_comp]
        simp [map_add, Polynomial.aeval_X, Polynomial.aeval_C, MvPolynomial.algebraMap_eq]
      rw [hcomp]
      have hdeg_s : (r.comp (Polynomial.X + Polynomial.C v)).natDegree = r.natDegree := by
        rw [Polynomial.natDegree_comp, Polynomial.natDegree_X_add_C, mul_one]
      have hlc_s : (r.comp (Polynomial.X + Polynomial.C v)).leadingCoeff = r.leadingCoeff := by
        rw [Polynomial.leadingCoeff_comp (by rw [Polynomial.natDegree_X_add_C]; decide),
          (Polynomial.monic_X_add_C v).leadingCoeff, one_pow, mul_one]
      have hne_s : r.comp (Polynomial.X + Polynomial.C v) ≠ 0 := by
        intro h0
        have := congrArg Polynomial.leadingCoeff h0
        rw [hlc_s, Polynomial.leadingCoeff_zero] at this
        exact Polynomial.leadingCoeff_ne_zero.mpr hr this
      have h1 := totalDegree_aeval_X (F := F) 1 (r.comp (Polynomial.X + Polynomial.C v))
      refine ⟨by rw [h1.1, hdeg_s], ?_⟩
      have ht := h1.2 hne_s
      rw [hdeg_s, hlc_s] at ht
      exact ht
    have hcomp_eq : MvPolynomial.homogeneousComponent D (K.embedZ (K.σ v A)) =
        linHomog v (MvPolynomial.homogeneousComponent D (K.embedZ A)) := by
      rw [(K.embedZ_totalDegree_and_top A).2 D le_rfl, hσA_eq, map_sum, map_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hne : A.coeff j ≠ 0 := Polynomial.mem_support_iff.mp hj
      have hjle : j * p ^ K.k + (A.coeff j).natDegree ≤ D := K.wdeg_term_le A j hne
      have h1 := hshift_top (A.coeff j) hne
      have h2 : ((K.Z_mv - Polynomial.aeval (MvPolynomial.X 1) (K.rv v)) ^ j).totalDegree ≤
          j * p ^ K.k :=
        (MvPolynomial.totalDegree_pow _ j).trans (Nat.mul_le_mul_left j hZsub_deg)
      by_cases heq : j * p ^ K.k + (A.coeff j).natDegree = D
      · simp only [heq, ↓reduceIte]
        rw [← heq, add_comm (j * p ^ K.k), homogeneousComponent_mul_of_le h1.1 h2, h1.2,
          homogeneousComponent_pow_of_le hZsub_deg j, hZsub_top]
        have h10 : (1 : Fin 2) ≠ 0 := by decide
        have hlin_pow : (linHomog v (MvPolynomial.C (-2 : F) * MvPolynomial.X 0 ^ p ^ K.k)) ^ j =
            linHomog v (MvPolynomial.C ((-2 : F) ^ j) * MvPolynomial.X 0 ^ (j * p ^ K.k)) := by
          rw [← map_pow, mul_pow, ← map_pow, ← pow_mul, mul_comm (p ^ K.k) j]
        rw [hlin_pow]
        simp only [linHomog, map_mul, map_pow, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
          h10, ↓reduceIte, MvPolynomial.algebraMap_eq]
        ring
      · simp only [heq, ↓reduceIte]
        exact MvPolynomial.homogeneousComponent_eq_zero D _
          ((MvPolynomial.totalDegree_mul _ _).trans_lt (by omega))
    rw [← hcomp_eq, hA v hv]
  -- Step 2: Express H_D as Q₁(x₀^(p^k), x₁) and deduce Q₁ has degree 0!
  let S_D : Finset ℕ := A.support.filter (fun j => j * p ^ K.k + (A.coeff j).natDegree = D)
  let Q₁ : Polynomial (Polynomial F) :=
    ∑ j ∈ S_D, Polynomial.C (Polynomial.C ((A.coeff j).leadingCoeff * (-2 : F) ^ j) *
      Polynomial.X ^ (A.coeff j).natDegree) * Polynomial.X ^ j
  have hQ₁_deg_lt : Q₁.natDegree < p ^ K.m := by
    have hle : Q₁.natDegree ≤ A.natDegree := by
      refine natDegree_finset_sum_le S_D _ A.natDegree fun j hj => ?_
      refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
      rw [Polynomial.natDegree_X_pow]
      exact Polynomial.le_natDegree_of_mem_supp j (Finset.mem_filter.mp hj).1
    omega
  have hQ₁_eval : mv2ToPolyPoly (MvPolynomial.homogeneousComponent D (K.embedZ A)) =
      Q₁.comp (Polynomial.X ^ (p ^ K.k)) := by
    rw [(K.embedZ_totalDegree_and_top A).2 D le_rfl, map_sum, Polynomial.sum_comp]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp,
      ← pow_mul, mul_comm (p ^ K.k) j]
    have hC : ∀ r : F, mv2ToPolyPoly (MvPolynomial.C r : MvPolynomial (Fin 2) F) =
        Polynomial.C (Polynomial.C r) := fun r => by
      change mv2ToPolyPoly (algebraMap F (MvPolynomial (Fin 2) F) r) = _
      rw [mv2ToPolyPoly.commutes]; rfl
    rw [map_mul, map_mul, hC, map_pow, map_pow, mv2ToPolyPoly_X0, mv2ToPolyPoly_X1,
      ← map_pow, mul_right_comm, ← map_mul]
  have hQ₁_inv : ∀ v ∈ K.V,
      Q₁.comp (Polynomial.X + Polynomial.C (Polynomial.C (v ^ (p ^ K.k)) * Polynomial.X ^ (p ^ K.k))) =
        Q₁ := by
    intro v hv
    have hlin_mv : ∀ P : MvPolynomial (Fin 2) F,
        mv2ToPolyPoly (linHomog v P) =
        (mv2ToPolyPoly P).comp (Polynomial.X + Polynomial.C (Polynomial.C v * Polynomial.X)) := by
      intro P
      have h10 : (1 : Fin 2) ≠ 0 := by decide
      have hc : mv2ToPolyPoly.toAlgHom.comp (linHomog v) =
          (polyCompAlgHom (AlgHom.id F (Polynomial F))
            (Polynomial.X + Polynomial.C (Polynomial.C v * Polynomial.X))).comp
            mv2ToPolyPoly.toAlgHom := by
        apply MvPolynomial.algHom_ext; intro i
        match i with
        | 0 =>
          simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, linHomog, MvPolynomial.aeval_X,
            ↓reduceIte, map_add, map_mul, mv2ToPolyPoly_X0, mv2ToPolyPoly_X1, polyCompAlgHom_X]
          have hC : mv2ToPolyPoly (MvPolynomial.C v) = Polynomial.C (Polynomial.C v) := by
            change mv2ToPolyPoly (algebraMap F (MvPolynomial (Fin 2) F) v) = _
            rw [mv2ToPolyPoly.commutes]; rfl
          rw [hC, ← map_mul]
        | 1 =>
          simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, linHomog, MvPolynomial.aeval_X,
            h10, ↓reduceIte, mv2ToPolyPoly_X1, polyCompAlgHom_C, AlgHom.id_apply]
      have h := AlgHom.congr_fun hc P
      simpa [polyCompAlgHom_id_apply] using h
    have heq := congrArg mv2ToPolyPoly (hlin_top v hv)
    rw [hlin_mv, hQ₁_eval, Polynomial.comp_assoc, Polynomial.pow_comp, Polynomial.X_comp] at heq
    have hpow : (Polynomial.X + Polynomial.C (Polynomial.C v * Polynomial.X) :
        Polynomial (Polynomial F)) ^ (p ^ K.k) =
        Polynomial.X ^ (p ^ K.k) +
          Polynomial.C (Polynomial.C (v ^ (p ^ K.k)) * Polynomial.X ^ (p ^ K.k)) := by
      rw [add_pow_char_pow_alg F p K.hp, ← map_pow, mul_pow, ← map_pow]
    rw [hpow] at heq
    have hcomp_eq : (Q₁.comp (Polynomial.X +
        Polynomial.C (Polynomial.C (v ^ (p ^ K.k)) * Polynomial.X ^ (p ^ K.k)))).comp
        (Polynomial.X ^ (p ^ K.k)) = Q₁.comp (Polynomial.X ^ (p ^ K.k)) := by
      rw [Polynomial.comp_assoc, Polynomial.add_comp, Polynomial.X_comp, Polynomial.C_comp]
      exact heq
    -- Cancel right composition with X^(p^k)
    apply sub_eq_zero.mp
    by_contra hne
    have h0 : (Q₁.comp (Polynomial.X +
        Polynomial.C (Polynomial.C (v ^ (p ^ K.k)) * Polynomial.X ^ (p ^ K.k))) - Q₁).comp
        (Polynomial.X ^ (p ^ K.k)) = 0 := by
      rw [Polynomial.sub_comp, hcomp_eq, sub_self]
    have hdeg := congrArg Polynomial.natDegree h0
    rw [Polynomial.natDegree_comp, Polynomial.natDegree_X_pow, Polynomial.natDegree_zero] at hdeg
    have hpos : 0 < p ^ K.k := pow_pos K.hp.pos K.k
    have hd0 : (Q₁.comp (Polynomial.X +
        Polynomial.C (Polynomial.C (v ^ (p ^ K.k)) * Polynomial.X ^ (p ^ K.k))) - Q₁).natDegree = 0 := by
      rcases Nat.mul_eq_zero.mp hdeg with h1 | h2
      · exact h1
      · omega
    rw [Polynomial.eq_C_of_natDegree_eq_zero hd0, Polynomial.C_comp] at h0
    rw [Polynomial.eq_C_of_natDegree_eq_zero hd0] at hne
    exact hne h0
  -- Step 3: Q₁ - C (Q₁.eval 0) vanishes at p^m distinct roots and has degree < p^m, so Q₁ = C (Q₁.eval 0)
  have hQ₁_const : Q₁ = Polynomial.C (Q₁.eval 0) := by
    let rt : F → Polynomial F := fun v => Polynomial.C (v ^ (p ^ K.k)) * Polynomial.X ^ (p ^ K.k)
    have hrt_inj : Function.Injective rt := by
      intro v₁ v₂ heq
      have hc := congrArg (fun r : Polynomial F => r.coeff (p ^ K.k)) heq
      simp only [rt, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_self, mul_one] at hc
      have hsub : (v₁ - v₂) ^ (p ^ K.k) = 0 := by
        have h1 := add_pow_char_pow_alg F p K.hp (v₁ - v₂) v₂ K.k
        rw [sub_add_cancel] at h1
        rw [hc] at h1
        exact add_right_cancel (b := v₂ ^ (p ^ K.k)) (by rw [zero_add]; exact h1.symm)
      exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero hsub)
    let sR : Finset (Polynomial F) := K.V.image rt
    have hsR_card : sR.card = p ^ K.m := by
      rw [Finset.card_image_of_injective K.V hrt_inj, K.hVm]
    have hdiff : Q₁ - Polynomial.C (Q₁.eval 0) = 0 := by
      apply poly_eq_zero_of_eval_eq_zero_on_finset sR
      · rw [hsR_card]
        refine (Polynomial.natDegree_sub_le _ _).trans_lt (max_lt hQ₁_deg_lt ?_)
        rw [Polynomial.natDegree_C]; exact pow_pos K.hp.pos K.m
      · intro r hr
        rcases Finset.mem_image.mp hr with ⟨v, hv, rfl⟩
        rw [Polynomial.eval_sub, Polynomial.eval_C]
        have h := congrArg (Polynomial.eval 0) (hQ₁_inv v hv)
        simp only [Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C,
          zero_add] at h
        rw [h, sub_self]
    exact sub_eq_zero.mp hdiff
  -- Step 4: Every j ∈ S_D must be 0!
  have hS_D_zero : ∀ j ∈ S_D, j = 0 := by
    intro j hj
    by_contra hj0
    have hc := congrArg (fun T : Polynomial (Polynomial F) => T.coeff j) hQ₁_const
    simp [Polynomial.coeff_C, hj0] at hc
    dsimp [Q₁] at hc
    rw [coeff_finset_sum, Finset.sum_eq_single j] at hc
    · rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_self, mul_one] at hc
      have hlc : (A.coeff j).leadingCoeff ≠ 0 :=
        Polynomial.leadingCoeff_ne_zero.mpr (Polynomial.mem_support_iff.mp (Finset.mem_filter.mp hj).1)
      have h2j : (-2 : F) ^ j ≠ 0 := pow_ne_zero j (neg_ne_zero.mpr K.two_ne_zero)
      have hc0 := congrArg (fun r : Polynomial F => r.coeff (A.coeff j).natDegree) hc
      simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_self, mul_one,
        Polynomial.coeff_zero] at hc0
      exact mul_ne_zero hlc h2j hc0
    · intro j' _ hne
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      simp [Ne.symm hne]
    · intro hnot; exact absurd hj hnot
  have hAne : A ≠ 0 := by
    intro h0; rw [h0, Polynomial.natDegree_zero] at hge1; omega
  have hS_D_ne : S_D.Nonempty := by
    obtain ⟨j₀, hj₀S, hj₀max⟩ := Finset.exists_mem_eq_sup A.support
      (Polynomial.support_nonempty.mpr hAne)
      (fun j => j * p ^ K.k + (A.coeff j).natDegree)
    exact ⟨j₀, Finset.mem_filter.mpr ⟨hj₀S, hj₀max.symm⟩⟩
  have h0_mem : 0 ∈ S_D := by
    obtain ⟨j₀, hj₀⟩ := hS_D_ne
    rw [hS_D_zero j₀ hj₀] at hj₀
    exact hj₀
  have hA0_ne : A.coeff 0 ≠ 0 := Polynomial.mem_support_iff.mp (Finset.mem_filter.mp h0_mem).1
  have hD_eq : D = (A.coeff 0).natDegree := by
    have h := (Finset.mem_filter.mp h0_mem).2
    simpa using h.symm
  have hstrict : A.natDegree * p ^ K.k + 1 ≤ (A.coeff 0).natDegree := by
    have hd_mem : A.natDegree ∈ A.support :=
      Polynomial.mem_support_iff.mpr (Polynomial.leadingCoeff_ne_zero.mpr hAne)
    have hle := K.wdeg_term_le A A.natDegree (Polynomial.leadingCoeff_ne_zero.mpr hAne)
    have hnot : A.natDegree ∉ S_D := fun hmem => by
      have := hS_D_zero A.natDegree hmem; omega
    have hne : A.natDegree * p ^ K.k + (A.coeff A.natDegree).natDegree ≠ D := fun heq =>
      hnot (Finset.mem_filter.mpr ⟨hd_mem, heq⟩)
    omega
  have htop_eq : MvPolynomial.homogeneousComponent D (K.embedZ A) =
      MvPolynomial.C (A.coeff 0).leadingCoeff * MvPolynomial.X 1 ^ D := by
    rw [(K.embedZ_totalDegree_and_top A).2 D le_rfl]
    change ∑ j ∈ S_D, _ = _
    rw [Finset.sum_eq_single 0]
    · simp [hD_eq]
    · intro j hj hne; exact absurd (hS_D_zero j hj) hne
    · intro hnot; exact absurd h0_mem hnot
  exact ⟨hA0_ne, hD_eq, hstrict, htop_eq⟩

end Case3Setup

end Case3Core


/- Section 5: Subgroup-Jump Induction, JumpStage, and Degree Semigroup Membership -/

section Case3JumpInduction

variable {F : Type} [Field F]

namespace Case3Setup

variable {p : ℕ} (K : Case3Setup F p)

/-- Extract `p`-adic valuation `n = p^v * u` with `¬ (p ∣ u)` for `p` prime and `n > 0`. -/
lemma exists_pow_mul_not_dvd {p : ℕ} (hp : p.Prime) :
    ∀ n : ℕ, 0 < n → ∃ v u : ℕ, n = p ^ v * u ∧ ¬ (p ∣ u) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn
    by_cases hd : p ∣ n
    · rcases hd with ⟨n', rfl⟩
      have hn' : 0 < n' := Nat.pos_of_mul_pos_left hn
      have hlt : n' < p * n' := lt_mul_of_one_lt_left hn' hp.one_lt
      obtain ⟨v, u, heq, hnd⟩ := ih n' hlt hn'
      refine ⟨v + 1, u, ?_, hnd⟩
      rw [heq, pow_succ]
      ring
    · exact ⟨0, n, by simp, hd⟩

lemma nat_add_mod_cancel {a b c m : ℕ} (hm : 0 < m)
    (h : (a + c) % m = (b + c) % m) : a % m = b % m := by
  have h1 : (a % m + c % m) % m = (b % m + c % m) % m := by
    rwa [← Nat.add_mod, ← Nat.add_mod]
  set a' := a % m; set b' := b % m; set c' := c % m
  have ha : a' < m := Nat.mod_lt a hm
  have hb : b' < m := Nat.mod_lt b hm
  have hc : c' < m := Nat.mod_lt c hm
  by_cases h1c : a' + c' < m <;> by_cases h2c : b' + c' < m
  · rw [Nat.mod_eq_of_lt h1c, Nat.mod_eq_of_lt h2c] at h1; omega
  · rw [Nat.mod_eq_of_lt h1c, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at h1; omega
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt h2c] at h1; omega
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at h1; omega

/-- Leading degree of a sum of polynomials whose nonzero terms have pairwise distinct degrees
    is at least the degree of each nonzero term. -/
lemma natDegree_finset_sum_ge_of_distinct_deg {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (g : ι → Polynomial F)
    (hinj : ∀ i₁ ∈ s, ∀ i₂ ∈ s, g i₁ ≠ 0 → g i₂ ≠ 0 →
      (g i₁).natDegree = (g i₂).natDegree → i₁ = i₂) :
    ∀ i ∈ s, g i ≠ 0 → (g i).natDegree ≤ (∑ j ∈ s, g j).natDegree := by
  classical
  intro i hi hgi
  let s' : Finset ι := s.filter (fun j => g j ≠ 0)
  have hi' : i ∈ s' := Finset.mem_filter.mpr ⟨hi, hgi⟩
  obtain ⟨i₀, hi₀', hi₀max⟩ := Finset.exists_mem_eq_sup s' ⟨i, hi'⟩ (fun j => (g j).natDegree)
  have hi₀s : i₀ ∈ s := (Finset.mem_filter.mp hi₀').1
  have hgi₀ : g i₀ ≠ 0 := (Finset.mem_filter.mp hi₀').2
  have hle : (g i).natDegree ≤ (g i₀).natDegree := by
    rw [← hi₀max]
    exact Finset.le_sup (f := fun j => (g j).natDegree) hi'
  have hcoeff : (∑ j ∈ s, g j).coeff (g i₀).natDegree = (g i₀).leadingCoeff := by
    rw [coeff_finset_sum, Finset.sum_eq_single i₀]
    · rfl
    · intro j hjs hne
      by_cases hgj : g j = 0
      · simp [hgj]
      · have hj' : j ∈ s' := Finset.mem_filter.mpr ⟨hjs, hgj⟩
        have hjle : (g j).natDegree ≤ (g i₀).natDegree := by
          rw [← hi₀max]
          exact Finset.le_sup (f := fun k => (g k).natDegree) hj'
        have hjne : (g j).natDegree ≠ (g i₀).natDegree := fun heq =>
          hne (hinj j hjs i₀ hi₀s hgj hgi₀ heq)
        exact Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_ne hjle hjne)
    · intro hnot; exact absurd hi₀s hnot
  have hne0 : (∑ j ∈ s, g j).coeff (g i₀).natDegree ≠ 0 := by
    rw [hcoeff]; exact Polynomial.leadingCoeff_ne_zero.mpr hgi₀
  exact hle.trans (Polynomial.le_natDegree_of_ne_zero hne0)

/-- Exact degree of a sum of polynomials whose nonzero terms have pairwise distinct degrees:
    there exists a nonzero summand achieving the degree of the sum. -/
lemma exists_mem_natDegree_eq_sum_of_distinct_deg {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (g : ι → Polynomial F)
    (hinj : ∀ i₁ ∈ s, ∀ i₂ ∈ s, g i₁ ≠ 0 → g i₂ ≠ 0 →
      (g i₁).natDegree = (g i₂).natDegree → i₁ = i₂)
    (hsum_ne : ∑ j ∈ s, g j ≠ 0) :
    ∃ i ∈ s, g i ≠ 0 ∧ (∑ j ∈ s, g j).natDegree = (g i).natDegree := by
  classical
  let s' : Finset ι := s.filter (fun j => g j ≠ 0)
  have hs'_ne : s'.Nonempty := by
    obtain ⟨i, hi, hgi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum_ne
    exact ⟨i, Finset.mem_filter.mpr ⟨hi, hgi⟩⟩
  obtain ⟨i₀, hi₀', hi₀max⟩ := Finset.exists_mem_eq_sup s' hs'_ne (fun j => (g j).natDegree)
  have hi₀s : i₀ ∈ s := (Finset.mem_filter.mp hi₀').1
  have hgi₀ : g i₀ ≠ 0 := (Finset.mem_filter.mp hi₀').2
  refine ⟨i₀, hi₀s, hgi₀, le_antisymm ?_
    (natDegree_finset_sum_ge_of_distinct_deg s g hinj i₀ hi₀s hgi₀)⟩
  refine natDegree_finset_sum_le s g (g i₀).natDegree fun j hjs => ?_
  by_cases hgj : g j = 0
  · simp [hgj]
  · rw [← hi₀max]
    exact Finset.le_sup (f := fun k => (g k).natDegree) (Finset.mem_filter.mpr ⟨hjs, hgj⟩)

/-- A `Polynomial (Polynomial F)` whose leading coefficient is a nonzero scalar `Polynomial.C u`. -/
def HasConstLC (A : Polynomial (Polynomial F)) : Prop :=
  ∃ u : F, u ≠ 0 ∧ A.leadingCoeff = Polynomial.C u

lemma hasConstLC_ne_zero {A : Polynomial (Polynomial F)} (h : HasConstLC A) : A ≠ 0 := by
  rcases h with ⟨u, hu, hlc⟩
  intro h0
  rw [h0, Polynomial.leadingCoeff_zero] at hlc
  exact Polynomial.C_ne_zero.mpr hu hlc.symm

lemma hasConstLC_one : HasConstLC (1 : Polynomial (Polynomial F)) :=
  ⟨1, one_ne_zero, by simp⟩

lemma hasConstLC_mul {A B : Polynomial (Polynomial F)}
    (hA : HasConstLC A) (hB : HasConstLC B) :
    HasConstLC (A * B) ∧ (A * B).natDegree = A.natDegree + B.natDegree := by
  rcases hA with ⟨u, hu, hlcA⟩
  rcases hB with ⟨v, hv, hlcB⟩
  have huv : u * v ≠ 0 := mul_ne_zero hu hv
  have hprod_ne : A.leadingCoeff * B.leadingCoeff ≠ 0 := by
    rw [hlcA, hlcB, ← map_mul]; exact Polynomial.C_ne_zero.mpr huv
  refine ⟨⟨u * v, huv, ?_⟩, Polynomial.natDegree_mul' hprod_ne⟩
  rw [Polynomial.leadingCoeff_mul' hprod_ne, hlcA, hlcB, map_mul]

lemma hasConstLC_pow {A : Polynomial (Polynomial F)} (hA : HasConstLC A) :
    ∀ n : ℕ, HasConstLC (A ^ n) ∧ (A ^ n).natDegree = n * A.natDegree
  | 0 => ⟨hasConstLC_one, by simp⟩
  | n + 1 => by
    obtain ⟨h1, h2⟩ := hasConstLC_pow hA n
    obtain ⟨hm1, hm2⟩ := hasConstLC_mul h1 hA
    rw [pow_succ, Nat.succ_mul]
    exact ⟨hm1, by rw [hm2, h2]⟩

lemma hasConstLC_C_mul {A : Polynomial (Polynomial F)} (hA : HasConstLC A) {c : F} (hc : c ≠ 0) :
    HasConstLC (Polynomial.C (Polynomial.C c) * A) ∧
    (Polynomial.C (Polynomial.C c) * A).natDegree = A.natDegree := by
  have hC : HasConstLC (Polynomial.C (Polynomial.C c) : Polynomial (Polynomial F)) :=
    ⟨c, hc, by simp⟩
  obtain ⟨hm1, hm2⟩ := hasConstLC_mul hC hA
  exact ⟨hm1, by simpa [Polynomial.natDegree_C] using hm2⟩

lemma hasConstLC_sub_of_natDegree_lt {A B : Polynomial (Polynomial F)}
    (hA : HasConstLC A) (hlt : B.natDegree < A.natDegree) :
    HasConstLC (A - B) ∧ (A - B).natDegree = A.natDegree := by
  rcases hA with ⟨u, hu, hlcA⟩
  have hdeg : (A - B).natDegree = A.natDegree :=
    Polynomial.natDegree_sub_eq_left_of_natDegree_lt hlt
  have hlc : (A - B).leadingCoeff = Polynomial.C u := by
    rw [sub_eq_add_neg, add_comm, Polynomial.leadingCoeff_add_of_degree_lt
      (by rw [Polynomial.degree_neg]; exact Polynomial.degree_lt_degree hlt), hlcA]
  exact ⟨⟨u, hu, hlc⟩, hdeg⟩

/-- State of the subgroup-jump induction at level `t ≤ K.m`. -/
structure JumpStage where
  t : ℕ
  ht : t ≤ K.m
  s : ℕ
  G_gen : Fin s → Polynomial (Polynomial F)
  D_gen : Fin s → ℕ
  q_jump : Fin s → ℕ
  rel_e0 : Fin s → ℕ
  rel_e : Fin s → Fin s → ℕ
  hrel_lt : ∀ r j : Fin s, r.1 ≤ j.1 → rel_e r j = 0
  hrel_bound : ∀ r j : Fin s, rel_e r j < q_jump j
  hrel_eq : ∀ r : Fin s,
    q_jump r * D_gen r = rel_e0 r * p ^ K.m + ∑ j : Fin s, rel_e r j * D_gen j
  hq_gt1 : ∀ r : Fin s, 1 < q_jump r
  hG_inv : ∀ r : Fin s, K.IsInv (G_gen r)
  hG_lc : ∀ r : Fin s, HasConstLC (G_gen r)
  hG_coeff0_monic : ∀ r : Fin s, ((G_gen r).coeff 0).Monic
  hG_wdeg : ∀ r : Fin s, K.wdeg (G_gen r) = D_gen r
  hG_deg0 : ∀ r : Fin s, ((G_gen r).coeff 0).natDegree = D_gen r
  hG_Dpos : ∀ r : Fin s, 0 < D_gen r
  hG_top : ∀ r : Fin s,
    MvPolynomial.homogeneousComponent (D_gen r) (K.embedZ (G_gen r)) =
      MvPolynomial.X 1 ^ (D_gen r)
  B : Fin (p ^ t) → Polynomial (Polynomial F)
  B_exp : Fin (p ^ t) → Fin s → ℕ
  hB_exp_lt : ∀ j : Fin (p ^ t), ∀ r : Fin s, B_exp j r < q_jump r
  hB_eq : ∀ j : Fin (p ^ t), B j = ∏ r : Fin s, G_gen r ^ (B_exp j r)
  hB_inv : ∀ j : Fin (p ^ t), K.IsInv (B j)
  hB_lc : ∀ j : Fin (p ^ t), HasConstLC (B j)
  hB_deg : ∀ j : Fin (p ^ t), (B j).natDegree = j.1
  hB_coeff0_monic : ∀ j : Fin (p ^ t), ((B j).coeff 0).Monic
  hB_wdeg : ∀ j : Fin (p ^ t), K.wdeg (B j) = ((B j).coeff 0).natDegree
  hB_deg0_eq : ∀ j : Fin (p ^ t), ((B j).coeff 0).natDegree = ∑ r : Fin s, B_exp j r * D_gen r
  hB_dvd : ∀ j : Fin (p ^ t), p ^ (K.m - t) ∣ ((B j).coeff 0).natDegree
  hB_mod_inj : ∀ j₁ j₂ : Fin (p ^ t),
    ((B j₁).coeff 0).natDegree % p ^ K.m = ((B j₂).coeff 0).natDegree % p ^ K.m → j₁ = j₂
  hB_surj_exp : ∀ α : Fin s → ℕ, (∀ r : Fin s, α r < q_jump r) → ∃ j : Fin (p ^ t), B_exp j = α

namespace JumpStage

variable {K}

/-- Every multiple of `p^(m - t)` is congruent mod `p^m` to some `((S.B j).coeff 0).natDegree`. -/
lemma exists_mod_eq_of_dvd (S : K.JumpStage) {d : ℕ} (hd : p ^ (K.m - S.t) ∣ d) :
    ∃ j : Fin (p ^ S.t), ((S.B j).coeff 0).natDegree % p ^ K.m = d % p ^ K.m := by
  have hmul : p ^ (K.m - S.t) * p ^ S.t = p ^ K.m := by
    rw [← pow_add, Nat.sub_add_cancel S.ht]
  have hpos : 0 < p ^ (K.m - S.t) := pow_pos K.hp.pos _
  let φ : Fin (p ^ S.t) → Fin (p ^ S.t) := fun j =>
    ⟨(((S.B j).coeff 0).natDegree % p ^ K.m) / p ^ (K.m - S.t), by
      have hlt : ((S.B j).coeff 0).natDegree % p ^ K.m < p ^ S.t * p ^ (K.m - S.t) := by
        rw [mul_comm, hmul]; exact Nat.mod_lt _ (pow_pos K.hp.pos K.m)
      exact (Nat.div_lt_iff_lt_mul hpos).mpr hlt⟩
  have hφ_inj : Function.Injective φ := by
    intro j₁ j₂ heq
    have hdiv_eq : (((S.B j₁).coeff 0).natDegree % p ^ K.m) / p ^ (K.m - S.t) =
        (((S.B j₂).coeff 0).natDegree % p ^ K.m) / p ^ (K.m - S.t) := congrArg Fin.val heq
    have hd1 : p ^ (K.m - S.t) ∣ ((S.B j₁).coeff 0).natDegree % p ^ K.m := by
      have h1 := S.hB_dvd j₁
      have h2 : p ^ (K.m - S.t) ∣ p ^ K.m := ⟨p ^ S.t, hmul.symm⟩
      exact (Nat.dvd_mod_iff h2).mpr h1
    have hd2 : p ^ (K.m - S.t) ∣ ((S.B j₂).coeff 0).natDegree % p ^ K.m := by
      have h1 := S.hB_dvd j₂
      have h2 : p ^ (K.m - S.t) ∣ p ^ K.m := ⟨p ^ S.t, hmul.symm⟩
      exact (Nat.dvd_mod_iff h2).mpr h1
    have hmod_eq : ((S.B j₁).coeff 0).natDegree % p ^ K.m =
        ((S.B j₂).coeff 0).natDegree % p ^ K.m := by
      rw [← Nat.mul_div_cancel' hd1, ← Nat.mul_div_cancel' hd2, hdiv_eq]
    exact S.hB_mod_inj j₁ j₂ hmod_eq
  have hφ_surj : Function.Surjective φ := Finite.injective_iff_surjective.mp hφ_inj
  have hdm : p ^ (K.m - S.t) ∣ d % p ^ K.m :=
    (Nat.dvd_mod_iff ⟨p ^ S.t, hmul.symm⟩).mpr hd
  let target : Fin (p ^ S.t) := ⟨(d % p ^ K.m) / p ^ (K.m - S.t), by
    have hlt : d % p ^ K.m < p ^ S.t * p ^ (K.m - S.t) := by
      rw [mul_comm, hmul]; exact Nat.mod_lt _ (pow_pos K.hp.pos K.m)
    exact (Nat.div_lt_iff_lt_mul hpos).mpr hlt⟩
  obtain ⟨j, hj⟩ := hφ_surj target
  refine ⟨j, ?_⟩
  have hdiv : (((S.B j).coeff 0).natDegree % p ^ K.m) / p ^ (K.m - S.t) =
      (d % p ^ K.m) / p ^ (K.m - S.t) := congrArg Fin.val hj
  have hdj : p ^ (K.m - S.t) ∣ ((S.B j).coeff 0).natDegree % p ^ K.m :=
    (Nat.dvd_mod_iff ⟨p ^ S.t, hmul.symm⟩).mpr (S.hB_dvd j)
  rw [← Nat.mul_div_cancel' hdj, ← Nat.mul_div_cancel' hdm, hdiv]

/-- Expand any `V`-invariant polynomial of `Z`-degree `< n ≤ p^t` as a `F[f]`-linear combination of `S.B`. -/
lemma expand_in_B [CharP F p] (S : K.JumpStage) :
    ∀ (n : ℕ) (hn : n ≤ p ^ S.t) (A : Polynomial (Polynomial F)),
      K.IsInv A → (hAdeg : A = 0 ∨ A.natDegree < n) →
    ∃ c : Fin (p ^ S.t) → Polynomial F,
      (∀ j : Fin (p ^ S.t), n ≤ j.1 → c j = 0) ∧
      A = ∑ j : Fin (p ^ S.t), Polynomial.C ((c j).comp K.f) * S.B j ∧
      (∀ (hA : A ≠ 0), c ⟨A.natDegree, lt_of_lt_of_le (hAdeg.resolve_left hA) hn⟩ ≠ 0) := by
  intro n
  induction n with
  | zero =>
    intro _ A _ hA
    have hA0 : A = 0 := by
      rcases hA with rfl | h
      · rfl
      · omega
    subst hA0
    exact ⟨fun _ => 0, fun _ _ => rfl, by simp, fun h => absurd rfl h⟩
  | succ n ih =>
    intro hn A hA hdeg
    by_cases hlt : A = 0 ∨ A.natDegree < n
    · obtain ⟨c, hc0, hsum, htop⟩ := ih (Nat.le_of_succ_le hn) A hA hlt
      refine ⟨c, fun j hj => hc0 j (Nat.le_of_succ_le hj), hsum, fun hAne => ?_⟩
      exact htop hAne
    · push Not at hlt
      rcases hlt with ⟨hAne, hge⟩
      have hAn : A.natDegree = n := by
        rcases hdeg with rfl | h
        · exact absurd rfl hAne
        · omega
      let j₀ : Fin (p ^ S.t) := ⟨n, hn⟩
      obtain ⟨c₀, hc₀⟩ := K.leadingCoeff_eq_comp_f hA
      rcases S.hB_lc j₀ with ⟨u, hu, hlcB⟩
      let c₁ : Polynomial F := Polynomial.C u⁻¹ * c₀
      have hc₁_ne : c₁ ≠ 0 := by
        intro h0
        have hc0 : c₀ = 0 := by
          have h := congrArg (fun r : Polynomial F => Polynomial.C u * r) h0
          simp only [c₁, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hu, map_one, one_mul, mul_zero] at h
          exact h
        rw [hc0, Polynomial.zero_comp] at hc₀
        exact Polynomial.leadingCoeff_ne_zero.mpr hAne hc₀
      have hcomp_c₁ : c₁.comp K.f = Polynomial.C u⁻¹ * (c₀.comp K.f) := by
        dsimp [c₁]; rw [Polynomial.mul_comp, Polynomial.C_comp]
      let term : Polynomial (Polynomial F) := Polynomial.C (c₁.comp K.f) * S.B j₀
      have hterm_inv : K.IsInv term := by
        refine K.isInv_mul ?_ (S.hB_inv j₀)
        intro v hv
        rw [K.σ_C, Polynomial.comp_assoc]
        have hf : K.f.comp (Polynomial.X + Polynomial.C v) = K.f := by
          have h := K.φ_Z_isInv v hv
          dsimp [φ_Z] at h
          rw [K.σ_C] at h
          exact Polynomial.C_injective h
        rw [hf]
      have hterm_deg : term.natDegree ≤ n := by
        refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
        rw [S.hB_deg j₀]
      have hterm_coeff : term.coeff n = A.coeff n := by
        dsimp [term]
        rw [Polynomial.coeff_C_mul]
        have hBn : (S.B j₀).coeff n = Polynomial.C u := by
          have := hlcB
          rwa [Polynomial.leadingCoeff, S.hB_deg j₀] at this
        rw [hBn, hcomp_c₁, mul_assoc, mul_comm (c₀.comp K.f), ← mul_assoc, ← map_mul,
          inv_mul_cancel₀ hu, map_one, one_mul, ← hc₀, Polynomial.leadingCoeff, hAn]
      let A' : Polynomial (Polynomial F) := A - term
      have hA'_inv : K.IsInv A' := K.isInv_sub hA hterm_inv
      have hA'_lt : A' = 0 ∨ A'.natDegree < n := by
        by_cases h0 : A' = 0
        · exact Or.inl h0
        · right
          have hle : A'.natDegree ≤ n :=
            (Polynomial.natDegree_sub_le A term).trans (max_le (le_of_eq hAn) hterm_deg)
          have hne : A'.natDegree ≠ n := by
            intro heq
            have hlc0 : A'.coeff n = 0 := by
              change (A - term).coeff n = 0
              rw [Polynomial.coeff_sub, hterm_coeff, sub_self]
            rw [← heq] at hlc0
            exact Polynomial.leadingCoeff_ne_zero.mpr h0 hlc0
          omega
      obtain ⟨c', hc'0, hsum', _⟩ := ih (Nat.le_of_succ_le hn) A' hA'_inv hA'_lt
      let c : Fin (p ^ S.t) → Polynomial F := fun j => if j = j₀ then c₁ else c' j
      have hcj0 : c j₀ = c₁ := by simp [c]
      refine ⟨c, ?_, ?_, ?_⟩
      · intro j hj
        have hne : j ≠ j₀ := by intro h; subst h; change n + 1 ≤ n at hj; omega
        simp only [c, hne, ↓reduceIte]
        exact hc'0 j (Nat.le_of_succ_le hj)
      · have hsplit : ∑ j : Fin (p ^ S.t), Polynomial.C ((c j).comp K.f) * S.B j =
            term + ∑ j : Fin (p ^ S.t), Polynomial.C ((c' j).comp K.f) * S.B j := by
          rw [← sub_eq_iff_eq_add, ← Finset.sum_sub_distrib, Finset.sum_eq_single j₀]
          · have hc'j0 : c' j₀ = 0 := hc'0 j₀ le_rfl
            rw [hcj0, hc'j0, Polynomial.zero_comp, map_zero, zero_mul, sub_zero]
          · intro j _ hne
            have hcj : c j = c' j := by simp [c, hne]
            rw [hcj, sub_self]
          · intro hnot; exact absurd (Finset.mem_univ j₀) hnot
        rw [hsplit, ← hsum']
        change A = term + (A - term)
        ring
      · intro hAne
        have heq : (⟨A.natDegree, lt_of_lt_of_le (hdeg.resolve_left hAne) hn⟩ : Fin (p ^ S.t)) = j₀ :=
          Fin.ext hAn
        rw [heq, hcj0]
        exact hc₁_ne

/-- Distinct-degree property for `(c j).comp K.f * (S.B j).coeff 0`. -/
lemma coeff0_summands_distinct_deg (S : K.JumpStage) (c : Fin (p ^ S.t) → Polynomial F) :
    ∀ j₁ ∈ (Finset.univ : Finset (Fin (p ^ S.t))), ∀ j₂ ∈ (Finset.univ : Finset (Fin (p ^ S.t))),
      (c j₁).comp K.f * (S.B j₁).coeff 0 ≠ 0 →
      (c j₂).comp K.f * (S.B j₂).coeff 0 ≠ 0 →
      ((c j₁).comp K.f * (S.B j₁).coeff 0).natDegree =
      ((c j₂).comp K.f * (S.B j₂).coeff 0).natDegree →
      j₁ = j₂ := by
  intro j₁ _ j₂ _ h1 h2 hdeg
  have hc1 : (c j₁).comp K.f ≠ 0 := left_ne_zero_of_mul h1
  have hc2 : (c j₂).comp K.f ≠ 0 := left_ne_zero_of_mul h2
  have hB1 : (S.B j₁).coeff 0 ≠ 0 := right_ne_zero_of_mul h1
  have hB2 : (S.B j₂).coeff 0 ≠ 0 := right_ne_zero_of_mul h2
  rw [Polynomial.natDegree_mul hc1 hB1, Polynomial.natDegree_mul hc2 hB2,
    Polynomial.natDegree_comp, Polynomial.natDegree_comp, K.f_natDegree] at hdeg
  have hmod := congrArg (fun n : ℕ => n % p ^ K.m) hdeg
  rw [Nat.mul_add_mod_self_right, Nat.mul_add_mod_self_right] at hmod
  exact S.hB_mod_inj j₁ j₂ hmod

/-- Uniform upper bound on `((S.B j).coeff 0).natDegree` via `trace_upper_bound`. -/
lemma B_coeff0_natDegree_le [CharP F p] (S : K.JumpStage) (j : Fin (p ^ S.t)) :
    ((S.B j).coeff 0).natDegree ≤ (p ^ S.t - 1) * p ^ K.k + p ^ K.m - 1 := by
  -- Take j_max corresponding to the maximal exponent tuple (q_r - 1)
  have hmax_lt : ∀ r : Fin S.s, S.q_jump r - 1 < S.q_jump r := fun r => by
    have := S.hq_gt1 r; omega
  obtain ⟨j_max, hj_max⟩ := S.hB_surj_exp (fun r => S.q_jump r - 1) hmax_lt
  have hj_le_max : ((S.B j).coeff 0).natDegree ≤ ((S.B j_max).coeff 0).natDegree := by
    rw [S.hB_deg0_eq j, S.hB_deg0_eq j_max]
    refine Finset.sum_le_sum fun r _ => ?_
    have hlt := S.hB_exp_lt j r
    rw [hj_max]
    dsimp only
    exact Nat.mul_le_mul_right _ (by omega)
  have hjmax_ltm : j_max.1 < p ^ K.m :=
    lt_of_lt_of_le j_max.2 (Nat.pow_le_pow_right K.hp.pos S.ht)
  obtain ⟨P, hP_inv, hP_monic, hP_deg, hP_deg0⟩ := K.trace_upper_bound j_max.1 hjmax_ltm
  obtain ⟨c, _, hP_sum, hP_top⟩ := S.expand_in_B (p ^ S.t) le_rfl P hP_inv
    (Or.inr (by rw [hP_deg]; exact j_max.2))
  have hP_ne : P ≠ 0 := hP_monic.ne_zero
  have hc_ne : c j_max ≠ 0 := by
    have h := hP_top hP_ne
    have heq : (⟨P.natDegree, by rw [hP_deg]; exact j_max.2⟩ : Fin (p ^ S.t)) = j_max :=
      Fin.ext hP_deg
    rwa [heq] at h
  have hcf_ne : (c j_max).comp K.f ≠ 0 := by
    intro h0
    have hdeg := congrArg Polynomial.natDegree h0
    rw [Polynomial.natDegree_comp, K.f_natDegree, Polynomial.natDegree_zero] at hdeg
    have hpos : 0 < p ^ K.m := pow_pos K.hp.pos K.m
    have hd0 : (c j_max).natDegree = 0 := by
      rcases Nat.mul_eq_zero.mp hdeg with h1 | h2
      · exact h1
      · omega
    rw [Polynomial.eq_C_of_natDegree_eq_zero hd0, Polynomial.C_comp] at h0
    rw [Polynomial.eq_C_of_natDegree_eq_zero hd0] at hc_ne
    exact hc_ne h0
  have hP0_sum : P.coeff 0 =
      ∑ i : Fin (p ^ S.t), (c i).comp K.f * (S.B i).coeff 0 := by
    conv_lhs => rw [hP_sum]
    rw [coeff_finset_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Polynomial.coeff_C_mul]
  have hterm_ne : (c j_max).comp K.f * (S.B j_max).coeff 0 ≠ 0 :=
    mul_ne_zero hcf_ne (S.hB_coeff0_monic j_max).ne_zero
  have hge := natDegree_finset_sum_ge_of_distinct_deg Finset.univ
    (fun i : Fin (p ^ S.t) => (c i).comp K.f * (S.B i).coeff 0)
    (S.coeff0_summands_distinct_deg c) j_max (Finset.mem_univ j_max) hterm_ne
  rw [← hP0_sum, Polynomial.natDegree_mul hcf_ne (S.hB_coeff0_monic j_max).ne_zero] at hge
  have hjmax_le : j_max.1 ≤ p ^ S.t - 1 := by have := j_max.2; omega
  have hmul_le : j_max.1 * p ^ K.k ≤ (p ^ S.t - 1) * p ^ K.k :=
    Nat.mul_le_mul_right _ hjmax_le
  have hpm_pos : 1 ≤ p ^ K.m := Nat.one_le_pow K.m p K.hp.pos
  omega

/-- Reduction lemma: any `V`-invariant `P` of `Z`-degree `p^t` with constant leading coeff
    can be reduced (keeping `Z`-degree `p^t` and constant leading coeff) so `p^(m - t) ∤ deg(P.coeff 0)`. -/
lemma reduce_degree_pt [CharP F p] (S : K.JumpStage) (ht_lt : S.t < K.m) :
    ∀ (d : ℕ) (P : Polynomial (Polynomial F)),
      (P.coeff 0).natDegree = d →
      K.IsInv P → P.natDegree = p ^ S.t → HasConstLC P →
      ∃ P' : Polynomial (Polynomial F),
        K.IsInv P' ∧ P'.natDegree = p ^ S.t ∧ HasConstLC P' ∧
        ¬ (p ^ (K.m - S.t) ∣ (P'.coeff 0).natDegree) := by
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro P hd hP hPdeg hPlc
    have hpt_ge1 : 1 ≤ P.natDegree := by rw [hPdeg]; exact Nat.one_le_pow S.t p K.hp.pos
    have hpt_ltm : P.natDegree < p ^ K.m := by
      rw [hPdeg]; exact Nat.pow_lt_pow_right K.hp.one_lt ht_lt
    have hlb := K.lower_bound hP hpt_ge1 hpt_ltm
    by_cases hdvd : p ^ (K.m - S.t) ∣ (P.coeff 0).natDegree
    · obtain ⟨j, hjmod⟩ := S.exists_mod_eq_of_dvd hdvd
      have hj_le : ((S.B j).coeff 0).natDegree ≤ (P.coeff 0).natDegree := by
        by_contra hgt
        push Not at hgt
        have hstep : (P.coeff 0).natDegree + p ^ K.m ≤ ((S.B j).coeff 0).natDegree := by
          have hq : ((S.B j).coeff 0).natDegree / p ^ K.m ≥ (P.coeff 0).natDegree / p ^ K.m + 1 := by
            have h1 := Nat.div_add_mod ((S.B j).coeff 0).natDegree (p ^ K.m)
            have h2 := Nat.div_add_mod (P.coeff 0).natDegree (p ^ K.m)
            have hpos : 0 < p ^ K.m := pow_pos K.hp.pos K.m
            nlinarith
          have h1 := Nat.div_add_mod ((S.B j).coeff 0).natDegree (p ^ K.m)
          have h2 := Nat.div_add_mod (P.coeff 0).natDegree (p ^ K.m)
          nlinarith
        have hB_ub := S.B_coeff0_natDegree_le j
        have hlb_pt : p ^ S.t * p ^ K.k + 1 ≤ (P.coeff 0).natDegree := by
          rw [← hPdeg]; exact hlb.2.2.1
        have hpk_pos : 1 ≤ p ^ K.k := Nat.one_le_pow K.k p K.hp.pos
        have hpt_pos : 1 ≤ p ^ S.t := Nat.one_le_pow S.t p K.hp.pos
        have hpm_pos : 1 ≤ p ^ K.m := Nat.one_le_pow K.m p K.hp.pos
        have hsub : (p ^ S.t - 1) * p ^ K.k ≤ p ^ S.t * p ^ K.k :=
          Nat.mul_le_mul_right _ (Nat.sub_le _ _)
        omega
      let e : ℕ := ((P.coeff 0).natDegree - ((S.B j).coeff 0).natDegree) / p ^ K.m
      have he_eq : e * p ^ K.m + ((S.B j).coeff 0).natDegree = (P.coeff 0).natDegree := by
        have hdiv : p ^ K.m ∣ ((P.coeff 0).natDegree - ((S.B j).coeff 0).natDegree) := by
          rw [Nat.dvd_iff_mod_eq_zero]
          have h1 := Nat.div_add_mod (P.coeff 0).natDegree (p ^ K.m)
          have h2 := Nat.div_add_mod ((S.B j).coeff 0).natDegree (p ^ K.m)
          have hsub : (P.coeff 0).natDegree - ((S.B j).coeff 0).natDegree =
              p ^ K.m * ((P.coeff 0).natDegree / p ^ K.m - ((S.B j).coeff 0).natDegree / p ^ K.m) := by
            rw [Nat.mul_sub_left_distrib]
            omega
          rw [hsub, Nat.mul_mod_right]
        have hcancel := Nat.div_mul_cancel hdiv
        dsimp [e]; omega
      let Q : Polynomial (Polynomial F) := K.φ_Z ^ e * S.B j
      have hQ_inv : K.IsInv Q := K.isInv_mul (K.isInv_pow K.φ_Z_isInv e) (S.hB_inv j)
      have hQ_deg_lt : Q.natDegree < p ^ S.t := by
        have hφ : K.φ_Z ^ e = Polynomial.C (K.f ^ e) := by
          dsimp [φ_Z]; rw [← map_pow]
        dsimp [Q]
        rw [hφ]
        exact (Polynomial.natDegree_C_mul_le _ _).trans_lt (by rw [S.hB_deg j]; exact j.2)
      have hQ0_monic : (Q.coeff 0).Monic := by
        have hφ : K.φ_Z ^ e = Polynomial.C (K.f ^ e) := by dsimp [φ_Z]; rw [← map_pow]
        dsimp [Q]
        rw [hφ, Polynomial.coeff_C_mul]
        exact (K.f_monic.pow e).mul (S.hB_coeff0_monic j)
      have hQ0_deg : (Q.coeff 0).natDegree = (P.coeff 0).natDegree := by
        have hφ : K.φ_Z ^ e = Polynomial.C (K.f ^ e) := by dsimp [φ_Z]; rw [← map_pow]
        dsimp [Q]
        rw [hφ, Polynomial.coeff_C_mul,
          Polynomial.natDegree_mul (K.f_monic.pow e).ne_zero (S.hB_coeff0_monic j).ne_zero,
          Polynomial.natDegree_pow, K.f_natDegree, he_eq]
      let lc : F := (P.coeff 0).leadingCoeff
      let P₁ : Polynomial (Polynomial F) := P - Polynomial.C (Polynomial.C lc) * Q
      have hP₁_inv : K.IsInv P₁ := K.isInv_sub hP (K.isInv_mul (K.isInv_C_C lc) hQ_inv)
      have hterm_lt : (Polynomial.C (Polynomial.C lc) * Q).natDegree < P.natDegree := by
        rw [hPdeg]
        exact (Polynomial.natDegree_C_mul_le _ _).trans_lt hQ_deg_lt
      obtain ⟨hP₁_lc, hP₁_deg⟩ := hasConstLC_sub_of_natDegree_lt hPlc hterm_lt
      rw [hPdeg] at hP₁_deg
      have hP₁_deg0_lt : (P₁.coeff 0).natDegree < d := by
        rw [← hd]
        have hP₁0 : P₁.coeff 0 = P.coeff 0 - Polynomial.C lc * Q.coeff 0 := by
          change (P - Polynomial.C (Polynomial.C lc) * Q).coeff 0 = _
          rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul]
        rw [hP₁0]
        have hd_pos : 0 < (P.coeff 0).natDegree := by
          have := hlb.2.2.1; omega
        by_cases hzero : P.coeff 0 - Polynomial.C lc * Q.coeff 0 = 0
        · rw [hzero, Polynomial.natDegree_zero]; exact hd_pos
        · have hle : (P.coeff 0 - Polynomial.C lc * Q.coeff 0).natDegree ≤ (P.coeff 0).natDegree := by
            refine (Polynomial.natDegree_sub_le _ _).trans (max_le le_rfl ?_)
            exact (Polynomial.natDegree_C_mul_le _ _).trans (le_of_eq hQ0_deg)
          have hne : (P.coeff 0 - Polynomial.C lc * Q.coeff 0).natDegree ≠ (P.coeff 0).natDegree := by
            intro heq
            have hc0 : (P.coeff 0 - Polynomial.C lc * Q.coeff 0).coeff (P.coeff 0).natDegree = 0 := by
              rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul, ← hQ0_deg,
                show (Q.coeff 0).coeff (Q.coeff 0).natDegree = 1 from hQ0_monic.leadingCoeff,
                mul_one, hQ0_deg]
              exact sub_self lc
            rw [← heq] at hc0
            exact Polynomial.leadingCoeff_ne_zero.mpr hzero hc0
          omega
      exact ih (P₁.coeff 0).natDegree hP₁_deg0_lt P₁ rfl hP₁_inv hP₁_deg hP₁_lc
    · exact ⟨P, hP, hPdeg, hPlc, hdvd⟩

/-- Base stage `t = 0, s = 0`. -/
def baseJumpStage (K : Case3Setup F p) : K.JumpStage where
  t := 0
  ht := Nat.zero_le K.m
  s := 0
  G_gen := Fin.elim0
  D_gen := Fin.elim0
  q_jump := Fin.elim0
  rel_e0 := Fin.elim0
  rel_e := Fin.elim0
  hrel_lt := fun r => Fin.elim0 r
  hrel_bound := fun r => Fin.elim0 r
  hrel_eq := fun r => Fin.elim0 r
  hq_gt1 := fun r => Fin.elim0 r
  hG_inv := fun r => Fin.elim0 r
  hG_lc := fun r => Fin.elim0 r
  hG_coeff0_monic := fun r => Fin.elim0 r
  hG_wdeg := fun r => Fin.elim0 r
  hG_deg0 := fun r => Fin.elim0 r
  hG_Dpos := fun r => Fin.elim0 r
  hG_top := fun r => Fin.elim0 r
  B := fun _ => 1
  B_exp := fun _ => Fin.elim0
  hB_exp_lt := fun _ r => Fin.elim0 r
  hB_eq := fun _ => by simp
  hB_inv := fun _ => K.isInv_one
  hB_lc := fun _ => hasConstLC_one
  hB_deg := fun j => by
    have hj0 : j.1 = 0 := by have := j.2; simp at this; omega
    simp [hj0]
  hB_coeff0_monic := fun _ => by simp [Polynomial.monic_one]
  hB_wdeg := fun _ => by rw [K.wdeg_one]; simp
  hB_deg0_eq := fun _ => by simp
  hB_dvd := fun _ => by simp
  hB_mod_inj := fun j₁ j₂ _ => by
    apply Fin.ext
    have h1 := j₁.2; have h2 := j₂.2; simp at h1 h2; omega
  hB_surj_exp := fun α _ => ⟨⟨0, by simp⟩, funext fun r => Fin.elim0 r⟩

/-- One jump step: given `S : K.JumpStage` with `S.t < K.m`, construct `S' : K.JumpStage`
    with `S.t < S'.t ≤ K.m`. -/
lemma jump_step [CharP F p] (S : K.JumpStage) (ht_lt : S.t < K.m) :
    ∃ S' : K.JumpStage, S.t < S'.t := by
  -- Step 1: Produce an initial V-invariant P₀ of Z-degree p^S.t with HasConstLC
  have hex_P0 : ∃ P₀ : Polynomial (Polynomial F),
      K.IsInv P₀ ∧ P₀.natDegree = p ^ S.t ∧ HasConstLC P₀ := by
    by_cases ht0 : S.t = 0
    · refine ⟨K.ψ_Z, K.ψ_Z_isInv, ?_, ?_⟩
      · dsimp [ψ_Z]
        rw [ht0, pow_zero, Polynomial.natDegree_X_add_C]
      · refine ⟨1, one_ne_zero, ?_⟩
        dsimp [ψ_Z]
        rw [(Polynomial.monic_X_add_C K.h).leadingCoeff, map_one]
    · have hlt : p ^ (S.t - 1) < p ^ S.t := Nat.pow_lt_pow_right K.hp.one_lt (by omega)
      let j_prev : Fin (p ^ S.t) := ⟨p ^ (S.t - 1), hlt⟩
      obtain ⟨hlc, hdeg⟩ := hasConstLC_pow (S.hB_lc j_prev) p
      refine ⟨(S.B j_prev) ^ p, K.isInv_pow (S.hB_inv j_prev) p, ?_, hlc⟩
      rw [hdeg, S.hB_deg j_prev]
      change p * p ^ (S.t - 1) = p ^ S.t
      rw [mul_comm, ← pow_succ, Nat.sub_add_cancel (by omega)]
  obtain ⟨P₀, hP0_inv, hP0_deg, hP0_lc⟩ := hex_P0
  -- Step 2: Reduce P₀ so p^(m - t) ∤ deg(P'.coeff 0)
  obtain ⟨P', hP'_inv, hP'_deg, hP'_lc, hP'_ndvd⟩ :=
    S.reduce_degree_pt ht_lt (P₀.coeff 0).natDegree P₀ rfl hP0_inv hP0_deg hP0_lc
  -- Wait: normalize P' so (G_next.coeff 0).Monic
  have hP'_lb := K.lower_bound hP'_inv (by rw [hP'_deg]; exact Nat.one_le_pow S.t p K.hp.pos)
    (by rw [hP'_deg]; exact Nat.pow_lt_pow_right K.hp.one_lt ht_lt)
  have hP'0_lc_ne : (P'.coeff 0).leadingCoeff ≠ 0 :=
    Polynomial.leadingCoeff_ne_zero.mpr hP'_lb.1
  let sc : F := (P'.coeff 0).leadingCoeff⁻¹
  have hsc_ne : sc ≠ 0 := inv_ne_zero hP'0_lc_ne
  let G_next : Polynomial (Polynomial F) := Polynomial.C (Polynomial.C sc) * P'
  have hG_inv : K.IsInv G_next := K.isInv_mul (K.isInv_C_C sc) hP'_inv
  obtain ⟨hG_lc, hG_deg_eq⟩ := hasConstLC_C_mul hP'_lc hsc_ne
  have hG_deg : G_next.natDegree = p ^ S.t := hG_deg_eq.trans hP'_deg
  have hG_coeff0_eq : G_next.coeff 0 = Polynomial.C sc * P'.coeff 0 := by
    dsimp [G_next]; rw [Polynomial.coeff_C_mul]
  have hG_coeff0_monic : (G_next.coeff 0).Monic := by
    rw [hG_coeff0_eq, Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C]
    exact inv_mul_cancel₀ hP'0_lc_ne
  have hG_deg0_eq : (G_next.coeff 0).natDegree = (P'.coeff 0).natDegree := by
    rw [hG_coeff0_eq, Polynomial.natDegree_C_mul hsc_ne]
  let D_next : ℕ := (G_next.coeff 0).natDegree
  have hG_lb := K.lower_bound hG_inv (by rw [hG_deg]; exact Nat.one_le_pow S.t p K.hp.pos)
    (by rw [hG_deg]; exact Nat.pow_lt_pow_right K.hp.one_lt ht_lt)
  have hG_wdeg : K.wdeg G_next = D_next := hG_lb.2.1
  have hD_lb : p ^ S.t * p ^ K.k + 1 ≤ D_next := by
    rw [← hG_deg]; exact hG_lb.2.2.1
  have hD_pos : 0 < D_next := by omega
  have hG_top : MvPolynomial.homogeneousComponent D_next (K.embedZ G_next) =
      MvPolynomial.X 1 ^ D_next := by
    have ht := hG_lb.2.2.2
    rw [hG_wdeg, hG_coeff0_monic.leadingCoeff, map_one, one_mul] at ht
    exact ht
  have hD_ndvd : ¬ (p ^ (K.m - S.t) ∣ D_next) := by
    rwa [show D_next = (P'.coeff 0).natDegree from hG_deg0_eq]
  -- Step 3: Extract p-adic valuation v < K.m - S.t of D_next
  obtain ⟨v, u, hD_fac, hu_ndvd⟩ := exists_pow_mul_not_dvd K.hp D_next hD_pos
  have hv_lt : v < K.m - S.t := by
    by_contra hge
    push Not at hge
    apply hD_ndvd
    rw [hD_fac]
    exact dvd_mul_of_dvd_left (Nat.pow_dvd_pow p hge) u
  let d_jump : ℕ := (K.m - S.t) - v
  have hd_pos : 1 ≤ d_jump := by omega
  let q_next : ℕ := p ^ d_jump
  have hq_gt1 : 1 < q_next := one_lt_pow₀ K.hp.one_lt (by omega)
  let t_new : ℕ := S.t + d_jump
  have ht_new_le : t_new ≤ K.m := by dsimp [t_new, d_jump]; omega
  have ht_new_sub : K.m - t_new = v := by dsimp [t_new, d_jump]; omega
  -- Step 4: Gluing relation q_next * D_next = e0_next * p^m + ∑ j, rel_e_next j * D_j
  have hqD_dvd : p ^ (K.m - S.t) ∣ q_next * D_next := by
    refine ⟨u, ?_⟩
    dsimp [q_next]
    rw [hD_fac, ← mul_assoc, ← pow_add, show d_jump + v = K.m - S.t by dsimp [d_jump]; omega]
  obtain ⟨j_glue, hj_glue_mod⟩ := S.exists_mod_eq_of_dvd hqD_dvd
  have hglue_le : ((S.B j_glue).coeff 0).natDegree ≤ q_next * D_next := by
    by_contra hgt
    push Not at hgt
    have hstep : q_next * D_next + p ^ K.m ≤ ((S.B j_glue).coeff 0).natDegree := by
      have hpos : 0 < p ^ K.m := pow_pos K.hp.pos K.m
      have h1 := Nat.div_add_mod ((S.B j_glue).coeff 0).natDegree (p ^ K.m)
      have h2 := Nat.div_add_mod (q_next * D_next) (p ^ K.m)
      have hq : (q_next * D_next) / p ^ K.m + 1 ≤ ((S.B j_glue).coeff 0).natDegree / p ^ K.m := by
        by_contra hle
        push Not at hle
        have h3 : ((S.B j_glue).coeff 0).natDegree / p ^ K.m ≤ (q_next * D_next) / p ^ K.m := by omega
        have h4 : p ^ K.m * (((S.B j_glue).coeff 0).natDegree / p ^ K.m) ≤
            p ^ K.m * ((q_next * D_next) / p ^ K.m) := Nat.mul_le_mul_left _ h3
        omega
      have hmul_le : p ^ K.m * ((q_next * D_next) / p ^ K.m + 1) ≤
          p ^ K.m * (((S.B j_glue).coeff 0).natDegree / p ^ K.m) := Nat.mul_le_mul_left _ hq
      rw [Nat.mul_add, mul_one] at hmul_le
      omega
    have hB_ub := S.B_coeff0_natDegree_le j_glue
    have hD_le_qD : D_next ≤ q_next * D_next := Nat.le_mul_of_pos_left D_next (by omega)
    have hsub : (p ^ S.t - 1) * p ^ K.k ≤ p ^ S.t * p ^ K.k :=
      Nat.mul_le_mul_right _ (Nat.sub_le _ _)
    omega
  let e0_next : ℕ := (q_next * D_next - ((S.B j_glue).coeff 0).natDegree) / p ^ K.m
  have hglue_eq : q_next * D_next = e0_next * p ^ K.m + ((S.B j_glue).coeff 0).natDegree := by
    have hdiv : p ^ K.m ∣ (q_next * D_next - ((S.B j_glue).coeff 0).natDegree) := by
      rw [Nat.dvd_iff_mod_eq_zero]
      have h1 := Nat.div_add_mod (q_next * D_next) (p ^ K.m)
      have h2 := Nat.div_add_mod ((S.B j_glue).coeff 0).natDegree (p ^ K.m)
      have hsub : q_next * D_next - ((S.B j_glue).coeff 0).natDegree =
          p ^ K.m * (q_next * D_next / p ^ K.m - ((S.B j_glue).coeff 0).natDegree / p ^ K.m) := by
        rw [Nat.mul_sub_left_distrib]; omega
      rw [hsub, Nat.mul_mod_right]
    have hcancel := Nat.div_mul_cancel hdiv
    dsimp [e0_next]; omega
  -- Step 5: Assemble the extended arrays G_new, D_new, q_new, rel_e0_new, rel_e_new, B_new, B_exp_new
  let G_new : Fin (S.s + 1) → Polynomial (Polynomial F) := Fin.snoc S.G_gen G_next
  let D_new : Fin (S.s + 1) → ℕ := Fin.snoc S.D_gen D_next
  let q_new : Fin (S.s + 1) → ℕ := Fin.snoc S.q_jump q_next
  let rel_e0_new : Fin (S.s + 1) → ℕ := Fin.snoc S.rel_e0 e0_next
  let rel_e_new : Fin (S.s + 1) → Fin (S.s + 1) → ℕ :=
    Fin.snoc (fun r : Fin S.s => Fin.snoc (S.rel_e r) 0)
      (Fin.snoc (S.B_exp j_glue) 0)
  have hpt_pos : 0 < p ^ S.t := pow_pos K.hp.pos S.t
  have hpow_split : p ^ t_new = p ^ S.t * q_next := by
    dsimp [t_new, q_next]; rw [pow_add]
  let idx0 : Fin (p ^ t_new) → Fin (p ^ S.t) := fun k =>
    ⟨k.1 % p ^ S.t, Nat.mod_lt k.1 hpt_pos⟩
  let idxC : Fin (p ^ t_new) → ℕ := fun k => k.1 / p ^ S.t
  have hidxC_lt : ∀ k : Fin (p ^ t_new), idxC k < q_next := fun k => by
    have hk : k.1 < p ^ S.t * q_next := by rw [← hpow_split]; exact k.2
    exact (Nat.div_lt_iff_lt_mul hpt_pos).mpr (by rwa [mul_comm])
  let B_new : Fin (p ^ t_new) → Polynomial (Polynomial F) := fun k =>
    S.B (idx0 k) * G_next ^ (idxC k)
  let B_exp_new : Fin (p ^ t_new) → Fin (S.s + 1) → ℕ := fun k =>
    Fin.snoc (S.B_exp (idx0 k)) (idxC k)
  -- Helper lemmas on B_new
  have hB_new_lc_deg : ∀ k : Fin (p ^ t_new),
      HasConstLC (B_new k) ∧ (B_new k).natDegree = k.1 := by
    intro k
    obtain ⟨hGl, hGd⟩ := hasConstLC_pow hG_lc (idxC k)
    obtain ⟨hlc, hdeg⟩ := hasConstLC_mul (S.hB_lc (idx0 k)) hGl
    refine ⟨hlc, ?_⟩
    rw [hdeg, S.hB_deg (idx0 k), hGd, hG_deg]
    change k.1 % p ^ S.t + (k.1 / p ^ S.t) * p ^ S.t = k.1
    rw [mul_comm, add_comm]
    exact Nat.div_add_mod k.1 (p ^ S.t)
  have hB_new_coeff0_eq : ∀ k : Fin (p ^ t_new),
      (B_new k).coeff 0 = (S.B (idx0 k)).coeff 0 * (G_next.coeff 0) ^ (idxC k) := by
    intro k
    dsimp [B_new]
    rw [Polynomial.mul_coeff_zero]
    congr 1
    induction idxC k with
    | zero => simp
    | succ c ihc => rw [pow_succ, pow_succ, Polynomial.mul_coeff_zero, ihc]
  have hB_new_coeff0_monic : ∀ k : Fin (p ^ t_new), ((B_new k).coeff 0).Monic := fun k => by
    rw [hB_new_coeff0_eq k]
    exact (S.hB_coeff0_monic (idx0 k)).mul (hG_coeff0_monic.pow (idxC k))
  have hB_new_deg0_split : ∀ k : Fin (p ^ t_new),
      ((B_new k).coeff 0).natDegree =
        ((S.B (idx0 k)).coeff 0).natDegree + idxC k * D_next := fun k => by
    rw [hB_new_coeff0_eq k,
      Polynomial.natDegree_mul (S.hB_coeff0_monic (idx0 k)).ne_zero
        (hG_coeff0_monic.pow (idxC k)).ne_zero,
      Polynomial.natDegree_pow]
  refine ⟨{
    t := t_new
    ht := ht_new_le
    s := S.s + 1
    G_gen := G_new
    D_gen := D_new
    q_jump := q_new
    rel_e0 := rel_e0_new
    rel_e := rel_e_new
    hrel_lt := fun r j => by
      refine Fin.lastCases ?_ (fun r' => ?_) r
      · refine Fin.lastCases ?_ (fun j' => ?_) j
        · intro _; dsimp only [rel_e_new]; rw [Fin.snoc_last, Fin.snoc_last]
        · intro hrj; exfalso; have h1 := j'.2; simp only [Fin.val_last, Fin.val_castSucc] at hrj; omega
      · refine Fin.lastCases ?_ (fun j' => ?_) j
        · intro _; dsimp only [rel_e_new]; rw [Fin.snoc_castSucc, Fin.snoc_last]
        · intro hrj; dsimp only [rel_e_new]; rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
          exact S.hrel_lt r' j' (by simpa using hrj)
    hrel_bound := fun r j => by
      refine Fin.lastCases ?_ (fun r' => ?_) r
      · refine Fin.lastCases ?_ (fun j' => ?_) j
        · dsimp only [rel_e_new, q_new]; rw [Fin.snoc_last, Fin.snoc_last, Fin.snoc_last]; omega
        · dsimp only [rel_e_new, q_new]; rw [Fin.snoc_last, Fin.snoc_castSucc, Fin.snoc_castSucc]
          exact S.hB_exp_lt j_glue j'
      · refine Fin.lastCases ?_ (fun j' => ?_) j
        · dsimp only [rel_e_new, q_new]; rw [Fin.snoc_castSucc, Fin.snoc_last, Fin.snoc_last]; omega
        · dsimp only [rel_e_new, q_new]; rw [Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc]
          exact S.hrel_bound r' j'
    hrel_eq := fun r => by
      refine Fin.lastCases ?_ (fun r' => ?_) r
      · simp only [q_new, D_new, rel_e0_new, rel_e_new, Fin.snoc_last, Fin.sum_univ_castSucc,
          Fin.snoc_castSucc, zero_mul, add_zero]
        rw [← S.hB_deg0_eq j_glue]
        exact hglue_eq
      · simp only [q_new, D_new, rel_e0_new, rel_e_new, Fin.snoc_castSucc, Fin.sum_univ_castSucc,
          Fin.snoc_last, zero_mul, add_zero]
        exact S.hrel_eq r'
    hq_gt1 := fun r => Fin.lastCases (by simp [q_new]; exact hq_gt1)
      (fun r' => by simp [q_new]; exact S.hq_gt1 r') r
    hG_inv := fun r => Fin.lastCases (by simp [G_new]; exact hG_inv)
      (fun r' => by simp [G_new]; exact S.hG_inv r') r
    hG_lc := fun r => Fin.lastCases (by simp [G_new]; exact hG_lc)
      (fun r' => by simp [G_new]; exact S.hG_lc r') r
    hG_coeff0_monic := fun r => Fin.lastCases (by simp [G_new]; exact hG_coeff0_monic)
      (fun r' => by simp [G_new]; exact S.hG_coeff0_monic r') r
    hG_wdeg := fun r => Fin.lastCases (by simp [G_new, D_new]; exact hG_wdeg)
      (fun r' => by simp [G_new, D_new]; exact S.hG_wdeg r') r
    hG_deg0 := fun r => Fin.lastCases (by simp [G_new, D_new]; rfl)
      (fun r' => by simp [G_new, D_new]; exact S.hG_deg0 r') r
    hG_Dpos := fun r => Fin.lastCases (by simp [D_new]; exact hD_pos)
      (fun r' => by simp [D_new]; exact S.hG_Dpos r') r
    hG_top := fun r => Fin.lastCases (by simp [G_new, D_new]; exact hG_top)
      (fun r' => by simp [G_new, D_new]; exact S.hG_top r') r
    B := B_new
    B_exp := B_exp_new
    hB_exp_lt := fun k r => Fin.lastCases
      (by simp [B_exp_new, q_new]; exact hidxC_lt k)
      (fun r' => by simp [B_exp_new, q_new]; exact S.hB_exp_lt (idx0 k) r') r
    hB_eq := fun k => by
      dsimp [B_new]
      rw [Fin.prod_univ_castSucc]
      simp only [G_new, B_exp_new, Fin.snoc_castSucc, Fin.snoc_last]
      rw [← S.hB_eq (idx0 k)]
    hB_inv := fun k => K.isInv_mul (S.hB_inv (idx0 k)) (K.isInv_pow hG_inv (idxC k))
    hB_lc := fun k => (hB_new_lc_deg k).1
    hB_deg := fun k => (hB_new_lc_deg k).2
    hB_coeff0_monic := hB_new_coeff0_monic
    hB_wdeg := fun k => by
      dsimp [B_new]
      have hGpow_ne : G_next ^ idxC k ≠ 0 := pow_ne_zero _ (hasConstLC_ne_zero hG_lc)
      have hB_ne : S.B (idx0 k) ≠ 0 := hasConstLC_ne_zero (S.hB_lc (idx0 k))
      have hGpow_wdeg : K.wdeg (G_next ^ idxC k) = idxC k * D_next := by
        induction idxC k with
        | zero => simp [wdeg_one]
        | succ c ihc =>
          rw [pow_succ, K.wdeg_mul_eq (pow_ne_zero c (hasConstLC_ne_zero hG_lc))
            (hasConstLC_ne_zero hG_lc), ihc, hG_wdeg, Nat.succ_mul]
      rw [K.wdeg_mul_eq hB_ne hGpow_ne, S.hB_wdeg (idx0 k), hGpow_wdeg, hB_new_deg0_split k]
    hB_deg0_eq := fun k => by
      rw [hB_new_deg0_split k, S.hB_deg0_eq (idx0 k), Fin.sum_univ_castSucc]
      simp [B_exp_new, D_new]
    hB_dvd := fun k => by
      rw [ht_new_sub, hB_new_deg0_split k]
      refine dvd_add ?_ ?_
      · exact dvd_trans (Nat.pow_dvd_pow p (Nat.le_of_lt hv_lt)) (S.hB_dvd (idx0 k))
      · exact dvd_mul_of_dvd_right ⟨u, hD_fac⟩ (idxC k)
    hB_mod_inj := fun k₁ k₂ hmod => by
      rw [hB_new_deg0_split k₁, hB_new_deg0_split k₂] at hmod
      -- First prove idxC k₁ = idxC k₂ modulo q_next = p^d_jump
      have hC_eq : idxC k₁ = idxC k₂ := by
        have hstep : ∀ a b : Fin (p ^ t_new),
            idxC b ≤ idxC a →
            (((S.B (idx0 a)).coeff 0).natDegree + idxC a * D_next) % p ^ K.m =
            (((S.B (idx0 b)).coeff 0).natDegree + idxC b * D_next) % p ^ K.m →
            idxC a = idxC b := by
          intro a b hle hm
          have hpm_dvd : p ^ (K.m - S.t) ∣ p ^ K.m := Nat.pow_dvd_pow p (Nat.sub_le K.m S.t)
          have hmod_mt : (((S.B (idx0 a)).coeff 0).natDegree + idxC a * D_next) % p ^ (K.m - S.t) =
              (((S.B (idx0 b)).coeff 0).natDegree + idxC b * D_next) % p ^ (K.m - S.t) := by
            calc (((S.B (idx0 a)).coeff 0).natDegree + idxC a * D_next) % p ^ (K.m - S.t)
                = ((((S.B (idx0 a)).coeff 0).natDegree + idxC a * D_next) % p ^ K.m) % p ^ (K.m - S.t) :=
                  (Nat.mod_mod_of_dvd _ hpm_dvd).symm
              _ = ((((S.B (idx0 b)).coeff 0).natDegree + idxC b * D_next) % p ^ K.m) % p ^ (K.m - S.t) := by
                  rw [hm]
              _ = (((S.B (idx0 b)).coeff 0).natDegree + idxC b * D_next) % p ^ (K.m - S.t) :=
                  Nat.mod_mod_of_dvd _ hpm_dvd
          have hda := Nat.dvd_iff_mod_eq_zero.mp (S.hB_dvd (idx0 a))
          have hdb := Nat.dvd_iff_mod_eq_zero.mp (S.hB_dvd (idx0 b))
          rw [Nat.add_mod, hda, zero_add, Nat.mod_mod, Nat.add_mod, hdb, zero_add, Nat.mod_mod] at hmod_mt
          have hsub_dvd : p ^ (K.m - S.t) ∣ (idxC a - idxC b) * D_next := by
            rw [Nat.sub_mul]
            have h1 := Nat.div_add_mod (idxC a * D_next) (p ^ (K.m - S.t))
            have h2 := Nat.div_add_mod (idxC b * D_next) (p ^ (K.m - S.t))
            refine ⟨idxC a * D_next / p ^ (K.m - S.t) - idxC b * D_next / p ^ (K.m - S.t), ?_⟩
            calc idxC a * D_next - idxC b * D_next
                = (p ^ (K.m - S.t) * (idxC a * D_next / p ^ (K.m - S.t)) +
                    idxC a * D_next % p ^ (K.m - S.t)) -
                  (p ^ (K.m - S.t) * (idxC b * D_next / p ^ (K.m - S.t)) +
                    idxC b * D_next % p ^ (K.m - S.t)) := by rw [h1, h2]
              _ = p ^ (K.m - S.t) * (idxC a * D_next / p ^ (K.m - S.t)) -
                  p ^ (K.m - S.t) * (idxC b * D_next / p ^ (K.m - S.t)) := by
                    rw [hmod_mt, Nat.add_sub_add_right]
              _ = p ^ (K.m - S.t) * (idxC a * D_next / p ^ (K.m - S.t) -
                    idxC b * D_next / p ^ (K.m - S.t)) := (Nat.mul_sub_left_distrib _ _ _).symm
          rw [hD_fac, show K.m - S.t = v + d_jump by dsimp [d_jump]; omega, pow_add] at hsub_dvd
          have hsub_dvd' : p ^ d_jump ∣ (idxC a - idxC b) * u := by
            rcases hsub_dvd with ⟨w, hw⟩
            refine ⟨w, ?_⟩
            have hmul_eq : p ^ v * ((idxC a - idxC b) * u) = p ^ v * (p ^ d_jump * w) := by
              calc p ^ v * ((idxC a - idxC b) * u) = (idxC a - idxC b) * (p ^ v * u) := by ring
                _ = p ^ v * p ^ d_jump * w := hw
                _ = p ^ v * (p ^ d_jump * w) := by ring
            exact Nat.eq_of_mul_eq_mul_left (pow_pos K.hp.pos v) hmul_eq
          have hcop : Nat.Coprime (p ^ d_jump) u :=
            (K.hp.coprime_iff_not_dvd.mpr hu_ndvd).pow_left d_jump
          have hdvd_diff : p ^ d_jump ∣ (idxC a - idxC b) := hcop.dvd_of_dvd_mul_right hsub_dvd'
          have hlt_a : idxC a < p ^ d_jump := hidxC_lt a
          have hdiff0 : idxC a - idxC b = 0 := by
            rcases hdvd_diff with ⟨w, hw⟩
            rcases Nat.eq_zero_or_pos w with rfl | hwpos
            · simpa using hw
            · have : p ^ d_jump ≤ p ^ d_jump * w := Nat.le_mul_of_pos_right _ hwpos
              omega
          omega
        rcases le_total (idxC k₂) (idxC k₁) with hle | hle
        · exact hstep k₁ k₂ hle hmod
        · exact (hstep k₂ k₁ hle hmod.symm).symm
      rw [hC_eq] at hmod
      have h0_mod : ((S.B (idx0 k₁)).coeff 0).natDegree % p ^ K.m =
          ((S.B (idx0 k₂)).coeff 0).natDegree % p ^ K.m :=
        nat_add_mod_cancel (pow_pos K.hp.pos K.m) hmod
      have h0_eq : idx0 k₁ = idx0 k₂ := S.hB_mod_inj (idx0 k₁) (idx0 k₂) h0_mod
      apply Fin.ext
      have hdiv1 := Nat.div_add_mod k₁.1 (p ^ S.t)
      have hdiv2 := Nat.div_add_mod k₂.1 (p ^ S.t)
      have hrem : k₁.1 % p ^ S.t = k₂.1 % p ^ S.t := congrArg Fin.val h0_eq
      change k₁.1 / p ^ S.t = k₂.1 / p ^ S.t at hC_eq
      rw [← hdiv1, ← hdiv2, hrem, hC_eq]
    hB_surj_exp := fun α hα => by
      let α₀ : Fin S.s → ℕ := fun r => α r.castSucc
      have hα₀ : ∀ r : Fin S.s, α₀ r < S.q_jump r := fun r => by
        have h := hα r.castSucc
        simpa [q_new] using h
      obtain ⟨j₀, hj₀⟩ := S.hB_surj_exp α₀ hα₀
      let c_val : ℕ := α (Fin.last S.s)
      have hc_lt : c_val < q_next := by
        have h := hα (Fin.last S.s)
        simpa [q_new] using h
      have hk_lt : j₀.1 + c_val * p ^ S.t < p ^ t_new := by
        rw [hpow_split, mul_comm (p ^ S.t) q_next]
        have hstep1 : j₀.1 + c_val * p ^ S.t < (c_val + 1) * p ^ S.t := by
          rw [Nat.succ_mul]; have := j₀.2; omega
        have hstep2 : (c_val + 1) * p ^ S.t ≤ q_next * p ^ S.t :=
          Nat.mul_le_mul_right (p ^ S.t) (Nat.succ_le_of_lt hc_lt)
        exact lt_of_lt_of_le hstep1 hstep2
      let k : Fin (p ^ t_new) := ⟨j₀.1 + c_val * p ^ S.t, hk_lt⟩
      refine ⟨k, funext fun r => ?_⟩
      have hidx0 : idx0 k = j₀ := by
        apply Fin.ext
        change (j₀.1 + c_val * p ^ S.t) % p ^ S.t = j₀.1
        rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt j₀.2]
      have hidxC : idxC k = c_val := by
        change (j₀.1 + c_val * p ^ S.t) / p ^ S.t = c_val
        rw [Nat.add_mul_div_right _ _ hpt_pos, Nat.div_eq_of_lt j₀.2, zero_add]
      refine Fin.lastCases ?_ (fun r' => ?_) r
      · simp [B_exp_new, hidxC, c_val]
      · simp [B_exp_new, hidx0, hj₀, α₀]
  }, by dsimp [t_new]; omega⟩

/-- Existence of a complete `JumpStage` with `S.t = K.m`. -/
lemma exists_full_jumpStage [CharP F p] (K : Case3Setup F p) :
    ∃ S : K.JumpStage, S.t = K.m := by
  have hrec : ∀ gap : ℕ, ∀ S : K.JumpStage, K.m - S.t = gap → ∃ S' : K.JumpStage, S'.t = K.m := by
    intro gap
    induction gap using Nat.strong_induction_on with
    | ind gap ih =>
      intro S hgap
      by_cases hdone : S.t = K.m
      · exact ⟨S, hdone⟩
      · have hlt : S.t < K.m := lt_of_le_of_ne S.ht hdone
        obtain ⟨S₁, hgt⟩ := S.jump_step hlt
        exact ih (K.m - S₁.t) (by have := S₁.ht; omega) S₁ rfl
  exact hrec K.m (baseJumpStage K) (by simp [baseJumpStage])

/-- Mixed-radix uniqueness for a full `JumpStage` (`S.t = K.m`). -/
lemma mixed_radix_unique (S : K.JumpStage)
    {a₀ b₀ : ℕ} {α β : Fin S.s → ℕ}
    (hα : ∀ r : Fin S.s, α r < S.q_jump r)
    (hβ : ∀ r : Fin S.s, β r < S.q_jump r)
    (heq : a₀ * p ^ K.m + ∑ r : Fin S.s, α r * S.D_gen r =
           b₀ * p ^ K.m + ∑ r : Fin S.s, β r * S.D_gen r) :
    a₀ = b₀ ∧ α = β := by
  obtain ⟨j₁, hj₁⟩ := S.hB_surj_exp α hα
  obtain ⟨j₂, hj₂⟩ := S.hB_surj_exp β hβ
  have hmod := congrArg (fun n : ℕ => n % p ^ K.m) heq
  rw [Nat.mul_add_mod_self_right, Nat.mul_add_mod_self_right,
    ← hj₁, ← S.hB_deg0_eq j₁, ← hj₂, ← S.hB_deg0_eq j₂] at hmod
  have hj_eq : j₁ = j₂ := S.hB_mod_inj j₁ j₂ hmod
  have hαβ : α = β := by rw [← hj₁, ← hj₂, hj_eq]
  rw [hαβ] at heq
  have hmul : a₀ * p ^ K.m = b₀ * p ^ K.m := Nat.add_right_cancel heq
  exact ⟨Nat.eq_of_mul_eq_mul_right (pow_pos K.hp.pos K.m) hmul, hαβ⟩

/-- Degree Semigroup Membership: for a full `JumpStage` (`S.t = K.m`) and any `V`-invariant `A`
    with `A.coeff 0 ≠ 0`, `(A.coeff 0).natDegree = a₀ * p^m + ∑ r, α r * D_r` with `α r < q_r`. -/
lemma deg_coeff_zero_mem_T [CharP F p] (S : K.JumpStage) (htm : S.t = K.m)
    {A : Polynomial (Polynomial F)} (hA : K.IsInv A) (hA0 : A.coeff 0 ≠ 0) :
    ∃ (a₀ : ℕ) (α : Fin S.s → ℕ),
      (∀ r : Fin S.s, α r < S.q_jump r) ∧
      (A.coeff 0).natDegree = a₀ * p ^ K.m + ∑ r : Fin S.s, α r * S.D_gen r := by
  -- Reduce A modulo the monic V-invariant polynomial K.N₁
  let Q : Polynomial (Polynomial F) := A /ₘ K.N₁
  let R : Polynomial (Polynomial F) := A %ₘ K.N₁
  have hdiv : R + K.N₁ * Q = A := Polynomial.modByMonic_add_div A K.N₁
  have hR_deg : R = 0 ∨ R.natDegree < p ^ K.m := by
    by_cases h0 : R = 0
    · exact Or.inl h0
    · right
      rw [← K.N₁_natDegree]
      exact Polynomial.natDegree_lt_natDegree h0 (Polynomial.degree_modByMonic_lt A K.N₁_monic)
  -- Show R is V-invariant by uniqueness of remainder mod N₁
  have hσ_deg_le : ∀ (v : F) (T : Polynomial (Polynomial F)), (K.σ v T).natDegree ≤ T.natDegree := by
    intro v T
    conv_lhs => rw [Polynomial.as_sum_range T]
    rw [map_sum]
    refine natDegree_finset_sum_le _ _ T.natDegree fun j hj => ?_
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, K.σ_C, K.σ_X]
    refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
    refine (Polynomial.natDegree_pow_le).trans ?_
    rw [Polynomial.natDegree_X_sub_C, mul_one]
    exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hR_inv : K.IsInv R := by
    intro v hv
    have hσA : K.σ v R + K.N₁ * K.σ v Q = A := by
      calc K.σ v R + K.N₁ * K.σ v Q = K.σ v R + K.σ v K.N₁ * K.σ v Q := by rw [K.N₁_isInv v hv]
        _ = K.σ v (R + K.N₁ * Q) := by rw [map_add, map_mul]
        _ = K.σ v A := by rw [hdiv]
        _ = A := hA v hv
    have hdiff : K.σ v R - R = K.N₁ * (Q - K.σ v Q) := by
      calc K.σ v R - R = (K.σ v R + K.N₁ * K.σ v Q) - (R + K.N₁ * Q) + K.N₁ * (Q - K.σ v Q) := by ring
        _ = A - A + K.N₁ * (Q - K.σ v Q) := by rw [hσA, hdiv]
        _ = K.N₁ * (Q - K.σ v Q) := by ring
    by_contra hne
    have hsub_ne : K.σ v R - R ≠ 0 := sub_ne_zero.mpr hne
    have hQdiff_ne : Q - K.σ v Q ≠ 0 := by
      intro h0; rw [h0, mul_zero] at hdiff; exact hsub_ne hdiff
    have hdeg_ge : p ^ K.m ≤ (K.σ v R - R).natDegree := by
      rw [hdiff, Polynomial.natDegree_mul K.N₁_monic.ne_zero hQdiff_ne, K.N₁_natDegree]
      omega
    have hdeg_lt : (K.σ v R - R).natDegree < p ^ K.m := by
      rcases hR_deg with hR0 | hRlt
      · exfalso; apply hne; rw [hR0, map_zero]
      · exact (Polynomial.natDegree_sub_le _ _).trans_lt (max_lt ((hσ_deg_le v R).trans_lt hRlt) hRlt)
    omega
  have hR0_eq : R.coeff 0 = A.coeff 0 := by
    have hc := congrArg (fun T : Polynomial (Polynomial F) => T.coeff 0) hdiv
    rw [Polynomial.coeff_add, Polynomial.mul_coeff_zero, K.N₁_coeff_zero, zero_mul, add_zero] at hc
    exact hc
  -- Expand R in S.B (since S.t = K.m)
  obtain ⟨c, _, hR_sum, _⟩ := S.expand_in_B (p ^ S.t) le_rfl R hR_inv (by rw [htm]; exact hR_deg)
  have hR0_sum : R.coeff 0 = ∑ j : Fin (p ^ S.t), (c j).comp K.f * (S.B j).coeff 0 := by
    conv_lhs => rw [hR_sum]
    rw [coeff_finset_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Polynomial.coeff_C_mul]
  have hsum_ne : ∑ j : Fin (p ^ S.t), (c j).comp K.f * (S.B j).coeff 0 ≠ 0 := by
    rw [← hR0_sum, hR0_eq]; exact hA0
  obtain ⟨j₀, _, hterm_ne, hdeg_eq⟩ := exists_mem_natDegree_eq_sum_of_distinct_deg Finset.univ
    (fun j : Fin (p ^ S.t) => (c j).comp K.f * (S.B j).coeff 0)
    (S.coeff0_summands_distinct_deg c) hsum_ne
  refine ⟨(c j₀).natDegree, S.B_exp j₀, S.hB_exp_lt j₀, ?_⟩
  rw [← hR0_eq, hR0_sum, hdeg_eq,
    Polynomial.natDegree_mul (left_ne_zero_of_mul hterm_ne) (right_ne_zero_of_mul hterm_ne),
    Polynomial.natDegree_comp, K.f_natDegree, S.hB_deg0_eq j₀]

end JumpStage

end Case3Setup

end Case3JumpInduction


/- Section 6: Case 3 Graded Complete Intersection Presentation & Final Assembly -/

section Case3Presentation

variable {F : Type} [Field F]

/-! Part 6A: Connecting a rescaled Case 3 subgroup `G` to `Case3Setup F p` -/

lemma case3_group_laws {G : Subgroup (GL (Fin 3) F)}
    (hU : ∀ g ∈ G, IsUpperUnitriangular ((g : GL (Fin 3) F) : Matrix (Fin 3) (Fin 3) F))
    (hab : ∀ g ∈ G, ((g : GL (Fin 3) F) : Matrix (Fin 3) (Fin 3) F) 0 1 =
      ((g : GL (Fin 3) F) : Matrix (Fin 3) (Fin 3) F) 1 2) :
    (∀ g ∈ G, ∀ h ∈ G,
      ((g * h : GL (Fin 3) F) : Matrix (Fin 3) (Fin 3) F) 1 2 =
      ((g : GL (Fin 3) F) : Matrix (Fin 3) (Fin 3) F) 1 2 +
      ((h : GL (Fin 3) F) : Matrix (Fin 3) (Fin 3) F) 1 2) ∧
    (∀ g ∈ G, ∀ h ∈ G,
      ((g * h : GL (Fin 3) F) : Matrix (Fin 3) (Fin 3) F) 0 2 =
      ((g : GL (Fin 3) F) : Matrix (Fin 3) (Fin 3) F) 0 2 +
      ((h : GL (Fin 3) F) : Matrix (Fin 3) (Fin 3) F) 0 2 +
      ((g : GL (Fin 3) F) : Matrix (Fin 3) (Fin 3) F) 1 2 *
      ((h : GL (Fin 3) F) : Matrix (Fin 3) (Fin 3) F) 1 2) := by
  refine ⟨fun g hg h hh => ?_, fun g hg h hh => ?_⟩
  · rcases hU g hg with ⟨_, h11, _, _, _, _⟩
    rcases hU h hh with ⟨_, _, h22', _, _, _⟩
    change (((g : Matrix (Fin 3) (Fin 3) F) * (h : Matrix (Fin 3) (Fin 3) F)) 1 2) = _
    simp only [Matrix.mul_apply, Fin.sum_univ_three, h11, h22', one_mul, mul_one]
    have h10 : ((g : GL (Fin 3) F) : Matrix (Fin 3) (Fin 3) F) 1 0 = 0 := (hU g hg).2.2.2.1
    rw [h10, zero_mul, zero_add, add_comm]
  · rcases hU g hg with ⟨h00, _, _, _, _, _⟩
    rcases hU h hh with ⟨_, _, h22', _, _, _⟩
    change (((g : Matrix (Fin 3) (Fin 3) F) * (h : Matrix (Fin 3) (Fin 3) F)) 0 2) = _
    simp only [Matrix.mul_apply, Fin.sum_univ_three, h00, h22', one_mul, mul_one, hab g hg]
    ring

lemma addPoly_aeval_two_mul {p : ℕ} (hp : p.Prime) [CharP F p] {R : Type*} [CommRing R]
    [Algebra F R] {P : Polynomial F} (hP : IsAddPoly p P) (x : R) :
    Polynomial.aeval (2 * x) P = 2 * Polynomial.aeval x P := by
  have h1 := hP.aeval_add hp x x
  simpa [two_mul] using h1

lemma aeval_self (P : Polynomial F) (x : F) : Polynomial.aeval x P = P.eval x := by
  induction P using Polynomial.induction_on' with
  | add a b iha ihb => rw [map_add, Polynomial.eval_add, iha, ihb]
  | monomial n c =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, Polynomial.aeval_C,
      Polynomial.aeval_X, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C,
      Polynomial.eval_X]
    rfl

lemma exists_case3_setup {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) [CharP F p]
    {G : Subgroup (GL (Fin 3) F)} (hG : IsFiniteElemAbelian p G)
    (hU : ∀ g ∈ G, IsUpperUnitriangular ((g : GL (Fin 3) F) : Matrix (Fin 3) (Fin 3) F))
    (hab : ∀ g ∈ G, ((g : GL (Fin 3) F) : Matrix (Fin 3) (Fin 3) F) 0 1 =
      ((g : GL (Fin 3) F) : Matrix (Fin 3) (Fin 3) F) 1 2)
    (hne : ∃ g ∈ G, ((g : GL (Fin 3) F) : Matrix (Fin 3) (Fin 3) F) 0 1 ≠ 0) :
    ∃ K : Case3Setup F p,
      (∀ g ∈ G, ((g : GL (Fin 3) F) : Matrix (Fin 3) (Fin 3) F) 1 2 ∈ K.V) ∧
      (∀ v ∈ K.V, ∃ g ∈ G, ((g : GL (Fin 3) F) : Matrix (Fin 3) (Fin 3) F) 1 2 = v) ∧
      (∀ g ∈ G, ∀ A : Polynomial (Polynomial F),
        affSubst ((g : GL (Fin 3) F) : Matrix (Fin 3) (Fin 3) F) (K.embedZ A) =
          K.embedZ (K.σ (((g : GL (Fin 3) F) : Matrix (Fin 3) (Fin 3) F) 1 2) A)) ∧
      (∀ P : MvPolynomial (Fin 2) F,
        (∀ g ∈ G, affSubst ((g : GL (Fin 3) F) : Matrix (Fin 3) (Fin 3) F) P = P) →
        ∃ A : Polynomial (Polynomial F), P = K.embedZ A ∧ K.IsInv A) := by
  classical
  have : Finite G := hG.1
  let _ : Fintype G := Fintype.ofFinite G
  let tG : GL (Fin 3) F → F := fun g => ((g : Matrix (Fin 3) (Fin 3) F) 1 2)
  let cG : GL (Fin 3) F → F := fun g => ((g : Matrix (Fin 3) (Fin 3) F) 0 2)
  let uG : GL (Fin 3) F → F := fun g => tG g ^ 2 - 2 * cG g
  have hlaws := case3_group_laws hU hab
  have ht_mul : ∀ g ∈ G, ∀ h ∈ G, tG (g * h) = tG g + tG h := hlaws.1
  have hc_mul : ∀ g ∈ G, ∀ h ∈ G, cG (g * h) = cG g + cG h + tG g * tG h := hlaws.2
  have hu_mul : ∀ g ∈ G, ∀ h ∈ G, uG (g * h) = uG g + uG h := fun g hg h hh => by
    dsimp [uG]; rw [ht_mul g hg h hh, hc_mul g hg h hh]; ring
  have ht_one : tG 1 = 0 := by
    change ((1 : Matrix (Fin 3) (Fin 3) F) 1 2) = 0; simp
  have hc_one : cG 1 = 0 := by
    change ((1 : Matrix (Fin 3) (Fin 3) F) 0 2) = 0; simp
  have hu_one : uG 1 = 0 := by simp [uG, ht_one, hc_one]
  have ht_inv : ∀ g ∈ G, tG g⁻¹ = -tG g := fun g hg => by
    have h := ht_mul g hg g⁻¹ (G.inv_mem hg)
    rw [mul_inv_cancel, ht_one] at h
    exact eq_neg_of_add_eq_zero_right h.symm
  have hu_inv : ∀ g ∈ G, uG g⁻¹ = -uG g := fun g hg => by
    have h := hu_mul g hg g⁻¹ (G.inv_mem hg)
    rw [mul_inv_cancel, hu_one] at h
    exact eq_neg_of_add_eq_zero_right h.symm
  let U_H : Finset F := (Finset.univ.filter (fun g : G => tG g.1 = 0)).image (fun g : G => uG g.1)
  let V : Finset F := Finset.univ.image (fun g : G => tG g.1)
  have hU_H : IsFinAddSubgroup U_H := by
    refine ⟨?_, ?_⟩
    · exact Finset.mem_image.mpr ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht_one⟩, hu_one⟩
    · intro a ha b hb
      rcases Finset.mem_image.mp ha with ⟨g₁, hg₁, rfl⟩
      rcases Finset.mem_image.mp hb with ⟨g₂, hg₂, rfl⟩
      have ht1 : tG g₁.1 = 0 := (Finset.mem_filter.mp hg₁).2
      have ht2 : tG g₂.1 = 0 := (Finset.mem_filter.mp hg₂).2
      refine Finset.mem_image.mpr ⟨g₁ * g₂, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · change tG (g₁.1 * g₂.1) = 0; rw [ht_mul g₁.1 g₁.2 g₂.1 g₂.2, ht1, ht2, add_zero]
      · change uG (g₁.1 * g₂.1) = uG g₁.1 + uG g₂.1; exact hu_mul g₁.1 g₁.2 g₂.1 g₂.2
  have hV : IsFinAddSubgroup V := by
    refine ⟨?_, ?_⟩
    · exact Finset.mem_image.mpr ⟨1, Finset.mem_univ _, ht_one⟩
    · intro a ha b hb
      rcases Finset.mem_image.mp ha with ⟨g₁, _, rfl⟩
      rcases Finset.mem_image.mp hb with ⟨g₂, _, rfl⟩
      exact Finset.mem_image.mpr ⟨g₁ * g₂, Finset.mem_univ _, ht_mul g₁.1 g₁.2 g₂.1 g₂.2⟩
  obtain ⟨k, hUk⟩ := card_finAddSubgroup_eq_pow hp hU_H
  obtain ⟨m, hVm⟩ := card_finAddSubgroup_eq_pow hp hV
  have hm : 1 ≤ m := by
    rcases hne with ⟨g₀, hg₀, ha₀⟩
    have ht₀ : tG g₀ ≠ 0 := by dsimp [tG]; rwa [← hab g₀ hg₀]
    have h0V : (0 : F) ∈ V := hV.1
    have htV : tG g₀ ∈ V := Finset.mem_image.mpr ⟨⟨g₀, hg₀⟩, Finset.mem_univ _, rfl⟩
    have hcard : 2 ≤ V.card := by
      have hsub : ({0, tG g₀} : Finset F) ⊆ V := by
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact h0V
        · rw [Finset.mem_singleton.mp hx']; exact htV
      have h2 : ({0, tG g₀} : Finset F).card = 2 := Finset.card_pair ht₀.symm
      exact h2 ▸ Finset.card_le_card hsub
    by_contra hm0
    have hm' : m = 0 := by omega
    rw [hm', pow_zero] at hVm
    omega
  let LH : Polynomial F := addPoly U_H
  have hLH_add : IsAddPoly p LH := addPoly_isAddPoly hp hU_H
  have hLH_eq_of_t_eq : ∀ g₁ ∈ G, ∀ g₂ ∈ G, tG g₁ = tG g₂ → LH.eval (uG g₁) = LH.eval (uG g₂) := by
    intro g₁ hg₁ g₂ hg₂ hteq
    have hmem : uG g₁ - uG g₂ ∈ U_H := by
      refine Finset.mem_image.mpr ⟨⟨g₁ * g₂⁻¹, G.mul_mem hg₁ (G.inv_mem hg₂)⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · change tG (g₁ * g₂⁻¹) = 0
        rw [ht_mul g₁ hg₁ g₂⁻¹ (G.inv_mem hg₂), ht_inv g₂ hg₂, hteq, add_neg_cancel]
      · change uG (g₁ * g₂⁻¹) = uG g₁ - uG g₂
        rw [hu_mul g₁ hg₁ g₂⁻¹ (G.inv_mem hg₂), hu_inv g₂ hg₂, sub_eq_add_neg]
    have h0 : LH.eval (uG g₁ - uG g₂) = 0 := (addPoly_eval_eq_zero_iff U_H _).mpr hmem
    have hsub := hLH_add.aeval_sub hp (uG g₁) (uG g₂)
    rw [aeval_self, aeval_self, aeval_self] at hsub
    rw [h0] at hsub
    exact sub_eq_zero.mp hsub.symm
  let wMap : F → F := fun v =>
    if hv : ∃ g : G, tG g.1 = v then LH.eval (uG hv.choose.1) else 0
  have hwMap_eq : ∀ g ∈ G, wMap (tG g) = LH.eval (uG g) := by
    intro g hg
    have hex : ∃ g' : G, tG g'.1 = tG g := ⟨⟨g, hg⟩, rfl⟩
    simp only [wMap, hex, ↓reduceDIte]
    exact hLH_eq_of_t_eq hex.choose.1 hex.choose.2 g hg hex.choose_spec
  have hwMap_add : ∀ v₁ ∈ V, ∀ v₂ ∈ V, wMap (v₁ + v₂) = wMap v₁ + wMap v₂ := by
    intro v₁ hv₁ v₂ hv₂
    rcases Finset.mem_image.mp hv₁ with ⟨g₁, _, rfl⟩
    rcases Finset.mem_image.mp hv₂ with ⟨g₂, _, rfl⟩
    rw [← ht_mul g₁.1 g₁.2 g₂.1 g₂.2, hwMap_eq _ (G.mul_mem g₁.2 g₂.2),
      hwMap_eq g₁.1 g₁.2, hwMap_eq g₂.1 g₂.2, hu_mul g₁.1 g₁.2 g₂.1 g₂.2]
    have h1 := hLH_add.aeval_add hp (uG g₁.1) (uG g₂.1)
    rw [aeval_self, aeval_self, aeval_self] at h1
    exact h1
  obtain ⟨q, hq_add, _, hq_interp⟩ := exists_moore_interp hp hV wMap hwMap_add
  let K : Case3Setup F p :=
    { hp := hp
      hp2 := hp2
      U_H := U_H
      V := V
      hU_H := hU_H
      hV := hV
      k := k
      m := m
      hUk := hUk
      hVm := hVm
      hm := hm
      q := q
      hq := hq_add }
  have hq_eval_G : ∀ g ∈ G, K.q.eval (tG g) = K.L_H.eval (uG g) := fun g hg => by
    have hv : tG g ∈ V := Finset.mem_image.mpr ⟨⟨g, hg⟩, Finset.mem_univ _, rfl⟩
    exact (hq_interp (tG g) hv).trans (hwMap_eq g hg)
  have haff_X0 : ∀ g ∈ G,
      affSubst ((g : GL (Fin 3) F) : Matrix (Fin 3) (Fin 3) F) (MvPolynomial.X 0) =
      MvPolynomial.X 0 + MvPolynomial.C (tG g) * MvPolynomial.X 1 + MvPolynomial.C (cG g) := by
    intro g hg
    simp [affSubst, MvPolynomial.aeval_X, hab g hg, tG, cG, add_assoc]
  have haff_X1 : ∀ g ∈ G,
      affSubst ((g : GL (Fin 3) F) : Matrix (Fin 3) (Fin 3) F) (MvPolynomial.X 1) =
      MvPolynomial.X 1 + MvPolynomial.C (tG g) := by
    intro g _
    simp [affSubst, MvPolynomial.aeval_X, tG]
  let y_mv : MvPolynomial (Fin 2) F := MvPolynomial.X 1 ^ 2 - MvPolynomial.C 2 * MvPolynomial.X 0
  have haff_y : ∀ g ∈ G,
      affSubst ((g : GL (Fin 3) F) : Matrix (Fin 3) (Fin 3) F) y_mv =
      y_mv + MvPolynomial.C (uG g) := by
    intro g hg
    dsimp [y_mv, uG]
    rw [map_sub, map_pow, map_mul, haff_X0 g hg, haff_X1 g hg]
    have hC2 : affSubst ((g : GL (Fin 3) F) : Matrix (Fin 3) (Fin 3) F) (MvPolynomial.C (2 : F)) =
        MvPolynomial.C 2 := by simp [affSubst]
    rw [hC2, map_sub, map_pow, map_mul, map_ofNat]
    ring
  have hLH_y : Polynomial.aeval y_mv K.L_H =
      Polynomial.aeval (MvPolynomial.X 1 ^ 2) K.L_H + K.Z_mv := by
    dsimp [y_mv, Case3Setup.Z_mv]
    have h1 := K.L_H_isAdd.aeval_sub hp (MvPolynomial.X 1 ^ 2 : MvPolynomial (Fin 2) F)
      (MvPolynomial.C 2 * MvPolynomial.X 0)
    have h2c : (MvPolynomial.C (2 : F) : MvPolynomial (Fin 2) F) = 2 := by
      rw [show (2 : F) = 1 + 1 by norm_num, map_add, MvPolynomial.C.map_one]
      norm_num
    have h2 : Polynomial.aeval ((MvPolynomial.C (2 : F) : MvPolynomial (Fin 2) F) * MvPolynomial.X 0) K.L_H =
        (MvPolynomial.C (2 : F) : MvPolynomial (Fin 2) F) * Polynomial.aeval (MvPolynomial.X 0) K.L_H := by
      rw [h2c]
      exact addPoly_aeval_two_mul hp K.L_H_isAdd (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) F)
    rw [h1, h2]
    ring
  have haff_Z : ∀ g ∈ G,
      affSubst ((g : GL (Fin 3) F) : Matrix (Fin 3) (Fin 3) F) K.Z_mv =
      K.Z_mv - Polynomial.aeval (MvPolynomial.X 1) (K.rv (tG g)) := by
    intro g hg
    have hL1 : affSubst ((g : GL (Fin 3) F) : Matrix (Fin 3) (Fin 3) F)
        (Polynomial.aeval y_mv K.L_H) =
        Polynomial.aeval y_mv K.L_H + MvPolynomial.C (K.L_H.eval (uG g)) := by
      rw [← Polynomial.aeval_algHom_apply, haff_y g hg,
        K.L_H_isAdd.aeval_add hp y_mv (MvPolynomial.C (uG g)), aeval_C_mv]
    have hL2 : affSubst ((g : GL (Fin 3) F) : Matrix (Fin 3) (Fin 3) F)
        (Polynomial.aeval y_mv K.L_H) =
        Polynomial.aeval ((MvPolynomial.X 1 + MvPolynomial.C (tG g)) ^ 2) K.L_H +
        affSubst ((g : GL (Fin 3) F) : Matrix (Fin 3) (Fin 3) F) K.Z_mv := by
      rw [hLH_y, map_add, ← Polynomial.aeval_algHom_apply, map_pow, haff_X1 g hg]
    have hrv_eval : Polynomial.aeval (MvPolynomial.X 1 : MvPolynomial (Fin 2) F) (K.rv (tG g)) =
        Polynomial.aeval ((MvPolynomial.X 1 + MvPolynomial.C (tG g)) ^ 2) K.L_H -
        Polynomial.aeval (MvPolynomial.X 1 ^ 2) K.L_H - MvPolynomial.C (K.q.eval (tG g)) := by
      have hrv_form : K.rv (tG g) =
          K.L_H.comp ((Polynomial.X + Polynomial.C (tG g)) ^ 2) -
          K.L_H.comp (Polynomial.X ^ 2) - Polynomial.C (K.q.eval (tG g)) := by
        dsimp [Case3Setup.rv, Case3Setup.h]
        rw [Polynomial.sub_comp, Polynomial.comp_assoc, Polynomial.pow_comp, Polynomial.X_comp]
        have hqsub : K.q.comp (Polynomial.X + Polynomial.C (tG g)) - K.q =
            Polynomial.C (K.q.eval (tG g)) := by
          have h1 := K.hq.aeval_add hp (Polynomial.X : Polynomial F) (Polynomial.C (tG g))
          rw [aeval_poly_eq_comp, aeval_poly_eq_comp, aeval_poly_eq_comp, Polynomial.comp_X,
            Polynomial.comp_C] at h1
          rw [h1, add_sub_cancel_left]
        calc K.L_H.comp ((Polynomial.X + Polynomial.C (tG g)) ^ 2) -
              K.q.comp (Polynomial.X + Polynomial.C (tG g)) -
              (K.L_H.comp (Polynomial.X ^ 2) - K.q)
            = K.L_H.comp ((Polynomial.X + Polynomial.C (tG g)) ^ 2) -
              K.L_H.comp (Polynomial.X ^ 2) -
              (K.q.comp (Polynomial.X + Polynomial.C (tG g)) - K.q) := by ring
          _ = _ := by rw [hqsub]
      rw [hrv_form, map_sub, map_sub, Polynomial.aeval_comp, Polynomial.aeval_comp,
        Polynomial.aeval_C, MvPolynomial.algebraMap_eq]
      simp [map_pow, map_add, Polynomial.aeval_X, Polynomial.aeval_C, MvPolynomial.algebraMap_eq]
    rw [hL1, hLH_y] at hL2
    rw [hrv_eval, hq_eval_G g hg]
    calc affSubst ((g : GL (Fin 3) F) : Matrix (Fin 3) (Fin 3) F) K.Z_mv
        = (Polynomial.aeval ((MvPolynomial.X 1 + MvPolynomial.C (tG g)) ^ 2) K.L_H +
            affSubst ((g : GL (Fin 3) F) : Matrix (Fin 3) (Fin 3) F) K.Z_mv) -
          Polynomial.aeval ((MvPolynomial.X 1 + MvPolynomial.C (tG g)) ^ 2) K.L_H := by ring
      _ = (Polynomial.aeval (MvPolynomial.X 1 ^ 2) K.L_H + K.Z_mv +
            MvPolynomial.C (K.L_H.eval (uG g))) -
          Polynomial.aeval ((MvPolynomial.X 1 + MvPolynomial.C (tG g)) ^ 2) K.L_H := by rw [← hL2]
      _ = K.Z_mv - (Polynomial.aeval ((MvPolynomial.X 1 + MvPolynomial.C (tG g)) ^ 2) K.L_H -
            Polynomial.aeval (MvPolynomial.X 1 ^ 2) K.L_H -
            MvPolynomial.C (K.L_H.eval (uG g))) := by ring
  have haff_embedZ : ∀ g ∈ G, ∀ A : Polynomial (Polynomial F),
      affSubst ((g : GL (Fin 3) F) : Matrix (Fin 3) (Fin 3) F) (K.embedZ A) =
        K.embedZ (K.σ (tG g) A) := by
    intro g hg A
    induction A using Polynomial.induction_on' with
    | add a b iha ihb => rw [map_add, map_add, map_add, map_add, iha, ihb]
    | monomial n r =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, K.embedZ_C, K.embedZ_X,
        map_mul, map_pow, haff_Z g hg, map_mul, map_pow, K.σ_C, K.σ_X, map_mul, map_pow,
        K.embedZ_C, map_sub, K.embedZ_X, K.embedZ_C]
      congr 1
      rw [← Polynomial.aeval_algHom_apply, haff_X1 g hg, Polynomial.aeval_comp]
      simp [map_add, Polynomial.aeval_X, Polynomial.aeval_C, MvPolynomial.algebraMap_eq]
  have h2ne : (2 : F) ≠ 0 := K.two_ne_zero
  let toY : MvPolynomial (Fin 2) F →ₐ[F] Polynomial (Polynomial F) :=
    MvPolynomial.aeval fun i : Fin 2 =>
      if i = 0 then Polynomial.C (Polynomial.C (2 : F)⁻¹ * Polynomial.X ^ 2) -
        Polynomial.C (Polynomial.C (2 : F)⁻¹) * Polynomial.X
      else Polynomial.C Polynomial.X
  let fromY : Polynomial (Polynomial F) →ₐ[F] MvPolynomial (Fin 2) F :=
    { toRingHom := Polynomial.eval₂RingHom
        (Polynomial.aeval (MvPolynomial.X 1 : MvPolynomial (Fin 2) F)).toRingHom y_mv
      commutes' := fun r => by
        change Polynomial.eval₂ _ _ (Polynomial.C (Polynomial.C r)) = MvPolynomial.C r
        rw [Polynomial.eval₂_C]
        simp [MvPolynomial.algebraMap_eq] }
  have hfromY_X : fromY Polynomial.X = y_mv := Polynomial.eval₂_X _ _
  have hfromY_C : ∀ r : Polynomial F, fromY (Polynomial.C r) = Polynomial.aeval (MvPolynomial.X 1) r :=
    fun r => Polynomial.eval₂_C _ _
  have hfromY_toY : ∀ P : MvPolynomial (Fin 2) F, fromY (toY P) = P := by
    have hc : fromY.comp toY = AlgHom.id F (MvPolynomial (Fin 2) F) := by
      apply MvPolynomial.algHom_ext; intro i
      match i with
      | 0 =>
        simp only [AlgHom.comp_apply, AlgHom.id_apply, toY, MvPolynomial.aeval_X, ↓reduceIte,
          map_sub, map_mul, hfromY_C, hfromY_X, y_mv]
        simp only [map_pow, Polynomial.aeval_C, Polynomial.aeval_X, MvPolynomial.algebraMap_eq]
        have h2c : (MvPolynomial.C (2 : F)⁻¹ : MvPolynomial (Fin 2) F) * MvPolynomial.C (2 : F) = 1 := by
          rw [← map_mul, inv_mul_cancel₀ h2ne, map_one]
        calc (MvPolynomial.C (2 : F)⁻¹ : MvPolynomial (Fin 2) F) * MvPolynomial.X 1 ^ 2 -
              MvPolynomial.C (2 : F)⁻¹ * (MvPolynomial.X 1 ^ 2 - MvPolynomial.C 2 * MvPolynomial.X 0)
            = ((MvPolynomial.C (2 : F)⁻¹ : MvPolynomial (Fin 2) F) * MvPolynomial.C 2) * MvPolynomial.X 0 := by ring
          _ = MvPolynomial.X 0 := by rw [h2c, one_mul]
      | 1 =>
        have h10 : (1 : Fin 2) ≠ 0 := by decide
        simp [toY, h10, hfromY_C]
    exact AlgHom.congr_fun hc
  have htoY_fromY : ∀ Q : Polynomial (Polynomial F), toY (fromY Q) = Q := by
    intro Q
    induction Q using Polynomial.induction_on' with
    | add a b iha ihb => rw [map_add, map_add, iha, ihb]
    | monomial n r =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, hfromY_C, hfromY_X,
        map_mul, map_pow]
      have hty : toY y_mv = Polynomial.X := by
        have h10 : (1 : Fin 2) ≠ 0 := by decide
        dsimp [y_mv]
        simp only [toY, map_sub, map_pow, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
          h10, ↓reduceIte]
        have h2inv : (algebraMap F (Polynomial (Polynomial F))) 2 *
            Polynomial.C (Polynomial.C (2 : F)⁻¹) = 1 := by
          change Polynomial.C (Polynomial.C (2 : F)) * Polynomial.C (Polynomial.C (2 : F)⁻¹) = 1
          rw [← map_mul, ← map_mul, mul_inv_cancel₀ h2ne, map_one, map_one]
        rw [mul_sub, ← mul_assoc, ← mul_assoc, h2inv, one_mul, one_mul]
        ring
      have htr : toY (Polynomial.aeval (MvPolynomial.X 1) r) = Polynomial.C r := by
        have h10 : (1 : Fin 2) ≠ 0 := by decide
        induction r using Polynomial.induction_on' with
        | add a b iha ihb => rw [map_add, map_add, map_add, iha, ihb]
        | monomial k c =>
          rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, Polynomial.aeval_C,
            Polynomial.aeval_X, MvPolynomial.algebraMap_eq, map_mul, map_pow]
          have hC : toY (MvPolynomial.C c) = Polynomial.C (Polynomial.C c) := by
            change toY (algebraMap F _ c) = _; rw [toY.commutes]; rfl
          have hX1 : toY (MvPolynomial.X 1) = Polynomial.C Polynomial.X := by simp [toY, h10]
          rw [hC, hX1, ← map_pow, ← map_mul]
      rw [hty, htr]
  refine ⟨K, fun g hg => Finset.mem_image.mpr ⟨⟨g, hg⟩, Finset.mem_univ _, rfl⟩,
    fun v hv => by rcases Finset.mem_image.mp hv with ⟨g, _, rfl⟩; exact ⟨g.1, g.2, rfl⟩,
    haff_embedZ, fun P hPinv => ?_⟩
  have hH_inv : ∀ w ∈ U_H, (toY P).comp (Polynomial.X + Polynomial.C (Polynomial.C w)) = toY P := by
    intro w hw
    rcases Finset.mem_image.mp hw with ⟨g, hg, rfl⟩
    have ht0 : tG g.1 = 0 := (Finset.mem_filter.mp hg).2
    have hcomp_from : ∀ Q : Polynomial (Polynomial F),
        fromY (Q.comp (Polynomial.X + Polynomial.C (Polynomial.C (uG g.1)))) =
        affSubst ((g.1 : GL (Fin 3) F) : Matrix (Fin 3) (Fin 3) F) (fromY Q) := by
      intro Q
      induction Q using Polynomial.induction_on' with
      | add a b iha ihb => rw [Polynomial.add_comp, map_add, map_add, map_add, iha, ihb]
      | monomial n r =>
        rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.mul_comp, Polynomial.C_comp,
          Polynomial.pow_comp, Polynomial.X_comp, map_mul, map_pow, map_add, hfromY_C, hfromY_X,
          hfromY_C, map_mul, map_pow, hfromY_C, hfromY_X, map_mul, map_pow, haff_y g.1 g.2]
        have hr_fix : affSubst ((g.1 : GL (Fin 3) F) : Matrix (Fin 3) (Fin 3) F)
            (Polynomial.aeval (MvPolynomial.X 1) r) = Polynomial.aeval (MvPolynomial.X 1) r := by
          rw [← Polynomial.aeval_algHom_apply, haff_X1 g.1 g.2, ht0, map_zero, add_zero]
        rw [hr_fix, Polynomial.aeval_C, MvPolynomial.algebraMap_eq]
    have h1 := hcomp_from (toY P)
    rw [hfromY_toY P, hPinv g.1 g.2] at h1
    have h2 := congrArg toY h1
    rw [htoY_fromY] at h2
    exact h2
  obtain ⟨Q, hQ⟩ := univar_invariants_of_finAddSubgroup (R := Polynomial F) hp hU_H
    (toY P).natDegree (toY P) le_rfl hH_inv
  let A : Polynomial (Polynomial F) :=
    Q.comp (Polynomial.X + Polynomial.C (K.L_H.comp (Polynomial.X ^ 2)))
  have hP_eq : P = K.embedZ A := by
    have hfrom_comp : fromY (Q.comp (K.L_H.map (algebraMap F (Polynomial F)))) = K.embedZ A := by
      have hfrom_LH : fromY (K.L_H.map (algebraMap F (Polynomial F))) =
          K.embedZ (Polynomial.X + Polynomial.C (K.L_H.comp (Polynomial.X ^ 2))) := by
        rw [map_add, K.embedZ_X, K.embedZ_C, Polynomial.aeval_comp]
        simp only [map_pow, Polynomial.aeval_X]
        rw [add_comm, ← hLH_y]
        have hgen : ∀ L : Polynomial F, fromY (L.map (algebraMap F (Polynomial F))) =
            Polynomial.aeval y_mv L := fun L => by
          induction L using Polynomial.induction_on' with
          | add a b iha ihb =>
            rw [Polynomial.map_add, map_add fromY, map_add (Polynomial.aeval y_mv), iha, ihb]
          | monomial n c =>
            rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.map_mul, Polynomial.map_pow,
              Polynomial.map_C, Polynomial.map_X, map_mul, map_pow, hfromY_C, hfromY_X,
              map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X,
              Polynomial.algebraMap_eq, Polynomial.aeval_C, MvPolynomial.algebraMap_eq]
        exact hgen K.L_H
      have hfrom_all : ∀ R : Polynomial (Polynomial F),
          fromY (R.comp (K.L_H.map (algebraMap F (Polynomial F)))) =
          K.embedZ (R.comp (Polynomial.X + Polynomial.C (K.L_H.comp (Polynomial.X ^ 2)))) := fun R => by
        induction R using Polynomial.induction_on' with
        | add a b iha ihb =>
          rw [Polynomial.add_comp, Polynomial.add_comp, map_add fromY, map_add K.embedZ, iha, ihb]
        | monomial n r =>
          rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.mul_comp, Polynomial.C_comp,
            Polynomial.pow_comp, Polynomial.X_comp, Polynomial.mul_comp, Polynomial.C_comp,
            Polynomial.pow_comp, Polynomial.X_comp, map_mul, map_pow, hfromY_C, hfrom_LH,
            map_mul, map_pow, K.embedZ_C]
      exact hfrom_all Q
    rw [← hfromY_toY P, hQ]
    exact hfrom_comp
  refine ⟨A, hP_eq, fun v hv => ?_⟩
  rcases Finset.mem_image.mp hv with ⟨g, _, rfl⟩
  apply K.embedZ_injective
  rw [← haff_embedZ g.1 g.2 A, ← hP_eq, hPinv g.1 g.2]

/-! Part 6B: Modular Graded Presentation Helpers on `(K : Case3Setup F p) (S : K.JumpStage)` -/

lemma weighted_homog_geom_sum (W : ℕ) :
    ∀ r : ℕ, W * (∑ j ∈ Finset.range r, (W + 1) ^ j) + 1 = (W + 1) ^ r
  | 0 => by simp
  | r + 1 => by
    rw [Finset.sum_range_succ, mul_add, add_right_comm, weighted_homog_geom_sum W r, pow_succ]
    ring

def cswIdxX2 (s : ℕ) : Fin (s + 3) := ⟨0, by omega⟩
def cswIdxPhi (s : ℕ) : Fin (s + 3) := ⟨1, by omega⟩
def cswIdxN1 (s : ℕ) : Fin (s + 3) := ⟨2, by omega⟩
def cswIdxG {s : ℕ} (r : Fin s) : Fin (s + 3) := ⟨r.1 + 3, by omega⟩

lemma cswIdxG_injective (s : ℕ) : Function.Injective (@cswIdxG s) := fun r₁ r₂ h => by
  apply Fin.ext; have := congrArg Fin.val h; dsimp [cswIdxG] at this; omega

lemma fin_univ_split_s3 (s : ℕ) :
    (Finset.univ : Finset (Fin (s + 3))) =
      insert (cswIdxX2 s) (insert (cswIdxPhi s) (insert (cswIdxN1 s) (Finset.univ.image cswIdxG))) := by
  ext i
  simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_image, true_and, true_iff]
  by_cases h0 : i.1 = 0
  · exact Or.inl (Fin.ext h0)
  · by_cases h1 : i.1 = 1
    · exact Or.inr (Or.inl (Fin.ext h1))
    · by_cases h2 : i.1 = 2
      · exact Or.inr (Or.inr (Or.inl (Fin.ext h2)))
      · exact Or.inr (Or.inr (Or.inr ⟨⟨i.1 - 3, by omega⟩, Fin.ext (by dsimp [cswIdxG]; omega)⟩))

lemma fin_sum_s3 {M : Type*} [AddCommMonoid M] (s : ℕ) (f : Fin (s + 3) → M) :
    ∑ i : Fin (s + 3), f i =
      f (cswIdxX2 s) + f (cswIdxPhi s) + f (cswIdxN1 s) + ∑ r : Fin s, f (cswIdxG r) := by
  rw [fin_univ_split_s3 s]
  have hnot0 : cswIdxX2 s ∉ insert (cswIdxPhi s) (insert (cswIdxN1 s) (Finset.univ.image cswIdxG)) := by
    simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and, not_or, not_exists]
    refine ⟨by intro h; have := congrArg Fin.val h; simp [cswIdxX2, cswIdxPhi] at this,
      by intro h; have := congrArg Fin.val h; simp [cswIdxX2, cswIdxN1] at this,
      fun r h => by have := congrArg Fin.val h; simp [cswIdxX2, cswIdxG] at this⟩
  have hnot1 : cswIdxPhi s ∉ insert (cswIdxN1 s) (Finset.univ.image cswIdxG) := by
    simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and, not_or, not_exists]
    refine ⟨by intro h; have := congrArg Fin.val h; simp [cswIdxPhi, cswIdxN1] at this,
      fun r h => by have := congrArg Fin.val h; simp [cswIdxPhi, cswIdxG] at this⟩
  have hnot2 : cswIdxN1 s ∉ Finset.univ.image cswIdxG := by
    simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
    exact fun r h => by have := congrArg Fin.val h; simp [cswIdxN1, cswIdxG] at this
  rw [Finset.sum_insert hnot0, Finset.sum_insert hnot1, Finset.sum_insert hnot2,
    Finset.sum_image (fun a _ b _ h => cswIdxG_injective s h)]
  abel

lemma fin_prod_s3 {M : Type*} [CommMonoid M] (s : ℕ) (f : Fin (s + 3) → M) :
    ∏ i : Fin (s + 3), f i =
      f (cswIdxX2 s) * f (cswIdxPhi s) * f (cswIdxN1 s) * ∏ r : Fin s, f (cswIdxG r) := by
  rw [fin_univ_split_s3 s]
  have hnot0 : cswIdxX2 s ∉ insert (cswIdxPhi s) (insert (cswIdxN1 s) (Finset.univ.image cswIdxG)) := by
    simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and, not_or, not_exists]
    refine ⟨by intro h; have := congrArg Fin.val h; simp [cswIdxX2, cswIdxPhi] at this,
      by intro h; have := congrArg Fin.val h; simp [cswIdxX2, cswIdxN1] at this,
      fun r h => by have := congrArg Fin.val h; simp [cswIdxX2, cswIdxG] at this⟩
  have hnot1 : cswIdxPhi s ∉ insert (cswIdxN1 s) (Finset.univ.image cswIdxG) := by
    simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and, not_or, not_exists]
    refine ⟨by intro h; have := congrArg Fin.val h; simp [cswIdxPhi, cswIdxN1] at this,
      fun r h => by have := congrArg Fin.val h; simp [cswIdxPhi, cswIdxG] at this⟩
  have hnot2 : cswIdxN1 s ∉ Finset.univ.image cswIdxG := by
    simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
    exact fun r h => by have := congrArg Fin.val h; simp [cswIdxN1, cswIdxG] at this
  rw [Finset.prod_insert hnot0, Finset.prod_insert hnot1, Finset.prod_insert hnot2,
    Finset.prod_image (fun a _ b _ h => cswIdxG_injective s h)]
  ac_rfl

def cswWt {p : ℕ} (K : Case3Setup F p) (S : K.JumpStage) (i : Fin (S.s + 3)) : ℕ :=
  if h0 : i.1 = 0 then 1
  else if h1 : i.1 = 1 then p ^ K.m
  else if h2 : i.1 = 2 then p ^ (K.k + K.m)
  else S.D_gen ⟨i.1 - 3, by omega⟩

lemma cswWt_X2 {p : ℕ} (K : Case3Setup F p) (S : K.JumpStage) :
    cswWt K S (cswIdxX2 S.s) = 1 := rfl
lemma cswWt_Phi {p : ℕ} (K : Case3Setup F p) (S : K.JumpStage) :
    cswWt K S (cswIdxPhi S.s) = p ^ K.m := rfl
lemma cswWt_N1 {p : ℕ} (K : Case3Setup F p) (S : K.JumpStage) :
    cswWt K S (cswIdxN1 S.s) = p ^ (K.k + K.m) := rfl
lemma cswWt_G {p : ℕ} (K : Case3Setup F p) (S : K.JumpStage) (r : Fin S.s) :
    cswWt K S (cswIdxG r) = S.D_gen r := by
  have h0 : (cswIdxG r).1 ≠ 0 := by simp [cswIdxG]
  have h1 : (cswIdxG r).1 ≠ 1 := by simp [cswIdxG]
  have h2 : (cswIdxG r).1 ≠ 2 := by simp [cswIdxG]
  simp only [cswWt, h0, h1, h2, ↓reduceDIte]
  have hfin : (⟨(cswIdxG r).1 - 3, by simp [cswIdxG]⟩ : Fin S.s) = r := Fin.ext (by simp [cswIdxG])
  rw [hfin]

def cswGen {p : ℕ} (K : Case3Setup F p) (S : K.JumpStage) (i : Fin (S.s + 3)) :
    MvPolynomial (Fin 3) F :=
  if h0 : i.1 = 0 then MvPolynomial.X 2
  else if h1 : i.1 = 1 then homog (p ^ K.m) (K.embedZ K.φ_Z)
  else if h2 : i.1 = 2 then homog (p ^ (K.k + K.m)) (K.embedZ K.N₁)
  else homog (S.D_gen ⟨i.1 - 3, by omega⟩) (K.embedZ (S.G_gen ⟨i.1 - 3, by omega⟩))

lemma cswGen_X2 {p : ℕ} (K : Case3Setup F p) (S : K.JumpStage) :
    cswGen K S (cswIdxX2 S.s) = MvPolynomial.X 2 := rfl
lemma cswGen_Phi {p : ℕ} (K : Case3Setup F p) (S : K.JumpStage) :
    cswGen K S (cswIdxPhi S.s) = homog (p ^ K.m) (K.embedZ K.φ_Z) := rfl
lemma cswGen_N1 {p : ℕ} (K : Case3Setup F p) (S : K.JumpStage) :
    cswGen K S (cswIdxN1 S.s) = homog (p ^ (K.k + K.m)) (K.embedZ K.N₁) := rfl
lemma cswGen_G {p : ℕ} (K : Case3Setup F p) (S : K.JumpStage) (r : Fin S.s) :
    cswGen K S (cswIdxG r) = homog (S.D_gen r) (K.embedZ (S.G_gen r)) := by
  have h0 : (cswIdxG r).1 ≠ 0 := by simp [cswIdxG]
  have h1 : (cswIdxG r).1 ≠ 1 := by simp [cswIdxG]
  have h2 : (cswIdxG r).1 ≠ 2 := by simp [cswIdxG]
  simp only [cswGen, h0, h1, h2, ↓reduceDIte]
  have hfin : (⟨(cswIdxG r).1 - 3, by simp [cswIdxG]⟩ : Fin S.s) = r := Fin.ext (by simp [cswIdxG])
  rw [hfin]

def cswPhiMv {p : ℕ} (K : Case3Setup F p) (S : K.JumpStage) :
    MvPolynomial (Fin (S.s + 3)) F →ₐ[F] MvPolynomial (Fin 3) F :=
  MvPolynomial.aeval (cswGen K S)

lemma csw_φ_wdeg {p : ℕ} (K : Case3Setup F p) : K.wdeg K.φ_Z = p ^ K.m := by
  rw [Case3Setup.φ_Z, K.wdeg_C, K.f_natDegree]

lemma csw_φ_top {p : ℕ} (K : Case3Setup F p) :
    MvPolynomial.homogeneousComponent (p ^ K.m) (K.embedZ K.φ_Z) =
      MvPolynomial.X 1 ^ (p ^ K.m) := by
  rw [Case3Setup.φ_Z, K.embedZ_C]
  have h := (Case3Setup.totalDegree_aeval_X (F := F) (1 : Fin 2) K.f).2 K.f_monic.ne_zero
  have hC1 : (MvPolynomial.C (1 : F) : MvPolynomial (Fin 2) F) = 1 := MvPolynomial.C.map_one
  rw [K.f_natDegree, K.f_monic.leadingCoeff, hC1, one_mul] at h
  exact h

lemma cswGen_isHomogeneous {p : ℕ} [CharP F p] (K : Case3Setup F p) (S : K.JumpStage)
    (i : Fin (S.s + 3)) : (cswGen K S i).IsHomogeneous (cswWt K S i) := by
  dsimp only [cswGen, cswWt]
  split_ifs
  · exact MvPolynomial.isHomogeneous_X F 2
  · exact homog_isHomogeneous (by rw [(K.embedZ_totalDegree_and_top _).1, csw_φ_wdeg])
  · exact homog_isHomogeneous (by rw [(K.embedZ_totalDegree_and_top _).1, K.wdeg_N₁])
  · exact homog_isHomogeneous (by rw [(K.embedZ_totalDegree_and_top _).1, S.hG_wdeg _])

lemma csw_monomial_wh {p : ℕ} (K : Case3Setup F p) (S : K.JumpStage)
    (e : Fin (S.s + 3) →₀ ℕ) (c : F) :
    (MvPolynomial.monomial e c).IsWeightedHomogeneous (cswWt K S) (Finsupp.weight (cswWt K S) e) := by
  intro d hd
  have hde : d = e := by
    by_contra hne'
    rw [MvPolynomial.coeff_monomial] at hd
    simp [Ne.symm hne'] at hd
  subst hde; rfl

lemma csw_weight_eval {p : ℕ} (K : Case3Setup F p) (S : K.JumpStage)
    (e : Fin (S.s + 3) →₀ ℕ) :
    Finsupp.weight (cswWt K S) e =
      e (cswIdxX2 S.s) + e (cswIdxPhi S.s) * p ^ K.m +
      e (cswIdxN1 S.s) * p ^ (K.k + K.m) + ∑ r : Fin S.s, e (cswIdxG r) * S.D_gen r := by
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp), fin_sum_s3 S.s]
  simp only [smul_eq_mul, cswWt_X2, cswWt_Phi, cswWt_N1, cswWt_G, mul_one]

lemma csw_weight_single {σ : Type*} (w : σ → ℕ) (i : σ) (n : ℕ) :
    Finsupp.weight w (Finsupp.single i n) = n * w i := by
  rw [Finsupp.weight_apply, Finsupp.sum_single_index (by simp), smul_eq_mul]

lemma cswPhiMv_isHomogeneous {p : ℕ} [CharP F p] (K : Case3Setup F p) (S : K.JumpStage)
    {W : ℕ} {Q : MvPolynomial (Fin (S.s + 3)) F}
    (hQ : Q.IsWeightedHomogeneous (cswWt K S) W) :
    (cswPhiMv K S Q).IsHomogeneous W := by
  rw [Q.as_sum, map_sum]
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun e he => ?_
  have heW : Finsupp.weight (cswWt K S) e = W := hQ (MvPolynomial.mem_support_iff.mp he)
  rw [MvPolynomial.monomial_eq, map_mul, cswPhiMv, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq,
    Finsupp.prod_fintype _ _ (fun _ => pow_zero _), map_prod]
  have hprod : (∏ i : Fin (S.s + 3), cswGen K S i ^ e i).IsHomogeneous
      (∑ i : Fin (S.s + 3), e i * cswWt K S i) := by
    have hsub : ∀ s : Finset (Fin (S.s + 3)),
        (∏ i ∈ s, cswGen K S i ^ e i).IsHomogeneous (∑ i ∈ s, e i * cswWt K S i) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simpa using MvPolynomial.isHomogeneous_one (Fin 3) F
      | insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.sum_insert ha, mul_comm (e a) (cswWt K S a)]
        exact ((cswGen_isHomogeneous K S a).pow (e a)).mul ih
    exact hsub Finset.univ
  have hwt_sum : ∑ i : Fin (S.s + 3), e i * cswWt K S i = W := by
    rw [← heW, Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp)]
    refine Finset.sum_congr rfl fun i _ => by simp [smul_eq_mul]
  rw [hwt_sum] at hprod
  have hcm := (MvPolynomial.isHomogeneous_C (Fin 3) (Q.coeff e)).mul hprod
  rw [zero_add] at hcm
  have hprod_eq : ∏ x : Fin (S.s + 3), (MvPolynomial.aeval (R := F) (cswGen K S)) (MvPolynomial.X x ^ e x) =
      ∏ i : Fin (S.s + 3), cswGen K S i ^ e i :=
    Finset.prod_congr rfl fun i _ => by rw [map_pow, MvPolynomial.aeval_X]
  rw [hprod_eq]
  exact hcm

lemma csw_surj_monomial {p : ℕ} [CharP F p] (K : Case3Setup F p) (S : K.JumpStage)
    (a₀ : ℕ) (α : Fin S.s → ℕ) :
    let M : Polynomial (Polynomial F) := K.φ_Z ^ a₀ * ∏ r : Fin S.s, S.G_gen r ^ α r
    let dM : ℕ := a₀ * p ^ K.m + ∑ r : Fin S.s, α r * S.D_gen r
    let Q_M : MvPolynomial (Fin (S.s + 3)) F :=
      MvPolynomial.X (cswIdxPhi S.s) ^ a₀ * ∏ r : Fin S.s, MvPolynomial.X (cswIdxG r) ^ α r
    K.IsInv M ∧ (M.coeff 0).Monic ∧ (M.coeff 0).natDegree = dM ∧ K.wdeg M = dM ∧
      Q_M.IsWeightedHomogeneous (cswWt K S) dM ∧
      cswPhiMv K S Q_M = homog dM (K.embedZ M) := by
  classical
  intro M dM Q_M
  have hM_inv : K.IsInv M := by
    refine K.isInv_mul (K.isInv_pow K.φ_Z_isInv a₀) ?_
    have hsub : ∀ s : Finset (Fin S.s), K.IsInv (∏ r ∈ s, S.G_gen r ^ α r) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simpa using K.isInv_one
      | insert a s ha ih =>
        rw [Finset.prod_insert ha]
        exact K.isInv_mul (K.isInv_pow (S.hG_inv a) (α a)) ih
    exact hsub Finset.univ
  have hM_coeff0 : M.coeff 0 = K.f ^ a₀ * ∏ r : Fin S.s, (S.G_gen r).coeff 0 ^ α r := by
    dsimp only [M]
    rw [Polynomial.mul_coeff_zero]
    have hφ0 : (K.φ_Z ^ a₀).coeff 0 = K.f ^ a₀ := by
      dsimp [Case3Setup.φ_Z]; rw [← map_pow, Polynomial.coeff_C_zero]
    have hprod0 : ∀ s : Finset (Fin S.s),
        (∏ r ∈ s, S.G_gen r ^ α r).coeff 0 = ∏ r ∈ s, (S.G_gen r).coeff 0 ^ α r := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.prod_insert ha, Polynomial.mul_coeff_zero, ih]
        congr 1
        induction α a with
        | zero => simp
        | succ n ihn => rw [pow_succ, pow_succ, Polynomial.mul_coeff_zero, ihn]
    rw [hφ0, hprod0 Finset.univ]
  have hM0_monic : (M.coeff 0).Monic := by
    rw [hM_coeff0]
    exact (K.f_monic.pow a₀).mul
      (Polynomial.monic_prod_of_monic _ _ fun r _ => (S.hG_coeff0_monic r).pow (α r))
  have hM0_deg : (M.coeff 0).natDegree = dM := by
    rw [hM_coeff0,
      Polynomial.natDegree_mul (K.f_monic.pow a₀).ne_zero
        (Polynomial.monic_prod_of_monic _ _ fun r _ => (S.hG_coeff0_monic r).pow (α r)).ne_zero,
      Polynomial.natDegree_pow, K.f_natDegree,
      Polynomial.natDegree_prod_of_monic _ _ fun r _ => (S.hG_coeff0_monic r).pow (α r)]
    simp only [Polynomial.natDegree_pow, S.hG_deg0, dM]
  have hM_wdeg : K.wdeg M = dM := by
    have hle : K.wdeg M ≤ dM := by
      dsimp only [M, dM]
      refine (K.wdeg_mul_le _ _).trans ?_
      refine (add_le_add (K.wdeg_pow_le _ a₀) (K.wdeg_prod_le _ _)).trans ?_
      rw [csw_φ_wdeg]
      exact Nat.add_le_add_left (Finset.sum_le_sum fun r _ =>
        (K.wdeg_pow_le _ (α r)).trans (by rw [S.hG_wdeg r])) _
    exact le_antisymm hle (by rw [← hM0_deg]; exact K.coeff_zero_natDegree_le_wdeg M)
  have hQM_w : Q_M.IsWeightedHomogeneous (cswWt K S) dM := by
    dsimp only [Q_M, dM]
    have h1 : (MvPolynomial.X (cswIdxPhi S.s) ^ a₀ : MvPolynomial (Fin (S.s + 3)) F).IsWeightedHomogeneous
        (cswWt K S) (a₀ * p ^ K.m) := by
      have h := (MvPolynomial.isWeightedHomogeneous_X F (cswWt K S) (cswIdxPhi S.s)).pow a₀
      rwa [cswWt_Phi, smul_eq_mul] at h
    have h2 : ∀ s : Finset (Fin S.s),
        (∏ r ∈ s, MvPolynomial.X (cswIdxG r) ^ α r : MvPolynomial (Fin (S.s + 3)) F).IsWeightedHomogeneous
          (cswWt K S) (∑ r ∈ s, α r * S.D_gen r) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simpa using MvPolynomial.isWeightedHomogeneous_one F (cswWt K S)
      | insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.sum_insert ha]
        have ha_wh : (MvPolynomial.X (cswIdxG a) ^ α a :
            MvPolynomial (Fin (S.s + 3)) F).IsWeightedHomogeneous (cswWt K S) (α a * S.D_gen a) := by
          have h := (MvPolynomial.isWeightedHomogeneous_X F (cswWt K S) (cswIdxG a)).pow (α a)
          rwa [cswWt_G, smul_eq_mul] at h
        exact ha_wh.mul ih
    exact h1.mul (h2 Finset.univ)
  have hQM_eval : cswPhiMv K S Q_M = homog dM (K.embedZ M) := by
    apply homog_eq_of_isHomogeneous (cswPhiMv_isHomogeneous K S hQM_w)
      (homog_isHomogeneous (by rw [(K.embedZ_totalDegree_and_top M).1, hM_wdeg]))
    rw [dehomog_homog]
    dsimp only [Q_M, M]
    rw [map_mul, map_pow, map_prod, map_mul, map_pow, map_prod,
      map_mul, map_pow, map_prod, cswPhiMv, MvPolynomial.aeval_X, cswGen_Phi, dehomog_homog]
    congr 1
    refine Finset.prod_congr rfl fun r _ => ?_
    rw [map_pow, map_pow, map_pow, MvPolynomial.aeval_X, cswGen_G, dehomog_homog]
  exact ⟨hM_inv, hM0_monic, hM0_deg, hM_wdeg, hQM_w, hQM_eval⟩

lemma csw_surj_embedZ {p : ℕ} [CharP F p] (K : Case3Setup F p) (S : K.JumpStage)
    (htm : S.t = K.m) :
    ∀ (D : ℕ) (A : Polynomial (Polynomial F)),
      K.IsInv A → K.wdeg A ≤ D →
      ∃ Q : MvPolynomial (Fin (S.s + 3)) F,
        Q.IsWeightedHomogeneous (cswWt K S) D ∧ cswPhiMv K S Q = homog D (K.embedZ A) := by
  classical
  intro D
  induction D using Nat.strong_induction_on with
  | ind D ihD =>
    have hinner : ∀ (meas : ℕ) (A : Polynomial (Polynomial F)),
        (if A.coeff 0 = 0 then 0 else (A.coeff 0).natDegree + 1) = meas →
        K.IsInv A → K.wdeg A ≤ D →
        ∃ Q : MvPolynomial (Fin (S.s + 3)) F,
          Q.IsWeightedHomogeneous (cswWt K S) D ∧ cswPhiMv K S Q = homog D (K.embedZ A) := by
      intro meas
      induction meas using Nat.strong_induction_on with
      | ind meas ihM =>
        intro A hmeas hA hAw
        by_cases hltD : K.wdeg A < D
        · obtain ⟨Q₁, hQ₁w, hQ₁eq⟩ := ihD (K.wdeg A) hltD A hA le_rfl
          let Q : MvPolynomial (Fin (S.s + 3)) F :=
            MvPolynomial.X (cswIdxX2 S.s) ^ (D - K.wdeg A) * Q₁
          have hX2w : (MvPolynomial.X (cswIdxX2 S.s) ^ (D - K.wdeg A) :
              MvPolynomial (Fin (S.s + 3)) F).IsWeightedHomogeneous (cswWt K S) (D - K.wdeg A) := by
            have h := (MvPolynomial.isWeightedHomogeneous_X F (cswWt K S) (cswIdxX2 S.s)).pow (D - K.wdeg A)
            rw [cswWt_X2, smul_eq_mul, mul_one] at h
            exact h
          have hQw : Q.IsWeightedHomogeneous (cswWt K S) D := by
            have hD_eq : (D - K.wdeg A) + K.wdeg A = D := by omega
            exact hD_eq ▸ hX2w.mul hQ₁w
          refine ⟨Q, hQw, ?_⟩
          dsimp only [Q]
          rw [map_mul, map_pow, cswPhiMv, MvPolynomial.aeval_X, cswGen_X2, ← cswPhiMv, hQ₁eq]
          have htot : (K.embedZ A).totalDegree = K.wdeg A := (K.embedZ_totalDegree_and_top A).1
          have hadd := homog_add_eq_X2_pow_mul (D := K.wdeg A) (k := D - K.wdeg A) (P := K.embedZ A)
            (le_of_eq htot)
          rw [show K.wdeg A + (D - K.wdeg A) = D by omega] at hadd
          exact hadd.symm
        · have hAw_eq : K.wdeg A = D := by omega
          by_cases hA0 : A.coeff 0 = 0
          · obtain ⟨A₁, hA₁inv, hAeq⟩ := K.N₁_dvd_of_coeff_zero hA hA0
            by_cases hA₁0 : A₁ = 0
            · subst hA₁0
              rw [mul_zero] at hAeq; subst hAeq
              exact ⟨0, MvPolynomial.isWeightedHomogeneous_zero _ _ _, by simp [homog]⟩
            · have hAw_split : D = p ^ (K.k + K.m) + K.wdeg A₁ := by
                rw [← hAw_eq, hAeq, K.wdeg_mul_eq K.N₁_monic.ne_zero hA₁0, K.wdeg_N₁]
              have hA₁lt : K.wdeg A₁ < D := by
                have hpos : 0 < p ^ (K.k + K.m) := pow_pos K.hp.pos _
                omega
              obtain ⟨Q₁, hQ₁w, hQ₁eq⟩ := ihD (K.wdeg A₁) hA₁lt A₁ hA₁inv le_rfl
              let Q : MvPolynomial (Fin (S.s + 3)) F := MvPolynomial.X (cswIdxN1 S.s) * Q₁
              have hQw : Q.IsWeightedHomogeneous (cswWt K S) D := by
                have hXN1 : (MvPolynomial.X (cswIdxN1 S.s) : MvPolynomial (Fin (S.s + 3)) F).IsWeightedHomogeneous
                    (cswWt K S) (p ^ (K.k + K.m)) := by
                  have h := MvPolynomial.isWeightedHomogeneous_X F (cswWt K S) (cswIdxN1 S.s)
                  rwa [cswWt_N1] at h
                exact hAw_split.symm ▸ hXN1.mul hQ₁w
              refine ⟨Q, hQw, ?_⟩
              dsimp only [Q]
              rw [map_mul, cswPhiMv, MvPolynomial.aeval_X, cswGen_N1, ← cswPhiMv, hQ₁eq]
              have hm := homog_mul (D₁ := p ^ (K.k + K.m)) (D₂ := K.wdeg A₁)
                (P := K.embedZ K.N₁) (Q := K.embedZ A₁)
                (by rw [(K.embedZ_totalDegree_and_top _).1, K.wdeg_N₁])
                (le_of_eq (K.embedZ_totalDegree_and_top _).1)
              rw [← hAw_split, ← map_mul, ← hAeq] at hm
              exact hm.symm
          · obtain ⟨a₀, α, _, hdeg0⟩ := S.deg_coeff_zero_mem_T htm hA hA0
            let M : Polynomial (Polynomial F) :=
              K.φ_Z ^ a₀ * ∏ r : Fin S.s, S.G_gen r ^ α r
            let dM : ℕ := a₀ * p ^ K.m + ∑ r : Fin S.s, α r * S.D_gen r
            let Q_M : MvPolynomial (Fin (S.s + 3)) F :=
              MvPolynomial.X (cswIdxPhi S.s) ^ a₀ * ∏ r : Fin S.s, MvPolynomial.X (cswIdxG r) ^ α r
            obtain ⟨hM_inv, hM0_monic, hM0_deg, hM_wdeg, hQM_w, hQM_eval⟩ :=
              csw_surj_monomial K S a₀ α
            have hM0_degA : (M.coeff 0).natDegree = (A.coeff 0).natDegree := hM0_deg.trans hdeg0.symm
            have hM_wdeg_le : dM ≤ D := by
              dsimp only [dM]; rw [← hdeg0, ← hAw_eq]; exact K.coeff_zero_natDegree_le_wdeg A
            let lc : F := (A.coeff 0).leadingCoeff
            let A' : Polynomial (Polynomial F) := A - Polynomial.C (Polynomial.C lc) * M
            have hA'_inv : K.IsInv A' := K.isInv_sub hA (K.isInv_mul (K.isInv_C_C lc) hM_inv)
            have hA'_wdeg : K.wdeg A' ≤ D := by
              refine (K.wdeg_sub_le _ _).trans (max_le hAw ?_)
              refine (K.wdeg_mul_le _ _).trans ?_
              rw [K.wdeg_C, Polynomial.natDegree_C, zero_add, hM_wdeg]
              exact hM_wdeg_le
            have hA'_meas_lt : (if A'.coeff 0 = 0 then 0 else (A'.coeff 0).natDegree + 1) < meas := by
              rw [← hmeas]
              simp only [hA0, ↓reduceIte]
              by_cases h0' : A'.coeff 0 = 0
              · simp [h0']
              · simp only [h0', ↓reduceIte]
                have hA'0_eq : A'.coeff 0 = A.coeff 0 - Polynomial.C lc * M.coeff 0 := by
                  change (A - Polynomial.C (Polynomial.C lc) * M).coeff 0 = _
                  rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul]
                have hle : (A'.coeff 0).natDegree ≤ (A.coeff 0).natDegree := by
                  rw [hA'0_eq]
                  refine (Polynomial.natDegree_sub_le _ _).trans (max_le le_rfl ?_)
                  exact (Polynomial.natDegree_C_mul_le _ _).trans (le_of_eq hM0_degA)
                have hne : (A'.coeff 0).natDegree ≠ (A.coeff 0).natDegree := by
                  intro heq
                  have hc0 : (A'.coeff 0).coeff (A.coeff 0).natDegree = 0 := by
                    rw [hA'0_eq, Polynomial.coeff_sub, Polynomial.coeff_C_mul, ← hM0_degA,
                      show (M.coeff 0).coeff (M.coeff 0).natDegree = 1 from hM0_monic.leadingCoeff,
                      mul_one, hM0_degA]
                    exact sub_self lc
                  rw [← heq] at hc0
                  exact Polynomial.leadingCoeff_ne_zero.mpr h0' hc0
                omega
            obtain ⟨Q', hQ'w, hQ'eq⟩ := ihM _ hA'_meas_lt A' rfl hA'_inv hA'_wdeg
            let Q : MvPolynomial (Fin (S.s + 3)) F :=
              Q' + MvPolynomial.C lc * MvPolynomial.X (cswIdxX2 S.s) ^ (D - dM) * Q_M
            have hterm_w : (MvPolynomial.C lc * MvPolynomial.X (cswIdxX2 S.s) ^ (D - dM) * Q_M).IsWeightedHomogeneous
                (cswWt K S) D := by
              have h1 : (MvPolynomial.C lc * MvPolynomial.X (cswIdxX2 S.s) ^ (D - dM) :
                  MvPolynomial (Fin (S.s + 3)) F).IsWeightedHomogeneous (cswWt K S) (D - dM) := by
                have hC := (MvPolynomial.isWeightedHomogeneous_C (cswWt K S) lc).mul
                  ((MvPolynomial.isWeightedHomogeneous_X F (cswWt K S) (cswIdxX2 S.s)).pow (D - dM))
                rw [zero_add, cswWt_X2, smul_eq_mul, mul_one] at hC
                exact hC
              have hD_eq : (D - dM) + dM = D := by omega
              have hQM_w' : Q_M.IsWeightedHomogeneous (cswWt K S) dM := hQM_w
              have hprod := h1.mul hQM_w'
              rw [hD_eq] at hprod
              exact hprod
            refine ⟨Q, hQ'w.add hterm_w, ?_⟩
            apply homog_eq_of_isHomogeneous (cswPhiMv_isHomogeneous K S (hQ'w.add hterm_w))
              (homog_isHomogeneous (by rw [(K.embedZ_totalDegree_and_top A).1]; exact hAw))
            rw [dehomog_homog]
            have hphi_Q : cswPhiMv K S (Q' + MvPolynomial.C lc * MvPolynomial.X (cswIdxX2 S.s) ^ (D - dM) * Q_M) =
                homog D (K.embedZ A') + MvPolynomial.C lc * (MvPolynomial.X 2 : MvPolynomial (Fin 3) F) ^ (D - dM) *
                  homog dM (K.embedZ M) := by
              rw [map_add, map_mul, map_mul, map_pow, cswPhiMv, MvPolynomial.aeval_C,
                MvPolynomial.algebraMap_eq, MvPolynomial.aeval_X, cswGen_X2, ← cswPhiMv, hQ'eq, hQM_eval]
            rw [hphi_Q, map_add, map_mul, map_mul, map_pow, dehomog_homog, dehomog_homog]
            have hdX2 : dehomog (MvPolynomial.X 2 : MvPolynomial (Fin 3) F) = 1 := by simp [dehomog]
            have hdC : dehomog (MvPolynomial.C lc : MvPolynomial (Fin 3) F) = MvPolynomial.C lc := by
              simp [dehomog]
            rw [hdX2, one_pow, mul_one, hdC]
            dsimp only [A']
            rw [map_sub, map_mul, K.embedZ_C, Polynomial.aeval_C, MvPolynomial.algebraMap_eq]
            ring
    exact fun A => hinner _ A rfl

lemma finsupp_finset_sum_apply {α β ι : Type*} [AddCommMonoid β] (s : Finset ι)
    (f : ι → α →₀ β) (a : α) : (∑ i ∈ s, f i) a = ∑ i ∈ s, f i a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih => rw [Finset.sum_insert hx, Finset.sum_insert hx, Finsupp.add_apply, ih]

lemma csw_red_mon {p : ℕ} (K : Case3Setup F p) (S : K.JumpStage)
    (Q_rel : Fin S.s → MvPolynomial (Fin (S.s + 3)) F)
    (hQ_rel_wh : ∀ r : Fin S.s,
      (Q_rel r).IsWeightedHomogeneous (cswWt K S) (S.q_jump r * S.D_gen r - 1))
    (B_rel : Fin S.s → MvPolynomial (Fin (S.s + 3)) F)
    (hB_def : ∀ r : Fin S.s, B_rel r =
      MvPolynomial.X (cswIdxG r) ^ (S.q_jump r) -
        MvPolynomial.X (cswIdxPhi S.s) ^ (S.rel_e0 r) *
          ∏ j : Fin S.s, MvPolynomial.X (cswIdxG j) ^ (S.rel_e r j) -
        MvPolynomial.X (cswIdxX2 S.s) * Q_rel r)
    (I : Ideal (MvPolynomial (Fin (S.s + 3)) F))
    (hB_mem_I : ∀ r : Fin S.s, B_rel r ∈ I)
    (W : ℕ) :
    ∀ (M : ℕ) (e : Fin (S.s + 3) →₀ ℕ),
      Finsupp.weight (cswWt K S) e = W → e (cswIdxX2 S.s) = 0 →
      (∑ r : Fin S.s, e (cswIdxG r) * (W + 1) ^ r.1) ≤ M →
      ∃ P₀ P₁ : MvPolynomial (Fin (S.s + 3)) F,
        MvPolynomial.monomial e (1 : F) - (P₀ + MvPolynomial.X (cswIdxX2 S.s) * P₁) ∈ I ∧
        P₀.IsWeightedHomogeneous (cswWt K S) W ∧
        (∀ e' ∈ P₀.support, e' (cswIdxX2 S.s) = 0 ∧ ∀ r : Fin S.s, e' (cswIdxG r) < S.q_jump r) ∧
        (W = 0 → P₁ = 0) ∧
        (1 ≤ W → P₁.IsWeightedHomogeneous (cswWt K S) (W - 1)) := by
  intro M
  induction M using Nat.strong_induction_on with
  | ind M ihM =>
    intro e heW he0 hμ
    by_cases hred : ∀ r : Fin S.s, e (cswIdxG r) < S.q_jump r
    · refine ⟨MvPolynomial.monomial e 1, 0, by simp [I.zero_mem],
        heW ▸ csw_monomial_wh K S e 1, ?_, fun _ => rfl,
        fun _ => MvPolynomial.isWeightedHomogeneous_zero _ _ _⟩
      intro e' he'
      have hde : e' = e := by
        by_contra hne'
        have h := MvPolynomial.mem_support_iff.mp he'
        rw [MvPolynomial.coeff_monomial] at h
        simp [Ne.symm hne'] at h
      subst hde
      exact ⟨he0, hred⟩
    · push Not at hred
      obtain ⟨r, hr_ge⟩ := hred
      let W_r : ℕ := S.q_jump r * S.D_gen r
      have hWr_pos : 1 ≤ W_r := by
        have h1 := S.hq_gt1 r; have h2 := S.hG_Dpos r; dsimp [W_r]; nlinarith
      let e_rem : Fin (S.s + 3) →₀ ℕ := e - Finsupp.single (cswIdxG r) (S.q_jump r)
      have he_split : e = e_rem + Finsupp.single (cswIdxG r) (S.q_jump r) := by
        ext i
        simp only [e_rem, Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
        by_cases hi : cswIdxG r = i
        · subst hi; simp only [↓reduceIte]; omega
        · simp [hi]
      have hrem_W : Finsupp.weight (cswWt K S) e_rem + W_r = W := by
        have h := congrArg (Finsupp.weight (cswWt K S)) he_split
        rw [map_add, csw_weight_single, cswWt_G] at h
        exact h.symm.trans heW
      have hW_pos : 1 ≤ W := by omega
      let e_rhs : Fin (S.s + 3) →₀ ℕ :=
        Finsupp.single (cswIdxPhi S.s) (S.rel_e0 r) +
          ∑ j : Fin S.s, Finsupp.single (cswIdxG j) (S.rel_e r j)
      let e_new : Fin (S.s + 3) →₀ ℕ := e_rem + e_rhs
      have hmon_rel : MvPolynomial.monomial e (1 : F) =
          MvPolynomial.monomial e_rem 1 * B_rel r +
          MvPolynomial.monomial e_new 1 +
          MvPolynomial.X (cswIdxX2 S.s) * (MvPolynomial.monomial e_rem 1 * Q_rel r) := by
        have hpow_mon : (MvPolynomial.X (cswIdxG r) ^ (S.q_jump r) : MvPolynomial (Fin (S.s + 3)) F) =
            MvPolynomial.monomial (Finsupp.single (cswIdxG r) (S.q_jump r)) 1 :=
          MvPolynomial.X_pow_eq_monomial
        have hrhs_mon : MvPolynomial.X (cswIdxPhi S.s) ^ (S.rel_e0 r) *
            ∏ j : Fin S.s, MvPolynomial.X (cswIdxG j) ^ (S.rel_e r j) =
            MvPolynomial.monomial e_rhs (1 : F) := by
          have hprod_m : ∀ s : Finset (Fin S.s),
              (∏ j ∈ s, (MvPolynomial.X (cswIdxG j) ^ (S.rel_e r j) : MvPolynomial (Fin (S.s + 3)) F)) =
              MvPolynomial.monomial (∑ j ∈ s, Finsupp.single (cswIdxG j) (S.rel_e r j)) 1 := by
            intro s
            induction s using Finset.induction_on with
            | empty => simp [MvPolynomial.monomial_zero']
            | insert a s ha ih =>
              rw [Finset.prod_insert ha, Finset.sum_insert ha, ih,
                MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, one_mul]
          rw [MvPolynomial.X_pow_eq_monomial, hprod_m Finset.univ,
            MvPolynomial.monomial_mul_monomial, one_mul]
        have h1 : MvPolynomial.monomial e (1 : F) =
            MvPolynomial.monomial e_rem 1 * MvPolynomial.X (cswIdxG r) ^ (S.q_jump r) := by
          rw [hpow_mon, MvPolynomial.monomial_mul_monomial, one_mul, ← he_split]
        have h2 : MvPolynomial.monomial e_new (1 : F) =
            MvPolynomial.monomial e_rem 1 *
              (MvPolynomial.X (cswIdxPhi S.s) ^ (S.rel_e0 r) *
                ∏ j : Fin S.s, MvPolynomial.X (cswIdxG j) ^ (S.rel_e r j)) := by
          rw [hrhs_mon, MvPolynomial.monomial_mul_monomial, one_mul]
        rw [h1, h2, hB_def r]
        ring
      have he_new_W : Finsupp.weight (cswWt K S) e_new = W := by
        dsimp only [e_new, e_rhs]
        rw [map_add, map_add, map_sum, csw_weight_single, cswWt_Phi]
        have hsum_w : ∑ j : Fin S.s, Finsupp.weight (cswWt K S) (Finsupp.single (cswIdxG j) (S.rel_e r j)) =
            ∑ j : Fin S.s, S.rel_e r j * S.D_gen j := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [csw_weight_single, cswWt_G]
        rw [hsum_w, ← S.hrel_eq r]
        exact hrem_W
      have he_new_0 : e_new (cswIdxX2 S.s) = 0 := by
        dsimp only [e_new, e_rem, e_rhs]
        rw [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.add_apply, finsupp_finset_sum_apply,
          he0, Nat.zero_sub, zero_add]
        have h1 : (Finsupp.single (cswIdxPhi S.s) (S.rel_e0 r)) (cswIdxX2 S.s) = 0 := by
          rw [Finsupp.single_apply]
          simp [show cswIdxPhi S.s ≠ cswIdxX2 S.s by
            intro h; have := congrArg Fin.val h; simp [cswIdxPhi, cswIdxX2] at this]
        have h2 : ∑ j : Fin S.s, (Finsupp.single (cswIdxG j) (S.rel_e r j)) (cswIdxX2 S.s) = 0 :=
          Finset.sum_eq_zero fun j _ => by
            rw [Finsupp.single_apply]
            simp [show cswIdxG j ≠ cswIdxX2 S.s by
              intro h; have := congrArg Fin.val h; simp [cswIdxG, cswIdxX2] at this]
        rw [h1, h2, add_zero]
      have hμ_lt : (∑ j : Fin S.s, e_new (cswIdxG j) * (W + 1) ^ j.1) <
          (∑ j : Fin S.s, e (cswIdxG j) * (W + 1) ^ j.1) := by
        have he_new_G : ∀ j : Fin S.s,
            e_new (cswIdxG j) = (if j = r then e (cswIdxG r) - S.q_jump r else e (cswIdxG j)) + S.rel_e r j := by
          intro j
          dsimp only [e_new, e_rem, e_rhs]
          rw [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.add_apply, finsupp_finset_sum_apply]
          have hphi : (Finsupp.single (cswIdxPhi S.s) (S.rel_e0 r)) (cswIdxG j) = 0 := by
            rw [Finsupp.single_apply]
            simp [show cswIdxPhi S.s ≠ cswIdxG j by
              intro h; have := congrArg Fin.val h; simp [cswIdxPhi, cswIdxG] at this]
          have hsum_j : ∑ k : Fin S.s, (Finsupp.single (cswIdxG k) (S.rel_e r k)) (cswIdxG j) = S.rel_e r j := by
            rw [Finset.sum_eq_single j]
            · simp
            · intro k _ hkj
              rw [Finsupp.single_apply]
              simp [show cswIdxG k ≠ cswIdxG j from fun h => hkj (cswIdxG_injective S.s h)]
            · intro hnot; exact absurd (Finset.mem_univ j) hnot
          rw [hphi, zero_add, hsum_j]
          by_cases hjr : j = r
          · subst hjr; simp
          · have hne' : cswIdxG r ≠ cswIdxG j := fun h => hjr (cswIdxG_injective S.s h.symm)
            simp [hjr, hne']
        have hsum_new : ∑ j : Fin S.s, e_new (cswIdxG j) * (W + 1) ^ j.1 + S.q_jump r * (W + 1) ^ r.1 =
            ∑ j : Fin S.s, e (cswIdxG j) * (W + 1) ^ j.1 +
            ∑ j : Fin S.s, S.rel_e r j * (W + 1) ^ j.1 := by
          have h1 : ∑ j : Fin S.s, e_new (cswIdxG j) * (W + 1) ^ j.1 =
              (∑ j : Fin S.s, (if j = r then e (cswIdxG r) - S.q_jump r else e (cswIdxG j)) * (W + 1) ^ j.1) +
              ∑ j : Fin S.s, S.rel_e r j * (W + 1) ^ j.1 := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun j _ => by rw [he_new_G j, add_mul]
          rw [h1]
          have h2 : (∑ j : Fin S.s, (if j = r then e (cswIdxG r) - S.q_jump r else e (cswIdxG j)) * (W + 1) ^ j.1) +
              S.q_jump r * (W + 1) ^ r.1 = ∑ j : Fin S.s, e (cswIdxG j) * (W + 1) ^ j.1 := by
            conv_lhs => arg 1; rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r)]
            conv_rhs => rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r)]
            simp only [↓reduceIte]
            have herase : ∑ j ∈ Finset.univ.erase r,
                (if j = r then e (cswIdxG r) - S.q_jump r else e (cswIdxG j)) * (W + 1) ^ j.1 =
                ∑ j ∈ Finset.univ.erase r, e (cswIdxG j) * (W + 1) ^ j.1 :=
              Finset.sum_congr rfl fun j hj => by simp [(Finset.mem_erase.mp hj).1]
            rw [herase]
            have hsub : (e (cswIdxG r) - S.q_jump r) * (W + 1) ^ r.1 + S.q_jump r * (W + 1) ^ r.1 =
                e (cswIdxG r) * (W + 1) ^ r.1 := by
              rw [← add_mul, Nat.sub_add_cancel hr_ge]
            linarith
          linarith
        have hrel_bound_sum : ∑ j : Fin S.s, S.rel_e r j * (W + 1) ^ j.1 < (W + 1) ^ r.1 := by
          have hle_sum : ∑ j : Fin S.s, S.rel_e r j * (W + 1) ^ j.1 ≤
              ∑ j ∈ Finset.range r.1, W * (W + 1) ^ j := by
            have hfilt : ∑ j : Fin S.s, S.rel_e r j * (W + 1) ^ j.1 =
                ∑ j ∈ Finset.univ.filter (fun j : Fin S.s => j.1 < r.1), S.rel_e r j * (W + 1) ^ j.1 := by
              symm
              refine Finset.sum_subset (Finset.filter_subset _ _) fun j _ hj => ?_
              have hge : r.1 ≤ j.1 := by
                have := (Finset.mem_filter.not.mp hj); push Not at this
                exact this (Finset.mem_univ j)
              rw [S.hrel_lt r j hge, zero_mul]
            rw [hfilt]
            have hle_j : ∀ j : Fin S.s, S.rel_e r j ≤ W := fun j => by
              have hDj : 1 ≤ S.D_gen j := S.hG_Dpos j
              have h0 : S.rel_e r j ≤ S.rel_e r j * S.D_gen j := Nat.le_mul_of_pos_right _ hDj
              have h1 : S.rel_e r j * S.D_gen j ≤ ∑ k : Fin S.s, S.rel_e r k * S.D_gen k :=
                Finset.single_le_sum (f := fun k : Fin S.s => S.rel_e r k * S.D_gen k)
                  (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
              have h2 := S.hrel_eq r
              dsimp only [W_r] at hrem_W
              omega
            calc ∑ j ∈ Finset.univ.filter (fun j : Fin S.s => j.1 < r.1), S.rel_e r j * (W + 1) ^ j.1
                ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin S.s => j.1 < r.1), W * (W + 1) ^ j.1 :=
                  Finset.sum_le_sum fun j _ => Nat.mul_le_mul_right _ (hle_j j)
              _ = ∑ j ∈ Finset.range r.1, W * (W + 1) ^ j := by
                  refine Finset.sum_bij (fun j _ => j.1)
                    (fun j hj => Finset.mem_range.mpr (Finset.mem_filter.mp hj).2)
                    (fun a _ b _ h => Fin.ext h)
                    (fun n hn => ⟨⟨n, lt_trans (Finset.mem_range.mp hn) r.2⟩,
                      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hn⟩, rfl⟩)
                    (fun _ _ => rfl)
          rw [← Finset.mul_sum] at hle_sum
          have hgeom := weighted_homog_geom_sum W r.1
          omega
        have hq_ge1 : 1 * (W + 1) ^ r.1 ≤ S.q_jump r * (W + 1) ^ r.1 :=
          Nat.mul_le_mul_right _ (by have := S.hq_gt1 r; omega)
        omega
      obtain ⟨P₀, P₁', hmem', hP₀w, hP₀supp, _, hP₁'w⟩ :=
        ihM _ (lt_of_lt_of_le hμ_lt hμ) e_new he_new_W he_new_0 le_rfl
      let P₁ : MvPolynomial (Fin (S.s + 3)) F :=
        P₁' + MvPolynomial.monomial e_rem 1 * Q_rel r
      have hP₁w : P₁.IsWeightedHomogeneous (cswWt K S) (W - 1) := by
        refine (hP₁'w hW_pos).add ?_
        have hrem_wh := csw_monomial_wh K S e_rem (1 : F)
        have hQr_wh := hQ_rel_wh r
        rw [show W - 1 = Finsupp.weight (cswWt K S) e_rem + (S.q_jump r * S.D_gen r - 1) by
          dsimp [W_r] at hrem_W hWr_pos; omega]
        exact hrem_wh.mul hQr_wh
      refine ⟨P₀, P₁, ?_, hP₀w, hP₀supp, fun hW0 => by omega, fun _ => hP₁w⟩
      have hdiff_eq : MvPolynomial.monomial e (1 : F) - (P₀ + MvPolynomial.X (cswIdxX2 S.s) * P₁) =
          MvPolynomial.monomial e_rem 1 * B_rel r +
          (MvPolynomial.monomial e_new 1 - (P₀ + MvPolynomial.X (cswIdxX2 S.s) * P₁')) := by
        rw [hmon_rel]; dsimp only [P₁]; ring
      rw [hdiff_eq]
      exact I.add_mem (I.mul_mem_left _ (hB_mem_I r)) hmem'

lemma csw_red_poly {p : ℕ} (K : Case3Setup F p) (S : K.JumpStage)
    (Q_rel : Fin S.s → MvPolynomial (Fin (S.s + 3)) F)
    (hQ_rel_wh : ∀ r : Fin S.s,
      (Q_rel r).IsWeightedHomogeneous (cswWt K S) (S.q_jump r * S.D_gen r - 1))
    (B_rel : Fin S.s → MvPolynomial (Fin (S.s + 3)) F)
    (hB_def : ∀ r : Fin S.s, B_rel r =
      MvPolynomial.X (cswIdxG r) ^ (S.q_jump r) -
        MvPolynomial.X (cswIdxPhi S.s) ^ (S.rel_e0 r) *
          ∏ j : Fin S.s, MvPolynomial.X (cswIdxG j) ^ (S.rel_e r j) -
        MvPolynomial.X (cswIdxX2 S.s) * Q_rel r)
    (I : Ideal (MvPolynomial (Fin (S.s + 3)) F))
    (hB_mem_I : ∀ r : Fin S.s, B_rel r ∈ I)
    (W : ℕ) (P : MvPolynomial (Fin (S.s + 3)) F)
    (hPW : P.IsWeightedHomogeneous (cswWt K S) W) :
    ∃ P₀ P₁ : MvPolynomial (Fin (S.s + 3)) F,
      P - (P₀ + MvPolynomial.X (cswIdxX2 S.s) * P₁) ∈ I ∧
      P₀.IsWeightedHomogeneous (cswWt K S) W ∧
      (∀ e' ∈ P₀.support, e' (cswIdxX2 S.s) = 0 ∧ ∀ r : Fin S.s, e' (cswIdxG r) < S.q_jump r) ∧
      (W = 0 → P₁ = 0) ∧
      (1 ≤ W → P₁.IsWeightedHomogeneous (cswWt K S) (W - 1)) := by
  classical
  have hterm : ∀ e ∈ P.support, ∃ P₀ P₁ : MvPolynomial (Fin (S.s + 3)) F,
      MvPolynomial.monomial e (P.coeff e) - (P₀ + MvPolynomial.X (cswIdxX2 S.s) * P₁) ∈ I ∧
      P₀.IsWeightedHomogeneous (cswWt K S) W ∧
      (∀ e' ∈ P₀.support, e' (cswIdxX2 S.s) = 0 ∧ ∀ r : Fin S.s, e' (cswIdxG r) < S.q_jump r) ∧
      (W = 0 → P₁ = 0) ∧
      (1 ≤ W → P₁.IsWeightedHomogeneous (cswWt K S) (W - 1)) := by
    intro e he
    have heW : Finsupp.weight (cswWt K S) e = W := hPW (MvPolynomial.mem_support_iff.mp he)
    by_cases he0 : e (cswIdxX2 S.s) = 0
    · obtain ⟨P₀, P₁, hmem, hP₀w, hP₀supp, hW0, hP₁w⟩ :=
        csw_red_mon K S Q_rel hQ_rel_wh B_rel hB_def I hB_mem_I W _ e heW he0 le_rfl
      refine ⟨MvPolynomial.C (P.coeff e) * P₀, MvPolynomial.C (P.coeff e) * P₁, ?_,
        by have h := (MvPolynomial.isWeightedHomogeneous_C (cswWt K S) (P.coeff e)).mul hP₀w; rwa [zero_add] at h,
        fun e' he' => hP₀supp e' (by
          have hne' : (MvPolynomial.C (P.coeff e) * P₀).coeff e' ≠ 0 :=
            MvPolynomial.mem_support_iff.mp he'
          rw [MvPolynomial.coeff_C_mul] at hne'
          exact MvPolynomial.mem_support_iff.mpr (right_ne_zero_of_mul hne')),
        fun h0 => by rw [hW0 h0, mul_zero],
        fun h1 => by have h := (MvPolynomial.isWeightedHomogeneous_C (cswWt K S) (P.coeff e)).mul (hP₁w h1); rwa [zero_add] at h⟩
      have hmon_c : MvPolynomial.monomial e (P.coeff e) =
          MvPolynomial.C (P.coeff e) * MvPolynomial.monomial e 1 := by
        rw [MvPolynomial.C_mul_monomial, mul_one]
      have heq : MvPolynomial.monomial e (P.coeff e) -
          (MvPolynomial.C (P.coeff e) * P₀ + MvPolynomial.X (cswIdxX2 S.s) * (MvPolynomial.C (P.coeff e) * P₁)) =
          MvPolynomial.C (P.coeff e) * (MvPolynomial.monomial e 1 - (P₀ + MvPolynomial.X (cswIdxX2 S.s) * P₁)) := by
        rw [hmon_c]; ring
      rw [heq]
      exact I.mul_mem_left _ hmem
    · have he_ge1 : 1 ≤ e (cswIdxX2 S.s) := by omega
      have hW_ge1 : 1 ≤ W := by
        have := csw_weight_eval K S e; omega
      let e' : Fin (S.s + 3) →₀ ℕ := e - Finsupp.single (cswIdxX2 S.s) 1
      have he_split : e = Finsupp.single (cswIdxX2 S.s) 1 + e' := by
        ext i
        simp only [e', Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
        by_cases hi : cswIdxX2 S.s = i
        · subst hi; simp only [↓reduceIte]; omega
        · simp [hi]
      have he'_W : Finsupp.weight (cswWt K S) e' = W - 1 := by
        have h := congrArg (Finsupp.weight (cswWt K S)) he_split
        rw [map_add, csw_weight_single, cswWt_X2, one_mul] at h
        omega
      refine ⟨0, MvPolynomial.monomial e' (P.coeff e), ?_,
        MvPolynomial.isWeightedHomogeneous_zero _ _ _,
        fun _ h => by simp at h,
        fun h0 => by omega,
        fun _ => he'_W ▸ csw_monomial_wh K S e' (P.coeff e)⟩
      have hmul : MvPolynomial.X (cswIdxX2 S.s) * MvPolynomial.monomial e' (P.coeff e) =
          MvPolynomial.monomial e (P.coeff e) := by
        rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul, ← he_split]
      rw [zero_add, hmul, sub_self]
      exact I.zero_mem
  have hsum_rec : ∀ s : Finset (Fin (S.s + 3) →₀ ℕ), s ⊆ P.support →
      ∃ P₀ P₁ : MvPolynomial (Fin (S.s + 3)) F,
        (∑ e ∈ s, MvPolynomial.monomial e (P.coeff e)) - (P₀ + MvPolynomial.X (cswIdxX2 S.s) * P₁) ∈ I ∧
        P₀.IsWeightedHomogeneous (cswWt K S) W ∧
        (∀ e' ∈ P₀.support, e' (cswIdxX2 S.s) = 0 ∧ ∀ r : Fin S.s, e' (cswIdxG r) < S.q_jump r) ∧
        (W = 0 → P₁ = 0) ∧
        (1 ≤ W → P₁.IsWeightedHomogeneous (cswWt K S) (W - 1)) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro _
      exact ⟨0, 0, by simp [I.zero_mem], MvPolynomial.isWeightedHomogeneous_zero _ _ _,
        fun _ h => by simp at h, fun _ => rfl,
        fun _ => MvPolynomial.isWeightedHomogeneous_zero _ _ _⟩
    | insert a s ha ih =>
      intro hsub
      obtain ⟨P₀a, P₁a, hma, hwa, hsa, h0a, h1a⟩ :=
        hterm a (hsub (Finset.mem_insert_self a s))
      obtain ⟨P₀s, P₁s, hms, hws, hss, h0s, h1s⟩ :=
        ih (fun x hx => hsub (Finset.mem_insert_of_mem hx))
      refine ⟨P₀a + P₀s, P₁a + P₁s, ?_, hwa.add hws, ?_,
        fun h0 => by rw [h0a h0, h0s h0, add_zero],
        fun h1 => (h1a h1).add (h1s h1)⟩
      · rw [Finset.sum_insert ha]
        have heq : MvPolynomial.monomial a (P.coeff a) +
            (∑ e ∈ s, MvPolynomial.monomial e (P.coeff e)) -
            (P₀a + P₀s + MvPolynomial.X (cswIdxX2 S.s) * (P₁a + P₁s)) =
            (MvPolynomial.monomial a (P.coeff a) - (P₀a + MvPolynomial.X (cswIdxX2 S.s) * P₁a)) +
            ((∑ e ∈ s, MvPolynomial.monomial e (P.coeff e)) - (P₀s + MvPolynomial.X (cswIdxX2 S.s) * P₁s)) := by
          ring
        rw [heq]
        exact I.add_mem hma hms
      · intro e' he'
        have hne' : (P₀a + P₀s).coeff e' ≠ 0 := MvPolynomial.mem_support_iff.mp he'
        rw [mv_coeff_add] at hne'
        by_cases ha' : P₀a.coeff e' ≠ 0
        · exact hsa e' (MvPolynomial.mem_support_iff.mpr ha')
        · push Not at ha'
          have hs' : P₀s.coeff e' ≠ 0 := by simpa [ha'] using hne'
          exact hss e' (MvPolynomial.mem_support_iff.mpr hs')
  obtain ⟨P₀, P₁, hmem, hP₀w, hP₀supp, hW0, hP₁w⟩ := hsum_rec P.support (Finset.Subset.refl _)
  rw [← P.as_sum] at hmem
  exact ⟨P₀, P₁, hmem, hP₀w, hP₀supp, hW0, hP₁w⟩

lemma csw_P0_eq_zero {p : ℕ} [CharP F p] (K : Case3Setup F p) (S : K.JumpStage)
    {W : ℕ} {P₀ : MvPolynomial (Fin (S.s + 3)) F}
    (hP₀w : P₀.IsWeightedHomogeneous (cswWt K S) W)
    (hP₀supp : ∀ e ∈ P₀.support, e (cswIdxX2 S.s) = 0 ∧ ∀ r : Fin S.s, e (cswIdxG r) < S.q_jump r)
    (hev0 : evalX2Zero (cswPhiMv K S P₀) = 0) :
    P₀ = 0 := by
  classical
  let H_N : MvPolynomial (Fin 2) F :=
    MvPolynomial.homogeneousComponent (p ^ (K.k + K.m)) (K.embedZ K.N₁)
  let T_N : Polynomial (Polynomial F) := mv2ToPolyPoly H_N
  have hTN_deg : T_N.natDegree = p ^ (K.k + K.m) := K.mv2ToPolyPoly_N₁_top_deg
  have hTN_ne : T_N ≠ 0 := by
    intro h0
    rw [h0, Polynomial.natDegree_zero] at hTN_deg
    exact (pow_ne_zero (K.k + K.m) K.hp.ne_zero) hTN_deg.symm
  let degX1 : (Fin (S.s + 3) →₀ ℕ) → ℕ := fun e =>
    e (cswIdxPhi S.s) * p ^ K.m + ∑ r : Fin S.s, e (cswIdxG r) * S.D_gen r
  have hmv_sum : mv2ToPolyPoly (evalX2Zero (cswPhiMv K S P₀)) =
      ∑ e ∈ P₀.support,
        Polynomial.C (Polynomial.C (P₀.coeff e) * Polynomial.X ^ degX1 e) *
          T_N ^ e (cswIdxN1 S.s) := by
    conv_lhs => rw [P₀.as_sum, map_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun e he => ?_
    have he0 : e (cswIdxX2 S.s) = 0 := (hP₀supp e he).1
    rw [MvPolynomial.monomial_eq, map_mul, cswPhiMv, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq,
      Finsupp.prod_fintype _ _ (fun _ => pow_zero _), map_prod, map_mul, map_prod,
      fin_prod_s3 S.s]
    have hev_C : evalX2Zero (MvPolynomial.C (P₀.coeff e) : MvPolynomial (Fin 3) F) =
        MvPolynomial.C (P₀.coeff e) := by simp [evalX2Zero]
    have hev_X2 : evalX2Zero ((MvPolynomial.aeval (R := F) (cswGen K S)) (MvPolynomial.X (cswIdxX2 S.s) ^ e (cswIdxX2 S.s))) = 1 := by
      rw [he0, pow_zero, map_one, map_one]
    have hev_Phi : evalX2Zero ((MvPolynomial.aeval (R := F) (cswGen K S)) (MvPolynomial.X (cswIdxPhi S.s) ^ e (cswIdxPhi S.s))) =
        MvPolynomial.X 1 ^ (e (cswIdxPhi S.s) * p ^ K.m) := by
      rw [map_pow, MvPolynomial.aeval_X, cswGen_Phi, map_pow,
        evalX2Zero_homog (by rw [(K.embedZ_totalDegree_and_top _).1, csw_φ_wdeg]),
        csw_φ_top, ← pow_mul, mul_comm (p ^ K.m)]
    have hev_N1 : evalX2Zero ((MvPolynomial.aeval (R := F) (cswGen K S)) (MvPolynomial.X (cswIdxN1 S.s) ^ e (cswIdxN1 S.s))) =
        H_N ^ e (cswIdxN1 S.s) := by
      rw [map_pow, MvPolynomial.aeval_X, cswGen_N1, map_pow,
        evalX2Zero_homog (by rw [(K.embedZ_totalDegree_and_top _).1, K.wdeg_N₁])]
    have hev_Gprod : ∏ r : Fin S.s, evalX2Zero ((MvPolynomial.aeval (R := F) (cswGen K S)) (MvPolynomial.X (cswIdxG r) ^ e (cswIdxG r))) =
        MvPolynomial.X 1 ^ (∑ r : Fin S.s, e (cswIdxG r) * S.D_gen r) := by
      have ht : ∀ r : Fin S.s,
          evalX2Zero ((MvPolynomial.aeval (R := F) (cswGen K S)) (MvPolynomial.X (cswIdxG r) ^ e (cswIdxG r))) =
          MvPolynomial.X 1 ^ (e (cswIdxG r) * S.D_gen r) := fun r => by
        rw [map_pow, MvPolynomial.aeval_X, cswGen_G, map_pow,
          evalX2Zero_homog (by rw [(K.embedZ_totalDegree_and_top _).1, S.hG_wdeg r]),
          S.hG_top r, ← pow_mul, mul_comm (S.D_gen r)]
      rw [Finset.prod_congr rfl fun r _ => ht r, Finset.prod_pow_eq_pow_sum]
    rw [hev_C, hev_X2, one_mul, hev_Phi, hev_N1, hev_Gprod]
    have hC_mv : mv2ToPolyPoly (MvPolynomial.C (P₀.coeff e) : MvPolynomial (Fin 2) F) =
        Polynomial.C (Polynomial.C (P₀.coeff e)) := by
      change mv2ToPolyPoly (algebraMap F (MvPolynomial (Fin 2) F) _) = _
      rw [mv2ToPolyPoly.commutes]; rfl
    have hX1_pow : ∀ k : ℕ, mv2ToPolyPoly ((MvPolynomial.X 1 : MvPolynomial (Fin 2) F) ^ k) =
        Polynomial.C (Polynomial.X ^ k) := fun k => by
      rw [map_pow, mv2ToPolyPoly_X1, ← Polynomial.C_pow]
    rw [map_mul, map_mul, map_mul, hC_mv, hX1_pow, hX1_pow, map_pow (f := mv2ToPolyPoly) H_N]
    dsimp only [degX1, T_N]
    rw [pow_add, map_mul, map_mul]
    ring
  rw [hev0, map_zero] at hmv_sum
  have hN1_inj : ∀ e₁ ∈ P₀.support, ∀ e₂ ∈ P₀.support,
      e₁ (cswIdxN1 S.s) = e₂ (cswIdxN1 S.s) → e₁ = e₂ := by
    intro e₁ he₁ e₂ he₂ hN1eq
    have hW1 : Finsupp.weight (cswWt K S) e₁ = W := hP₀w (MvPolynomial.mem_support_iff.mp he₁)
    have hW2 : Finsupp.weight (cswWt K S) e₂ = W := hP₀w (MvPolynomial.mem_support_iff.mp he₂)
    have h10 := (hP₀supp e₁ he₁).1
    have h20 := (hP₀supp e₂ he₂).1
    have hdeg_eq : degX1 e₁ = degX1 e₂ := by
      have hw1 := csw_weight_eval K S e₁; have hw2 := csw_weight_eval K S e₂
      rw [hN1eq] at hw1
      dsimp only [degX1]
      omega
    obtain ⟨hphi_eq, hG_eq⟩ := S.mixed_radix_unique
      (hP₀supp e₁ he₁).2 (hP₀supp e₂ he₂).2 hdeg_eq
    ext i
    by_cases h0 : i.1 = 0
    · have hi : i = cswIdxX2 S.s := Fin.ext h0; rw [hi, h10, h20]
    · by_cases h1 : i.1 = 1
      · have hi : i = cswIdxPhi S.s := Fin.ext h1; rw [hi, hphi_eq]
      · by_cases h2 : i.1 = 2
        · have hi : i = cswIdxN1 S.s := Fin.ext h2; rw [hi, hN1eq]
        · let r : Fin S.s := ⟨i.1 - 3, by omega⟩
          have hi : i = cswIdxG r := Fin.ext (by dsimp [cswIdxG, r]; omega)
          rw [hi]
          exact congrFun hG_eq r
  by_contra hP₀ne
  have hsupp_ne : P₀.support.Nonempty := MvPolynomial.support_nonempty.mpr hP₀ne
  obtain ⟨e_max, he_max, hmax_eq⟩ := Finset.exists_mem_eq_sup P₀.support hsupp_ne
    (fun e => e (cswIdxN1 S.s))
  let d_max : ℕ := e_max (cswIdxN1 S.s) * p ^ (K.k + K.m)
  have hterm_deg : ∀ e ∈ P₀.support,
      (Polynomial.C (Polynomial.C (P₀.coeff e) * Polynomial.X ^ degX1 e) *
        T_N ^ e (cswIdxN1 S.s)).natDegree = e (cswIdxN1 S.s) * p ^ (K.k + K.m) := fun e he => by
    have hc_ne : Polynomial.C (P₀.coeff e) * Polynomial.X ^ degX1 e ≠ 0 :=
      mul_ne_zero (Polynomial.C_ne_zero.mpr (MvPolynomial.mem_support_iff.mp he))
        (pow_ne_zero _ Polynomial.X_ne_zero)
    rw [Polynomial.natDegree_C_mul hc_ne, Polynomial.natDegree_pow, hTN_deg]
  have hcoeff0 := congrArg (fun T : Polynomial (Polynomial F) => T.coeff d_max) hmv_sum
  rw [Polynomial.coeff_zero, coeff_finset_sum, Finset.sum_eq_single e_max] at hcoeff0
  · have hc_ne : Polynomial.C (P₀.coeff e_max) * Polynomial.X ^ degX1 e_max ≠ 0 :=
      mul_ne_zero (Polynomial.C_ne_zero.mpr (MvPolynomial.mem_support_iff.mp he_max))
        (pow_ne_zero _ Polynomial.X_ne_zero)
    have hTpow_lc : (T_N ^ e_max (cswIdxN1 S.s)).coeff d_max ≠ 0 := by
      have hdeg : (T_N ^ e_max (cswIdxN1 S.s)).natDegree = d_max := by
        rw [Polynomial.natDegree_pow, hTN_deg]
      rw [← hdeg, ← Polynomial.leadingCoeff]
      exact Polynomial.leadingCoeff_ne_zero.mpr (pow_ne_zero _ hTN_ne)
    rw [Polynomial.coeff_C_mul] at hcoeff0
    exact mul_ne_zero hc_ne hTpow_lc hcoeff0.symm
  · intro e he hne_e
    have hle : e (cswIdxN1 S.s) ≤ e_max (cswIdxN1 S.s) := by
      rw [← hmax_eq]; exact Finset.le_sup (f := fun e => e (cswIdxN1 S.s)) he
    have hne_N1 : e (cswIdxN1 S.s) ≠ e_max (cswIdxN1 S.s) :=
      fun heq => hne_e (hN1_inj e he e_max he_max heq)
    have hlt : e (cswIdxN1 S.s) * p ^ (K.k + K.m) < d_max :=
      Nat.mul_lt_mul_of_pos_right (lt_of_le_of_ne hle hne_N1) (pow_pos K.hp.pos _)
    exact Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hterm_deg e he]; exact hlt)
  · intro hnot; exact absurd he_max hnot

lemma case3_isCompleteIntersection3 {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) [CharP F p]
    {G : Subgroup (GL (Fin 3) F)} (hG : IsFiniteElemAbelian p G)
    (hU : ∀ g ∈ G, IsUpperUnitriangular ((g : GL (Fin 3) F) : Matrix (Fin 3) (Fin 3) F))
    (hab : ∀ g ∈ G, ((g : GL (Fin 3) F) : Matrix (Fin 3) (Fin 3) F) 0 1 =
      ((g : GL (Fin 3) F) : Matrix (Fin 3) (Fin 3) F) 1 2)
    (hne : ∃ g ∈ G, ((g : GL (Fin 3) F) : Matrix (Fin 3) (Fin 3) F) 0 1 ≠ 0) :
    IsCompleteIntersection3 (invariants G) := by
  classical
  obtain ⟨K, htV, _, haff_embedZ, hinv_embedZ⟩ := exists_case3_setup hp hp2 hG hU hab hne
  obtain ⟨S, htm⟩ := Case3Setup.JumpStage.exists_full_jumpStage K
  have hgen_inv : ∀ i : Fin (S.s + 3), cswGen K S i ∈ invariants G := fun i => by
    dsimp only [cswGen]
    split_ifs
    · exact X2_mem_invariants hU
    · refine homog_mem_invariants hU (by rw [(K.embedZ_totalDegree_and_top _).1, csw_φ_wdeg]) fun g hg => ?_
      rw [haff_embedZ g hg, K.φ_Z_isInv _ (htV g hg)]
    · refine homog_mem_invariants hU (by rw [(K.embedZ_totalDegree_and_top _).1, K.wdeg_N₁]) fun g hg => ?_
      rw [haff_embedZ g hg, K.N₁_isInv _ (htV g hg)]
    · refine homog_mem_invariants hU (by rw [(K.embedZ_totalDegree_and_top _).1, S.hG_wdeg _]) fun g hg => ?_
      rw [haff_embedZ g hg, S.hG_inv _ _ (htV g hg)]
  have hΦ_mem : ∀ Q : MvPolynomial (Fin (S.s + 3)) F, cswPhiMv K S Q ∈ invariants G := fun Q => by
    refine MvPolynomial.induction_on (motive := fun Q => cswPhiMv K S Q ∈ invariants G) Q
      (fun c => by
        dsimp only [cswPhiMv]; rw [MvPolynomial.aeval_C]
        exact (invariants G).algebraMap_mem c)
      (fun p₁ p₂ hp₁ hp₂ => by
        dsimp only [cswPhiMv] at hp₁ hp₂ ⊢; rw [map_add]; exact (invariants G).add_mem hp₁ hp₂)
      (fun p₁ i hp₁ => by
        dsimp only [cswPhiMv] at hp₁ ⊢; rw [map_mul, MvPolynomial.aeval_X]
        exact (invariants G).mul_mem hp₁ (hgen_inv i))
  let Φ : MvPolynomial (Fin (S.s + 3)) F →ₐ[F] invariants G :=
    (cswPhiMv K S).codRestrict (invariants G) hΦ_mem
  have hsurj_homog : ∀ {D : ℕ} {H : MvPolynomial (Fin 3) F},
      H ∈ invariants G → H.IsHomogeneous D →
      ∃ Q : MvPolynomial (Fin (S.s + 3)) F,
        Q.IsWeightedHomogeneous (cswWt K S) D ∧ cswPhiMv K S Q = H := by
    intro D H hHinv hHhom
    have hPinv : ∀ g ∈ G, affSubst ((g : GL (Fin 3) F) : Matrix (Fin 3) (Fin 3) F) (dehomog H) =
        dehomog H := fun g hg => by
      rw [← dehomog_linSubst (hU g hg) H, (mem_invariants_iff G H).mp hHinv g hg]
    obtain ⟨A, hAeq, hAinv⟩ := hinv_embedZ (dehomog H) hPinv
    have hAw : K.wdeg A ≤ D := by
      rw [← (K.embedZ_totalDegree_and_top A).1, ← hAeq]
      exact totalDegree_dehomog_le hHhom
    obtain ⟨Q, hQw, hQeq⟩ := csw_surj_embedZ K S htm D A hAinv hAw
    refine ⟨Q, hQw, ?_⟩
    rw [hQeq, ← hAeq, homog_dehomog hHhom]
  have hΦ_surj : Function.Surjective Φ := by
    intro ⟨H, hHinv⟩
    have hcomp : ∀ d : ℕ, ∃ Q : MvPolynomial (Fin (S.s + 3)) F,
        cswPhiMv K S Q = MvPolynomial.homogeneousComponent d H := fun d => by
      obtain ⟨Q, _, hQ⟩ := hsurj_homog (homogeneousComponent_mem_invariants G hHinv d)
        (MvPolynomial.homogeneousComponent_isHomogeneous d H)
      exact ⟨Q, hQ⟩
    choose Qf hQf using hcomp
    refine ⟨∑ d ∈ Finset.range (H.totalDegree + 1), Qf d, Subtype.ext ?_⟩
    change cswPhiMv K S _ = H
    rw [map_sum]
    calc ∑ d ∈ Finset.range (H.totalDegree + 1), cswPhiMv K S (Qf d)
        = ∑ d ∈ Finset.range (H.totalDegree + 1), MvPolynomial.homogeneousComponent d H :=
          Finset.sum_congr rfl fun d _ => hQf d
      _ = H := MvPolynomial.sum_homogeneousComponent H
  -- Construct the s lifted gluing relations
  have hrel_lift : ∀ r : Fin S.s, ∃ Q_r : MvPolynomial (Fin (S.s + 3)) F,
      Q_r.IsWeightedHomogeneous (cswWt K S) (S.q_jump r * S.D_gen r - 1) ∧
      cswPhiMv K S (MvPolynomial.X (cswIdxG r) ^ (S.q_jump r) -
        MvPolynomial.X (cswIdxPhi S.s) ^ (S.rel_e0 r) *
          ∏ j : Fin S.s, MvPolynomial.X (cswIdxG j) ^ (S.rel_e r j) -
        MvPolynomial.X (cswIdxX2 S.s) * Q_r) = 0 := by
    intro r
    let W_r : ℕ := S.q_jump r * S.D_gen r
    let b_r : MvPolynomial (Fin (S.s + 3)) F :=
      MvPolynomial.X (cswIdxG r) ^ (S.q_jump r) -
        MvPolynomial.X (cswIdxPhi S.s) ^ (S.rel_e0 r) *
          ∏ j : Fin S.s, MvPolynomial.X (cswIdxG j) ^ (S.rel_e r j)
    have hb_wh : b_r.IsWeightedHomogeneous (cswWt K S) W_r := by
      have h1 : (MvPolynomial.X (cswIdxG r) ^ (S.q_jump r) :
          MvPolynomial (Fin (S.s + 3)) F).IsWeightedHomogeneous (cswWt K S) W_r := by
        have h := (MvPolynomial.isWeightedHomogeneous_X F (cswWt K S) (cswIdxG r)).pow (S.q_jump r)
        rwa [cswWt_G, smul_eq_mul] at h
      have h2 : (MvPolynomial.X (cswIdxPhi S.s) ^ (S.rel_e0 r) *
          ∏ j : Fin S.s, MvPolynomial.X (cswIdxG j) ^ (S.rel_e r j) :
          MvPolynomial (Fin (S.s + 3)) F).IsWeightedHomogeneous (cswWt K S) W_r := by
        have hp1 : (MvPolynomial.X (cswIdxPhi S.s) ^ (S.rel_e0 r) :
            MvPolynomial (Fin (S.s + 3)) F).IsWeightedHomogeneous (cswWt K S) (S.rel_e0 r * p ^ K.m) := by
          have h := (MvPolynomial.isWeightedHomogeneous_X F (cswWt K S) (cswIdxPhi S.s)).pow (S.rel_e0 r)
          rwa [cswWt_Phi, smul_eq_mul] at h
        have hp2 : ∀ s : Finset (Fin S.s),
            (∏ j ∈ s, MvPolynomial.X (cswIdxG j) ^ (S.rel_e r j) :
              MvPolynomial (Fin (S.s + 3)) F).IsWeightedHomogeneous (cswWt K S) (∑ j ∈ s, S.rel_e r j * S.D_gen j) := by
          intro s
          induction s using Finset.induction_on with
          | empty => simpa using MvPolynomial.isWeightedHomogeneous_one F (cswWt K S)
          | insert a s ha ih =>
            rw [Finset.prod_insert ha, Finset.sum_insert ha]
            have ha_wh : (MvPolynomial.X (cswIdxG a) ^ (S.rel_e r a) :
                MvPolynomial (Fin (S.s + 3)) F).IsWeightedHomogeneous (cswWt K S) (S.rel_e r a * S.D_gen a) := by
              have h := (MvPolynomial.isWeightedHomogeneous_X F (cswWt K S) (cswIdxG a)).pow (S.rel_e r a)
              rwa [cswWt_G, smul_eq_mul] at h
            exact ha_wh.mul ih
        rw [show W_r = S.rel_e0 r * p ^ K.m + ∑ j : Fin S.s, S.rel_e r j * S.D_gen j from S.hrel_eq r]
        exact hp1.mul (hp2 Finset.univ)
      exact h1.sub h2
    have hΦb_hom : (cswPhiMv K S b_r).IsHomogeneous W_r := cswPhiMv_isHomogeneous K S hb_wh
    have hΦb_eval0 : evalX2Zero (cswPhiMv K S b_r) = 0 := by
      dsimp only [b_r]
      rw [map_sub, map_pow, map_mul, map_pow, map_prod, cswPhiMv, MvPolynomial.aeval_X,
        MvPolynomial.aeval_X, cswGen_G, cswGen_Phi, map_sub, map_pow, map_mul, map_pow, map_prod]
      have hevG : ∀ j : Fin S.s, evalX2Zero (cswGen K S (cswIdxG j)) = MvPolynomial.X 1 ^ (S.D_gen j) := fun j => by
        rw [cswGen_G, evalX2Zero_homog (by rw [(K.embedZ_totalDegree_and_top _).1, S.hG_wdeg j]),
          S.hG_top j]
      have hevPhi : evalX2Zero (homog (p ^ K.m) (K.embedZ K.φ_Z)) = MvPolynomial.X 1 ^ (p ^ K.m) := by
        rw [evalX2Zero_homog (by rw [(K.embedZ_totalDegree_and_top _).1, csw_φ_wdeg]), csw_φ_top]
      have hevGr : evalX2Zero (homog (S.D_gen r) (K.embedZ (S.G_gen r))) =
          MvPolynomial.X 1 ^ (S.D_gen r) := by
        rw [← cswGen_G K S r]; exact hevG r
      rw [hevGr, hevPhi, ← pow_mul, mul_comm (S.D_gen r), ← pow_mul, mul_comm (p ^ K.m)]
      have hprod_ev : ∏ j : Fin S.s,
          evalX2Zero ((MvPolynomial.aeval (R := F) (cswGen K S)) (MvPolynomial.X (cswIdxG j) ^ S.rel_e r j)) =
          MvPolynomial.X 1 ^ (∑ j : Fin S.s, S.rel_e r j * S.D_gen j) := by
        have hterm : ∀ j : Fin S.s,
            evalX2Zero ((MvPolynomial.aeval (R := F) (cswGen K S)) (MvPolynomial.X (cswIdxG j) ^ S.rel_e r j)) =
            MvPolynomial.X 1 ^ (S.rel_e r j * S.D_gen j) := fun j => by
          rw [map_pow, MvPolynomial.aeval_X, map_pow, hevG j, ← pow_mul, mul_comm (S.D_gen j)]
        rw [Finset.prod_congr rfl fun j _ => hterm j, Finset.prod_pow_eq_pow_sum]
      rw [hprod_ev, ← pow_add, ← S.hrel_eq r, sub_self]
    have hWr_pos : 1 ≤ W_r := by
      have h1 := S.hq_gt1 r; have h2 := S.hG_Dpos r; dsimp [W_r]; nlinarith
    rcases exists_X2_mul_of_evalX2Zero_eq_zero hΦb_hom hΦb_eval0 with ⟨hW0, _⟩ | ⟨D', R, hD', hR_hom, hR_eq⟩
    · exfalso; omega
    have hD'_eq : D' = W_r - 1 := by omega
    rw [hD'_eq] at hR_hom
    have hR_inv : R ∈ invariants G := by
      rw [mem_invariants_iff]
      intro g hg
      have hX2_fix : linSubst ((g : GL (Fin 3) F) : Matrix (Fin 3) (Fin 3) F) (MvPolynomial.X 2) =
          MvPolynomial.X 2 := (mem_invariants_iff G _).mp (X2_mem_invariants hU) g hg
      have hb_fix : linSubst ((g : GL (Fin 3) F) : Matrix (Fin 3) (Fin 3) F) (cswPhiMv K S b_r) =
          cswPhiMv K S b_r := (mem_invariants_iff G _).mp (hΦ_mem b_r) g hg
      have hmul : MvPolynomial.X 2 * linSubst ((g : GL (Fin 3) F) : Matrix (Fin 3) (Fin 3) F) R =
          MvPolynomial.X 2 * R := by
        calc MvPolynomial.X 2 * linSubst ((g : GL (Fin 3) F) : Matrix (Fin 3) (Fin 3) F) R
            = linSubst ((g : GL (Fin 3) F) : Matrix (Fin 3) (Fin 3) F) (MvPolynomial.X 2 * R) := by
              rw [map_mul, hX2_fix]
          _ = linSubst ((g : GL (Fin 3) F) : Matrix (Fin 3) (Fin 3) F) (cswPhiMv K S b_r) := by rw [← hR_eq]
          _ = cswPhiMv K S b_r := hb_fix
          _ = MvPolynomial.X 2 * R := hR_eq
      exact mul_left_cancel₀ (MvPolynomial.X_ne_zero (2 : Fin 3)) hmul
    obtain ⟨Q_r, hQr_wh, hQr_eq⟩ := hsurj_homog hR_inv hR_hom
    refine ⟨Q_r, hQr_wh, ?_⟩
    change cswPhiMv K S (b_r - MvPolynomial.X (cswIdxX2 S.s) * Q_r) = 0
    rw [map_sub, map_mul, cswPhiMv, MvPolynomial.aeval_X, cswGen_X2, ← cswPhiMv, hQr_eq, hR_eq,
      sub_self]
  choose Q_rel hQ_rel_wh hB_rel_ker using hrel_lift
  let B_rel : Fin S.s → MvPolynomial (Fin (S.s + 3)) F := fun r =>
    MvPolynomial.X (cswIdxG r) ^ (S.q_jump r) -
      MvPolynomial.X (cswIdxPhi S.s) ^ (S.rel_e0 r) *
        ∏ j : Fin S.s, MvPolynomial.X (cswIdxG j) ^ (S.rel_e r j) -
      MvPolynomial.X (cswIdxX2 S.s) * Q_rel r
  let relSet : Finset (MvPolynomial (Fin (S.s + 3)) F) := Finset.univ.image B_rel
  let I : Ideal (MvPolynomial (Fin (S.s + 3)) F) := Ideal.span (relSet : Set _)
  have hB_mem_I : ∀ r : Fin S.s, B_rel r ∈ I := fun r =>
    Ideal.subset_span (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨r, Finset.mem_univ r, rfl⟩))
  have hI_le_ker : I ≤ RingHom.ker Φ := by
    rw [Ideal.span_le]
    intro x hx
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hx) with ⟨r, _, rfl⟩
    change B_rel r ∈ RingHom.ker Φ
    rw [RingHom.mem_ker]
    exact Subtype.ext (hB_rel_ker r)
  have hker_wh : ∀ (W : ℕ) (P : MvPolynomial (Fin (S.s + 3)) F),
      P.IsWeightedHomogeneous (cswWt K S) W → cswPhiMv K S P = 0 → P ∈ I := by
    intro W
    induction W using Nat.strong_induction_on with
    | ind W ihW =>
      intro P hPW hP0
      obtain ⟨P₀, P₁, hmem, hP₀w, hP₀supp, hW0, hP₁w⟩ :=
        csw_red_poly K S Q_rel hQ_rel_wh B_rel (fun _ => rfl) I hB_mem_I W P hPW
      have hΦ_sum0 : cswPhiMv K S (P₀ + MvPolynomial.X (cswIdxX2 S.s) * P₁) = 0 := by
        have hdiff0 : cswPhiMv K S (P - (P₀ + MvPolynomial.X (cswIdxX2 S.s) * P₁)) = 0 := by
          have hk : P - (P₀ + MvPolynomial.X (cswIdxX2 S.s) * P₁) ∈ RingHom.ker Φ := hI_le_ker hmem
          rw [RingHom.mem_ker] at hk
          exact congrArg Subtype.val hk
        rw [map_sub, hP0, zero_sub, neg_eq_zero] at hdiff0
        exact hdiff0
      have hev0 : evalX2Zero (cswPhiMv K S P₀) = 0 := by
        have h := congrArg evalX2Zero hΦ_sum0
        rw [map_zero, map_add, map_mul, cswPhiMv, MvPolynomial.aeval_X, cswGen_X2, ← cswPhiMv,
          map_add, map_mul] at h
        have hx2 : evalX2Zero (MvPolynomial.X 2 : MvPolynomial (Fin 3) F) = 0 := by simp [evalX2Zero]
        rw [hx2, zero_mul, add_zero] at h
        exact h
      have hP₀_zero : P₀ = 0 := csw_P0_eq_zero K S hP₀w hP₀supp hev0
      rw [hP₀_zero, zero_add] at hmem hΦ_sum0
      rw [map_mul, cswPhiMv, MvPolynomial.aeval_X, cswGen_X2, ← cswPhiMv] at hΦ_sum0
      have hP₁0 : cswPhiMv K S P₁ = 0 :=
        (mul_eq_zero.mp hΦ_sum0).resolve_left (MvPolynomial.X_ne_zero (2 : Fin 3))
      have hP₁_mem : P₁ ∈ I := by
        by_cases hW : W = 0
        · rw [hW0 hW]; exact I.zero_mem
        · exact ihW (W - 1) (by omega) P₁ (hP₁w (by omega)) hP₁0
      have hP_eq : P = (P - MvPolynomial.X (cswIdxX2 S.s) * P₁) + MvPolynomial.X (cswIdxX2 S.s) * P₁ := by ring
      rw [hP_eq]
      exact I.add_mem hmem (I.mul_mem_left _ hP₁_mem)
  have hker_eq : RingHom.ker Φ = I := by
    refine le_antisymm ?_ hI_le_ker
    intro P hP
    rw [RingHom.mem_ker] at hP
    have hP0 : cswPhiMv K S P = 0 := congrArg Subtype.val hP
    let M : ℕ := P.support.sup (fun e => Finsupp.weight (cswWt K S) e)
    have hP_sum : P = ∑ W ∈ Finset.range (M + 1),
        MvPolynomial.weightedHomogeneousComponent (cswWt K S) W P := by
      have hsub : ∀ e ∈ P.support, Finsupp.weight (cswWt K S) e < M + 1 := fun e he =>
        Nat.lt_succ_of_le (Finset.le_sup (f := fun e => Finsupp.weight (cswWt K S) e) he)
      ext e
      rw [MvPolynomial.coeff_sum]
      by_cases he : e ∈ P.support
      · rw [Finset.sum_eq_single (Finsupp.weight (cswWt K S) e)]
        · rw [MvPolynomial.coeff_weightedHomogeneousComponent]; simp
        · intro W _ hW
          rw [MvPolynomial.coeff_weightedHomogeneousComponent]
          simp [Ne.symm hW]
        · intro hnot; exact absurd (Finset.mem_range.mpr (hsub e he)) hnot
      · have h0 : P.coeff e = 0 := MvPolynomial.notMem_support_iff.mp he
        rw [h0]
        symm
        refine Finset.sum_eq_zero fun W _ => ?_
        rw [MvPolynomial.coeff_weightedHomogeneousComponent]
        split_ifs <;> simp [h0]
    rw [hP_sum]
    refine I.sum_mem fun W hW_mem => hker_wh W _
      (MvPolynomial.weightedHomogeneousComponent_isWeightedHomogeneous W P) ?_
    have h0 := congrArg (MvPolynomial.homogeneousComponent W) (by rw [← hP_sum, hP0] :
      cswPhiMv K S (∑ W' ∈ Finset.range (M + 1),
        MvPolynomial.weightedHomogeneousComponent (cswWt K S) W' P) = 0)
    rw [map_sum, map_sum, map_zero] at h0
    rw [Finset.sum_eq_single W] at h0
    · rwa [homogComp_eq_self_of_isHomog
        (cswPhiMv_isHomogeneous K S (MvPolynomial.weightedHomogeneousComponent_isWeightedHomogeneous W P))] at h0
    · intro W' _ hne'
      exact homogComp_eq_zero_of_isHomog_ne
        (cswPhiMv_isHomogeneous K S (MvPolynomial.weightedHomogeneousComponent_isWeightedHomogeneous W' P)) hne'
    · intro hnot; exact absurd hW_mem hnot
  refine ⟨S.s + 3, Φ, relSet, hΦ_surj, hker_eq, ?_⟩
  have hcard : relSet.card ≤ S.s :=
    (Finset.card_image_le).trans (by simp)
  omega

end Case3Presentation

/- Section 7: Final Assembly of the Campbell-Shank-Wehlau Conjecture -/

theorem main_theorem :
    Boundless.Problems.Curated.ElementaryAbelianThreeDimInvariantsCI.Goal := by
  intro p hp F _ _ G hG
  obtain ⟨P, hU₁⟩ := exists_upperUnitriangular_conj p hp G hG
  have hG₁ : IsFiniteElemAbelian p (conjSubgroup P G) := isFiniteElemAbelian_conj p P G hG
  obtain ⟨e₁⟩ := invariants_conj_equiv P G
  suffices hCI₁ : IsCompleteIntersection3 (invariants (conjSubgroup P G)) by
    exact isCompleteIntersection3_of_algEquiv e₁ hCI₁
  by_cases ha : ∀ g ∈ conjSubgroup P G,
      ((g : GL (Fin 3) F) : Matrix (Fin 3) (Fin 3) F) 0 1 = 0
  · exact case1_isCompleteIntersection3 hp hG₁.1 hU₁ ha
  · by_cases hb : ∀ g ∈ conjSubgroup P G,
        ((g : GL (Fin 3) F) : Matrix (Fin 3) (Fin 3) F) 1 2 = 0
    · exact case2_isCompleteIntersection3 hG₁.1 hU₁ hb
    · by_cases hp2 : p = 2
      · subst hp2
        rcases charTwo_case1_or_case2 hG₁ hU₁ with h1 | h2
        · exact absurd h1 ha
        · exact absurd h2 hb
      · push Not at ha hb
        obtain ⟨P₂, hU₂, hab₂, hne₂⟩ := exists_case3_rescaled_conj hG₁.2.1 hU₁ ha hb
        have hG₂ : IsFiniteElemAbelian p (conjSubgroup P₂ (conjSubgroup P G)) :=
          isFiniteElemAbelian_conj p P₂ (conjSubgroup P G) hG₁
        obtain ⟨e₂⟩ := invariants_conj_equiv P₂ (conjSubgroup P G)
        exact isCompleteIntersection3_of_algEquiv e₂
          (case3_isCompleteIntersection3 hp hp2 hG₂ hU₂ hab₂ hne₂)

end CampbellShankWehlauProof

theorem BR.solution :
    Boundless.Problems.Curated.ElementaryAbelianThreeDimInvariantsCI.Goal :=
  CampbellShankWehlauProof.main_theorem

