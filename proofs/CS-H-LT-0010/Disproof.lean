import Boundless.Problems.Curated.HadamardBoostingGap
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.Dimension.Finrank

namespace Boundless.Problems.Curated.HadamardBoostingGap

section Disproof

open scoped BigOperators

/-- Sign character `(-1)^x` on `ZMod 2`. -/
private def chi (x : ZMod 2) : ℝ :=
  if x = 0 then 1 else -1

private lemma chi_zero : chi 0 = 1 := rfl

private lemma chi_one : chi 1 = -1 := by
  simp [chi]

private lemma zmod2_cases (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x
  · exact Or.inl rfl
  · exact Or.inr rfl

private lemma chi_add (x y : ZMod 2) : chi (x + y) = chi x * chi y := by
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  rcases zmod2_cases x with rfl | rfl <;> rcases zmod2_cases y with rfl | rfl
  · simp [chi]
  · simp [chi]
  · simp [chi]
  · simp [chi, h11]

private lemma chi_neg_one_pow (n : ℕ) : chi (n : ZMod 2) = (-1 : ℝ) ^ n := by
  induction n with
  | zero => simp [chi]
  | succ n ih =>
    rw [Nat.cast_succ, chi_add, ih, chi_one, pow_succ]

private lemma abs_chi (x : ZMod 2) : |chi x| = 1 := by
  rcases zmod2_cases x with rfl | rfl <;> simp [chi]

private lemma zmod2_eq_one_of_ne_zero {z : ZMod 2} (hz : z ≠ 0) : z = 1 := by
  fin_cases z
  · exact False.elim (hz rfl)
  · rfl

/-- Orthogonality of additive characters on any finite `ZMod 2`-vector space:
if a linear functional `L` is nonzero, the sum of `chi (L v)` vanishes. -/
private lemma sum_chi_linear_eq_zero {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V]
    (L : V →ₗ[ZMod 2] ZMod 2) (hL : L ≠ 0) :
    ∑ v : V, chi (L v) = 0 := by
  have hex : ∃ v₀ : V, L v₀ ≠ 0 := by
    by_contra h
    push Not at h
    exact hL (LinearMap.ext h)
  obtain ⟨v₀, hv₀⟩ := hex
  have hv₁ : L v₀ = 1 := zmod2_eq_one_of_ne_zero hv₀
  have hshift : ∑ v : V, chi (L v) = ∑ v : V, chi (L (v + v₀)) :=
    (Fintype.sum_equiv (Equiv.addRight v₀) _ _ fun _ => rfl).symm
  have hneg : ∑ v : V, chi (L (v + v₀)) = -(∑ v : V, chi (L v)) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [map_add, hv₁, chi_add, chi_one]
    ring
  linarith

/-- Indicator of `x = 0` on `Fin d → ZMod 2` via character sum. -/
private lemma sum_chi_dot_eq_ite {d : ℕ} (y : Fin d → ZMod 2) :
    ∑ lam : Fin d → ZMod 2, chi (∑ t : Fin d, lam t * y t) =
      if y = 0 then (2 : ℝ) ^ d else 0 := by
  by_cases hy : y = 0
  · subst hy
    simp [chi_zero, Fintype.card_pi, ZMod.card]
  · simp only [hy, ↓reduceIte]
    let L : (Fin d → ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
      { toFun := fun lam => ∑ t : Fin d, lam t * y t
        map_add' := fun a b => by
          simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
        map_smul' := fun c a => by
          simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_assoc, Finset.mul_sum] }
    have hL : L ≠ 0 := by
      intro h0
      have hex : ∃ t : Fin d, y t ≠ 0 := by
        by_contra hall
        push Not at hall
        exact hy (funext hall)
      obtain ⟨t₀, ht₀⟩ := hex
      have hval := congrArg (fun f => f (Pi.single t₀ 1)) h0
      simp only [L, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.zero_apply] at hval
      have hsingle : (∑ t : Fin d, (Pi.single t₀ (1 : ZMod 2) : Fin d → ZMod 2) t * y t) = y t₀ := by
        rw [Finset.sum_eq_single t₀]
        · simp
        · intro t _ hne
          simp [Pi.single_eq_of_ne hne]
        · intro hnot
          exact False.elim (hnot (Finset.mem_univ t₀))
      rw [hsingle] at hval
      exact ht₀ hval
    exact sum_chi_linear_eq_zero L hL

/-- Bit representation of `Fin (2^k)` as `Fin k → ZMod 2`. -/
private def bitsOf (k : ℕ) (x : Fin (2 ^ k)) : Fin k → ZMod 2 :=
  fun b => if Nat.testBit x.val b.val then 1 else 0

private lemma bitsOf_injective (k : ℕ) : Function.Injective (bitsOf k) := by
  intro x y hxy
  ext
  apply Nat.eq_of_testBit_eq
  intro b
  by_cases hb : b < k
  · have h := congrFun hxy ⟨b, hb⟩
    dsimp [bitsOf] at h
    by_cases hx : Nat.testBit x.val b <;> by_cases hy : Nat.testBit y.val b <;> simp_all
  · have hx := Nat.testBit_lt_two_pow (lt_of_lt_of_le x.isLt (Nat.pow_le_pow_right (by norm_num) (le_of_not_gt hb)))
    have hy := Nat.testBit_lt_two_pow (lt_of_lt_of_le y.isLt (Nat.pow_le_pow_right (by norm_num) (le_of_not_gt hb)))
    rw [hx, hy]

private lemma bitsOf_bijective (k : ℕ) : Function.Bijective (bitsOf k) := by
  refine (Fintype.bijective_iff_injective_and_card (bitsOf k)).mpr ⟨bitsOf_injective k, ?_⟩
  simp [Fintype.card_pi, ZMod.card]

private noncomputable def bitsEquiv (k : ℕ) : Fin (2 ^ k) ≃ (Fin k → ZMod 2) :=
  Equiv.ofBijective (bitsOf k) (bitsOf_bijective k)

private lemma hadamard_eq_chi_dot (k : ℕ) (i j : Fin (2 ^ k)) :
    hadamard k i j = chi (∑ b : Fin k, bitsOf k i b * bitsOf k j b) := by
  unfold hadamard
  rw [← chi_neg_one_pow]
  congr 1
  have hsum : (∑ b : Fin k, bitsOf k i b * bitsOf k j b) =
      (((Finset.univ : Finset (Fin k)).filter
        (fun b => Nat.testBit i.val b.val && Nat.testBit j.val b.val)).card : ZMod 2) := by
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    dsimp [bitsOf]
    by_cases hi : Nat.testBit i.val b.val <;> by_cases hj : Nat.testBit j.val b.val <;> simp [hi, hj]
  rw [hsum]
  congr 1
  refine Finset.card_bij (fun (b : ℕ) hb => (⟨b, (Finset.mem_range.mp (Finset.mem_filter.mp hb).1)⟩ : Fin k))
    ?_ ?_ ?_
  · intro b hb
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact (Finset.mem_filter.mp hb).2
  · intro b₁ _ b₂ _ h
    exact congrArg Fin.val h
  · intro b hb
    refine ⟨b.val, ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_range]
    exact ⟨b.isLt, (Finset.mem_filter.mp hb).2⟩

/-- Splitting `Fin (2 * m) → ZMod 2` into two halves `(Fin m → ZMod 2) × (Fin m → ZMod 2)`. -/
private def splitEquiv (m : ℕ) : (Fin (2 * m) → ZMod 2) ≃ (Fin m → ZMod 2) × (Fin m → ZMod 2) where
  toFun v := (fun b => v ⟨b.val, by omega⟩, fun b => v ⟨m + b.val, by omega⟩)
  invFun p := fun b =>
    if h : b.val < m then p.1 ⟨b.val, h⟩ else p.2 ⟨b.val - m, by omega⟩
  left_inv v := by
    funext b
    by_cases h : b.val < m
    · simp [h]
    · simp only [h, ↓reduceDIte]
      congr 1
      exact Fin.ext (by dsimp; omega)
  right_inv p := by
    apply Prod.ext
    · funext b
      simp [b.isLt]
    · funext b
      have hnot : ¬ (m + b.val < m) := by omega
      simp only [hnot, ↓reduceDIte]
      exact congrArg p.2 (Fin.ext (by dsimp; omega))

private lemma dot_split (m : ℕ) (r x : Fin (2 * m) → ZMod 2) :
    (∑ b : Fin (2 * m), r b * x b) =
      (∑ b : Fin m, (splitEquiv m r).1 b * (splitEquiv m x).1 b) +
      (∑ b : Fin m, (splitEquiv m r).2 b * (splitEquiv m x).2 b) := by
  let e : Fin m ⊕ Fin m ≃ Fin (2 * m) :=
    { toFun := fun s => match s with
        | Sum.inl b => ⟨b.val, by omega⟩
        | Sum.inr b => ⟨m + b.val, by omega⟩
      invFun := fun b =>
        if h : b.val < m then Sum.inl ⟨b.val, h⟩ else Sum.inr ⟨b.val - m, by omega⟩
      left_inv := fun s => by
        cases s with
        | inl b => simp [b.isLt]
        | inr b =>
          have hnot : ¬ (m + b.val < m) := by omega
          simp only [hnot, ↓reduceDIte, Sum.inr.injEq]
          exact Fin.ext (by dsimp; omega)
      right_inv := fun b => by
        by_cases h : b.val < m
        · simp [h]
        · simp only [h, ↓reduceDIte]
          exact Fin.ext (by dsimp; omega) }
  rw [← Fintype.sum_equiv e (fun s => r (e s) * x (e s)) (fun b => r b * x b) (fun _ => rfl)]
  rw [Fintype.sum_sum_type]
  rfl

/-- Core finite-field construction: for `1 ≤ d ≤ m`, there is a subset `S ⊆ Fin (2^(2*m))`
with `2^(2*m - d) ≤ |S| ≤ 2^(2*m - d + 1)` such that for every nonzero `r`,
`|∑ j ∈ S, hadamard (2*m) r j| ≤ 2^m`. -/
private lemma exists_low_bias_set (m d : ℕ) (hm : 0 < m) (hdm : d ≤ m) :
    ∃ S : Finset (Fin (2 ^ (2 * m))),
      2 ^ (2 * m - d) ≤ S.card ∧
      S.card ≤ 2 ^ (2 * m - d + 1) ∧
      ∀ r : Fin (2 ^ (2 * m)), r.val ≠ 0 →
        |∑ j ∈ S, hadamard (2 * m) r j| ≤ (2 : ℝ) ^ m := by
  classical
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : NeZero m := ⟨Nat.ne_of_gt hm⟩
  let F := GaloisField 2 m
  let _ : Fintype F := Fintype.ofFinite F
  have hcardF : Fintype.card F = 2 ^ m := by
    rw [Fintype.card_eq_nat_card]
    simpa [F] using GaloisField.card 2 m (Nat.ne_of_gt hm)
  have hrank : Module.finrank (ZMod 2) F = m := by
    have h1 := Module.card_eq_pow_finrank (K := ZMod 2) (V := F)
    rw [hcardF, ZMod.card] at h1
    exact (Nat.pow_right_injective (by norm_num : 1 < 2) h1).symm
  let B : Module.Basis (Fin m) (ZMod 2) F :=
    (Module.finBasis (ZMod 2) F).reindex (finCongr hrank)
  let φ : (Fin m → ZMod 2) ≃ₗ[ZMod 2] F := B.equivFun.symm
  let proj : (Fin m → ZMod 2) →ₗ[ZMod 2] (Fin d → ZMod 2) :=
    { toFun := fun v t => v ⟨t.val, lt_of_lt_of_le t.isLt hdm⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let π : F →ₗ[ZMod 2] (Fin d → ZMod 2) := proj.comp φ.symm.toLinearMap
  have hπ_surj : Function.Surjective π := by
    intro y
    let v : Fin m → ZMod 2 := fun b => if h : b.val < d then y ⟨b.val, h⟩ else 0
    refine ⟨φ v, ?_⟩
    ext t
    simp [π, proj, v, t.isLt]
  let E : Fin (2 ^ (2 * m)) ≃ F × F :=
    ((bitsEquiv (2 * m)).trans (splitEquiv m)).trans (Equiv.prodCongr φ.toEquiv φ.toEquiv)
  let S : Finset (Fin (2 ^ (2 * m))) :=
    Finset.univ.filter fun j => π ((E j).1 * (E j).2) = 0
  -- Exact cardinality of S: 2^m + (2^m - 1) * 2^(m - d)
  have htotal : S.card = 2 ^ m + (2 ^ m - 1) * 2 ^ (m - d) := by
    have hcardS : S.card = (Finset.univ.filter fun p : F × F => π (p.1 * p.2) = 0).card := by
      refine Finset.card_bij (fun j _ => E j) ?_ ?_ ?_
      · intro j hj
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        exact hj
      · intro j₁ _ j₂ _ h
        exact E.injective h
      · intro p hp
        refine ⟨E.symm p, ?_, E.apply_symm_apply p⟩
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Equiv.apply_symm_apply]
        exact (Finset.mem_filter.mp hp).2
    let A : Finset F := Finset.univ.filter fun x => π x = 0
    have hcardA : A.card = 2 ^ (m - d) := by
      have hcardA' : A.card = (Finset.univ.filter fun v : Fin m → ZMod 2 => proj v = 0).card := by
        refine Finset.card_bij (fun x _ => φ.symm x) ?_ ?_ ?_
        · intro x hx
          simp only [A, π, LinearMap.comp_apply, LinearEquiv.coe_coe,
            Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
          exact hx
        · intro x₁ _ x₂ _ h
          exact φ.symm.injective h
        · intro v hv
          refine ⟨φ v, ?_, φ.symm_apply_apply v⟩
          simp only [A, π, LinearMap.comp_apply, LinearEquiv.coe_coe, φ.symm_apply_apply,
            Finset.mem_filter, Finset.mem_univ, true_and]
          exact (Finset.mem_filter.mp hv).2
      rw [hcardA']
      let eA : {v : Fin m → ZMod 2 // proj v = 0} ≃ (Fin (m - d) → ZMod 2) :=
        { toFun := fun v b => v.1 ⟨d + b.val, by omega⟩
          invFun := fun w =>
            ⟨fun b => if h : b.val < d then 0 else w ⟨b.val - d, by omega⟩, by
              ext t
              simp [proj, t.isLt]⟩
          left_inv := fun v => by
            apply Subtype.ext
            funext b
            by_cases h : b.val < d
            · simp only [h, ↓reduceDIte]
              have hv := congrFun v.2 ⟨b.val, h⟩
              simpa [proj] using hv.symm
            · simp only [h, ↓reduceDIte]
              exact congrArg v.1 (Fin.ext (by dsimp; omega))
          right_inv := fun w => by
            funext b
            have hnot : ¬ (d + b.val < d) := by omega
            simp only [hnot, ↓reduceDIte]
            congr 1
            exact Fin.ext (by dsimp; omega) }
      have h1 : (Finset.univ.filter fun v : Fin m → ZMod 2 => proj v = 0).card =
          Fintype.card {v : Fin m → ZMod 2 // proj v = 0} := (Fintype.card_subtype _).symm
      rw [h1, Fintype.card_congr eA]
      simp [Fintype.card_pi, ZMod.card]
    have hcount : (Finset.univ.filter fun p : F × F => π (p.1 * p.2) = 0).card =
        ∑ u : F, (Finset.univ.filter fun v : F => π (u * v) = 0).card := by
      rw [Finset.card_filter, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.card_filter]
    have hfiber : ∀ u : F, u ≠ 0 → (Finset.univ.filter fun v : F => π (u * v) = 0).card = A.card := by
      intro u hu
      refine Finset.card_bij (fun v _ => u * v) ?_ ?_ ?_
      · intro v hv
        simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
        exact hv
      · intro v₁ _ v₂ _ h
        exact mul_left_cancel₀ hu h
      · intro y hy
        refine ⟨u⁻¹ * y, ?_, mul_inv_cancel_left₀ hu y⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, mul_inv_cancel_left₀ hu]
        exact (Finset.mem_filter.mp hy).2
    have hfiber0 : (Finset.univ.filter fun v : F => π ((0 : F) * v) = 0).card = 2 ^ m := by
      simp only [zero_mul, map_zero, Finset.filter_true, Finset.card_univ, hcardF]
    rw [hcardS, hcount, ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : F)), hfiber0]
    congr 1
    have hsum_er : ∑ u ∈ Finset.univ.erase (0 : F),
        (Finset.univ.filter fun v : F => π (u * v) = 0).card =
        ∑ _u ∈ Finset.univ.erase (0 : F), A.card :=
      Finset.sum_congr rfl fun u hu => hfiber u (Finset.ne_of_mem_erase hu)
    rw [hsum_er, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ (0 : F)),
      Finset.card_univ, hcardF, hcardA, smul_eq_mul]
  refine ⟨S, ?_, ?_, ?_⟩
  -- 1. Lower bound on |S|
  · rw [htotal]
    have hpow : 2 ^ (2 * m - d) = 2 ^ m * 2 ^ (m - d) := by
      rw [← pow_add]; congr 1; omega
    have hle1 : 2 ^ (m - d) ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hpos : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by norm_num)
    zify [hpos, hle1] at hpow ⊢
    nlinarith
  -- 2. Upper bound on |S|
  · rw [htotal]
    have hpow1 : 2 ^ (2 * m - d) = 2 ^ m * 2 ^ (m - d) := by
      rw [← pow_add]; congr 1; omega
    have hpow2 : 2 ^ (2 * m - d + 1) = 2 * 2 ^ (2 * m - d) := by
      rw [pow_succ]; ring
    have hle1 : 2 ^ m ≤ 2 ^ (2 * m - d) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hpos : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by norm_num)
    zify [hpos] at hpow1 hpow2 hle1 ⊢
    nlinarith
  -- 3. Fourier bound |∑ j ∈ S, hadamard (2*m) r j| ≤ 2^m for every r ≠ 0
  · intro r hr
    let rpair := splitEquiv m (bitsOf (2 * m) r)
    let r₁ : Fin m → ZMod 2 := rpair.1
    let r₂ : Fin m → ZMod 2 := rpair.2
    have hr_ne : r₁ ≠ 0 ∨ r₂ ≠ 0 := by
      by_contra hboth
      push Not at hboth
      have hbits0 : bitsOf (2 * m) r = 0 := by
        apply (splitEquiv m).injective
        apply Prod.ext
        · funext b; exact congrFun hboth.1 b
        · funext b; exact congrFun hboth.2 b
      have hr0 : r = ⟨0, pow_pos (by norm_num) _⟩ := by
        apply bitsOf_injective (2 * m)
        rw [hbits0]
        funext b
        simp [bitsOf]
      exact hr (congrArg Fin.val hr0)
    have hrew : ∑ j ∈ S, hadamard (2 * m) r j =
        ∑ p : F × F, (if π (p.1 * p.2) = 0 then (1 : ℝ) else 0) *
          chi ((∑ b : Fin m, r₁ b * φ.symm p.1 b) + (∑ b : Fin m, r₂ b * φ.symm p.2 b)) := by
      have h1 : ∑ j ∈ S, hadamard (2 * m) r j =
          ∑ j ∈ Finset.univ.filter (fun j => π ((E j).1 * (E j).2) = 0),
            chi ((∑ b : Fin m, r₁ b * φ.symm (E j).1 b) + (∑ b : Fin m, r₂ b * φ.symm (E j).2 b)) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hadamard_eq_chi_dot, dot_split]
        congr 1
        simp [E, r₁, r₂, rpair, bitsEquiv]
      rw [h1, Finset.sum_filter]
      refine Fintype.sum_equiv E _ _ fun j => ?_
      split_ifs <;> ring
    have hexpand : (2 : ℝ) ^ d * ∑ j ∈ S, hadamard (2 * m) r j =
        ∑ lam : Fin d → ZMod 2,
          ∑ u : F, chi (∑ b : Fin m, r₁ b * φ.symm u b) *
            ∑ v : F, chi ((∑ t : Fin d, lam t * π (u * v) t) + (∑ b : Fin m, r₂ b * φ.symm v b)) := by
      rw [hrew, Finset.mul_sum]
      have hterm : ∀ p : F × F,
          (2 : ℝ) ^ d * ((if π (p.1 * p.2) = 0 then (1 : ℝ) else 0) *
            chi ((∑ b : Fin m, r₁ b * φ.symm p.1 b) + (∑ b : Fin m, r₂ b * φ.symm p.2 b))) =
          ∑ lam : Fin d → ZMod 2,
            chi (∑ b : Fin m, r₁ b * φ.symm p.1 b) *
            chi ((∑ t : Fin d, lam t * π (p.1 * p.2) t) + (∑ b : Fin m, r₂ b * φ.symm p.2 b)) := by
        intro p
        have hite : (2 : ℝ) ^ d * (if π (p.1 * p.2) = 0 then (1 : ℝ) else 0) =
            ∑ lam : Fin d → ZMod 2, chi (∑ t : Fin d, lam t * π (p.1 * p.2) t) := by
          rw [sum_chi_dot_eq_ite]
          split_ifs <;> ring
        rw [← mul_assoc, hite, Finset.sum_mul]
        refine Finset.sum_congr rfl fun lam _ => ?_
        rw [chi_add, chi_add]
        ring
      simp_rw [hterm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun lam _ => ?_
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.mul_sum]
    have hlam_bound : ∀ lam : Fin d → ZMod 2,
        |∑ u : F, chi (∑ b : Fin m, r₁ b * φ.symm u b) *
          ∑ v : F, chi ((∑ t : Fin d, lam t * π (u * v) t) + (∑ b : Fin m, r₂ b * φ.symm v b))| ≤
          (2 : ℝ) ^ m := by
      intro lam
      by_cases hlam0 : lam = 0
      · subst hlam0
        have hzero : ∑ u : F, chi (∑ b : Fin m, r₁ b * φ.symm u b) *
            ∑ v : F, chi ((∑ t : Fin d, (0 : Fin d → ZMod 2) t * π (u * v) t) +
              (∑ b : Fin m, r₂ b * φ.symm v b)) = 0 := by
          simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, zero_add]
          rw [← Finset.sum_mul]
          rcases hr_ne with hr1 | hr2
          · have hL1 : ∑ u : F, chi (∑ b : Fin m, r₁ b * φ.symm u b) = 0 := by
              let L₁ : F →ₗ[ZMod 2] ZMod 2 :=
                { toFun := fun u => ∑ b : Fin m, r₁ b * φ.symm u b
                  map_add' := fun x y => by
                    simp only [map_add, Pi.add_apply, mul_add, Finset.sum_add_distrib]
                  map_smul' := fun c x => by
                    simp only [map_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
                      mul_left_comm, Finset.mul_sum] }
              have hne : L₁ ≠ 0 := by
                intro h0
                obtain ⟨b₀, hb₀⟩ : ∃ b, r₁ b ≠ 0 := by
                  by_contra hall; push Not at hall; exact hr1 (funext hall)
                have hval := congrArg (fun f => f (φ (Pi.single b₀ 1))) h0
                simp only [L₁, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.zero_apply,
                  φ.symm_apply_apply] at hval
                have hs : (∑ b : Fin m, r₁ b * (Pi.single b₀ (1 : ZMod 2) : Fin m → ZMod 2) b) = r₁ b₀ := by
                  rw [Finset.sum_eq_single b₀]
                  · simp
                  · intro b _ hne; simp [Pi.single_eq_of_ne hne]
                  · intro hnot; exact False.elim (hnot (Finset.mem_univ b₀))
                rw [hs] at hval
                exact hb₀ hval
              exact sum_chi_linear_eq_zero L₁ hne
            rw [hL1, zero_mul]
          · have hL2 : ∑ v : F, chi (∑ b : Fin m, r₂ b * φ.symm v b) = 0 := by
              let L₂ : F →ₗ[ZMod 2] ZMod 2 :=
                { toFun := fun v => ∑ b : Fin m, r₂ b * φ.symm v b
                  map_add' := fun x y => by
                    simp only [map_add, Pi.add_apply, mul_add, Finset.sum_add_distrib]
                  map_smul' := fun c x => by
                    simp only [map_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
                      mul_left_comm, Finset.mul_sum] }
              have hne : L₂ ≠ 0 := by
                intro h0
                obtain ⟨b₀, hb₀⟩ : ∃ b, r₂ b ≠ 0 := by
                  by_contra hall; push Not at hall; exact hr2 (funext hall)
                have hval := congrArg (fun f => f (φ (Pi.single b₀ 1))) h0
                simp only [L₂, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.zero_apply,
                  φ.symm_apply_apply] at hval
                have hs : (∑ b : Fin m, r₂ b * (Pi.single b₀ (1 : ZMod 2) : Fin m → ZMod 2) b) = r₂ b₀ := by
                  rw [Finset.sum_eq_single b₀]
                  · simp
                  · intro b _ hne; simp [Pi.single_eq_of_ne hne]
                  · intro hnot; exact False.elim (hnot (Finset.mem_univ b₀))
                rw [hs] at hval
                exact hb₀ hval
              exact sum_chi_linear_eq_zero L₂ hne
            rw [hL2, mul_zero]
        rw [hzero, abs_zero]
        positivity
      · let ell : F →ₗ[ZMod 2] ZMod 2 :=
          { toFun := fun x => ∑ t : Fin d, lam t * π x t
            map_add' := fun x y => by
              simp only [map_add, Pi.add_apply, mul_add, Finset.sum_add_distrib]
            map_smul' := fun c x => by
              simp only [map_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
                mul_left_comm, Finset.mul_sum] }
        have hell_ne : ell ≠ 0 := by
          intro h0
          obtain ⟨t₀, ht₀⟩ : ∃ t, lam t ≠ 0 := by
            by_contra hall; push Not at hall; exact hlam0 (funext hall)
          obtain ⟨x₀, hx₀⟩ := hπ_surj (Pi.single t₀ 1)
          have hval := congrArg (fun f => f x₀) h0
          simp only [ell, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.zero_apply, hx₀] at hval
          have hs : (∑ t : Fin d, lam t * (Pi.single t₀ (1 : ZMod 2) : Fin d → ZMod 2) t) = lam t₀ := by
            rw [Finset.sum_eq_single t₀]
            · simp
            · intro t _ hne; simp [Pi.single_eq_of_ne hne]
            · intro hnot; exact False.elim (hnot (Finset.mem_univ t₀))
          rw [hs] at hval
          exact ht₀ hval
        let Fu : F → (F →ₗ[ZMod 2] ZMod 2) := fun u =>
          { toFun := fun v => ell (u * v) + ∑ b : Fin m, r₂ b * φ.symm v b
            map_add' := fun x y => by
              simp only [mul_add, map_add, Pi.add_apply, Finset.sum_add_distrib]
              ring
            map_smul' := fun c x => by
              have hmul : u * (c • x) = c • (u * x) := mul_smul_comm c u x
              simp only [hmul, map_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
              rw [mul_add, Finset.mul_sum]
              congr 1
              refine Finset.sum_congr rfl fun b _ => by ring }
        have huniq : ∀ u₁ u₂ : F, Fu u₁ = 0 → Fu u₂ = 0 → u₁ = u₂ := by
          intro u₁ u₂ h1 h2
          by_contra hne
          have hdiff : u₁ - u₂ ≠ 0 := sub_ne_zero.mpr hne
          apply hell_ne
          ext x
          have hv1 := congrArg (fun f => f ((u₁ - u₂)⁻¹ * x)) h1
          have hv2 := congrArg (fun f => f ((u₁ - u₂)⁻¹ * x)) h2
          simp only [Fu, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.zero_apply] at hv1 hv2
          have hsub : ell (u₁ * ((u₁ - u₂)⁻¹ * x)) - ell (u₂ * ((u₁ - u₂)⁻¹ * x)) = 0 := by
            have := congrArg (fun z => z - (∑ b : Fin m, r₂ b * φ.symm ((u₁ - u₂)⁻¹ * x) b))
              (hv1.trans hv2.symm)
            simp only [add_sub_cancel_right] at this
            rw [this, sub_self]
          rw [← map_sub, ← sub_mul, mul_inv_cancel_left₀ hdiff] at hsub
          exact hsub
        by_cases hex : ∃ u₀ : F, Fu u₀ = 0
        · obtain ⟨u₀, hu₀⟩ := hex
          rw [Finset.sum_eq_single u₀]
          · have hinner : ∑ v : F, chi ((∑ t : Fin d, lam t * π (u₀ * v) t) +
                (∑ b : Fin m, r₂ b * φ.symm v b)) = (2 : ℝ) ^ m := by
              have h0 : ∀ v : F, (∑ t : Fin d, lam t * π (u₀ * v) t) +
                  (∑ b : Fin m, r₂ b * φ.symm v b) = 0 := fun v =>
                congrArg (fun f => f v) hu₀
              simp_rw [h0, chi_zero]
              simp only [Finset.sum_const, Finset.card_univ, hcardF, nsmul_eq_mul, mul_one,
                Nat.cast_pow, Nat.cast_ofNat]
            rw [hinner, abs_mul, abs_chi, one_mul, abs_of_nonneg (by positivity)]
          · intro u _ hne
            have hFne : Fu u ≠ 0 := fun h0 => hne (huniq u u₀ h0 hu₀)
            have h0 := sum_chi_linear_eq_zero (Fu u) hFne
            have heq : (∑ v : F, chi ((∑ t : Fin d, lam t * π (u * v) t) +
                (∑ b : Fin m, r₂ b * φ.symm v b))) = 0 := h0
            rw [heq, mul_zero]
          · intro hnot
            exact False.elim (hnot (Finset.mem_univ u₀))
        · push Not at hex
          have hall0 : ∀ u : F, ∑ v : F, chi ((∑ t : Fin d, lam t * π (u * v) t) +
              (∑ b : Fin m, r₂ b * φ.symm v b)) = 0 := fun u =>
            sum_chi_linear_eq_zero (Fu u) (hex u)
          simp_rw [hall0, mul_zero, Finset.sum_const_zero, abs_zero]
          positivity
    have htri : |(2 : ℝ) ^ d * ∑ j ∈ S, hadamard (2 * m) r j| ≤ (2 : ℝ) ^ d * (2 : ℝ) ^ m := by
      rw [hexpand]
      calc |∑ lam : Fin d → ZMod 2,
              ∑ u : F, chi (∑ b : Fin m, r₁ b * φ.symm u b) *
                ∑ v : F, chi ((∑ t : Fin d, lam t * π (u * v) t) + (∑ b : Fin m, r₂ b * φ.symm v b))|
          ≤ ∑ lam : Fin d → ZMod 2,
              |∑ u : F, chi (∑ b : Fin m, r₁ b * φ.symm u b) *
                ∑ v : F, chi ((∑ t : Fin d, lam t * π (u * v) t) + (∑ b : Fin m, r₂ b * φ.symm v b))| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _lam : Fin d → ZMod 2, (2 : ℝ) ^ m :=
            Finset.sum_le_sum fun lam _ => hlam_bound lam
        _ = (2 : ℝ) ^ d * (2 : ℝ) ^ m := by
            simp [Fintype.card_pi, ZMod.card]
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ d)] at htri
    exact le_of_mul_le_mul_left htri (by positivity : (0 : ℝ) < (2 : ℝ) ^ d)

private lemma two_mul_le_two_pow (n : ℕ) (hn : 2 ≤ n) : 2 * n ≤ 2 ^ n := by
  induction n with
  | zero => omega
  | succ k ih =>
    by_cases hk : 2 ≤ k
    · have := ih hk
      rw [pow_succ]
      omega
    · have : k = 1 := by omega
      subst this
      norm_num

/-- Disproof of Nie–Warmuth–Vishwanathan–Zhang Conjecture 1 (`CS-H-LT-0010`). -/
theorem disprove_goal : ¬ Goal := by
  rintro ⟨c, c', hc_pos, hc_lt, hc'_pos, hc'_lt, k₀, hGoal⟩
  obtain ⟨d, hd⟩ := exists_nat_gt (2 / c)
  have hc_bound : (2 : ℝ) / (2 : ℝ) ^ d ≤ c := by
    have h2d : (d : ℝ) ≤ (2 : ℝ) ^ d := by
      exact_mod_cast Nat.le_of_lt (Nat.lt_two_pow_self (n := d))
    have hlt : 2 / c < (2 : ℝ) ^ d := lt_of_lt_of_le hd h2d
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ d)]
    rw [div_lt_iff₀ hc_pos] at hlt
    linarith
  obtain ⟨M, hM⟩ := exists_nat_gt ((2 : ℝ) ^ d / (c' ^ 2 * Real.log 2))
  let m : ℕ := max (max k₀ (d + 2)) (M + 1)
  have hm_pos : 0 < m := by omega
  have hdm : d ≤ m := by omega
  have hk0 : k₀ ≤ 2 * m := by omega
  obtain ⟨S, hS_lo, hS_hi, hS_fourier⟩ := exists_low_bias_set m d hm_pos hdm
  have hS_pos_nat : 0 < S.card := lt_of_lt_of_le (Nat.pow_pos (by norm_num)) hS_lo
  have hS_pos : (0 : ℝ) < S.card := Nat.cast_pos.mpr hS_pos_nat
  have hlog2_lt_one : Real.log 2 < 1 := by
    have h1 : (2 : ℝ) < Real.exp 1 := by
      have := Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)
      linarith
    calc Real.log 2 < Real.log (Real.exp 1) := Real.log_lt_log (by norm_num) h1
      _ = 1 := Real.log_exp 1
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog_le_S : Real.log ((2 : ℝ) ^ (2 * m)) ≤ S.card := by
    rw [Real.log_pow]
    have h1 : (2 * m : ℝ) * Real.log 2 ≤ (2 * m : ℝ) := by nlinarith
    have h2 : 2 * m ≤ 2 ^ (2 * m - d) := by
      have hmd : 2 * m - d ≥ m := by omega
      have h3 : 2 * m ≤ 2 ^ m := two_mul_le_two_pow m (by omega)
      exact le_trans h3 (Nat.pow_le_pow_right (by norm_num) hmd)
    have h3 : (2 * m : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast le_trans h2 hS_lo
    push_cast at h1 ⊢
    linarith
  have hS_le_c : (S.card : ℝ) ≤ c * (2 : ℝ) ^ (2 * m) := by
    have h1 : (S.card : ℝ) ≤ (2 : ℝ) ^ (2 * m - d + 1) := by exact_mod_cast hS_hi
    have h2 : (2 : ℝ) ^ (2 * m - d + 1) = (2 : ℝ) / (2 : ℝ) ^ d * (2 : ℝ) ^ (2 * m) := by
      have hpow : (2 : ℝ) ^ (2 * m) = (2 : ℝ) ^ (2 * m - d) * (2 : ℝ) ^ d := by
        rw [← pow_add]; congr 1; omega
      rw [pow_succ, hpow]
      field_simp [ne_of_gt (by positivity : (0 : ℝ) < (2 : ℝ) ^ d)]
    rw [h2] at h1
    nlinarith [show (0 : ℝ) < (2 : ℝ) ^ (2 * m) by positivity]
  let w : Fin (2 ^ (2 * m)) → ℝ := fun j => if j ∈ S then (S.card : ℝ)⁻¹ else 0
  have hw_nn : ∀ j, 0 ≤ w j := by intro j; dsimp [w]; split_ifs <;> positivity
  have hw_supp : ∀ j, j ∉ S → w j = 0 := by intro j hj; simp [w, hj]
  have hw_sum : ∑ j, w j = 1 := by
    dsimp [w]
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
      Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ (ne_of_gt hS_pos)]
  obtain ⟨r, hr_ne, hr_ge⟩ := hGoal (2 * m) hk0 S hlog_le_S hS_le_c w hw_nn hw_supp hw_sum
  have hcorr_le : |∑ j, hadamard (2 * m) r j * w j| ≤ (2 : ℝ) ^ m / S.card := by
    have hsum_eq : ∑ j, hadamard (2 * m) r j * w j = (∑ j ∈ S, hadamard (2 * m) r j) / S.card := by
      rw [div_eq_mul_inv, Finset.sum_mul]
      rw [← Finset.sum_subset (Finset.subset_univ S)]
      · refine Finset.sum_congr rfl fun j hj => by simp [w, hj]
      · intro j _ hj; simp [w, hj]
    rw [hsum_eq, abs_div, abs_of_pos hS_pos]
    exact div_le_div_of_nonneg_right (hS_fourier r hr_ne) (le_of_lt hS_pos)
  have hcomb : c' * Real.sqrt (Real.log ((2 : ℝ) ^ (2 * m)) / S.card) ≤ (2 : ℝ) ^ m / S.card :=
    le_trans hr_ge hcorr_le
  have hsq : (c' * Real.sqrt (Real.log ((2 : ℝ) ^ (2 * m)) / S.card)) ^ 2 ≤ ((2 : ℝ) ^ m / S.card) ^ 2 := by
    have hnn : 0 ≤ c' * Real.sqrt (Real.log ((2 : ℝ) ^ (2 * m)) / S.card) :=
      mul_nonneg (le_of_lt hc'_pos) (Real.sqrt_nonneg _)
    nlinarith
  have hlog_nn : 0 ≤ Real.log ((2 : ℝ) ^ (2 * m)) / S.card := by
    rw [Real.log_pow]; positivity
  rw [mul_pow, Real.sq_sqrt hlog_nn, div_pow, ← pow_mul, mul_comm m 2] at hsq
  have hmul : c' ^ 2 * Real.log ((2 : ℝ) ^ (2 * m)) * S.card ≤ (2 : ℝ) ^ (2 * m) := by
    have hS2_pos : (0 : ℝ) < S.card ^ 2 := sq_pos_of_pos hS_pos
    have h1 := mul_le_mul_of_nonneg_right hsq (le_of_lt hS2_pos)
    have hL : c' ^ 2 * (Real.log ((2 : ℝ) ^ (2 * m)) / S.card) * S.card ^ 2 =
        c' ^ 2 * Real.log ((2 : ℝ) ^ (2 * m)) * S.card := by
      field_simp [ne_of_gt hS_pos]
    have hR : (2 : ℝ) ^ (2 * m) / S.card ^ 2 * S.card ^ 2 = (2 : ℝ) ^ (2 * m) := by
      field_simp [ne_of_gt hS_pos]
    linarith
  have hS_lo_real : (2 : ℝ) ^ (2 * m - d) ≤ S.card := by exact_mod_cast hS_lo
  have hpow_eq : (2 : ℝ) ^ (2 * m) = (2 : ℝ) ^ (2 * m - d) * (2 : ℝ) ^ d := by
    rw [← pow_add]; congr 1; omega
  have hlog_eq : Real.log ((2 : ℝ) ^ (2 * m)) = (2 * m : ℝ) * Real.log 2 := by
    rw [Real.log_pow]; push_cast; ring
  have hstep : c' ^ 2 * ((2 * m : ℝ) * Real.log 2) * (2 : ℝ) ^ (2 * m - d) ≤
      (2 : ℝ) ^ (2 * m - d) * (2 : ℝ) ^ d := by
    rw [← hpow_eq]
    calc c' ^ 2 * ((2 * m : ℝ) * Real.log 2) * (2 : ℝ) ^ (2 * m - d)
        ≤ c' ^ 2 * ((2 * m : ℝ) * Real.log 2) * S.card :=
          mul_le_mul_of_nonneg_left hS_lo_real (by positivity)
      _ = c' ^ 2 * Real.log ((2 : ℝ) ^ (2 * m)) * S.card := by rw [hlog_eq]
      _ ≤ (2 : ℝ) ^ (2 * m) := hmul
  have hcancel : c' ^ 2 * ((2 * m : ℝ) * Real.log 2) ≤ (2 : ℝ) ^ d := by
    have hp : (0 : ℝ) < (2 : ℝ) ^ (2 * m - d) := by positivity
    nlinarith
  have hm_gt : (2 : ℝ) ^ d / (c' ^ 2 * Real.log 2) < (m : ℝ) := by
    have hM_lt_m : (M : ℝ) < (m : ℝ) := by exact_mod_cast (show M < m by omega)
    exact lt_trans hM hM_lt_m
  rw [div_lt_iff₀ (by positivity : (0 : ℝ) < c' ^ 2 * Real.log 2)] at hm_gt
  have hpos_m : 0 ≤ (m : ℝ) * (c' ^ 2 * Real.log 2) := by positivity
  linarith

end Disproof

end Boundless.Problems.Curated.HadamardBoostingGap

theorem BR.solution : ¬ (Boundless.Problems.Curated.HadamardBoostingGap.Goal) :=
  Boundless.Problems.Curated.HadamardBoostingGap.disprove_goal
