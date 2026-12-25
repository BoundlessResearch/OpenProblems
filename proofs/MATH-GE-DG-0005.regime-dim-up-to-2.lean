import Boundless.Problems.Curated.HadwigerCovering
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Topology.Bases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

open Boundless.Problems.Curated.HadwigerCovering
open Pointwise

private lemma boundIn_zero : BoundIn 0 := by
  intro K hK
  obtain ⟨_, _, p0, hp0⟩ := hK
  have hp0K : p0 ∈ K := interior_subset hp0
  refine ⟨fun _ => 0, fun _ => 1 / 2, fun _ => by norm_num, fun q _ => ?_⟩
  refine Set.mem_iUnion.mpr ⟨⟨0, by decide⟩, ?_⟩
  refine ⟨0, Set.mem_singleton 0, (1 / 2 : ℝ) • p0, ⟨p0, hp0K, rfl⟩, ?_⟩
  ext i
  exact i.elim0

private lemma boundIn_one : BoundIn 1 := by
  intro K hK
  obtain ⟨hcomp, hconv, p0, hp0⟩ := hK
  have hKne : K.Nonempty := ⟨p0, interior_subset hp0⟩
  let f : EuclideanSpace ℝ (Fin 1) → ℝ := fun p => p 0
  have hfcont : Continuous f := PiLp.continuous_apply 2 (fun _ : Fin 1 => ℝ) 0
  obtain ⟨pmin, hpminK, hmin⟩ := hcomp.exists_isMinOn hKne hfcont.continuousOn
  obtain ⟨pmax, hpmaxK, hmax⟩ := hcomp.exists_isMaxOn hKne hfcont.continuousOn
  obtain ⟨ε, hεpos, hball⟩ := Metric.isOpen_iff.mp isOpen_interior p0 hp0
  have hlt : pmin 0 < pmax 0 := by
    let v : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ => ε / 2)
    have hvnorm : ‖v‖ = ε / 2 := by
      rw [EuclideanSpace.norm_eq]
      simp only [v, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs]
      exact Real.sqrt_sq (by linarith)
    have hplus : p0 + v ∈ K := interior_subset (hball (by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, hvnorm]
      linarith))
    have hminus : p0 - v ∈ K := interior_subset (hball (by
      rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, hvnorm]
      linarith))
    have h1 : pmin 0 ≤ (p0 - v) 0 := hmin hminus
    have h2 : (p0 + v) 0 ≤ pmax 0 := hmax hplus
    have hm : (p0 - v) 0 = p0 0 - ε / 2 := rfl
    have hp : (p0 + v) 0 = p0 0 + ε / 2 := rfl
    linarith
  let x : Fin 2 → EuclideanSpace ℝ (Fin 1) := ![(1 / 3 : ℝ) • pmin, (1 / 3 : ℝ) • pmax]
  let c : Fin 2 → ℝ := fun _ => 2 / 3
  refine ⟨x, c, fun _ => by norm_num [c], fun q hqK => ?_⟩
  have hqmin : pmin 0 ≤ q 0 := hmin hqK
  have hqmax : q 0 ≤ pmax 0 := hmax hqK
  have hdiff : 0 < pmax 0 - pmin 0 := by linarith
  by_cases hmid : q 0 ≤ (pmin 0 + pmax 0) / 2
  · let r : EuclideanSpace ℝ (Fin 1) := (3 / 2 : ℝ) • (q - (1 / 3 : ℝ) • pmin)
    have hr0 : r 0 = (3 / 2 : ℝ) * (q 0 - (1 / 3 : ℝ) * pmin 0) := by
      simp [r]
    have : pmin 0 ≤ r 0 := by linarith
    have : r 0 ≤ pmax 0 := by linarith
    let t : ℝ := (pmax 0 - r 0) / (pmax 0 - pmin 0)
    have ht0 : 0 ≤ t := div_nonneg (by linarith) (le_of_lt hdiff)
    have ht1 : 0 ≤ 1 - t := by
      dsimp only [t]
      rw [sub_nonneg, div_le_one hdiff]
      linarith
    have hcomb : t • pmin + (1 - t) • pmax = r := by
      ext i
      fin_cases i
      change (t • pmin + (1 - t) • pmax) 0 = r 0
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      dsimp only [t]
      field_simp [ne_of_gt hdiff]
      ring
    have hrK : r ∈ K := by
      rw [← hcomb]
      exact hconv hpminK hpmaxK ht0 ht1 (by ring)
    refine Set.mem_iUnion.mpr ⟨0, ?_⟩
    refine ⟨x 0, Set.mem_singleton _, c 0 • r, ⟨r, hrK, rfl⟩, ?_⟩
    ext i
    fin_cases i
    change (x 0 + c 0 • r) 0 = q 0
    simp only [x, c, r, Matrix.cons_val_zero, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply,
      smul_eq_mul]
    ring
  · push Not at hmid
    let r : EuclideanSpace ℝ (Fin 1) := (3 / 2 : ℝ) • (q - (1 / 3 : ℝ) • pmax)
    have hr0 : r 0 = (3 / 2 : ℝ) * (q 0 - (1 / 3 : ℝ) * pmax 0) := by
      simp [r]
    have : pmin 0 ≤ r 0 := by linarith
    have : r 0 ≤ pmax 0 := by linarith
    let t : ℝ := (pmax 0 - r 0) / (pmax 0 - pmin 0)
    have ht0 : 0 ≤ t := div_nonneg (by linarith) (le_of_lt hdiff)
    have ht1 : 0 ≤ 1 - t := by
      dsimp only [t]
      rw [sub_nonneg, div_le_one hdiff]
      linarith
    have hcomb : t • pmin + (1 - t) • pmax = r := by
      ext i
      fin_cases i
      change (t • pmin + (1 - t) • pmax) 0 = r 0
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      dsimp only [t]
      field_simp [ne_of_gt hdiff]
      ring
    have hrK : r ∈ K := by
      rw [← hcomb]
      exact hconv hpminK hpmaxK ht0 ht1 (by ring)
    refine Set.mem_iUnion.mpr ⟨1, ?_⟩
    refine ⟨x 1, Set.mem_singleton _, c 1 • r, ⟨r, hrK, rfl⟩, ?_⟩
    ext i
    fin_cases i
    change (x 1 + c 1 • r) 0 = q 0
    simp only [x, c, r, Matrix.cons_val_one, Matrix.cons_val_zero, PiLp.add_apply,
      PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
    ring

private lemma coveredByHomothets_translate {n m : ℕ}
    (K : Set (EuclideanSpace ℝ (Fin n))) (p0 : EuclideanSpace ℝ (Fin n))
    (hcov : CoveredByHomothets ((fun q => q - p0) '' K) m) :
    CoveredByHomothets K m := by
  obtain ⟨x', c, hc, hsub⟩ := hcov
  refine ⟨fun i => x' i + (1 - c i) • p0, c, hc, fun q hqK => ?_⟩
  have hq' : q - p0 ∈ (fun z => z - p0) '' K := ⟨q, hqK, rfl⟩
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hsub hq')
  rcases hi with ⟨a, ha, b, ⟨r', ⟨r, hrK, rfl⟩, rfl⟩, hab⟩
  rw [Set.mem_singleton_iff] at ha
  subst ha
  dsimp only at hab
  refine Set.mem_iUnion.mpr ⟨i, ?_⟩
  refine ⟨x' i + (1 - c i) • p0, Set.mem_singleton _, c i • r, ⟨r, hrK, rfl⟩, ?_⟩
  have heq : q = x' i + c i • (r - p0) + p0 := by
    calc
      q = (q - p0) + p0 := (sub_add_cancel q p0).symm
      _ = x' i + c i • (r - p0) + p0 := by rw [← hab]
  rw [heq, smul_sub, sub_smul, one_smul]
  abel_nf

private lemma isConvexBody_translate_zero {n : ℕ}
    (K : Set (EuclideanSpace ℝ (Fin n))) (hK : IsConvexBody K)
    (p0 : EuclideanSpace ℝ (Fin n)) (hp0 : p0 ∈ interior K) :
    IsConvexBody ((fun q => q - p0) '' K) ∧ (0 : EuclideanSpace ℝ (Fin n)) ∈
      interior ((fun q => q - p0) '' K) := by
  obtain ⟨hcomp, hconv, _⟩ := hK
  let K' : Set (EuclideanSpace ℝ (Fin n)) := (fun q => q - p0) '' K
  have hcomp' : IsCompact K' :=
    hcomp.image (continuous_id.sub continuous_const)
  have hconv' : Convex ℝ K' := by
    rintro _ ⟨q1, hq1, rfl⟩ _ ⟨q2, hq2, rfl⟩ a b ha hb hab
    refine ⟨a • q1 + b • q2, hconv hq1 hq2 ha hb hab, ?_⟩
    rw [smul_sub, smul_sub]
    have h1 : a • p0 + b • p0 = p0 := by
      rw [← add_smul, hab, one_smul]
    calc
      a • q1 + b • q2 - p0 = a • q1 + b • q2 - (a • p0 + b • p0) := by rw [h1]
      _ = (a • q1 - a • p0) + (b • q2 - b • p0) := by abel_nf
  have h0int : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior K' := by
    let U : Set (EuclideanSpace ℝ (Fin n)) := (fun z => z + p0) ⁻¹' interior K
    have hUopen : IsOpen U := isOpen_interior.preimage (continuous_id.add continuous_const)
    have h0U : (0 : EuclideanSpace ℝ (Fin n)) ∈ U := by
      simpa [U] using hp0
    have hUK' : U ⊆ K' := fun z hz => ⟨z + p0, interior_subset hz, add_sub_cancel_right z p0⟩
    exact mem_interior.mpr ⟨U, hUK', hUopen, h0U⟩
  exact ⟨⟨hcomp', hconv', ⟨0, h0int⟩⟩, h0int⟩

private noncomputable def unitU (θ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![Real.cos θ, Real.sin θ]

private noncomputable def unitV (θ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![-Real.sin θ, Real.cos θ]

private lemma inner_unitU (θ : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    inner ℝ (unitU θ) p = Real.cos θ * p 0 + Real.sin θ * p 1 := by
  simp only [unitU, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

private lemma inner_unitV (θ : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    inner ℝ (unitV θ) p = -Real.sin θ * p 0 + Real.cos θ * p 1 := by
  simp only [unitV, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

private lemma norm_unitU (θ : ℝ) : ‖unitU θ‖ = 1 := by
  rw [EuclideanSpace.norm_eq]
  simp only [unitU, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Real.norm_eq_abs, sq_abs, Real.cos_sq_add_sin_sq, Real.sqrt_one]

private lemma decomp_unitUV (θ : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    p = (inner ℝ (unitU θ) p) • unitU θ + (inner ℝ (unitV θ) p) • unitV θ := by
  ext i
  rw [inner_unitU, inner_unitV]
  fin_cases i
  · change p 0 = ((Real.cos θ * p 0 + Real.sin θ * p 1) • unitU θ +
      (-Real.sin θ * p 0 + Real.cos θ * p 1) • unitV θ) 0
    simp only [unitU, unitV, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero]
    have hcs := Real.cos_sq_add_sin_sq θ
    linear_combination -(p 0) * hcs
  · change p 1 = ((Real.cos θ * p 0 + Real.sin θ * p 1) • unitU θ +
      (-Real.sin θ * p 0 + Real.cos θ * p 1) • unitV θ) 1
    simp only [unitU, unitV, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      Matrix.cons_val_one, Matrix.cons_val_zero]
    have hcs := Real.cos_sq_add_sin_sq θ
    linear_combination -(p 1) * hcs

private lemma unitU_add_pi (θ : ℝ) : unitU (θ + Real.pi) = -unitU θ := by
  ext i
  fin_cases i
  · simp [unitU, Real.cos_add_pi]
  · simp [unitU, Real.sin_add_pi]

private lemma combo_mem_interior_of_zero {n : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin n))} (hconv : Convex ℝ K)
    (h0 : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior K)
    {p : EuclideanSpace ℝ (Fin n)} (hp : p ∈ K)
    {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    β • p ∈ interior K := by
  obtain ⟨ρ, hρpos, hball⟩ := Metric.isOpen_iff.mp isOpen_interior 0 h0
  refine mem_interior.mpr ⟨Metric.ball (β • p) ((1 - β) * ρ), ?_, Metric.isOpen_ball,
    Metric.mem_ball_self (mul_pos (by linarith) hρpos)⟩
  intro q hq
  have h1β : 0 < 1 - β := by linarith
  let w : EuclideanSpace ℝ (Fin n) := (1 - β)⁻¹ • (q - β • p)
  have hwball : w ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) ρ := by
    rw [Metric.mem_ball, dist_zero_right]
    rw [Metric.mem_ball, dist_eq_norm] at hq
    dsimp only [w]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr h1β)]
    rw [inv_mul_lt_iff₀ h1β]
    linarith
  have hwK : w ∈ K := interior_subset (hball hwball)
  have hqeq : q = β • p + (1 - β) • w := by
    dsimp only [w]
    rw [smul_smul, mul_inv_cancel₀ (ne_of_gt h1β), one_smul]
    abel
  rw [hqeq]
  exact hconv hp hwK hβ0 (le_of_lt h1β) (by ring)

private lemma open_triangle_isOpen (θ : ℝ) (a b : EuclideanSpace ℝ (Fin 2))
    (hab : a ≠ b) (hpos : 0 < inner ℝ (unitU θ) a)
    (heq : inner ℝ (unitU θ) b = inner ℝ (unitU θ) a) :
    IsOpen {p : EuclideanSpace ℝ (Fin 2) |
      ∃ s t : ℝ, 0 < s ∧ 0 < t ∧ s + t < 1 ∧ p = s • a + t • b} := by
  set h : ℝ := inner ℝ (unitU θ) a
  set det : ℝ := a 0 * b 1 - a 1 * b 0
  have hdet_ne : det ≠ 0 := by
    intro hdet0
    have h1 : Real.cos θ * a 0 + Real.sin θ * a 1 = h := by
      rw [← inner_unitU]
    have h2 : Real.cos θ * b 0 + Real.sin θ * b 1 = h := by
      rw [← inner_unitU, heq]
    have hc1 : h * (b 1 - a 1) = Real.cos θ * det := by
      dsimp only [det]
      linear_combination -b 1 * h1 + a 1 * h2
    have hc2 : h * (a 0 - b 0) = Real.sin θ * det := by
      dsimp only [det]
      linear_combination b 0 * h1 - a 0 * h2
    rw [hdet0, mul_zero] at hc1 hc2
    have hb1a1 : b 1 = a 1 := by nlinarith
    have ha0b0 : a 0 = b 0 := by nlinarith
    apply hab
    ext i
    fin_cases i
    · exact ha0b0
    · exact hb1a1.symm
  let sfn : EuclideanSpace ℝ (Fin 2) → ℝ := fun p => (b 1 * p 0 - b 0 * p 1) / det
  let tfn : EuclideanSpace ℝ (Fin 2) → ℝ := fun p => (-a 1 * p 0 + a 0 * p 1) / det
  have hTeq : {p : EuclideanSpace ℝ (Fin 2) |
      ∃ s t : ℝ, 0 < s ∧ 0 < t ∧ s + t < 1 ∧ p = s • a + t • b} =
      {p | 0 < sfn p} ∩ {p | 0 < tfn p} ∩ {p | sfn p + tfn p < 1} := by
    ext p
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨s, t, hs, ht, hst, rfl⟩
      have hs_eq : sfn (s • a + t • b) = s := by
        dsimp only [sfn]
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        rw [div_eq_iff hdet_ne]
        dsimp only [det]
        ring
      have ht_eq : tfn (s • a + t • b) = t := by
        dsimp only [tfn]
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        rw [div_eq_iff hdet_ne]
        dsimp only [det]
        ring
      exact ⟨⟨hs_eq.symm ▸ hs, ht_eq.symm ▸ ht⟩, by linarith⟩
    · rintro ⟨⟨hs, ht⟩, hst⟩
      refine ⟨sfn p, tfn p, hs, ht, hst, ?_⟩
      ext i
      fin_cases i
      · change p 0 = (sfn p • a + tfn p • b) 0
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, sfn, tfn]
        field_simp [hdet_ne]
        dsimp only [det]
        ring
      · change p 1 = (sfn p • a + tfn p • b) 1
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, sfn, tfn]
        field_simp [hdet_ne]
        dsimp only [det]
        ring
  rw [hTeq]
  have h0c : Continuous fun p : EuclideanSpace ℝ (Fin 2) => p 0 :=
    PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 0
  have h1c : Continuous fun p : EuclideanSpace ℝ (Fin 2) => p 1 :=
    PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 1
  have hsc : Continuous sfn :=
    ((continuous_const.mul h0c).sub (continuous_const.mul h1c)).div_const det
  have htc : Continuous tfn :=
    ((continuous_const.mul h0c).add (continuous_const.mul h1c)).div_const det
  exact ((isOpen_lt continuous_const hsc).inter (isOpen_lt continuous_const htc)).inter
    (isOpen_lt (hsc.add htc) continuous_const)

private lemma open_triangles_disjoint
    {K : Set (EuclideanSpace ℝ (Fin 2))} (hconv : Convex ℝ K)
    {θ1 θ2 : ℝ} (hθ1 : θ1 ∈ Set.Ioo (0 : ℝ) (2 * Real.pi))
    (hθ2 : θ2 ∈ Set.Ioo (0 : ℝ) (2 * Real.pi)) (hne : θ1 ≠ θ2)
    {a1 b1 a2 b2 : EuclideanSpace ℝ (Fin 2)}
    (ha1K : a1 ∈ K) (hb1K : b1 ∈ K) (hab1 : a1 ≠ b1)
    (ha2K : a2 ∈ K) (hb2K : b2 ∈ K)
    (ha1max : ∀ q ∈ K, inner ℝ (unitU θ1) q ≤ inner ℝ (unitU θ1) a1)
    (hb1max : ∀ q ∈ K, inner ℝ (unitU θ1) q ≤ inner ℝ (unitU θ1) b1)
    (ha2max : ∀ q ∈ K, inner ℝ (unitU θ2) q ≤ inner ℝ (unitU θ2) a2)
    (hb2max : ∀ q ∈ K, inner ℝ (unitU θ2) q ≤ inner ℝ (unitU θ2) b2)
    (hh1pos : 0 < inner ℝ (unitU θ1) a1) (hh2pos : 0 < inner ℝ (unitU θ2) a2)
    {p : EuclideanSpace ℝ (Fin 2)} {s1 t1 s2 t2 : ℝ}
    (hs1 : 0 < s1) (ht1 : 0 < t1) (hs2 : 0 < s2) (ht2 : 0 < t2)
    (hp1 : p = s1 • a1 + t1 • b1) (hp2 : p = s2 • a2 + t2 • b2) : False := by
  set l1 : ℝ := s1 + t1
  set l2 : ℝ := s2 + t2
  have hl1 : 0 < l1 := by linarith
  have hl2 : 0 < l2 := by linarith
  set q1 : EuclideanSpace ℝ (Fin 2) := l1⁻¹ • p
  set q2 : EuclideanSpace ℝ (Fin 2) := l2⁻¹ • p
  have hq1_comb : q1 = (s1 / l1) • a1 + (t1 / l1) • b1 := by
    dsimp only [q1]
    rw [hp1, smul_add, smul_smul, smul_smul]
    simp [div_eq_inv_mul]
  have hq2_comb : q2 = (s2 / l2) • a2 + (t2 / l2) • b2 := by
    dsimp only [q2]
    rw [hp2, smul_add, smul_smul, smul_smul]
    simp [div_eq_inv_mul]
  have hsum1 : s1 / l1 + t1 / l1 = 1 := by
    dsimp only [l1]
    field_simp [ne_of_gt hl1]
  have hsum2 : s2 / l2 + t2 / l2 = 1 := by
    dsimp only [l2]
    field_simp [ne_of_gt hl2]
  have hq1K : q1 ∈ K := by
    rw [hq1_comb]
    exact hconv ha1K hb1K (le_of_lt (div_pos hs1 hl1)) (le_of_lt (div_pos ht1 hl1)) hsum1
  have hq2K : q2 ∈ K := by
    rw [hq2_comb]
    exact hconv ha2K hb2K (le_of_lt (div_pos hs2 hl2)) (le_of_lt (div_pos ht2 hl2)) hsum2
  set h1 : ℝ := inner ℝ (unitU θ1) a1
  set h2 : ℝ := inner ℝ (unitU θ2) a2
  have hbh1 : inner ℝ (unitU θ1) b1 = h1 := le_antisymm (ha1max b1 hb1K) (hb1max a1 ha1K)
  have hbh2 : inner ℝ (unitU θ2) b2 = h2 := le_antisymm (ha2max b2 hb2K) (hb2max a2 ha2K)
  have hq1_val : inner ℝ (unitU θ1) q1 = h1 := by
    rw [hq1_comb, inner_add_right, inner_smul_right, inner_smul_right, hbh1]
    change s1 / l1 * h1 + t1 / l1 * h1 = h1
    rw [← add_mul, hsum1, one_mul]
  have hq2_val : inner ℝ (unitU θ2) q2 = h2 := by
    rw [hq2_comb, inner_add_right, inner_smul_right, inner_smul_right, hbh2]
    change s2 / l2 * h2 + t2 / l2 * h2 = h2
    rw [← add_mul, hsum2, one_mul]
  have hq2_from_q1 : q2 = (l1 / l2) • q1 := by
    dsimp only [q1, q2]
    rw [smul_smul, div_mul_eq_mul_div, mul_inv_cancel₀ (ne_of_gt hl1), one_div]
  have hq1_from_q2 : q1 = (l2 / l1) • q2 := by
    dsimp only [q1, q2]
    rw [smul_smul, div_mul_eq_mul_div, mul_inv_cancel₀ (ne_of_gt hl2), one_div]
  have hl1_le : l1 ≤ l2 := by
    have hle := ha1max q2 hq2K
    rw [hq2_from_q1, inner_smul_right, hq1_val] at hle
    have hdiv : l1 / l2 ≤ 1 := by nlinarith only [hle, hh1pos]
    rwa [div_le_one hl2] at hdiv
  have hl2_le : l2 ≤ l1 := by
    have hle := ha2max q1 hq1K
    rw [hq1_from_q2, inner_smul_right, hq2_val] at hle
    have hdiv : l2 / l1 ≤ 1 := by nlinarith only [hle, hh2pos]
    rwa [div_le_one hl1] at hdiv
  have hl_eq : l1 = l2 := le_antisymm hl1_le hl2_le
  have hq_eq : q1 = q2 := by
    dsimp only [q1, q2]
    rw [hl_eq]
  have hq1_max2 : inner ℝ (unitU θ2) q1 = h2 := by rw [hq_eq, hq2_val]
  have ha1_le2 : inner ℝ (unitU θ2) a1 ≤ h2 := ha2max a1 ha1K
  have hb1_le2 : inner ℝ (unitU θ2) b1 ≤ h2 := ha2max b1 hb1K
  have hcomb2 : (s1 / l1) * inner ℝ (unitU θ2) a1 +
      (t1 / l1) * inner ℝ (unitU θ2) b1 = h2 := by
    rw [← hq1_max2, hq1_comb, inner_add_right, inner_smul_right, inner_smul_right]
  have hs1d : 0 < s1 / l1 := div_pos hs1 hl1
  have ht1d : 0 < t1 / l1 := div_pos ht1 hl1
  have hdiffsum : (s1 / l1) * (h2 - inner ℝ (unitU θ2) a1) +
      (t1 / l1) * (h2 - inner ℝ (unitU θ2) b1) = 0 := by
    linear_combination h2 * hsum1 - hcomb2
  have hpa : 0 ≤ (s1 / l1) * (h2 - inner ℝ (unitU θ2) a1) :=
    mul_nonneg (le_of_lt hs1d) (by linarith)
  have hpb : 0 ≤ (t1 / l1) * (h2 - inner ℝ (unitU θ2) b1) :=
    mul_nonneg (le_of_lt ht1d) (by linarith)
  have hza : (s1 / l1) * (h2 - inner ℝ (unitU θ2) a1) = 0 := by linarith
  have hzb : (t1 / l1) * (h2 - inner ℝ (unitU θ2) b1) = 0 := by linarith
  have ha1_eq2 : inner ℝ (unitU θ2) a1 = h2 := by
    linarith [(mul_eq_zero.mp hza).resolve_left (ne_of_gt hs1d)]
  have hb1_eq2 : inner ℝ (unitU θ2) b1 = h2 := by
    linarith [(mul_eq_zero.mp hzb).resolve_left (ne_of_gt ht1d)]
  have horth1 : Real.cos θ1 * (b1 0 - a1 0) + Real.sin θ1 * (b1 1 - a1 1) = 0 := by
    have ha1' : Real.cos θ1 * a1 0 + Real.sin θ1 * a1 1 = h1 := by rw [← inner_unitU]
    have hb1' : Real.cos θ1 * b1 0 + Real.sin θ1 * b1 1 = h1 := by rw [← inner_unitU, hbh1]
    linarith
  have horth2 : Real.cos θ2 * (b1 0 - a1 0) + Real.sin θ2 * (b1 1 - a1 1) = 0 := by
    have ha2' : Real.cos θ2 * a1 0 + Real.sin θ2 * a1 1 = h2 := by rw [← inner_unitU, ha1_eq2]
    have hb2' : Real.cos θ2 * b1 0 + Real.sin θ2 * b1 1 = h2 := by rw [← inner_unitU, hb1_eq2]
    linarith
  have hsin0 : Real.sin (θ2 - θ1) = 0 := by
    have hsindef : Real.sin (θ2 - θ1) = Real.sin θ2 * Real.cos θ1 - Real.cos θ2 * Real.sin θ1 :=
      Real.sin_sub θ2 θ1
    have hx0 : (b1 0 - a1 0) * Real.sin (θ2 - θ1) = 0 := by
      rw [hsindef]
      linear_combination Real.sin θ2 * horth1 - Real.sin θ1 * horth2
    have hx1 : (b1 1 - a1 1) * Real.sin (θ2 - θ1) = 0 := by
      rw [hsindef]
      linear_combination -Real.cos θ2 * horth1 + Real.cos θ1 * horth2
    by_contra hsn
    have h0eq : b1 0 = a1 0 := by
      have := (mul_eq_zero.mp hx0).resolve_right hsn
      linarith
    have h1eq : b1 1 = a1 1 := by
      have := (mul_eq_zero.mp hx1).resolve_right hsn
      linarith
    apply hab1
    ext i
    fin_cases i
    · exact h0eq.symm
    · exact h1eq.symm
  obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp hsin0
  have hk_lt : (k : ℝ) < 2 := by
    have hlt2 : (k : ℝ) * Real.pi < 2 * Real.pi := by linarith [hθ1.1, hθ2.2]
    exact (mul_lt_mul_iff_left₀ Real.pi_pos).mp hlt2
  have hk_gt : (-2 : ℝ) < (k : ℝ) := by
    have hgt2 : -2 * Real.pi < (k : ℝ) * Real.pi := by linarith [hθ1.2, hθ2.1]
    exact (mul_lt_mul_iff_left₀ Real.pi_pos).mp hgt2
  have hk_int_lt : k < 2 := by exact_mod_cast hk_lt
  have hk_int_gt : -2 < k := by exact_mod_cast hk_gt
  have hk_ne0 : k ≠ 0 := by
    intro hk0
    rw [hk0, Int.cast_zero, zero_mul] at hk
    exact hne (by linarith)
  have hpi : θ2 = θ1 + Real.pi ∨ θ1 = θ2 + Real.pi := by
    have hk1 : k = 1 ∨ k = -1 := by omega
    rcases hk1 with rfl | rfl
    · left
      simp only [Int.cast_one, one_mul] at hk
      linarith
    · right
      simp only [Int.cast_neg, Int.cast_one, neg_mul, one_mul] at hk
      linarith
  have hu_opp : unitU θ2 = -unitU θ1 := by
    rcases hpi with rfl | rfl
    · exact unitU_add_pi θ1
    · rw [unitU_add_pi, neg_neg]
  have hcontr : h2 = -h1 := by
    rw [← hq1_max2, hu_opp, inner_neg_left, hq1_val]
  linarith

private lemma exists_strict_support_angle
    (K : Set (EuclideanSpace ℝ (Fin 2))) (hcomp : IsCompact K) (hconv : Convex ℝ K)
    (h0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ interior K) :
    ∃ (θ : ℝ) (pL pR : EuclideanSpace ℝ (Fin 2)),
      pL ∈ K ∧ pR ∈ K ∧
      (∀ q ∈ K, inner ℝ (unitU θ) q ≤ inner ℝ (unitU θ) pR) ∧
      (∀ q ∈ K, inner ℝ (unitU θ) pL ≤ inner ℝ (unitU θ) q) ∧
      (∀ q ∈ K, inner ℝ (unitU θ) q = inner ℝ (unitU θ) pR → q = pR) ∧
      (∀ q ∈ K, inner ℝ (unitU θ) q = inner ℝ (unitU θ) pL → q = pL) ∧
      inner ℝ (unitU θ) pL < 0 ∧ 0 < inner ℝ (unitU θ) pR := by
  classical
  obtain ⟨ρ, hρpos, hball⟩ := Metric.isOpen_iff.mp isOpen_interior 0 h0
  let F : ℝ → Set (EuclideanSpace ℝ (Fin 2)) :=
    fun θ => {p ∈ K | ∀ q ∈ K, inner ℝ (unitU θ) q ≤ inner ℝ (unitU θ) p}
  have hFne : ∀ θ : ℝ, (F θ).Nonempty := by
    intro θ
    have hcont : Continuous fun q : EuclideanSpace ℝ (Fin 2) => inner ℝ (unitU θ) q :=
      continuous_const.inner continuous_id
    obtain ⟨p, hpK, hpmax⟩ := hcomp.exists_isMaxOn ⟨0, interior_subset h0⟩ hcont.continuousOn
    exact ⟨p, hpK, fun q hq => hpmax hq⟩
  have hFpos : ∀ θ : ℝ, ∀ p ∈ F θ, 0 < inner ℝ (unitU θ) p := by
    intro θ p hp
    have hball_pt : (ρ / 2) • unitU θ ∈ K := interior_subset (hball (by
      rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs,
        abs_of_pos (by linarith), norm_unitU, mul_one]
      linarith))
    have hle := hp.2 ((ρ / 2) • unitU θ) hball_pt
    have hin : inner ℝ (unitU θ) ((ρ / 2) • unitU θ) = ρ / 2 := by
      rw [inner_smul_right, real_inner_self_eq_norm_sq, norm_unitU]
      ring
    linarith
  let Bad : Set ℝ := {θ ∈ Set.Ioo (0 : ℝ) (2 * Real.pi) | ¬ (F θ).Subsingleton}
  have hpair : ∀ θ : ℝ, θ ∈ Bad → ∃ a b : EuclideanSpace ℝ (Fin 2), a ∈ F θ ∧ b ∈ F θ ∧ a ≠ b := by
    intro θ hθ
    have hns := hθ.2
    rw [Set.not_subsingleton_iff] at hns
    obtain ⟨a, ha, b, hb, hab⟩ := hns
    exact ⟨a, b, ha, hb, hab⟩
  let aF : ℝ → EuclideanSpace ℝ (Fin 2) := fun θ =>
    if h : θ ∈ Bad then (hpair θ h).choose else 0
  let bF : ℝ → EuclideanSpace ℝ (Fin 2) := fun θ =>
    if h : θ ∈ Bad then (hpair θ h).choose_spec.choose else 0
  have haFbF : ∀ θ ∈ Bad, aF θ ∈ F θ ∧ bF θ ∈ F θ ∧ aF θ ≠ bF θ := by
    intro θ hθ
    simp only [aF, bF, hθ, ↓reduceDIte]
    exact (hpair θ hθ).choose_spec.choose_spec
  let T : ℝ → Set (EuclideanSpace ℝ (Fin 2)) := fun θ =>
    {p | ∃ s t : ℝ, 0 < s ∧ 0 < t ∧ s + t < 1 ∧ p = s • aF θ + t • bF θ}
  have hTne : ∀ θ ∈ Bad, (T θ).Nonempty := fun θ _ =>
    ⟨(1 / 3 : ℝ) • aF θ + (1 / 3 : ℝ) • bF θ, 1 / 3, 1 / 3, by norm_num, by norm_num,
      by norm_num, rfl⟩
  have hTopen : ∀ θ ∈ Bad, IsOpen (T θ) := by
    intro θ hθ
    obtain ⟨haF, hbF, hab⟩ := haFbF θ hθ
    exact open_triangle_isOpen θ (aF θ) (bF θ) hab (hFpos θ (aF θ) haF)
      (le_antisymm (haF.2 _ hbF.1) (hbF.2 _ haF.1))
  have hTdisj : Bad.PairwiseDisjoint T := by
    intro θ1 hθ1 θ2 hθ2 hne
    rw [Function.onFun, Set.disjoint_iff]
    rintro p ⟨⟨s1, t1, hs1, ht1, _, hp1⟩, ⟨s2, t2, hs2, ht2, _, hp2⟩⟩
    obtain ⟨ha1, hb1, hab1⟩ := haFbF θ1 hθ1
    obtain ⟨ha2, hb2, _⟩ := haFbF θ2 hθ2
    exact open_triangles_disjoint hconv hθ1.1 hθ2.1 hne ha1.1 hb1.1 hab1 ha2.1 hb2.1
      ha1.2 hb1.2 ha2.2 hb2.2 (hFpos θ1 _ ha1) (hFpos θ2 _ ha2) hs1 ht1 hs2 ht2 hp1 hp2
  have hBadCount : Bad.Countable := hTdisj.countable_of_isOpen hTopen hTne
  have hShiftCount : ((fun θ : ℝ => θ + Real.pi) ⁻¹' Bad).Countable :=
    hBadCount.preimage (add_left_injective Real.pi)
  have hUnionCount : (Bad ∪ (fun θ : ℝ => θ + Real.pi) ⁻¹' Bad).Countable :=
    hBadCount.union hShiftCount
  have hIooUncount : ¬ (Set.Ioo (0 : ℝ) Real.pi).Countable := by
    rw [Cardinal.Real.Ioo_countable_iff]
    linarith [Real.pi_pos]
  have hExists : ∃ θ ∈ Set.Ioo (0 : ℝ) Real.pi,
      θ ∉ Bad ∪ (fun θ : ℝ => θ + Real.pi) ⁻¹' Bad := by
    by_contra hall
    push Not at hall
    exact hIooUncount (hUnionCount.mono hall)
  obtain ⟨θ, hθIoo, hθnot⟩ := hExists
  have hθ1 : θ ∉ Bad := fun h => hθnot (Or.inl h)
  have hθ2 : θ + Real.pi ∉ Bad := fun h => hθnot (Or.inr h)
  have hSubR : (F θ).Subsingleton := by
    by_contra hns
    exact hθ1 ⟨⟨hθIoo.1, by linarith [hθIoo.2, Real.pi_pos]⟩, hns⟩
  have hSubL : (F (θ + Real.pi)).Subsingleton := by
    by_contra hns
    exact hθ2 ⟨⟨by linarith [hθIoo.1, Real.pi_pos], by linarith [hθIoo.2]⟩, hns⟩
  obtain ⟨pR, hpR⟩ := hFne θ
  obtain ⟨pL, hpL⟩ := hFne (θ + Real.pi)
  refine ⟨θ, pL, pR, hpL.1, hpR.1, hpR.2, ?_, ?_, ?_, ?_, hFpos θ pR hpR⟩
  · intro q hqK
    have hle := hpL.2 q hqK
    rw [unitU_add_pi, inner_neg_left, inner_neg_left] at hle
    linarith
  · intro q hqK hqeq
    exact hSubR ⟨hqK, fun z hz => hqeq.symm ▸ hpR.2 z hz⟩ hpR
  · intro q hqK hqeq
    refine hSubL ⟨hqK, fun z hz => ?_⟩ hpL
    have hle := hpL.2 z hz
    rw [unitU_add_pi, inner_neg_left, inner_neg_left] at hle ⊢
    linarith
  · have hposL := hFpos (θ + Real.pi) pL hpL
    rw [unitU_add_pi, inner_neg_left] at hposL
    linarith

private lemma illumination_to_homothets {n m : ℕ}
    (K : Set (EuclideanSpace ℝ (Fin n))) (hcomp : IsCompact K) (hconv : Convex ℝ K)
    (h0 : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior K)
    (d : Fin m → EuclideanSpace ℝ (Fin n))
    (hillum : ∀ p ∈ K, ∃ i : Fin m, ∃ t : ℝ, 0 < t ∧ p + t • d i ∈ interior K) :
    CoveredByHomothets K m := by
  classical
  obtain ⟨R0, hR0⟩ := hcomp.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin n))
  set R : ℝ := max R0 1
  have hRpos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hRbound : ∀ q ∈ K, ‖q‖ ≤ R := fun q hq => by
    have h1 : q ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R0 := hR0 hq
    rw [Metric.mem_closedBall, dist_zero_right] at h1
    exact le_trans h1 (le_max_left _ _)
  set D : ℝ := 1 + ∑ j : Fin m, ‖d j‖
  have hDpos : 0 < D := by
    have hnn : 0 ≤ ∑ j : Fin m, ‖d j‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
    linarith
  have hDbound : ∀ i : Fin m, ‖d i‖ ≤ D := fun i => by
    have h1 : ‖d i‖ ≤ ∑ j : Fin m, ‖d j‖ :=
      Finset.single_le_sum (fun j _ => norm_nonneg (d j)) (Finset.mem_univ i)
    linarith
  have hlocal : ∀ p : K, ∃ (i : Fin m) (t ε : ℝ),
      0 < t ∧ 0 < ε ∧ Metric.ball (p.1 + t • d i) ε ⊆ interior K := by
    intro p
    obtain ⟨i, t, ht, hint⟩ := hillum p.1 p.2
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior (p.1 + t • d i) hint
    exact ⟨i, t, ε, ht, hε, hball⟩
  let ip : K → Fin m := fun p => (hlocal p).choose
  let tp : K → ℝ := fun p => (hlocal p).choose_spec.choose
  let εp : K → ℝ := fun p => (hlocal p).choose_spec.choose_spec.choose
  have htp_pos : ∀ p : K, 0 < tp p := fun p => (hlocal p).choose_spec.choose_spec.choose_spec.1
  have hεp_pos : ∀ p : K, 0 < εp p := fun p => (hlocal p).choose_spec.choose_spec.choose_spec.2.1
  have hballp : ∀ p : K, Metric.ball (p.1 + tp p • d (ip p)) (εp p) ⊆ interior K :=
    fun p => (hlocal p).choose_spec.choose_spec.choose_spec.2.2
  let U : K → Set (EuclideanSpace ℝ (Fin n)) := fun p => Metric.ball p.1 (εp p / 4)
  have hcover : K ⊆ ⋃ p : K, U p := fun q hq =>
    Set.mem_iUnion.mpr ⟨⟨q, hq⟩, Metric.mem_ball_self (by linarith [hεp_pos ⟨q, hq⟩])⟩
  obtain ⟨F, hFcov⟩ := hcomp.elim_finite_subcover U (fun _ => Metric.isOpen_ball) hcover
  have hFne : F.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have h0in := hFcov (interior_subset h0)
    simp [hemp] at h0in
  let Mp : K → ℝ := fun p => max (2 * tp p) (8 * tp p * (R + tp p * D) / εp p + 1)
  let δp : K → ℝ := fun p => tp p / 2
  obtain ⟨pM, _, hMmax⟩ := Finset.exists_max_image F Mp hFne
  obtain ⟨pδ, hpδ, hδmin⟩ := Finset.exists_min_image F δp hFne
  set M : ℝ := Mp pM
  set δ : ℝ := δp pδ
  have hδpos : 0 < δ := by
    dsimp only [δ, δp]
    linarith [htp_pos pδ]
  have hδ_lt_M : δ < M := by
    have h2 : δ < 2 * tp pδ := by
      dsimp only [δ, δp]
      linarith [htp_pos pδ]
    have h3 : 2 * tp pδ ≤ Mp pδ := le_max_left _ _
    have h4 : Mp pδ ≤ M := hMmax pδ hpδ
    linarith
  have hMpos : 0 < M := lt_trans hδpos hδ_lt_M
  set c : ℝ := 1 - δ / M
  have hc_lt1 : c < 1 := by
    dsimp only [c]
    have := div_pos hδpos hMpos
    linarith
  have hc_pos : 0 < c := by
    dsimp only [c]
    have : δ / M < 1 := (div_lt_one hMpos).mpr hδ_lt_M
    linarith
  refine ⟨fun i => -(δ • d i), fun _ => c, fun _ => ⟨hc_pos, hc_lt1⟩, fun q hqK => ?_⟩
  have hqcov := hFcov hqK
  simp only [Set.mem_iUnion] at hqcov
  obtain ⟨p, hpF, hqU⟩ := hqcov
  set i := ip p
  set t := tp p
  set ε := εp p
  have htpos : 0 < t := htp_pos p
  have hεpos : 0 < ε := hεp_pos p
  have hδ_le_t2 : δ ≤ t / 2 := hδmin p hpF
  have hMp_le_M : Mp p ≤ M := hMmax p hpF
  have h2t_le_M : 2 * t ≤ M := le_trans (le_max_left _ _) hMp_le_M
  have hbig_le_M : 8 * t * (R + t * D) / ε + 1 ≤ M := le_trans (le_max_right _ _) hMp_le_M
  have hc_ge_half : (1 / 2 : ℝ) ≤ c := by
    dsimp only [c]
    have h1 : δ / M ≤ 1 / 4 := by
      rw [div_le_iff₀ hMpos]
      linarith
    linarith
  let z : EuclideanSpace ℝ (Fin n) :=
    q + t • d i + c⁻¹ • ((t / M) • q + (δ * t / M) • d i)
  have hz_ball : z ∈ Metric.ball (p.1 + t • d i) ε := by
    rw [Metric.mem_ball, dist_eq_norm]
    have hdiff_eq : z - (p.1 + t • d i) =
        (q - p.1) + c⁻¹ • ((t / M) • q + (δ * t / M) • d i) := by
      dsimp only [z]
      abel
    rw [hdiff_eq]
    have hqp : ‖q - p.1‖ < ε / 4 := by
      simpa [U, Metric.mem_ball, dist_eq_norm] using hqU
    have hcinv_le : c⁻¹ ≤ 2 := by
      rw [inv_le_iff_one_le_mul₀ hc_pos]
      linarith
    have hnorm_tail : ‖c⁻¹ • ((t / M) • q + (δ * t / M) • d i)‖ ≤
        2 * ((t / M) * R + (δ * t / M) * D) := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hc_pos)]
      have htri : ‖(t / M) • q + (δ * t / M) • d i‖ ≤ (t / M) * R + (δ * t / M) * D := by
        calc
          ‖(t / M) • q + (δ * t / M) • d i‖ ≤ ‖(t / M) • q‖ + ‖(δ * t / M) • d i‖ :=
            norm_add_le _ _
          _ = (t / M) * ‖q‖ + (δ * t / M) * ‖d i‖ := by
            rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
              abs_of_pos (div_pos htpos hMpos), abs_of_pos (div_pos (mul_pos hδpos htpos) hMpos)]
          _ ≤ (t / M) * R + (δ * t / M) * D :=
            add_le_add (mul_le_mul_of_nonneg_left (hRbound q hqK) (le_of_lt (div_pos htpos hMpos)))
              (mul_le_mul_of_nonneg_left (hDbound i)
                (le_of_lt (div_pos (mul_pos hδpos htpos) hMpos)))
      have hnn : 0 ≤ ‖(t / M) • q + (δ * t / M) • d i‖ := norm_nonneg _
      have : 0 ≤ (t / M) * R + (δ * t / M) * D :=
        add_nonneg (mul_nonneg (le_of_lt (div_pos htpos hMpos)) (le_of_lt hRpos))
          (mul_nonneg (le_of_lt (div_pos (mul_pos hδpos htpos) hMpos)) (le_of_lt hDpos))
      nlinarith
    have htail_lt : 2 * ((t / M) * R + (δ * t / M) * D) < ε / 4 := by
      have : δ ≤ t := by linarith
      have hstep1 : 2 * ((t / M) * R + (δ * t / M) * D) ≤ 2 * (t * (R + t * D) / M) := by
        have hnum : (t / M) * R + (δ * t / M) * D ≤ t * (R + t * D) / M := by
          have heq1 : (t / M) * R + (δ * t / M) * D = t * (R + δ * D) / M := by ring
          rw [heq1]
          exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
            (by nlinarith [hDpos]) (le_of_lt htpos)) (le_of_lt hMpos)
        linarith
      have hstep2 : 8 * t * (R + t * D) / ε < M := by linarith
      have hstep3 : 8 * t * (R + t * D) < M * ε := (div_lt_iff₀ hεpos).mp hstep2
      have hstep4 : 2 * (t * (R + t * D) / M) < ε / 4 := by
        have : 2 * (t * (R + t * D) / M) = (2 * t * (R + t * D)) / M := by ring
        rw [this, div_lt_iff₀ hMpos]
        linarith
      linarith
    have htri2 := norm_add_le (q - p.1) (c⁻¹ • ((t / M) • q + (δ * t / M) • d i))
    linarith
  have hzK : z ∈ K := interior_subset (hballp p hz_ball)
  let r : EuclideanSpace ℝ (Fin n) := c⁻¹ • (q + δ • d i)
  have hr_comb : r = (1 - δ / t) • q + (δ / t) • z := by
    have h1 : (1 - δ / t) • q + (δ / t) • z =
        q + δ • d i + c⁻¹ • ((δ / M) • q + (δ * δ / M) • d i) := by
      dsimp only [z]
      rw [smul_add, smul_add, smul_smul, smul_smul, smul_add, smul_smul, smul_smul,
        sub_smul, one_smul]
      have hc1 : δ / t * t = δ := div_mul_cancel₀ δ (ne_of_gt htpos)
      have hc2 : δ / t * c⁻¹ * (t / M) = c⁻¹ * (δ / M) := by
        field_simp [ne_of_gt htpos, ne_of_gt hMpos, ne_of_gt hc_pos]
      have hc3 : δ / t * c⁻¹ * (δ * t / M) = c⁻¹ * (δ * δ / M) := by
        field_simp [ne_of_gt htpos, ne_of_gt hMpos, ne_of_gt hc_pos]
      rw [hc1, hc2, hc3, mul_smul, mul_smul, ← smul_add]
      abel
    rw [h1]
    dsimp only [r]
    have h2 : q + δ • d i = c⁻¹ • (c • q + (c * δ) • d i) := by
      rw [smul_add, smul_smul, smul_smul, inv_mul_cancel₀ (ne_of_gt hc_pos), one_smul,
        ← mul_assoc, inv_mul_cancel₀ (ne_of_gt hc_pos), one_mul]
    conv_rhs => rw [h2]
    rw [← smul_add]
    congr 1
    have hadd_q : c • q + (δ / M) • q = q := by
      rw [← add_smul]
      have : c + δ / M = 1 := by dsimp only [c]; ring
      rw [this, one_smul]
    have hadd_d : (c * δ) • d i + (δ * δ / M) • d i = δ • d i := by
      rw [← add_smul]
      have : c * δ + δ * δ / M = δ := by dsimp only [c]; ring
      rw [this]
    calc
      q + δ • d i = (c • q + (δ / M) • q) + ((c * δ) • d i + (δ * δ / M) • d i) := by
        rw [hadd_q, hadd_d]
      _ = (c • q + (c * δ) • d i) + ((δ / M) • q + (δ * δ / M) • d i) := by abel
  have hrK : r ∈ K := by
    rw [hr_comb]
    refine hconv hqK hzK ?_ (le_of_lt (div_pos hδpos htpos)) (by ring)
    rw [sub_nonneg, div_le_one htpos]
    linarith
  refine Set.mem_iUnion.mpr ⟨i, ?_⟩
  refine ⟨-(δ • d i), Set.mem_singleton _, c • r, ⟨r, hrK, rfl⟩, ?_⟩
  dsimp only [r]
  rw [smul_smul, mul_inv_cancel₀ (ne_of_gt hc_pos), one_smul]
  abel

private lemma boundIn_two : BoundIn 2 := by
  intro K hK
  have ⟨_, _, p0, hp0⟩ := hK
  obtain ⟨hK', h0⟩ := isConvexBody_translate_zero K hK p0 hp0
  apply coveredByHomothets_translate K p0
  set K' : Set (EuclideanSpace ℝ (Fin 2)) := (fun q => q - p0) '' K
  obtain ⟨hcomp, hconv, _⟩ := hK'
  obtain ⟨θ, pL, pR, hpLK, hpRK, hmaxR, hminL, huniqR, huniqL, hLneg, hRpos⟩ :=
    exists_strict_support_angle K' hcomp hconv h0
  let d : Fin 4 → EuclideanSpace ℝ (Fin 2) := ![unitV θ, -unitV θ, -pL, -pR]
  apply illumination_to_homothets K' hcomp hconv h0 d
  intro p hpK
  by_cases hpL_eq : p = pL
  · refine ⟨2, 1, one_pos, ?_⟩
    subst hpL_eq
    simpa [d] using h0
  · by_cases hpR_eq : p = pR
    · refine ⟨3, 1, one_pos, ?_⟩
      subst hpR_eq
      simpa [d] using h0
    · have hltR : inner ℝ (unitU θ) p < inner ℝ (unitU θ) pR :=
        lt_of_le_of_ne (hmaxR p hpK) (fun heq => hpR_eq (huniqR p hpK heq))
      have hgtL : inner ℝ (unitU θ) pL < inner ℝ (unitU θ) p :=
        lt_of_le_of_ne (hminL p hpK) (fun heq => hpL_eq (huniqL p hpK heq.symm))
      obtain ⟨q, hqint, hqinner⟩ : ∃ q ∈ interior K',
          inner ℝ (unitU θ) q = inner ℝ (unitU θ) p := by
        rcases lt_trichotomy (inner ℝ (unitU θ) p) 0 with hneg | hzero | hpos
        · let β : ℝ := inner ℝ (unitU θ) p / inner ℝ (unitU θ) pL
          have hβ0 : 0 ≤ β := le_of_lt (div_pos_of_neg_of_neg hneg hLneg)
          have hβ1 : β < 1 := by
            dsimp only [β]
            rw [div_lt_one_of_neg hLneg]
            exact hgtL
          refine ⟨β • pL, combo_mem_interior_of_zero hconv h0 hpLK hβ0 hβ1, ?_⟩
          rw [inner_smul_right]
          dsimp only [β]
          exact div_mul_cancel₀ _ (ne_of_lt hLneg)
        · exact ⟨0, h0, by simp [hzero]⟩
        · let β : ℝ := inner ℝ (unitU θ) p / inner ℝ (unitU θ) pR
          have hβ0 : 0 ≤ β := le_of_lt (div_pos hpos hRpos)
          have hβ1 : β < 1 := (div_lt_one hRpos).mpr hltR
          refine ⟨β • pR, combo_mem_interior_of_zero hconv h0 hpRK hβ0 hβ1, ?_⟩
          rw [inner_smul_right]
          dsimp only [β]
          exact div_mul_cancel₀ _ (ne_of_gt hRpos)
      set s : ℝ := inner ℝ (unitV θ) (q - p)
      have hqp_eq : q - p = s • unitV θ := by
        have hdec := decomp_unitUV θ (q - p)
        have hu0 : inner ℝ (unitU θ) (q - p) = 0 := by
          rw [inner_sub_right, hqinner, sub_self]
        rw [hu0, zero_smul, zero_add] at hdec
        exact hdec
      rcases lt_trichotomy s 0 with hsneg | hs0 | hspos
      · refine ⟨1, -s, by linarith, ?_⟩
        have heq : p + (-s) • d 1 = q := by
          simp only [d, Matrix.cons_val_one, Matrix.cons_val_zero, smul_neg, neg_smul, neg_neg]
          rw [← hqp_eq]
          abel
        rw [heq]
        exact hqint
      · have hqp : q = p := by
          rw [hs0, zero_smul] at hqp_eq
          exact sub_eq_zero.mp hqp_eq
        have hpint : p ∈ interior K' := hqp ▸ hqint
        obtain ⟨ε, hεpos, hball⟩ := Metric.isOpen_iff.mp isOpen_interior p hpint
        refine ⟨0, ε / 2, by linarith, hball ?_⟩
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
        have hvn : ‖unitV θ‖ = 1 := by
          rw [EuclideanSpace.norm_eq]
          simp only [unitV, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
            Real.norm_eq_abs, sq_abs, neg_sq]
          rw [add_comm, Real.cos_sq_add_sin_sq, Real.sqrt_one]
        simp only [d, Matrix.cons_val_zero]
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith), hvn, mul_one]
        linarith
      · refine ⟨0, s, hspos, ?_⟩
        have heq : p + s • d 0 = q := by
          simp only [d, Matrix.cons_val_zero]
          rw [← hqp_eq]
          abel
        rw [heq]
        exact hqint

theorem BR.solution : Boundless.Problems.Curated.HadwigerCovering.LowDimensions := by
  intro n hn
  interval_cases n
  · exact boundIn_zero
  · exact boundIn_one
  · exact boundIn_two
