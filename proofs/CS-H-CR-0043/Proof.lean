import Boundless.Problems.CR40.GeometryExtensions
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Topology.Order.Compact

open scoped BigOperators
open CertifiedRobustness20.GeometryExtensions

namespace CS_H_CR_0043_Proof

private def KIntZ (o i : Fin 2) (a b : Fin 3) : ℤ :=
  match o.val, i.val, a.val, b.val with
  | 0, 0, 0, 0 => -1
  | 0, 0, 0, 2 => 1
  | 0, 0, 2, 0 => 1
  | 0, 0, 2, 2 => 1
  | 1, 1, 0, 0 => 1
  | 1, 1, 0, 2 => 1
  | 1, 1, 2, 0 => -1
  | 1, 1, 2, 2 => 1
  | _, _, _, _ => 0

private def KInt : Kernel := fun o i a b => (KIntZ o i a b : ℝ)

private noncomputable def KStar : Kernel :=
  fun o i a b => KInt o i a b / Real.sqrt 5

private def vLInt : Kernel := fun o i a b =>
  if o = 0 ∧ i = 1 then -KInt 1 1 a b
  else if o = 1 ∧ i = 0 then KInt 0 0 a b
  else 0

private def vRInt : Kernel := fun o i a b =>
  if o = 0 ∧ i = 1 then -KInt 0 0 a b
  else if o = 1 ∧ i = 0 then KInt 1 1 a b
  else 0

private def kInner (X Y : Kernel) : ℝ :=
  ∑ o : Fin 2, ∑ i : Fin 2, ∑ a : Fin 3, ∑ b : Fin 3, X o i a b * Y o i a b

private def kNormSq (X : Kernel) : ℝ :=
  ∑ o : Fin 2, ∑ i : Fin 2, ∑ a : Fin 3, ∑ b : Fin 3, (X o i a b) ^ 2

private def kSub (X Y : Kernel) : Kernel :=
  fun o i a b => X o i a b - Y o i a b

private def kAdd (X Y : Kernel) : Kernel :=
  fun o i a b => X o i a b + Y o i a b

private noncomputable def leftRot (θ : ℝ) (K : Kernel) : Kernel :=
  fun o i a b =>
    if o = 0 then Real.cos θ * K 0 i a b - Real.sin θ * K 1 i a b
    else Real.sin θ * K 0 i a b + Real.cos θ * K 1 i a b

private noncomputable def rightRot (φ : ℝ) (K : Kernel) : Kernel :=
  fun o i a b =>
    if i = 0 then Real.cos φ * K o 0 a b + Real.sin φ * K o 1 a b
    else -Real.sin φ * K o 0 a b + Real.cos φ * K o 1 a b

private noncomputable def rotKernel (θ φ : ℝ) (K : Kernel) : Kernel :=
  rightRot φ (leftRot θ K)

private def autocorr (K : Kernel) (i1 i2 : Fin 2) (dr dc : Fin 5) : ℝ :=
  ∑ o : Fin 2, ∑ a1 : Fin 3, ∑ b1 : Fin 3, ∑ a2 : Fin 3, ∑ b2 : Fin 3,
    if (a1.val + 5 - a2.val) % 5 = dr.val ∧ (b1.val + 5 - b2.val) % 5 = dc.val then
      K o i1 a1 b1 * K o i2 a2 b2
    else 0

private def autocorrPenalty (K : Kernel) : ℝ :=
  ∑ i1 : Fin 2, ∑ i2 : Fin 2, ∑ dr : Fin 5, ∑ dc : Fin 5,
    (autocorr K i1 i2 dr dc - if i1 = i2 ∧ dr = 0 ∧ dc = 0 then 1 else 0) ^ 2

private lemma mod5_pair_iff (r1 r2 : Fin 5) (a1 a2 : Fin 3) (tr : Fin 5) :
    (r1.val = (tr.val + 5 - a1.val) % 5 ∧ r2.val = (tr.val + 5 - a2.val) % 5) ↔
    (tr = ⟨(r1.val + a1.val) % 5, Nat.mod_lt _ (by decide)⟩ ∧
      (a1.val + 5 - a2.val) % 5 = (r2 - r1).val) := by
  have hsub : (r2 - r1).val = (r2.val + 5 - r1.val) % 5 := by
    fin_cases r1 <;> fin_cases r2 <;> decide
  rw [hsub, Fin.ext_iff]
  dsimp only
  have hr1 := r1.isLt; have hr2 := r2.isLt; have ha1 := a1.isLt; have ha2 := a2.isLt; have htr := tr.isLt
  omega

private lemma convInner_eq_autocorr (K : Kernel) (i1 i2 : Fin 2) (r1 c1 r2 c2 : Fin 5) :
    (∑ t : Pixel, convolutionEntry K t (i1, r1, c1) * convolutionEntry K t (i2, r2, c2)) =
      autocorr K i1 i2 (r2 - r1) (c2 - c1) := by
  unfold convolutionEntry autocorr
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun o _ => ?_
  rw [Fintype.sum_prod_type]
  have hmul : ∀ tr tc : Fin 5,
      (∑ a1 : Fin 3, ∑ b1 : Fin 3,
        if r1.val = (tr.val + 5 - a1.val) % 5 ∧ c1.val = (tc.val + 5 - b1.val) % 5 then
          K o i1 a1 b1 else 0) *
      (∑ a2 : Fin 3, ∑ b2 : Fin 3,
        if r2.val = (tr.val + 5 - a2.val) % 5 ∧ c2.val = (tc.val + 5 - b2.val) % 5 then
          K o i2 a2 b2 else 0) =
      ∑ a1 : Fin 3, ∑ b1 : Fin 3, ∑ a2 : Fin 3, ∑ b2 : Fin 3,
        if (r1.val = (tr.val + 5 - a1.val) % 5 ∧ r2.val = (tr.val + 5 - a2.val) % 5) ∧
           (c1.val = (tc.val + 5 - b1.val) % 5 ∧ c2.val = (tc.val + 5 - b2.val) % 5) then
          K o i1 a1 b1 * K o i2 a2 b2
        else 0 := by
    intro tr tc
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun a1 _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun b1 _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a2 _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b2 _ => ?_
    by_cases hA : r1.val = (tr.val + 5 - a1.val) % 5 <;>
    by_cases hB : c1.val = (tc.val + 5 - b1.val) % 5 <;>
    by_cases hC : r2.val = (tr.val + 5 - a2.val) % 5 <;>
    by_cases hD : c2.val = (tc.val + 5 - b2.val) % 5 <;>
    simp [hA, hB, hC, hD]
  simp_rw [hmul]
  have hswap : ∀ f : Fin 5 → Fin 5 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ,
      (∑ tr : Fin 5, ∑ tc : Fin 5, ∑ a1 : Fin 3, ∑ b1 : Fin 3, ∑ a2 : Fin 3, ∑ b2 : Fin 3,
        f tr tc a1 b1 a2 b2) =
      (∑ a1 : Fin 3, ∑ b1 : Fin 3, ∑ a2 : Fin 3, ∑ b2 : Fin 3, ∑ tr : Fin 5, ∑ tc : Fin 5,
        f tr tc a1 b1 a2 b2) := by
    intro f
    have h1 : ∀ g : Fin 5 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ,
        (∑ t : Fin 5, ∑ a1 : Fin 3, ∑ b1 : Fin 3, ∑ a2 : Fin 3, ∑ b2 : Fin 3, g t a1 b1 a2 b2) =
        (∑ a1 : Fin 3, ∑ b1 : Fin 3, ∑ a2 : Fin 3, ∑ b2 : Fin 3, ∑ t : Fin 5, g t a1 b1 a2 b2) := by
      intro g
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a1 _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b1 _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a2 _ => ?_
      rw [Finset.sum_comm]
    calc
      (∑ tr : Fin 5, ∑ tc : Fin 5, ∑ a1 : Fin 3, ∑ b1 : Fin 3, ∑ a2 : Fin 3, ∑ b2 : Fin 3,
          f tr tc a1 b1 a2 b2)
        = ∑ tr : Fin 5, ∑ a1 : Fin 3, ∑ b1 : Fin 3, ∑ a2 : Fin 3, ∑ b2 : Fin 3, ∑ tc : Fin 5,
            f tr tc a1 b1 a2 b2 := by
          refine Finset.sum_congr rfl fun tr _ => h1 (fun tc a1 b1 a2 b2 => f tr tc a1 b1 a2 b2)
      _ = ∑ a1 : Fin 3, ∑ b1 : Fin 3, ∑ a2 : Fin 3, ∑ b2 : Fin 3, ∑ tr : Fin 5, ∑ tc : Fin 5,
            f tr tc a1 b1 a2 b2 := h1 (fun tr a1 b1 a2 b2 => ∑ tc : Fin 5, f tr tc a1 b1 a2 b2)
  rw [hswap]
  refine Finset.sum_congr rfl fun a1 _ => Finset.sum_congr rfl fun b1 _ =>
    Finset.sum_congr rfl fun a2 _ => Finset.sum_congr rfl fun b2 _ => ?_
  have hcond : ∀ tr tc : Fin 5,
      ((r1.val = (tr.val + 5 - a1.val) % 5 ∧ r2.val = (tr.val + 5 - a2.val) % 5) ∧
       (c1.val = (tc.val + 5 - b1.val) % 5 ∧ c2.val = (tc.val + 5 - b2.val) % 5)) ↔
      (tr = ⟨(r1.val + a1.val) % 5, Nat.mod_lt _ (by decide)⟩ ∧
       tc = ⟨(c1.val + b1.val) % 5, Nat.mod_lt _ (by decide)⟩ ∧
       (a1.val + 5 - a2.val) % 5 = (r2 - r1).val ∧
       (b1.val + 5 - b2.val) % 5 = (c2 - c1).val) := by
    intro tr tc
    rw [mod5_pair_iff r1 r2 a1 a2 tr, mod5_pair_iff c1 c2 b1 b2 tc]
    tauto
  simp_rw [hcond]
  by_cases h : (a1.val + 5 - a2.val) % 5 = (r2 - r1).val ∧ (b1.val + 5 - b2.val) % 5 = (c2 - c1).val
  · simp only [h, and_true, ite_true]
    rw [Finset.sum_eq_single ⟨(r1.val + a1.val) % 5, Nat.mod_lt _ (by decide)⟩]
    · simp only [true_and]
      rw [Finset.sum_eq_single ⟨(c1.val + b1.val) % 5, Nat.mod_lt _ (by decide)⟩]
      · simp
      · intro b _ hb; simp [hb]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · intro a _ ha; simp [ha]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  · simp only [h, ite_false]
    refine Finset.sum_eq_zero fun tr _ => Finset.sum_eq_zero fun tc _ => ?_
    have hnot : ¬ (tr = ⟨(r1.val + a1.val) % 5, Nat.mod_lt _ (by decide)⟩ ∧
        tc = ⟨(c1.val + b1.val) % 5, Nat.mod_lt _ (by decide)⟩ ∧
        (a1.val + 5 - a2.val) % 5 = (r2 - r1).val ∧
        (b1.val + 5 - b2.val) % 5 = (c2 - c1).val) := by
      rintro ⟨_, _, h1, h2⟩; exact h ⟨h1, h2⟩
    simp

private lemma orthogonalityPenalty_eq_25_autocorr (K : Kernel) :
    orthogonalityPenalty K = 25 * autocorrPenalty K := by
  unfold orthogonalityPenalty autocorrPenalty
  have hinner : ∀ (i1 i2 : Fin 2) (r1 c1 r2 c2 : Fin 5),
      ((∑ t : Pixel, convolutionEntry K t (i1, r1, c1) * convolutionEntry K t (i2, r2, c2)) -
        if (i1, r1, c1) = (i2, r2, c2) then 1 else 0) ^ 2 =
      (autocorr K i1 i2 (r2 - r1) (c2 - c1) -
        if i1 = i2 ∧ r2 - r1 = 0 ∧ c2 - c1 = 0 then 1 else 0) ^ 2 := by
    intro i1 i2 r1 c1 r2 c2
    rw [convInner_eq_autocorr]
    have heq : ((i1, r1, c1) = (i2, r2, c2)) ↔ (i1 = i2 ∧ r2 - r1 = 0 ∧ c2 - c1 = 0) := by
      simp [Prod.ext_iff, sub_eq_zero, eq_comm]
    simp only [heq]
  have hshift : ∀ (i1 i2 : Fin 2) (r1 c1 : Fin 5),
      (∑ r2 : Fin 5, ∑ c2 : Fin 5,
        (autocorr K i1 i2 (r2 - r1) (c2 - c1) -
          if i1 = i2 ∧ r2 - r1 = 0 ∧ c2 - c1 = 0 then 1 else 0) ^ 2) =
      (∑ dr : Fin 5, ∑ dc : Fin 5,
        (autocorr K i1 i2 dr dc - if i1 = i2 ∧ dr = 0 ∧ dc = 0 then 1 else 0) ^ 2) := by
    intro i1 i2 r1 c1
    refine Fintype.sum_equiv (Equiv.subRight r1) _ _ fun r2 => ?_
    refine Fintype.sum_equiv (Equiv.subRight c1) _ _ fun c2 => ?_
    rfl
  rw [Fintype.sum_prod_type]
  have hstep :
      (∑ i1 : Fin 2, ∑ p1 : Fin 5 × Fin 5, ∑ j : Pixel,
        ((∑ t : Pixel, convolutionEntry K t (i1, p1) * convolutionEntry K t j) -
          if (i1, p1) = j then 1 else 0) ^ 2) =
      (∑ i1 : Fin 2, ∑ r1 : Fin 5, ∑ c1 : Fin 5, ∑ i2 : Fin 2, ∑ r2 : Fin 5, ∑ c2 : Fin 5,
        (autocorr K i1 i2 (r2 - r1) (c2 - c1) -
          if i1 = i2 ∧ r2 - r1 = 0 ∧ c2 - c1 = 0 then 1 else 0) ^ 2) := by
    refine Finset.sum_congr rfl fun i1 _ => ?_
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun r1 _ => Finset.sum_congr rfl fun c1 _ => ?_
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i2 _ => ?_
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun r2 _ => Finset.sum_congr rfl fun c2 _ => ?_
    exact hinner i1 i2 r1 c1 r2 c2
  rw [hstep]
  calc
    (∑ i1 : Fin 2, ∑ r1 : Fin 5, ∑ c1 : Fin 5, ∑ i2 : Fin 2, ∑ r2 : Fin 5, ∑ c2 : Fin 5,
      (autocorr K i1 i2 (r2 - r1) (c2 - c1) -
        if i1 = i2 ∧ r2 - r1 = 0 ∧ c2 - c1 = 0 then 1 else 0) ^ 2)
      = ∑ i1 : Fin 2, ∑ i2 : Fin 2, ∑ r1 : Fin 5, ∑ c1 : Fin 5,
          ∑ r2 : Fin 5, ∑ c2 : Fin 5,
            (autocorr K i1 i2 (r2 - r1) (c2 - c1) -
              if i1 = i2 ∧ r2 - r1 = 0 ∧ c2 - c1 = 0 then 1 else 0) ^ 2 := by
        refine Finset.sum_congr rfl fun i1 _ => ?_
        calc
          (∑ r1 : Fin 5, ∑ c1 : Fin 5, ∑ i2 : Fin 2, ∑ r2 : Fin 5, ∑ c2 : Fin 5,
              (autocorr K i1 i2 (r2 - r1) (c2 - c1) -
                if i1 = i2 ∧ r2 - r1 = 0 ∧ c2 - c1 = 0 then 1 else 0) ^ 2)
            = ∑ r1 : Fin 5, ∑ i2 : Fin 2, ∑ c1 : Fin 5, ∑ r2 : Fin 5, ∑ c2 : Fin 5,
                (autocorr K i1 i2 (r2 - r1) (c2 - c1) -
                  if i1 = i2 ∧ r2 - r1 = 0 ∧ c2 - c1 = 0 then 1 else 0) ^ 2 := by
              refine Finset.sum_congr rfl fun r1 _ => Finset.sum_comm
          _ = ∑ i2 : Fin 2, ∑ r1 : Fin 5, ∑ c1 : Fin 5, ∑ r2 : Fin 5, ∑ c2 : Fin 5,
                (autocorr K i1 i2 (r2 - r1) (c2 - c1) -
                  if i1 = i2 ∧ r2 - r1 = 0 ∧ c2 - c1 = 0 then 1 else 0) ^ 2 := Finset.sum_comm
    _ = ∑ i1 : Fin 2, ∑ i2 : Fin 2, ∑ _r1 : Fin 5, ∑ _c1 : Fin 5,
          ∑ dr : Fin 5, ∑ dc : Fin 5,
            (autocorr K i1 i2 dr dc - if i1 = i2 ∧ dr = 0 ∧ dc = 0 then 1 else 0) ^ 2 := by
        refine Finset.sum_congr rfl fun i1 _ => Finset.sum_congr rfl fun i2 _ =>
          Finset.sum_congr rfl fun r1 _ => Finset.sum_congr rfl fun c1 _ => hshift i1 i2 r1 c1
    _ = 25 * ∑ i1 : Fin 2, ∑ i2 : Fin 2, ∑ dr : Fin 5, ∑ dc : Fin 5,
          (autocorr K i1 i2 dr dc - if i1 = i2 ∧ dr = 0 ∧ dc = 0 then 1 else 0) ^ 2 := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        simp_rw [← Finset.mul_sum]
        ring

private lemma autocorr_leftRot (θ : ℝ) (K : Kernel) (i1 i2 : Fin 2) (dr dc : Fin 5) :
    autocorr (leftRot θ K) i1 i2 dr dc = autocorr K i1 i2 dr dc := by
  unfold autocorr leftRot
  simp only [Fin.sum_univ_two, Fin.isValue, ite_true, ite_false, one_ne_zero]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a1 _ => ?_
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b1 _ => ?_
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a2 _ => ?_
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b2 _ => ?_
  split_ifs
  · calc
      (Real.cos θ * K 0 i1 a1 b1 - Real.sin θ * K 1 i1 a1 b1) *
          (Real.cos θ * K 0 i2 a2 b2 - Real.sin θ * K 1 i2 a2 b2) +
        (Real.sin θ * K 0 i1 a1 b1 + Real.cos θ * K 1 i1 a1 b1) *
          (Real.sin θ * K 0 i2 a2 b2 + Real.cos θ * K 1 i2 a2 b2)
        = (Real.sin θ ^ 2 + Real.cos θ ^ 2) *
            (K 0 i1 a1 b1 * K 0 i2 a2 b2 + K 1 i1 a1 b1 * K 1 i2 a2 b2) := by ring
      _ = K 0 i1 a1 b1 * K 0 i2 a2 b2 + K 1 i1 a1 b1 * K 1 i2 a2 b2 := by
        rw [Real.sin_sq_add_cos_sq, one_mul]
  · ring

private lemma autocorrPenalty_rightRot (φ : ℝ) (K : Kernel) :
    autocorrPenalty (rightRot φ K) = autocorrPenalty K := by
  unfold autocorrPenalty
  have hswap : ∀ M : Fin 2 → Fin 2 → Fin 5 → Fin 5 → ℝ,
      (∑ i1 : Fin 2, ∑ i2 : Fin 2, ∑ dr : Fin 5, ∑ dc : Fin 5, M i1 i2 dr dc) =
      (∑ dr : Fin 5, ∑ dc : Fin 5, ∑ i1 : Fin 2, ∑ i2 : Fin 2, M i1 i2 dr dc) := by
    intro M
    have h1 : ∀ f : Fin 2 → Fin 5 → Fin 5 → ℝ,
        (∑ i : Fin 2, ∑ dr : Fin 5, ∑ dc : Fin 5, f i dr dc) =
        (∑ dr : Fin 5, ∑ dc : Fin 5, ∑ i : Fin 2, f i dr dc) := by
      intro f
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun dr _ => Finset.sum_comm
    calc
      (∑ i1 : Fin 2, ∑ i2 : Fin 2, ∑ dr : Fin 5, ∑ dc : Fin 5, M i1 i2 dr dc)
        = ∑ i1 : Fin 2, ∑ dr : Fin 5, ∑ dc : Fin 5, ∑ i2 : Fin 2, M i1 i2 dr dc :=
          Finset.sum_congr rfl fun i1 _ => h1 (fun i2 dr dc => M i1 i2 dr dc)
      _ = ∑ dr : Fin 5, ∑ dc : Fin 5, ∑ i1 : Fin 2, ∑ i2 : Fin 2, M i1 i2 dr dc :=
          h1 (fun i1 dr dc => ∑ i2 : Fin 2, M i1 i2 dr dc)
  rw [hswap, hswap]
  refine Finset.sum_congr rfl fun dr _ => Finset.sum_congr rfl fun dc _ => ?_
  set c := Real.cos φ
  set s := Real.sin φ
  have hcs : s ^ 2 + c ^ 2 = 1 := Real.sin_sq_add_cos_sq φ
  set r00 := autocorr K 0 0 dr dc
  set r01 := autocorr K 0 1 dr dc
  set r10 := autocorr K 1 0 dr dc
  set r11 := autocorr K 1 1 dr dc
  have hlin : ∀ (α β γ δ : ℝ) (f : Fin 2 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ),
      (∑ o : Fin 2, ∑ a1 : Fin 3, ∑ b1 : Fin 3, ∑ a2 : Fin 3, ∑ b2 : Fin 3,
        if (a1.val + 5 - a2.val) % 5 = dr.val ∧ (b1.val + 5 - b2.val) % 5 = dc.val then
          f o a1 b1 a2 b2 else 0) =
      (∑ o : Fin 2, ∑ a1 : Fin 3, ∑ b1 : Fin 3, ∑ a2 : Fin 3, ∑ b2 : Fin 3,
        if (a1.val + 5 - a2.val) % 5 = dr.val ∧ (b1.val + 5 - b2.val) % 5 = dc.val then
          α * (K o 0 a1 b1 * K o 0 a2 b2) + β * (K o 0 a1 b1 * K o 1 a2 b2) +
          γ * (K o 1 a1 b1 * K o 0 a2 b2) + δ * (K o 1 a1 b1 * K o 1 a2 b2) else 0) →
      (∑ o : Fin 2, ∑ a1 : Fin 3, ∑ b1 : Fin 3, ∑ a2 : Fin 3, ∑ b2 : Fin 3,
        if (a1.val + 5 - a2.val) % 5 = dr.val ∧ (b1.val + 5 - b2.val) % 5 = dc.val then
          f o a1 b1 a2 b2 else 0) = α * r00 + β * r01 + γ * r10 + δ * r11 := by
    intro α β γ δ f hfeq
    rw [hfeq]
    unfold r00 r01 r10 r11 autocorr
    simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun o _ => Finset.sum_congr rfl fun a1 _ =>
      Finset.sum_congr rfl fun b1 _ => Finset.sum_congr rfl fun a2 _ =>
        Finset.sum_congr rfl fun b2 _ => by split_ifs <;> ring
  have h00 : autocorr (rightRot φ K) 0 0 dr dc = c * c * r00 + c * s * r01 + s * c * r10 + s * s * r11 := by
    unfold autocorr rightRot
    simp only [Fin.isValue, ite_true]
    exact hlin (c * c) (c * s) (s * c) (s * s) _ (by
      refine Finset.sum_congr rfl fun o _ => Finset.sum_congr rfl fun a1 _ =>
        Finset.sum_congr rfl fun b1 _ => Finset.sum_congr rfl fun a2 _ =>
          Finset.sum_congr rfl fun b2 _ => by split_ifs <;> ring)
  have h01 : autocorr (rightRot φ K) 0 1 dr dc = -c * s * r00 + c * c * r01 - s * s * r10 + s * c * r11 := by
    unfold autocorr rightRot
    simp only [Fin.isValue, ite_true, ite_false, one_ne_zero]
    have h := hlin (-c * s) (c * c) (-s * s) (s * c)
      (fun o a1 b1 a2 b2 => (c * K o 0 a1 b1 + s * K o 1 a1 b1) * (-s * K o 0 a2 b2 + c * K o 1 a2 b2)) (by
      refine Finset.sum_congr rfl fun o _ => Finset.sum_congr rfl fun a1 _ =>
        Finset.sum_congr rfl fun b1 _ => Finset.sum_congr rfl fun a2 _ =>
          Finset.sum_congr rfl fun b2 _ => by split_ifs <;> ring)
    linarith
  have h10 : autocorr (rightRot φ K) 1 0 dr dc = -s * c * r00 - s * s * r01 + c * c * r10 + c * s * r11 := by
    unfold autocorr rightRot
    simp only [Fin.isValue, ite_true, ite_false, one_ne_zero]
    have h := hlin (-s * c) (-s * s) (c * c) (c * s)
      (fun o a1 b1 a2 b2 => (-s * K o 0 a1 b1 + c * K o 1 a1 b1) * (c * K o 0 a2 b2 + s * K o 1 a2 b2)) (by
      refine Finset.sum_congr rfl fun o _ => Finset.sum_congr rfl fun a1 _ =>
        Finset.sum_congr rfl fun b1 _ => Finset.sum_congr rfl fun a2 _ =>
          Finset.sum_congr rfl fun b2 _ => by split_ifs <;> ring)
    linarith
  have h11 : autocorr (rightRot φ K) 1 1 dr dc = s * s * r00 - s * c * r01 - c * s * r10 + c * c * r11 := by
    unfold autocorr rightRot
    simp only [Fin.isValue, ite_false, one_ne_zero]
    have h := hlin (s * s) (-s * c) (-c * s) (c * c)
      (fun o a1 b1 a2 b2 => (-s * K o 0 a1 b1 + c * K o 1 a1 b1) * (-s * K o 0 a2 b2 + c * K o 1 a2 b2)) (by
      refine Finset.sum_congr rfl fun o _ => Finset.sum_congr rfl fun a1 _ =>
        Finset.sum_congr rfl fun b1 _ => Finset.sum_congr rfl fun a2 _ =>
          Finset.sum_congr rfl fun b2 _ => by split_ifs <;> ring)
    linarith
  simp only [Fin.sum_univ_two, Fin.isValue, true_and, false_and, zero_ne_one, one_ne_zero, ite_false, sub_zero]
  rw [h00, h01, h10, h11]
  change (c * c * r00 + c * s * r01 + s * c * r10 + s * s * r11 - if dr = 0 ∧ dc = 0 then 1 else 0) ^ 2 +
      (-c * s * r00 + c * c * r01 - s * s * r10 + s * c * r11) ^ 2 +
      ((-s * c * r00 - s * s * r01 + c * c * r10 + c * s * r11) ^ 2 +
        (s * s * r00 - s * c * r01 - c * s * r10 + c * c * r11 - if dr = 0 ∧ dc = 0 then 1 else 0) ^ 2) =
      (r00 - if dr = 0 ∧ dc = 0 then 1 else 0) ^ 2 + r01 ^ 2 +
      (r10 ^ 2 + (r11 - if dr = 0 ∧ dc = 0 then 1 else 0) ^ 2)
  by_cases h0 : dr = 0 ∧ dc = 0
  · simp only [h0, true_and, ite_true]
    have key :
        (c * c * r00 + c * s * r01 + s * c * r10 + s * s * r11 - 1) ^ 2 +
        (-c * s * r00 + c * c * r01 - s * s * r10 + s * c * r11) ^ 2 +
        ((-s * c * r00 - s * s * r01 + c * c * r10 + c * s * r11) ^ 2 +
         (s * s * r00 - s * c * r01 - c * s * r10 + c * c * r11 - 1) ^ 2) -
        ((r00 - 1) ^ 2 + r01 ^ 2 + (r10 ^ 2 + (r11 - 1) ^ 2)) =
        (s ^ 2 + c ^ 2 - 1) * ((s ^ 2 + c ^ 2 + 1) * (r00 ^ 2 + r01 ^ 2 + r10 ^ 2 + r11 ^ 2) - 2 * (r00 + r11)) := by
      ring
    have hz : (s ^ 2 + c ^ 2 - 1) * ((s ^ 2 + c ^ 2 + 1) * (r00 ^ 2 + r01 ^ 2 + r10 ^ 2 + r11 ^ 2) - 2 * (r00 + r11)) = 0 := by
      rw [hcs]; ring
    linarith
  · simp only [h0, ite_false, sub_zero]
    have key :
        (c * c * r00 + c * s * r01 + s * c * r10 + s * s * r11) ^ 2 +
        (-c * s * r00 + c * c * r01 - s * s * r10 + s * c * r11) ^ 2 +
        ((-s * c * r00 - s * s * r01 + c * c * r10 + c * s * r11) ^ 2 +
         (s * s * r00 - s * c * r01 - c * s * r10 + c * c * r11) ^ 2) -
        (r00 ^ 2 + r01 ^ 2 + (r10 ^ 2 + r11 ^ 2)) =
        (s ^ 2 + c ^ 2 - 1) * (s ^ 2 + c ^ 2 + 1) * (r00 ^ 2 + r01 ^ 2 + r10 ^ 2 + r11 ^ 2) := by
      ring
    have hz : (s ^ 2 + c ^ 2 - 1) * (s ^ 2 + c ^ 2 + 1) * (r00 ^ 2 + r01 ^ 2 + r10 ^ 2 + r11 ^ 2) = 0 := by
      rw [hcs]; ring
    linarith

private lemma orthogonalityPenalty_rotKernel (θ φ : ℝ) (K : Kernel) :
    orthogonalityPenalty (rotKernel θ φ K) = orthogonalityPenalty K := by
  rw [orthogonalityPenalty_eq_25_autocorr, orthogonalityPenalty_eq_25_autocorr]
  unfold rotKernel
  rw [autocorrPenalty_rightRot]
  unfold autocorrPenalty
  simp_rw [autocorr_leftRot]

private lemma leftRot_add (θ₁ θ₂ : ℝ) (K : Kernel) :
    leftRot θ₁ (leftRot θ₂ K) = leftRot (θ₁ + θ₂) K := by
  ext o i a b
  unfold leftRot
  fin_cases o <;> simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, ite_true, ite_false, one_ne_zero]
  · rw [Real.cos_add, Real.sin_add]; ring
  · rw [Real.cos_add, Real.sin_add]; ring

private lemma rightRot_add (φ₁ φ₂ : ℝ) (K : Kernel) :
    rightRot φ₁ (rightRot φ₂ K) = rightRot (φ₁ + φ₂) K := by
  ext o i a b
  unfold rightRot
  fin_cases i <;> simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, ite_true, ite_false, one_ne_zero]
  · rw [Real.cos_add, Real.sin_add]; ring
  · rw [Real.cos_add, Real.sin_add]; ring

private lemma leftRot_rightRot_comm (θ φ : ℝ) (K : Kernel) :
    leftRot θ (rightRot φ K) = rightRot φ (leftRot θ K) := by
  ext o i a b
  unfold leftRot rightRot
  fin_cases o <;> fin_cases i <;>
    simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, ite_true, ite_false, one_ne_zero] <;> ring

private lemma rotKernel_zero (K : Kernel) : rotKernel 0 0 K = K := by
  ext o i a b
  unfold rotKernel rightRot leftRot
  fin_cases o <;> fin_cases i <;> simp

private lemma rotKernel_periodic_left (θ φ : ℝ) (k : ℤ) (K : Kernel) :
    rotKernel (θ + k * (2 * Real.pi)) φ K = rotKernel θ φ K := by
  ext o i a b
  unfold rotKernel rightRot leftRot
  fin_cases o <;> fin_cases i <;>
    simp [Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]

private lemma rotKernel_periodic_right (θ φ : ℝ) (k : ℤ) (K : Kernel) :
    rotKernel θ (φ + k * (2 * Real.pi)) K = rotKernel θ φ K := by
  ext o i a b
  unfold rotKernel rightRot leftRot
  fin_cases o <;> fin_cases i <;>
    simp [Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]

private lemma exists_gauge_fixed_rot (K : Kernel) :
    ∃ θ φ : ℝ,
      kernelDistanceSquared (rotKernel θ φ K) KStar ≤ kernelDistanceSquared K KStar ∧
      kInner (kSub (rotKernel θ φ K) KStar) vLInt = 0 ∧
      kInner (kSub (rotKernel θ φ K) KStar) vRInt = 0 := by
  let f : ℝ × ℝ → ℝ := fun p => kernelDistanceSquared (rotKernel p.1 p.2 K) KStar
  let S : Set (ℝ × ℝ) := Set.Icc 0 (2 * Real.pi) ×ˢ Set.Icc 0 (2 * Real.pi)
  have hS_comp : IsCompact S := isCompact_Icc.prod isCompact_Icc
  have hS_ne : S.Nonempty := ⟨(0, 0), ⟨⟨le_rfl, by positivity⟩, ⟨le_rfl, by positivity⟩⟩⟩
  have hf_cont : Continuous f := by
    unfold f kernelDistanceSquared rotKernel rightRot leftRot
    simp only [Fin.sum_univ_two, Fin.isValue, ite_true, ite_false, one_ne_zero]
    fun_prop
  obtain ⟨⟨θ₀, φ₀⟩, hmem, hmin⟩ := hS_comp.exists_isMinOn hS_ne hf_cont.continuousOn
  have hglobal : ∀ θ φ : ℝ, f (θ₀, φ₀) ≤ f (θ, φ) := by
    intro θ φ
    have hpi : 0 < 2 * Real.pi := by positivity
    let k1 : ℤ := ⌊θ / (2 * Real.pi)⌋
    let k2 : ℤ := ⌊φ / (2 * Real.pi)⌋
    let θ' : ℝ := θ - k1 * (2 * Real.pi)
    let φ' : ℝ := φ - k2 * (2 * Real.pi)
    have hθ' : θ' ∈ Set.Icc 0 (2 * Real.pi) := by
      constructor
      · have := Int.floor_le (θ / (2 * Real.pi))
        have h1 : (k1 : ℝ) * (2 * Real.pi) ≤ θ := by
          have := mul_le_mul_of_nonneg_right this hpi.le
          rwa [div_mul_cancel₀ _ hpi.ne'] at this
        linarith
      · have := Int.lt_floor_add_one (θ / (2 * Real.pi))
        have h1 : θ < ((k1 : ℝ) + 1) * (2 * Real.pi) := by
          have := mul_lt_mul_of_pos_right this hpi
          rwa [div_mul_cancel₀ _ hpi.ne'] at this
        linarith
    have hφ' : φ' ∈ Set.Icc 0 (2 * Real.pi) := by
      constructor
      · have := Int.floor_le (φ / (2 * Real.pi))
        have h1 : (k2 : ℝ) * (2 * Real.pi) ≤ φ := by
          have := mul_le_mul_of_nonneg_right this hpi.le
          rwa [div_mul_cancel₀ _ hpi.ne'] at this
        linarith
      · have := Int.lt_floor_add_one (φ / (2 * Real.pi))
        have h1 : φ < ((k2 : ℝ) + 1) * (2 * Real.pi) := by
          have := mul_lt_mul_of_pos_right this hpi
          rwa [div_mul_cancel₀ _ hpi.ne'] at this
        linarith
    have heq : f (θ', φ') = f (θ, φ) := by
      unfold f
      have h1 : θ' + k1 * (2 * Real.pi) = θ := by ring
      have h2 : φ' + k2 * (2 * Real.pi) = φ := by ring
      rw [← h1, ← h2, rotKernel_periodic_left, rotKernel_periodic_right]
    rw [← heq]
    exact hmin ⟨hθ', hφ'⟩
  refine ⟨θ₀, φ₀, ?_, ?_, ?_⟩
  · have := hglobal 0 0
    simpa [f, rotKernel_zero] using this
  · set K' := rotKernel θ₀ φ₀ K
    let gL : ℝ → ℝ := fun t => kernelDistanceSquared (leftRot t K') KStar
    have hgL_min : IsLocalMin gL 0 := by
      refine Filter.Eventually.of_forall fun t => ?_
      change kernelDistanceSquared (leftRot 0 K') KStar ≤ kernelDistanceSquared (leftRot t K') KStar
      have h0 : leftRot 0 K' = K' := by
        ext o i a b; unfold leftRot; fin_cases o <;> simp
      have ht : leftRot t K' = rotKernel (t + θ₀) φ₀ K := by
        unfold K' rotKernel
        rw [leftRot_rightRot_comm, leftRot_add]
      rw [h0, ht]
      exact hglobal (t + θ₀) φ₀
    have hgL_eq : gL = fun t => ∑ i : Fin 2, ∑ a : Fin 3, ∑ b : Fin 3,
        ((Real.cos t * K' 0 i a b - Real.sin t * K' 1 i a b - KStar 0 i a b) ^ 2 +
         (Real.sin t * K' 0 i a b + Real.cos t * K' 1 i a b - KStar 1 i a b) ^ 2) := by
      funext t
      unfold gL kernelDistanceSquared leftRot
      simp only [Fin.sum_univ_two, Fin.isValue, ite_true, ite_false, one_ne_zero]
      simp_rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
    have hgL_deriv : HasDerivAt gL
        (∑ i : Fin 2, ∑ a : Fin 3, ∑ b : Fin 3,
          (2 * (K' 0 i a b - KStar 0 i a b) * (-K' 1 i a b) +
           2 * (K' 1 i a b - KStar 1 i a b) * (K' 0 i a b))) 0 := by
      rw [hgL_eq]
      refine HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun a _ => HasDerivAt.fun_sum fun b _ => ?_
      have hc : HasDerivAt Real.cos 0 0 := by simpa using Real.hasDerivAt_cos 0
      have hs : HasDerivAt Real.sin 1 0 := by simpa using Real.hasDerivAt_sin 0
      have h1 : HasDerivAt (fun t => (Real.cos t * K' 0 i a b - Real.sin t * K' 1 i a b - KStar 0 i a b) ^ 2)
          (2 * (K' 0 i a b - KStar 0 i a b) * (-K' 1 i a b)) 0 := by
        have hu := ((hc.mul_const (K' 0 i a b)).sub (hs.mul_const (K' 1 i a b))).sub_const (KStar 0 i a b)
        simpa using hu.fun_pow 2
      have h2 : HasDerivAt (fun t => (Real.sin t * K' 0 i a b + Real.cos t * K' 1 i a b - KStar 1 i a b) ^ 2)
          (2 * (K' 1 i a b - KStar 1 i a b) * (K' 0 i a b)) 0 := by
        have hu := ((hs.mul_const (K' 0 i a b)).add (hc.mul_const (K' 1 i a b))).sub_const (KStar 1 i a b)
        simpa using hu.fun_pow 2
      exact h1.add h2
    have hzero : (∑ i : Fin 2, ∑ a : Fin 3, ∑ b : Fin 3,
        (2 * (K' 0 i a b - KStar 0 i a b) * (-K' 1 i a b) +
         2 * (K' 1 i a b - KStar 1 i a b) * (K' 0 i a b))) = 0 := by
      rw [← hgL_deriv.deriv]
      exact hgL_min.deriv_eq_zero
    have hcancel : ∀ (i : Fin 2) (a b : Fin 3),
        2 * (K' 0 i a b - KStar 0 i a b) * (-K' 1 i a b) +
        2 * (K' 1 i a b - KStar 1 i a b) * (K' 0 i a b) =
        2 * ((K' 0 i a b - KStar 0 i a b) * (-KStar 1 i a b) +
             (K' 1 i a b - KStar 1 i a b) * (KStar 0 i a b)) := by
      intro i a b; ring
    simp_rw [hcancel] at hzero
    have hsqrt5 : Real.sqrt 5 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    have hK01 : ∀ a b : Fin 3, KInt 0 1 a b = 0 := fun a b => by
      fin_cases a <;> fin_cases b <;> rfl
    have hK10 : ∀ a b : Fin 3, KInt 1 0 a b = 0 := fun a b => by
      fin_cases a <;> fin_cases b <;> rfl
    have hinner_eq : (∑ i : Fin 2, ∑ a : Fin 3, ∑ b : Fin 3,
        2 * ((K' 0 i a b - KStar 0 i a b) * (-KStar 1 i a b) +
             (K' 1 i a b - KStar 1 i a b) * (KStar 0 i a b))) =
        (2 / Real.sqrt 5) * kInner (kSub K' KStar) vLInt := by
      unfold kInner kSub vLInt KStar
      simp only [Fin.sum_univ_two, Fin.isValue, ite_true, ite_false, zero_ne_one, one_ne_zero,
        true_and, false_and, hK01, hK10, zero_div, neg_zero, mul_zero, add_zero, zero_add,
        Finset.sum_const_zero]
      simp_rw [mul_add, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      ring
    rw [hinner_eq] at hzero
    have h2 : (2 / Real.sqrt 5 : ℝ) ≠ 0 := div_ne_zero (by norm_num) hsqrt5
    exact (mul_eq_zero.mp hzero).resolve_left h2
  · set K' := rotKernel θ₀ φ₀ K
    let gR : ℝ → ℝ := fun t => kernelDistanceSquared (rightRot t K') KStar
    have hgR_min : IsLocalMin gR 0 := by
      refine Filter.Eventually.of_forall fun t => ?_
      change kernelDistanceSquared (rightRot 0 K') KStar ≤ kernelDistanceSquared (rightRot t K') KStar
      have h0 : rightRot 0 K' = K' := by
        ext o i a b; unfold rightRot; fin_cases i <;> simp
      have ht : rightRot t K' = rotKernel θ₀ (t + φ₀) K := by
        unfold K' rotKernel
        rw [rightRot_add]
      rw [h0, ht]
      exact hglobal θ₀ (t + φ₀)
    have hgR_eq : gR = fun t => ∑ o : Fin 2, ∑ a : Fin 3, ∑ b : Fin 3,
        ((Real.cos t * K' o 0 a b + Real.sin t * K' o 1 a b - KStar o 0 a b) ^ 2 +
         (-Real.sin t * K' o 0 a b + Real.cos t * K' o 1 a b - KStar o 1 a b) ^ 2) := by
      funext t
      unfold gR kernelDistanceSquared rightRot
      refine Finset.sum_congr rfl fun o _ => ?_
      simp only [Fin.sum_univ_two, Fin.isValue, ite_true, ite_false, one_ne_zero]
      simp_rw [← Finset.sum_add_distrib]
    have hgR_deriv : HasDerivAt gR
        (∑ o : Fin 2, ∑ a : Fin 3, ∑ b : Fin 3,
          (2 * (K' o 0 a b - KStar o 0 a b) * (K' o 1 a b) +
           2 * (K' o 1 a b - KStar o 1 a b) * (-K' o 0 a b))) 0 := by
      rw [hgR_eq]
      refine HasDerivAt.fun_sum fun o _ => HasDerivAt.fun_sum fun a _ => HasDerivAt.fun_sum fun b _ => ?_
      have hc : HasDerivAt Real.cos 0 0 := by simpa using Real.hasDerivAt_cos 0
      have hs : HasDerivAt Real.sin 1 0 := by simpa using Real.hasDerivAt_sin 0
      have h1 : HasDerivAt (fun t => (Real.cos t * K' o 0 a b + Real.sin t * K' o 1 a b - KStar o 0 a b) ^ 2)
          (2 * (K' o 0 a b - KStar o 0 a b) * (K' o 1 a b)) 0 := by
        have hu := ((hc.mul_const (K' o 0 a b)).add (hs.mul_const (K' o 1 a b))).sub_const (KStar o 0 a b)
        simpa using hu.fun_pow 2
      have h2 : HasDerivAt (fun t => (-Real.sin t * K' o 0 a b + Real.cos t * K' o 1 a b - KStar o 1 a b) ^ 2)
          (2 * (K' o 1 a b - KStar o 1 a b) * (-K' o 0 a b)) 0 := by
        have hu := (((hs.neg).mul_const (K' o 0 a b)).add (hc.mul_const (K' o 1 a b))).sub_const (KStar o 1 a b)
        simpa using hu.fun_pow 2
      exact h1.add h2
    have hzero : (∑ o : Fin 2, ∑ a : Fin 3, ∑ b : Fin 3,
        (2 * (K' o 0 a b - KStar o 0 a b) * (K' o 1 a b) +
         2 * (K' o 1 a b - KStar o 1 a b) * (-K' o 0 a b))) = 0 := by
      rw [← hgR_deriv.deriv]
      exact hgR_min.deriv_eq_zero
    have hcancel : ∀ (o : Fin 2) (a b : Fin 3),
        2 * (K' o 0 a b - KStar o 0 a b) * (K' o 1 a b) +
        2 * (K' o 1 a b - KStar o 1 a b) * (-K' o 0 a b) =
        2 * ((K' o 0 a b - KStar o 0 a b) * (KStar o 1 a b) +
             (K' o 1 a b - KStar o 1 a b) * (-KStar o 0 a b)) := by
      intro o a b; ring
    simp_rw [hcancel] at hzero
    have hsqrt5 : Real.sqrt 5 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    have hK01 : ∀ a b : Fin 3, KInt 0 1 a b = 0 := fun a b => by
      fin_cases a <;> fin_cases b <;> rfl
    have hK10 : ∀ a b : Fin 3, KInt 1 0 a b = 0 := fun a b => by
      fin_cases a <;> fin_cases b <;> rfl
    have hinner_eq : (∑ o : Fin 2, ∑ a : Fin 3, ∑ b : Fin 3,
        2 * ((K' o 0 a b - KStar o 0 a b) * (KStar o 1 a b) +
             (K' o 1 a b - KStar o 1 a b) * (-KStar o 0 a b))) =
        (2 / Real.sqrt 5) * kInner (kSub K' KStar) vRInt := by
      unfold kInner kSub vRInt KStar
      simp only [Fin.sum_univ_two, Fin.isValue, ite_true, ite_false, zero_ne_one, one_ne_zero,
        true_and, false_and, hK01, hK10, zero_div, neg_zero, mul_zero, add_zero, zero_add,
        Finset.sum_const_zero]
      simp_rw [mul_add, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      ring
    rw [hinner_eq] at hzero
    have h2 : (2 / Real.sqrt 5 : ℝ) ≠ 0 := div_ne_zero (by norm_num) hsqrt5
    exact (mul_eq_zero.mp hzero).resolve_left h2

private def e0IntZ (i1 i2 : Fin 2) (dr dc : Fin 5) : ℤ :=
  (∑ o : Fin 2, ∑ a1 : Fin 3, ∑ b1 : Fin 3, ∑ a2 : Fin 3, ∑ b2 : Fin 3,
    if (a1.val + 5 - a2.val) % 5 = dr.val ∧ (b1.val + 5 - b2.val) % 5 = dc.val then
      KIntZ o i1 a1 b1 * KIntZ o i2 a2 b2
    else 0) - if i1 = i2 ∧ dr = 0 ∧ dc = 0 then 5 else 0

private def e0ValZ (i1 i2 : Fin 2) (dr dc : Fin 5) : ℤ :=
  match i1.val, i2.val, dr.val, dc.val with
  | 0, 0, 0, 0 => -1
  | 0, 0, 2, 2 => -1
  | 0, 0, 2, 3 => 1
  | 0, 0, 3, 2 => 1
  | 0, 0, 3, 3 => -1
  | 1, 1, 0, 0 => -1
  | 1, 1, 2, 2 => 1
  | 1, 1, 2, 3 => -1
  | 1, 1, 3, 2 => -1
  | 1, 1, 3, 3 => 1
  | _, _, _, _ => 0

private lemma e0IntZ_eq_e0ValZ : ∀ (i1 i2 : Fin 2) (dr dc : Fin 5),
    e0IntZ i1 i2 dr dc = e0ValZ i1 i2 dr dc := by decide

private lemma e0ValZ_sq_sum :
    (∑ i1 : Fin 2, ∑ i2 : Fin 2, ∑ dr : Fin 5, ∑ dc : Fin 5, (e0ValZ i1 i2 dr dc) ^ 2) = 10 := by
  decide

private def e0Int (i1 i2 : Fin 2) (dr dc : Fin 5) : ℝ :=
  (∑ o : Fin 2, ∑ a1 : Fin 3, ∑ b1 : Fin 3, ∑ a2 : Fin 3, ∑ b2 : Fin 3,
    if (a1.val + 5 - a2.val) % 5 = dr.val ∧ (b1.val + 5 - b2.val) % 5 = dc.val then
      KInt o i1 a1 b1 * KInt o i2 a2 b2
    else 0) - if i1 = i2 ∧ dr = 0 ∧ dc = 0 then 5 else 0

private def e0Val (i1 i2 : Fin 2) (dr dc : Fin 5) : ℝ := (e0ValZ i1 i2 dr dc : ℝ)

private lemma e0Int_eq_e0Val (i1 i2 : Fin 2) (dr dc : Fin 5) :
    e0Int i1 i2 dr dc = e0Val i1 i2 dr dc := by
  have hcast : e0Int i1 i2 dr dc = (e0IntZ i1 i2 dr dc : ℝ) := by
    unfold e0Int e0IntZ KInt
    push_cast
    rfl
  rw [hcast, e0IntZ_eq_e0ValZ]
  rfl

private lemma e0Int_sq_sum :
    (∑ i1 : Fin 2, ∑ i2 : Fin 2, ∑ dr : Fin 5, ∑ dc : Fin 5, (e0Int i1 i2 dr dc) ^ 2) = 10 := by
  simp_rw [e0Int_eq_e0Val, e0Val]
  have h := congrArg (Int.cast (R := ℝ)) e0ValZ_sq_sum
  simpa using h

private def LInt (Δ : Kernel) (i1 i2 : Fin 2) (dr dc : Fin 5) : ℝ :=
  ∑ o : Fin 2, ∑ a1 : Fin 3, ∑ b1 : Fin 3, ∑ a2 : Fin 3, ∑ b2 : Fin 3,
    if (a1.val + 5 - a2.val) % 5 = dr.val ∧ (b1.val + 5 - b2.val) % 5 = dc.val then
      KInt o i1 a1 b1 * Δ o i2 a2 b2 + Δ o i1 a1 b1 * KInt o i2 a2 b2
    else 0

private def QInt (Δ : Kernel) (i1 i2 : Fin 2) (dr dc : Fin 5) : ℝ :=
  autocorr Δ i1 i2 dr dc

private lemma autocorr_expand (Δ : Kernel) (i1 i2 : Fin 2) (dr dc : Fin 5) :
    autocorr (kAdd KStar Δ) i1 i2 dr dc - (if i1 = i2 ∧ dr = 0 ∧ dc = 0 then 1 else 0) =
      e0Int i1 i2 dr dc / 5 + LInt Δ i1 i2 dr dc / Real.sqrt 5 + QInt Δ i1 i2 dr dc := by
  unfold QInt autocorr kAdd KStar e0Int LInt
  have hsq : Real.sqrt 5 * Real.sqrt 5 = 5 := Real.mul_self_sqrt (by norm_num)
  have hterm : ∀ (o : Fin 2) (a1 b1 a2 b2 : Fin 3),
      (KInt o i1 a1 b1 / Real.sqrt 5 + Δ o i1 a1 b1) *
      (KInt o i2 a2 b2 / Real.sqrt 5 + Δ o i2 a2 b2) =
      (KInt o i1 a1 b1 * KInt o i2 a2 b2) / 5 +
      (KInt o i1 a1 b1 * Δ o i2 a2 b2 + Δ o i1 a1 b1 * KInt o i2 a2 b2) / Real.sqrt 5 +
      Δ o i1 a1 b1 * Δ o i2 a2 b2 := by
    intro o a1 b1 a2 b2
    have hmul : (KInt o i1 a1 b1 / Real.sqrt 5) * (KInt o i2 a2 b2 / Real.sqrt 5) =
        (KInt o i1 a1 b1 * KInt o i2 a2 b2) / 5 := by
      rw [div_mul_div_comm, hsq]
    linarith [hmul, show (KInt o i1 a1 b1 / Real.sqrt 5 + Δ o i1 a1 b1) *
        (KInt o i2 a2 b2 / Real.sqrt 5 + Δ o i2 a2 b2) =
        (KInt o i1 a1 b1 / Real.sqrt 5) * (KInt o i2 a2 b2 / Real.sqrt 5) +
        (KInt o i1 a1 b1 * Δ o i2 a2 b2 + Δ o i1 a1 b1 * KInt o i2 a2 b2) / Real.sqrt 5 +
        Δ o i1 a1 b1 * Δ o i2 a2 b2 by ring]
  have hsum : (∑ o : Fin 2, ∑ a1 : Fin 3, ∑ b1 : Fin 3, ∑ a2 : Fin 3, ∑ b2 : Fin 3,
      if (a1.val + 5 - a2.val) % 5 = dr.val ∧ (b1.val + 5 - b2.val) % 5 = dc.val then
        (KInt o i1 a1 b1 / Real.sqrt 5 + Δ o i1 a1 b1) *
        (KInt o i2 a2 b2 / Real.sqrt 5 + Δ o i2 a2 b2)
      else 0) =
      (∑ o : Fin 2, ∑ a1 : Fin 3, ∑ b1 : Fin 3, ∑ a2 : Fin 3, ∑ b2 : Fin 3,
        if (a1.val + 5 - a2.val) % 5 = dr.val ∧ (b1.val + 5 - b2.val) % 5 = dc.val then
          KInt o i1 a1 b1 * KInt o i2 a2 b2 else 0) / 5 +
      (∑ o : Fin 2, ∑ a1 : Fin 3, ∑ b1 : Fin 3, ∑ a2 : Fin 3, ∑ b2 : Fin 3,
        if (a1.val + 5 - a2.val) % 5 = dr.val ∧ (b1.val + 5 - b2.val) % 5 = dc.val then
          KInt o i1 a1 b1 * Δ o i2 a2 b2 + Δ o i1 a1 b1 * KInt o i2 a2 b2 else 0) / Real.sqrt 5 +
      (∑ o : Fin 2, ∑ a1 : Fin 3, ∑ b1 : Fin 3, ∑ a2 : Fin 3, ∑ b2 : Fin 3,
        if (a1.val + 5 - a2.val) % 5 = dr.val ∧ (b1.val + 5 - b2.val) % 5 = dc.val then
          Δ o i1 a1 b1 * Δ o i2 a2 b2 else 0) := by
    simp_rw [Finset.sum_div, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun o _ => Finset.sum_congr rfl fun a1 _ =>
      Finset.sum_congr rfl fun b1 _ => Finset.sum_congr rfl fun a2 _ =>
        Finset.sum_congr rfl fun b2 _ => by
          split_ifs
          · exact hterm o a1 b1 a2 b2
          · ring
  rw [hsum, sub_div]
  have h15 : (if i1 = i2 ∧ dr = 0 ∧ dc = 0 then (5 : ℝ) else 0) / 5 =
      if i1 = i2 ∧ dr = 0 ∧ dc = 0 then (1 : ℝ) else 0 := by
    split_ifs <;> norm_num
  rw [h15]
  ring

private lemma autocorrPenalty_KStar : autocorrPenalty KStar = 2 / 5 := by
  have h0 : kAdd KStar (fun _ _ _ _ => 0) = KStar := by
    ext o i a b; simp [kAdd]
  rw [← h0]
  unfold autocorrPenalty
  have hterm : ∀ i1 i2 dr dc,
      (autocorr (kAdd KStar (fun _ _ _ _ => 0)) i1 i2 dr dc -
        if i1 = i2 ∧ dr = 0 ∧ dc = 0 then 1 else 0) ^ 2 =
      (e0Int i1 i2 dr dc) ^ 2 / 25 := by
    intro i1 i2 dr dc
    rw [autocorr_expand]
    have hL : LInt (fun _ _ _ _ => 0) i1 i2 dr dc = 0 := by
      unfold LInt; simp
    have hQ : QInt (fun _ _ _ _ => 0) i1 i2 dr dc = 0 := by
      unfold QInt autocorr; simp
    rw [hL, hQ]
    ring
  simp_rw [hterm, ← Finset.sum_div, e0Int_sq_sum]
  norm_num

private lemma orthogonalityPenalty_KStar : orthogonalityPenalty KStar = 10 := by
  rw [orthogonalityPenalty_eq_25_autocorr, autocorrPenalty_KStar]
  norm_num

private def QIntO (o : Fin 2) (Δ : Kernel) (i1 i2 : Fin 2) (dr dc : Fin 5) : ℝ :=
  ∑ a1 : Fin 3, ∑ b1 : Fin 3, ∑ a2 : Fin 3, ∑ b2 : Fin 3,
    if (a1.val + 5 - a2.val) % 5 = dr.val ∧ (b1.val + 5 - b2.val) % 5 = dc.val then
      Δ o i1 a1 b1 * Δ o i2 a2 b2
    else 0

private def sumMod5 (f : Fin 3 → Fin 3 → ℝ) (d : Fin 5) : ℝ :=
  match d.val with
  | 0 => f 0 0 + f 1 1 + f 2 2
  | 1 => f 1 0 + f 2 1
  | 2 => f 2 0
  | 3 => f 0 2
  | 4 => f 0 1 + f 1 2
  | _ => 0

private lemma sum_mod5_eq (f : Fin 3 → Fin 3 → ℝ) (d : Fin 5) :
    (∑ a1 : Fin 3, ∑ a2 : Fin 3, if (a1.val + 5 - a2.val) % 5 = d.val then f a1 a2 else 0) =
    sumMod5 f d := by
  fin_cases d <;> (
    unfold sumMod5
    simp only [Fin.sum_univ_three, Fin.isValue]
    norm_num)

private lemma sum_mod5_2d (g : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) (dr dc : Fin 5) :
    (∑ a1 : Fin 3, ∑ b1 : Fin 3, ∑ a2 : Fin 3, ∑ b2 : Fin 3,
      if (a1.val + 5 - a2.val) % 5 = dr.val ∧ (b1.val + 5 - b2.val) % 5 = dc.val then
        g a1 b1 a2 b2
      else 0) =
    sumMod5 (fun a1 a2 => sumMod5 (fun b1 b2 => g a1 b1 a2 b2) dc) dr := by
  have h1 :
      (∑ a1 : Fin 3, ∑ b1 : Fin 3, ∑ a2 : Fin 3, ∑ b2 : Fin 3,
        if (a1.val + 5 - a2.val) % 5 = dr.val ∧ (b1.val + 5 - b2.val) % 5 = dc.val then
          g a1 b1 a2 b2
        else 0) =
      (∑ a1 : Fin 3, ∑ a2 : Fin 3,
        if (a1.val + 5 - a2.val) % 5 = dr.val then
          ∑ b1 : Fin 3, ∑ b2 : Fin 3,
            if (b1.val + 5 - b2.val) % 5 = dc.val then g a1 b1 a2 b2 else 0
        else 0) := by
    refine Finset.sum_congr rfl fun a1 _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a2 _ => ?_
    by_cases hr : (a1.val + 5 - a2.val) % 5 = dr.val
    · simp only [hr, true_and, ite_true]
    · simp only [hr, false_and, ite_false, Finset.sum_const_zero]
  rw [h1]
  simp_rw [sum_mod5_eq]

private lemma QIntO_eq (o : Fin 2) (Δ : Kernel) (i1 i2 : Fin 2) (dr dc : Fin 5) :
    QIntO o Δ i1 i2 dr dc =
      sumMod5 (fun a1 a2 => sumMod5 (fun b1 b2 => Δ o i1 a1 b1 * Δ o i2 a2 b2) dc) dr :=
  sum_mod5_2d (fun a1 b1 a2 b2 => Δ o i1 a1 b1 * Δ o i2 a2 b2) dr dc

private lemma LInt_eq (Δ : Kernel) (i1 i2 : Fin 2) (dr dc : Fin 5) :
    LInt Δ i1 i2 dr dc =
      sumMod5 (fun a1 a2 => sumMod5 (fun b1 b2 =>
        KInt 0 i1 a1 b1 * Δ 0 i2 a2 b2 + Δ 0 i1 a1 b1 * KInt 0 i2 a2 b2) dc) dr +
      sumMod5 (fun a1 a2 => sumMod5 (fun b1 b2 =>
        KInt 1 i1 a1 b1 * Δ 1 i2 a2 b2 + Δ 1 i1 a1 b1 * KInt 1 i2 a2 b2) dc) dr := by
  unfold LInt
  rw [Fin.sum_univ_two]
  rw [sum_mod5_2d, sum_mod5_2d]

private lemma LInt_eval (Δ : Kernel) (i1 i2 : Fin 2) (dr dc : Fin 5) :
    LInt Δ i1 i2 dr dc =
      sumMod5 (fun a1 a2 => sumMod5 (fun b1 b2 =>
        (KIntZ 0 i1 a1 b1 : ℝ) * Δ 0 i2 a2 b2 + Δ 0 i1 a1 b1 * (KIntZ 0 i2 a2 b2 : ℝ)) dc) dr +
      sumMod5 (fun a1 a2 => sumMod5 (fun b1 b2 =>
        (KIntZ 1 i1 a1 b1 : ℝ) * Δ 1 i2 a2 b2 + Δ 1 i1 a1 b1 * (KIntZ 1 i2 a2 b2 : ℝ)) dc) dr :=
  LInt_eq Δ i1 i2 dr dc

private lemma linear_term_sum_zero (Δ : Kernel) :
    (∑ i1 : Fin 2, ∑ i2 : Fin 2, ∑ dr : Fin 5, ∑ dc : Fin 5,
      e0Int i1 i2 dr dc * LInt Δ i1 i2 dr dc) = 0 := by
  simp_rw [e0Int_eq_e0Val, e0Val]
  simp only [Fin.sum_univ_two, Fin.sum_univ_five, Fin.isValue]
  dsimp only [e0ValZ]
  norm_num
  simp only [LInt_eval]
  dsimp only [sumMod5, KIntZ]
  norm_num
  ring

private def normSqCh (Δ : Kernel) (o i : Fin 2) : ℝ :=
  ∑ a : Fin 3, ∑ b : Fin 3, (Δ o i a b) ^ 2

private def sosBlocks00 (Δ : Kernel) : ℝ :=
  4 * (Δ 0 0 0 0 ^ 2 + Δ 0 0 0 2 ^ 2 + Δ 0 0 2 0 ^ 2 + Δ 0 0 2 2 ^ 2) +
  8 * (-Δ 0 0 0 0 + Δ 0 0 0 2 + Δ 0 0 2 0 + Δ 0 0 2 2) ^ 2 +
  8 * Δ 0 0 1 1 ^ 2 +
  16 * (Δ 0 0 1 2 ^ 2 + Δ 0 0 2 1 ^ 2)

private def sosBlocks11 (Δ : Kernel) : ℝ :=
  4 * (Δ 1 1 0 0 ^ 2 + Δ 1 1 0 2 ^ 2 + Δ 1 1 2 0 ^ 2 + Δ 1 1 2 2 ^ 2) +
  8 * (Δ 1 1 0 0 + Δ 1 1 0 2 - Δ 1 1 2 0 + Δ 1 1 2 2) ^ 2 +
  8 * Δ 1 1 1 1 ^ 2 +
  16 * (Δ 1 1 0 1 ^ 2 + Δ 1 1 1 2 ^ 2)

private def sosBlocksOff (Δ : Kernel) : ℝ :=
  4 * (Δ 0 1 0 0 ^ 2 + Δ 0 1 2 0 ^ 2 + Δ 1 0 0 0 ^ 2 + Δ 1 0 2 0 ^ 2) +
  2 * (Δ 0 1 0 0 - Δ 0 1 2 0 - Δ 1 0 0 0 + Δ 1 0 2 0) ^ 2 +
  4 * (Δ 0 1 0 0 + Δ 1 0 2 0) ^ 2 +
  4 * (Δ 0 1 2 0 + Δ 1 0 0 0) ^ 2 +
  4 * (Δ 0 1 0 2 ^ 2 + Δ 0 1 2 2 ^ 2 + Δ 1 0 0 2 ^ 2 + Δ 1 0 2 2 ^ 2) +
  2 * (Δ 0 1 0 2 + Δ 0 1 2 2 + Δ 1 0 0 2 + Δ 1 0 2 2) ^ 2 +
  4 * (Δ 0 1 0 2 + Δ 1 0 2 2) ^ 2 +
  4 * (Δ 0 1 2 2 + Δ 1 0 0 2) ^ 2 +
  8 * (Δ 0 1 1 0 + Δ 1 0 1 0) ^ 2 +
  8 * (Δ 0 1 1 2 + Δ 1 0 1 2) ^ 2 +
  8 * (Δ 0 1 0 1 ^ 2 + Δ 0 1 1 1 ^ 2 + Δ 0 1 2 1 ^ 2 +
       Δ 1 0 0 1 ^ 2 + Δ 1 0 1 1 ^ 2 + Δ 1 0 2 1 ^ 2)

private def sosBlocks (Δ : Kernel) : ℝ :=
  sosBlocks00 Δ + sosBlocks11 Δ + sosBlocksOff Δ

private lemma sosBlocks_nonneg (Δ : Kernel) : 0 ≤ sosBlocks Δ := by
  unfold sosBlocks sosBlocks00 sosBlocks11 sosBlocksOff
  positivity

private lemma quad_block_00 (Δ : Kernel) :
    2 * (∑ dr : Fin 5, ∑ dc : Fin 5,
      ((LInt Δ 0 0 dr dc) ^ 2 + 2 * e0Val 0 0 dr dc * QIntO 0 Δ 0 0 dr dc)) -
    4 * normSqCh Δ 0 0 = sosBlocks00 Δ := by
  unfold e0Val normSqCh sosBlocks00
  simp only [Fin.sum_univ_five, Fin.sum_univ_three, Fin.isValue, LInt_eval, QIntO_eq]
  dsimp only [e0ValZ, sumMod5, KIntZ]
  norm_num
  ring

private lemma quad_block_11 (Δ : Kernel) :
    2 * (∑ dr : Fin 5, ∑ dc : Fin 5,
      ((LInt Δ 1 1 dr dc) ^ 2 + 2 * e0Val 1 1 dr dc * QIntO 1 Δ 1 1 dr dc)) -
    4 * normSqCh Δ 1 1 = sosBlocks11 Δ := by
  unfold e0Val normSqCh sosBlocks11
  simp only [Fin.sum_univ_five, Fin.sum_univ_three, Fin.isValue, LInt_eval, QIntO_eq]
  dsimp only [e0ValZ, sumMod5, KIntZ]
  norm_num
  ring

private lemma quad_block_off (Δ : Kernel) :
    2 * (∑ dr : Fin 5, ∑ dc : Fin 5, ((LInt Δ 0 1 dr dc) ^ 2 + (LInt Δ 1 0 dr dc) ^ 2)) +
    4 * (∑ dr : Fin 5, ∑ dc : Fin 5,
      (e0Val 0 0 dr dc * QIntO 1 Δ 0 0 dr dc + e0Val 1 1 dr dc * QIntO 0 Δ 1 1 dr dc)) +
    (kInner Δ vLInt) ^ 2 + (kInner Δ vRInt) ^ 2 -
    4 * (normSqCh Δ 0 1 + normSqCh Δ 1 0) = sosBlocksOff Δ := by
  unfold e0Val kInner vLInt vRInt normSqCh sosBlocksOff KInt
  simp only [Fin.sum_univ_two, Fin.sum_univ_five, Fin.sum_univ_three, Fin.isValue,
    LInt_eval, QIntO_eq, ite_true, ite_false, zero_ne_one, one_ne_zero, true_and, false_and]
  dsimp only [e0ValZ, sumMod5, KIntZ]
  norm_num
  ring

private lemma quadratic_sos_identity (Δ : Kernel) :
    2 * (∑ i1 : Fin 2, ∑ i2 : Fin 2, ∑ dr : Fin 5, ∑ dc : Fin 5,
      ((LInt Δ i1 i2 dr dc) ^ 2 + 2 * e0Int i1 i2 dr dc * QInt Δ i1 i2 dr dc)) +
    (kInner Δ vLInt) ^ 2 + (kInner Δ vRInt) ^ 2 - 4 * kNormSq Δ = sosBlocks Δ := by
  simp_rw [e0Int_eq_e0Val]
  have hQ : ∀ i1 i2 dr dc, QInt Δ i1 i2 dr dc = QIntO 0 Δ i1 i2 dr dc + QIntO 1 Δ i1 i2 dr dc := by
    intro i1 i2 dr dc
    unfold QInt autocorr QIntO
    simp only [Fin.sum_univ_two, Fin.isValue]
  have hN : kNormSq Δ = normSqCh Δ 0 0 + normSqCh Δ 0 1 + normSqCh Δ 1 0 + normSqCh Δ 1 1 := by
    unfold kNormSq normSqCh
    simp only [Fin.sum_univ_two, Fin.isValue]
    ring
  have he0_01 : ∀ dr dc, e0Val 0 1 dr dc = 0 := by
    intro dr dc; unfold e0Val; fin_cases dr <;> fin_cases dc <;> rfl
  have he0_10 : ∀ dr dc, e0Val 1 0 dr dc = 0 := by
    intro dr dc; unfold e0Val; fin_cases dr <;> fin_cases dc <;> rfl
  simp_rw [hQ, Fin.sum_univ_two, he0_01, he0_10, mul_zero, zero_mul, add_zero]
  rw [hN]
  have h00 := quad_block_00 Δ
  have h11 := quad_block_11 Δ
  have hoff := quad_block_off Δ
  unfold sosBlocks
  simp only [mul_add, Finset.sum_add_distrib] at h00 h11 hoff ⊢
  have hm1 : (∑ x : Fin 5, ∑ x_1 : Fin 5, 2 * e0Val 0 0 x x_1 * QIntO 1 Δ 0 0 x x_1) =
      2 * (∑ x : Fin 5, ∑ x_1 : Fin 5, e0Val 0 0 x x_1 * QIntO 1 Δ 0 0 x x_1) := by
    simp_rw [mul_assoc, ← Finset.mul_sum]
  have hm2 : (∑ x : Fin 5, ∑ x_1 : Fin 5, 2 * e0Val 1 1 x x_1 * QIntO 0 Δ 1 1 x x_1) =
      2 * (∑ x : Fin 5, ∑ x_1 : Fin 5, e0Val 1 1 x x_1 * QIntO 0 Δ 1 1 x x_1) := by
    simp_rw [mul_assoc, ← Finset.mul_sum]
  rw [hm1, hm2]
  linarith

private lemma entry_abs_le_sqrt_normSq (Δ : Kernel) (o i : Fin 2) (a b : Fin 3) :
    |Δ o i a b| ≤ Real.sqrt (kNormSq Δ) := by
  have hle : (Δ o i a b) ^ 2 ≤ kNormSq Δ := by
    unfold kNormSq
    have h1 : (Δ o i a b) ^ 2 ≤ ∑ b' : Fin 3, (Δ o i a b') ^ 2 :=
      Finset.single_le_sum (f := fun b' : Fin 3 => (Δ o i a b') ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ b)
    have h2 : (∑ b' : Fin 3, (Δ o i a b') ^ 2) ≤ ∑ a' : Fin 3, ∑ b' : Fin 3, (Δ o i a' b') ^ 2 :=
      Finset.single_le_sum (f := fun a' : Fin 3 => ∑ b' : Fin 3, (Δ o i a' b') ^ 2)
        (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ a)
    have h3 : (∑ a' : Fin 3, ∑ b' : Fin 3, (Δ o i a' b') ^ 2) ≤
        ∑ i' : Fin 2, ∑ a' : Fin 3, ∑ b' : Fin 3, (Δ o i' a' b') ^ 2 :=
      Finset.single_le_sum (f := fun i' : Fin 2 => ∑ a' : Fin 3, ∑ b' : Fin 3, (Δ o i' a' b') ^ 2)
        (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ i)
    have h4 : (∑ i' : Fin 2, ∑ a' : Fin 3, ∑ b' : Fin 3, (Δ o i' a' b') ^ 2) ≤
        ∑ o' : Fin 2, ∑ i' : Fin 2, ∑ a' : Fin 3, ∑ b' : Fin 3, (Δ o' i' a' b') ^ 2 :=
      Finset.single_le_sum (f := fun o' : Fin 2 => ∑ i' : Fin 2, ∑ a' : Fin 3, ∑ b' : Fin 3, (Δ o' i' a' b') ^ 2)
        (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
        (Finset.mem_univ o)
    exact le_trans h1 (le_trans h2 (le_trans h3 h4))
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt hle

private lemma abs_LInt_le (Δ : Kernel) (i1 i2 : Fin 2) (dr dc : Fin 5) :
    |LInt Δ i1 i2 dr dc| ≤ 324 * Real.sqrt (kNormSq Δ) := by
  unfold LInt
  have hK : ∀ o i a b, |KInt o i a b| ≤ 1 := by
    intro o i a b
    unfold KInt
    fin_cases o <;> fin_cases i <;> fin_cases a <;> fin_cases b <;>
      simp [KIntZ]
  have hbound : ∀ (o : Fin 2) (a1 b1 a2 b2 : Fin 3),
      |(if (a1.val + 5 - a2.val) % 5 = dr.val ∧ (b1.val + 5 - b2.val) % 5 = dc.val then
          KInt o i1 a1 b1 * Δ o i2 a2 b2 + Δ o i1 a1 b1 * KInt o i2 a2 b2
        else 0)| ≤ 2 * Real.sqrt (kNormSq Δ) := by
    intro o a1 b1 a2 b2
    split_ifs
    · have h1 := mul_le_mul (hK o i1 a1 b1) (entry_abs_le_sqrt_normSq Δ o i2 a2 b2) (abs_nonneg _) (by norm_num)
      have h2 := mul_le_mul (entry_abs_le_sqrt_normSq Δ o i1 a1 b1) (hK o i2 a2 b2) (abs_nonneg _) (Real.sqrt_nonneg _)
      rw [← abs_mul] at h1 h2
      have htri := abs_add_le (KInt o i1 a1 b1 * Δ o i2 a2 b2) (Δ o i1 a1 b1 * KInt o i2 a2 b2)
      linarith
    · rw [abs_zero]
      exact mul_nonneg (by norm_num) (Real.sqrt_nonneg _)
  calc
    |∑ o : Fin 2, ∑ a1 : Fin 3, ∑ b1 : Fin 3, ∑ a2 : Fin 3, ∑ b2 : Fin 3,
      if (a1.val + 5 - a2.val) % 5 = dr.val ∧ (b1.val + 5 - b2.val) % 5 = dc.val then
        KInt o i1 a1 b1 * Δ o i2 a2 b2 + Δ o i1 a1 b1 * KInt o i2 a2 b2
      else 0|
      ≤ ∑ o : Fin 2, ∑ a1 : Fin 3, ∑ b1 : Fin 3, ∑ a2 : Fin 3, ∑ b2 : Fin 3,
          |(if (a1.val + 5 - a2.val) % 5 = dr.val ∧ (b1.val + 5 - b2.val) % 5 = dc.val then
            KInt o i1 a1 b1 * Δ o i2 a2 b2 + Δ o i1 a1 b1 * KInt o i2 a2 b2
          else 0)| := by
        refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun _ _ => ?_)
        refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun _ _ => ?_)
        refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun _ _ => ?_)
        refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun _ _ => ?_)
        exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _o : Fin 2, ∑ _a1 : Fin 3, ∑ _b1 : Fin 3, ∑ _a2 : Fin 3, ∑ _b2 : Fin 3,
          (2 * Real.sqrt (kNormSq Δ)) := by
        refine Finset.sum_le_sum fun o _ => Finset.sum_le_sum fun a1 _ =>
          Finset.sum_le_sum fun b1 _ => Finset.sum_le_sum fun a2 _ =>
            Finset.sum_le_sum fun b2 _ => hbound o a1 b1 a2 b2
    _ = 324 * Real.sqrt (kNormSq Δ) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

private lemma abs_QInt_le (Δ : Kernel) (i1 i2 : Fin 2) (dr dc : Fin 5) :
    |QInt Δ i1 i2 dr dc| ≤ 162 * kNormSq Δ := by
  unfold QInt autocorr
  have hns : 0 ≤ kNormSq Δ := by
    unfold kNormSq; positivity
  have hbound : ∀ (o : Fin 2) (a1 b1 a2 b2 : Fin 3),
      |(if (a1.val + 5 - a2.val) % 5 = dr.val ∧ (b1.val + 5 - b2.val) % 5 = dc.val then
          Δ o i1 a1 b1 * Δ o i2 a2 b2
        else 0)| ≤ kNormSq Δ := by
    intro o a1 b1 a2 b2
    split_ifs
    · have h1 := entry_abs_le_sqrt_normSq Δ o i1 a1 b1
      have h2 := entry_abs_le_sqrt_normSq Δ o i2 a2 b2
      have hm := mul_le_mul h1 h2 (abs_nonneg _) (Real.sqrt_nonneg _)
      rw [← abs_mul, Real.mul_self_sqrt hns] at hm
      exact hm
    · rw [abs_zero]; exact hns
  calc
    |∑ o : Fin 2, ∑ a1 : Fin 3, ∑ b1 : Fin 3, ∑ a2 : Fin 3, ∑ b2 : Fin 3,
      if (a1.val + 5 - a2.val) % 5 = dr.val ∧ (b1.val + 5 - b2.val) % 5 = dc.val then
        Δ o i1 a1 b1 * Δ o i2 a2 b2
      else 0|
      ≤ ∑ o : Fin 2, ∑ a1 : Fin 3, ∑ b1 : Fin 3, ∑ a2 : Fin 3, ∑ b2 : Fin 3,
          |(if (a1.val + 5 - a2.val) % 5 = dr.val ∧ (b1.val + 5 - b2.val) % 5 = dc.val then
            Δ o i1 a1 b1 * Δ o i2 a2 b2
          else 0)| := by
        refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun _ _ => ?_)
        refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun _ _ => ?_)
        refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun _ _ => ?_)
        refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun _ _ => ?_)
        exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _o : Fin 2, ∑ _a1 : Fin 3, ∑ _b1 : Fin 3, ∑ _a2 : Fin 3, ∑ _b2 : Fin 3, kNormSq Δ := by
        refine Finset.sum_le_sum fun o _ => Finset.sum_le_sum fun a1 _ =>
          Finset.sum_le_sum fun b1 _ => Finset.sum_le_sum fun a2 _ =>
            Finset.sum_le_sum fun b2 _ => hbound o a1 b1 a2 b2
    _ = 162 * kNormSq Δ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

private lemma sum4_add (f g : Fin 2 → Fin 2 → Fin 5 → Fin 5 → ℝ) :
    (∑ i1 : Fin 2, ∑ i2 : Fin 2, ∑ dr : Fin 5, ∑ dc : Fin 5, (f i1 i2 dr dc + g i1 i2 dr dc)) =
    (∑ i1 : Fin 2, ∑ i2 : Fin 2, ∑ dr : Fin 5, ∑ dc : Fin 5, f i1 i2 dr dc) +
    (∑ i1 : Fin 2, ∑ i2 : Fin 2, ∑ dr : Fin 5, ∑ dc : Fin 5, g i1 i2 dr dc) := by
  simp_rw [Finset.sum_add_distrib]

private lemma autocorrPenalty_ge_on_slice (Δ : Kernel)
    (hL : kInner Δ vLInt = 0) (hR : kInner Δ vRInt = 0)
    (hsmall : kNormSq Δ < (1 : ℝ) / (30000000 : ℝ) ^ 2) :
    2 / 5 ≤ autocorrPenalty (kAdd KStar Δ) := by
  have hsqrt5_ge1 : (1 : ℝ) ≤ Real.sqrt 5 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by norm_num)
  have hsqrt5_pos : 0 < Real.sqrt 5 := by linarith
  have hns : 0 ≤ kNormSq Δ := by
    unfold kNormSq; positivity
  have hterm_ge : ∀ i1 i2 dr dc,
      (autocorr (kAdd KStar Δ) i1 i2 dr dc - if i1 = i2 ∧ dr = 0 ∧ dc = 0 then 1 else 0) ^ 2 ≥
      (e0Int i1 i2 dr dc) ^ 2 / 25 +
      (2 / (5 * Real.sqrt 5)) * (e0Int i1 i2 dr dc * LInt Δ i1 i2 dr dc) +
      ((LInt Δ i1 i2 dr dc) ^ 2 + 2 * e0Int i1 i2 dr dc * QInt Δ i1 i2 dr dc) / 5 +
      2 * (LInt Δ i1 i2 dr dc * QInt Δ i1 i2 dr dc) / Real.sqrt 5 := by
    intro i1 i2 dr dc
    rw [autocorr_expand]
    have hq : 0 ≤ (QInt Δ i1 i2 dr dc) ^ 2 := sq_nonneg _
    have hident :
        (e0Int i1 i2 dr dc / 5 + LInt Δ i1 i2 dr dc / Real.sqrt 5 + QInt Δ i1 i2 dr dc) ^ 2 -
        ((e0Int i1 i2 dr dc) ^ 2 / 25 +
         (2 / (5 * Real.sqrt 5)) * (e0Int i1 i2 dr dc * LInt Δ i1 i2 dr dc) +
         ((LInt Δ i1 i2 dr dc) ^ 2 + 2 * e0Int i1 i2 dr dc * QInt Δ i1 i2 dr dc) / 5 +
         2 * (LInt Δ i1 i2 dr dc * QInt Δ i1 i2 dr dc) / Real.sqrt 5) =
        (QInt Δ i1 i2 dr dc) ^ 2 := by
      have hdiv : (LInt Δ i1 i2 dr dc / Real.sqrt 5) ^ 2 = (LInt Δ i1 i2 dr dc) ^ 2 / 5 := by
        rw [div_pow, Real.sq_sqrt (by norm_num)]
      have hlin : 2 * (e0Int i1 i2 dr dc / 5) * (LInt Δ i1 i2 dr dc / Real.sqrt 5) =
          (2 / (5 * Real.sqrt 5)) * (e0Int i1 i2 dr dc * LInt Δ i1 i2 dr dc) := by ring
      linarith [hdiv, hlin, show (e0Int i1 i2 dr dc / 5 + LInt Δ i1 i2 dr dc / Real.sqrt 5 + QInt Δ i1 i2 dr dc) ^ 2 =
          (e0Int i1 i2 dr dc) ^ 2 / 25 +
          2 * (e0Int i1 i2 dr dc / 5) * (LInt Δ i1 i2 dr dc / Real.sqrt 5) +
          (LInt Δ i1 i2 dr dc / Real.sqrt 5) ^ 2 +
          2 * e0Int i1 i2 dr dc * QInt Δ i1 i2 dr dc / 5 +
          2 * (LInt Δ i1 i2 dr dc * QInt Δ i1 i2 dr dc) / Real.sqrt 5 +
          (QInt Δ i1 i2 dr dc) ^ 2 by ring]
    linarith
  have hsum_ge :
      (∑ i1 : Fin 2, ∑ i2 : Fin 2, ∑ dr : Fin 5, ∑ dc : Fin 5,
        ((e0Int i1 i2 dr dc) ^ 2 / 25 +
         (2 / (5 * Real.sqrt 5)) * (e0Int i1 i2 dr dc * LInt Δ i1 i2 dr dc) +
         ((LInt Δ i1 i2 dr dc) ^ 2 + 2 * e0Int i1 i2 dr dc * QInt Δ i1 i2 dr dc) / 5 +
         2 * (LInt Δ i1 i2 dr dc * QInt Δ i1 i2 dr dc) / Real.sqrt 5)) ≤
      autocorrPenalty (kAdd KStar Δ) := by
    unfold autocorrPenalty
    refine Finset.sum_le_sum fun i1 _ => Finset.sum_le_sum fun i2 _ =>
      Finset.sum_le_sum fun dr _ => Finset.sum_le_sum fun dc _ => hterm_ge i1 i2 dr dc
  set S_Q := (∑ i1 : Fin 2, ∑ i2 : Fin 2, ∑ dr : Fin 5, ∑ dc : Fin 5,
      ((LInt Δ i1 i2 dr dc) ^ 2 + 2 * e0Int i1 i2 dr dc * QInt Δ i1 i2 dr dc)) / 5
  set S_C := ∑ i1 : Fin 2, ∑ i2 : Fin 2, ∑ dr : Fin 5, ∑ dc : Fin 5,
      2 * (LInt Δ i1 i2 dr dc * QInt Δ i1 i2 dr dc) / Real.sqrt 5
  have hquad_ge : (2 / 5 : ℝ) * kNormSq Δ ≤ S_Q := by
    have hsos := quadratic_sos_identity Δ
    have hnn := sosBlocks_nonneg Δ
    rw [hL, hR] at hsos
    dsimp only [S_Q]
    linarith
  have hcubic_ge : -(10497600 : ℝ) * Real.sqrt (kNormSq Δ) * kNormSq Δ ≤ S_C := by
    have hpt : ∀ i1 i2 dr dc,
        -(104976 : ℝ) * Real.sqrt (kNormSq Δ) * kNormSq Δ ≤
        2 * (LInt Δ i1 i2 dr dc * QInt Δ i1 i2 dr dc) / Real.sqrt 5 := by
      intro i1 i2 dr dc
      have h1 := abs_LInt_le Δ i1 i2 dr dc
      have h2 := abs_QInt_le Δ i1 i2 dr dc
      have hm := mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
      rw [← abs_mul] at hm
      have hd : |2 * (LInt Δ i1 i2 dr dc * QInt Δ i1 i2 dr dc) / Real.sqrt 5| ≤
          2 * (324 * Real.sqrt (kNormSq Δ) * (162 * kNormSq Δ)) := by
        rw [abs_div, abs_of_pos hsqrt5_pos, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
        have hdiv_le : 2 * |LInt Δ i1 i2 dr dc * QInt Δ i1 i2 dr dc| / Real.sqrt 5 ≤
            2 * |LInt Δ i1 i2 dr dc * QInt Δ i1 i2 dr dc| :=
          div_le_self (by positivity) hsqrt5_ge1
        linarith
      have hneg := neg_abs_le (2 * (LInt Δ i1 i2 dr dc * QInt Δ i1 i2 dr dc) / Real.sqrt 5)
      linarith
    calc
      -(10497600 : ℝ) * Real.sqrt (kNormSq Δ) * kNormSq Δ
        = ∑ _i1 : Fin 2, ∑ _i2 : Fin 2, ∑ _dr : Fin 5, ∑ _dc : Fin 5,
            (-(104976 : ℝ) * Real.sqrt (kNormSq Δ) * kNormSq Δ) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
      _ ≤ S_C := by
          dsimp only [S_C]
          refine Finset.sum_le_sum fun i1 _ => Finset.sum_le_sum fun i2 _ =>
            Finset.sum_le_sum fun dr _ => Finset.sum_le_sum fun dc _ => hpt i1 i2 dr dc
  have hr_lt : Real.sqrt (kNormSq Δ) < 1 / (30000000 : ℝ) := by
    have h1 : Real.sqrt (kNormSq Δ) < Real.sqrt ((1 : ℝ) / (30000000 : ℝ) ^ 2) :=
      Real.sqrt_lt_sqrt hns hsmall
    have h2 : Real.sqrt ((1 : ℝ) / (30000000 : ℝ) ^ 2) = 1 / (30000000 : ℝ) := by
      rw [Real.sqrt_div (by norm_num), Real.sqrt_one, Real.sqrt_sq (by norm_num)]
    linarith
  have hmargin : 0 ≤ (2 / 5 : ℝ) * kNormSq Δ - (10497600 : ℝ) * Real.sqrt (kNormSq Δ) * kNormSq Δ := by
    have hcoeff : 0 ≤ (2 / 5 : ℝ) - (10497600 : ℝ) * Real.sqrt (kNormSq Δ) := by linarith
    have hfac : (2 / 5 : ℝ) * kNormSq Δ - (10497600 : ℝ) * Real.sqrt (kNormSq Δ) * kNormSq Δ =
        ((2 / 5 : ℝ) - (10497600 : ℝ) * Real.sqrt (kNormSq Δ)) * kNormSq Δ := by ring
    rw [hfac]
    exact mul_nonneg hcoeff hns
  have hsplit_sum :
      (∑ i1 : Fin 2, ∑ i2 : Fin 2, ∑ dr : Fin 5, ∑ dc : Fin 5,
        ((e0Int i1 i2 dr dc) ^ 2 / 25 +
         (2 / (5 * Real.sqrt 5)) * (e0Int i1 i2 dr dc * LInt Δ i1 i2 dr dc) +
         ((LInt Δ i1 i2 dr dc) ^ 2 + 2 * e0Int i1 i2 dr dc * QInt Δ i1 i2 dr dc) / 5 +
         2 * (LInt Δ i1 i2 dr dc * QInt Δ i1 i2 dr dc) / Real.sqrt 5)) =
      (∑ i1 : Fin 2, ∑ i2 : Fin 2, ∑ dr : Fin 5, ∑ dc : Fin 5, (e0Int i1 i2 dr dc) ^ 2) / 25 +
      (2 / (5 * Real.sqrt 5)) *
        (∑ i1 : Fin 2, ∑ i2 : Fin 2, ∑ dr : Fin 5, ∑ dc : Fin 5, e0Int i1 i2 dr dc * LInt Δ i1 i2 dr dc) +
      S_Q + S_C := by
    have hs1 : (∑ i1 : Fin 2, ∑ i2 : Fin 2, ∑ dr : Fin 5, ∑ dc : Fin 5, (e0Int i1 i2 dr dc) ^ 2 / 25) =
        (∑ i1 : Fin 2, ∑ i2 : Fin 2, ∑ dr : Fin 5, ∑ dc : Fin 5, (e0Int i1 i2 dr dc) ^ 2) / 25 := by
      simp_rw [← Finset.sum_div]
    have hs2 : (∑ i1 : Fin 2, ∑ i2 : Fin 2, ∑ dr : Fin 5, ∑ dc : Fin 5,
          (2 / (5 * Real.sqrt 5)) * (e0Int i1 i2 dr dc * LInt Δ i1 i2 dr dc)) =
        (2 / (5 * Real.sqrt 5)) *
          (∑ i1 : Fin 2, ∑ i2 : Fin 2, ∑ dr : Fin 5, ∑ dc : Fin 5, e0Int i1 i2 dr dc * LInt Δ i1 i2 dr dc) := by
      simp_rw [← Finset.mul_sum]
    have hs3 : (∑ i1 : Fin 2, ∑ i2 : Fin 2, ∑ dr : Fin 5, ∑ dc : Fin 5,
          ((LInt Δ i1 i2 dr dc) ^ 2 + 2 * e0Int i1 i2 dr dc * QInt Δ i1 i2 dr dc) / 5) = S_Q := by
      dsimp only [S_Q]
      simp_rw [← Finset.sum_div]
    rw [sum4_add, sum4_add, sum4_add, hs1, hs2, hs3]
  rw [hsplit_sum, e0Int_sq_sum, linear_term_sum_zero] at hsum_ge
  have h1 : (2 / 5 : ℝ) ≤ (10 : ℝ) / 25 + (2 / (5 * Real.sqrt 5)) * 0 + S_Q + S_C := by
    have hSQC : 0 ≤ S_Q + S_C := by
      have hsub : (2 / 5 : ℝ) * kNormSq Δ + (-(10497600 : ℝ) * Real.sqrt (kNormSq Δ) * kNormSq Δ) ≤ S_Q + S_C :=
        add_le_add hquad_ge hcubic_ge
      linarith [hmargin, hsub]
    have hzero : (2 / (5 * Real.sqrt 5)) * (0 : ℝ) = 0 := mul_zero _
    rw [hzero]
    linarith [hSQC]
  exact le_trans h1 hsum_ge

end CS_H_CR_0043_Proof

theorem BR.solution :
    CertifiedRobustness20.GeometryExtensions.SquareConvolutionSpuriousLocalMinimum := by
  refine ⟨CS_H_CR_0043_Proof.KStar, ?_, (1 : ℝ) / (30000000 : ℝ) ^ 2, by positivity, ?_⟩
  · rw [CS_H_CR_0043_Proof.orthogonalityPenalty_KStar]
    norm_num
  · intro competitor hdist
    obtain ⟨θ, φ, hle, hL, hR⟩ := CS_H_CR_0043_Proof.exists_gauge_fixed_rot competitor
    set K' := CS_H_CR_0043_Proof.rotKernel θ φ competitor
    set Δ := CS_H_CR_0043_Proof.kSub K' CS_H_CR_0043_Proof.KStar
    have hK'eq : K' = CS_H_CR_0043_Proof.kAdd CS_H_CR_0043_Proof.KStar Δ := by
      ext o i a b
      simp [Δ, CS_H_CR_0043_Proof.kAdd, CS_H_CR_0043_Proof.kSub]
    have hnorm : CS_H_CR_0043_Proof.kNormSq Δ = kernelDistanceSquared K' CS_H_CR_0043_Proof.KStar := by
      rfl
    have hsmall : CS_H_CR_0043_Proof.kNormSq Δ < (1 : ℝ) / (30000000 : ℝ) ^ 2 := by
      linarith
    have hge := CS_H_CR_0043_Proof.autocorrPenalty_ge_on_slice Δ hL hR hsmall
    rw [← hK'eq] at hge
    rw [CS_H_CR_0043_Proof.orthogonalityPenalty_KStar]
    rw [← CS_H_CR_0043_Proof.orthogonalityPenalty_rotKernel θ φ competitor]
    change 10 ≤ orthogonalityPenalty K'
    rw [CS_H_CR_0043_Proof.orthogonalityPenalty_eq_25_autocorr]
    linarith
