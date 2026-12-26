import Boundless.Problems.Curated.CompartmentalCycleSingularLocus
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Tactic

open Boundless.Problems.Curated.CompartmentalCycleSingularLocus

namespace CCSLRefute

abbrev E3 := (Fin 3 → ℝ) × (Fin 3 → ℝ)

lemma coord {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {m : ℕ} (f : E → Fin m → ℝ)
    (x v : E) (i : Fin m) (h : DifferentiableAt ℝ f x) :
    fderiv ℝ f x v i = fderiv ℝ (fun y => f y i) x v := by
  have : HasFDerivAt (fun y => f y i) ((ContinuousLinearMap.proj i).comp (fderiv ℝ f x)) x :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) i).hasFDerivAt.comp x h.hasFDerivAt
  rw [this.fderiv]
  rfl

lemma diff_finset_prod {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq ι]
    (s : Finset ι) (f : ι → E → ℝ) (hf : ∀ i ∈ s, Differentiable ℝ (f i)) :
    Differentiable ℝ (fun x => ∏ i ∈ s, f i x) := by
  induction s using Finset.induction_on with
  | empty => simpa using differentiable_const (1 : ℝ)
  | insert a s ha ih =>
    have hmul : (fun x => ∏ i ∈ insert a s, f i x) = fun x => f a x * ∏ i ∈ s, f i x := by
      funext x; exact Finset.prod_insert ha
    rw [hmul]
    exact (hf a (Finset.mem_insert_self a s)).mul (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma diff_finset_sum {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq ι]
    (s : Finset ι) (f : ι → E → ℝ) (hf : ∀ i ∈ s, Differentiable ℝ (f i)) :
    Differentiable ℝ (fun x => ∑ i ∈ s, f i x) := by
  induction s using Finset.induction_on with
  | empty => simpa using differentiable_const (0 : ℝ)
  | insert a s ha ih =>
    have hadd : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x := by
      funext x; exact Finset.sum_insert ha
    rw [hadd]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma diffMap {n : ℕ} (p : Fin n) (L : Finset (Fin n)) : Differentiable ℝ (coeffMap p L) := by
  rw [differentiable_pi]
  intro idx
  have hd : ∀ i : Fin n, Differentiable ℝ
      (fun x : (Fin n → ℝ) × (Fin n → ℝ) => x.1 i + if i ∈ L then x.2 i else 0) := fun i => by
    by_cases hi : i ∈ L <;> simp only [hi, ↓reduceIte, add_zero] <;> fun_prop
  have hk1 : ∀ i : Fin n, Differentiable ℝ (fun x : (Fin n → ℝ) × (Fin n → ℝ) => x.1 i) :=
    fun i => by fun_prop
  unfold coeffMap esymm
  split_ifs
  · exact (diff_finset_sum _ _ fun T _ => diff_finset_prod _ _ fun i _ => hd i).sub
      (diff_finset_prod _ _ fun i _ => hk1 i)
  · exact diff_finset_sum _ _ fun T _ => diff_finset_prod _ _ fun i _ => hd i
  · exact (diff_finset_prod _ _ fun i _ => hk1 i).mul
      (diff_finset_sum _ _ fun T _ => diff_finset_prod _ _ fun i _ => hd i)

lemma hk (i : Fin 3) (y : E3) : HasFDerivAt (fun y : E3 => y.1 i)
    ((ContinuousLinearMap.proj i).comp (ContinuousLinearMap.fst ℝ (Fin 3 → ℝ) (Fin 3 → ℝ))) y :=
  ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i).comp
    (ContinuousLinearMap.fst ℝ (Fin 3 → ℝ) (Fin 3 → ℝ))).hasFDerivAt

lemma hl (i : Fin 3) (y : E3) : HasFDerivAt (fun y : E3 => y.2 i)
    ((ContinuousLinearMap.proj i).comp (ContinuousLinearMap.snd ℝ (Fin 3 → ℝ) (Fin 3 → ℝ))) y :=
  ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i).comp
    (ContinuousLinearMap.snd ℝ (Fin 3 → ℝ) (Fin 3 → ℝ))).hasFDerivAt

lemma pc1 : (Finset.univ : Finset (Fin 3)).powersetCard 1 = {{0}, {1}, {2}} := by decide
lemma pc3 : (Finset.univ : Finset (Fin 3)).powersetCard 3 = {Finset.univ} := by decide
lemma flt : (Finset.univ.filter (fun j : Fin 3 => j.1 < (1 : Fin 3).1)) = {0} := by decide
lemma fgt : (Finset.univ.filter (fun j : Fin 3 => (1 : Fin 3).1 < j.1)) = {2} := by decide

lemma c0 : (fun y : E3 => coeffMap (1 : Fin 3) {1} y ⟨0, by norm_num⟩) =
    fun y => y.1 0 + (y.1 1 + y.2 1) + y.1 2 := by
  funext y
  simp [coeffMap, esymm, pc1]
  ring

lemma c2 : (fun y : E3 => coeffMap (1 : Fin 3) {1} y ⟨2, by norm_num⟩) =
    fun y => y.1 0 * y.2 1 * y.1 2 := by
  funext y
  simp [coeffMap, esymm, pc3, Fin.prod_univ_three]
  ring

lemma c3 : (fun y : E3 => coeffMap (1 : Fin 3) {1} y ⟨3, by norm_num⟩) = fun y => y.1 0 := by
  funext y
  simp only [coeffMap, esymm, flt]
  simp

lemma c4 : (fun y : E3 => coeffMap (1 : Fin 3) {1} y ⟨4, by norm_num⟩) =
    fun y => y.1 0 * y.1 2 := by
  funext y
  simp only [coeffMap, esymm, flt, fgt]
  simp [Finset.powersetCard_one]

lemma d0 (x v : E3) : fderiv ℝ (fun y : E3 => y.1 0 + (y.1 1 + y.2 1) + y.1 2) x v =
    v.1 0 + (v.1 1 + v.2 1) + v.1 2 := by
  have h' : HasFDerivAt (fun y : E3 => y.1 0 + (y.1 1 + y.2 1) + y.1 2) _ x :=
    (((hk 0 x).add ((hk 1 x).add (hl 1 x))).add (hk 2 x))
  rw [h'.fderiv]
  simp

lemma d2 (x v : E3) : fderiv ℝ (fun y : E3 => y.1 0 * y.2 1 * y.1 2) x v =
    v.1 0 * x.2 1 * x.1 2 + x.1 0 * v.2 1 * x.1 2 + x.1 0 * x.2 1 * v.1 2 := by
  have h' : HasFDerivAt (fun y : E3 => y.1 0 * y.2 1 * y.1 2) _ x :=
    (((hk 0 x).mul (hl 1 x)).mul (hk 2 x))
  rw [h'.fderiv]
  simp
  ring

lemma d3 (x v : E3) : fderiv ℝ (fun y : E3 => y.1 0) x v = v.1 0 := by
  rw [(hk 0 x).fderiv]
  simp

lemma d4 (x v : E3) : fderiv ℝ (fun y : E3 => y.1 0 * y.1 2) x v =
    v.1 0 * x.1 2 + x.1 0 * v.1 2 := by
  have h' : HasFDerivAt (fun y : E3 => y.1 0 * y.1 2) _ x := ((hk 0 x).mul (hk 2 x))
  rw [h'.fderiv]
  simp
  ring

lemma inj (x : E3) (h0 : x.1 0 ≠ 0) (h2 : x.1 2 ≠ 0) (v : E3)
    (hv : Active ({1} : Finset (Fin 3)) v)
    (hd : fderiv ℝ (coeffMap (1 : Fin 3) {1}) x v = 0) : v = 0 := by
  have hD := (diffMap (1 : Fin 3) {1}) x
  have e0 := congrFun hd ⟨0, by norm_num⟩
  have e2 := congrFun hd ⟨2, by norm_num⟩
  have e3 := congrFun hd ⟨3, by norm_num⟩
  have e4 := congrFun hd ⟨4, by norm_num⟩
  rw [coord _ _ _ _ hD, c0, d0] at e0
  rw [coord _ _ _ _ hD, c2, d2] at e2
  rw [coord _ _ _ _ hD, c3, d3] at e3
  rw [coord _ _ _ _ hD, c4, d4] at e4
  simp only [Pi.zero_apply] at e0 e2 e3 e4
  have w0 : v.2 0 = 0 := hv 0 (by decide)
  have w2 : v.2 2 = 0 := hv 2 (by decide)
  have u0 : v.1 0 = 0 := e3
  have u2 : v.1 2 = 0 := by
    rw [u0, zero_mul, zero_add] at e4
    rcases mul_eq_zero.1 e4 with h | h
    · exact absurd h h0
    · exact h
  have w1 : v.2 1 = 0 := by
    rw [u0, u2] at e2
    have : x.1 0 * x.1 2 * v.2 1 = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h (mul_ne_zero h0 h2)
    · exact h
  have u1 : v.1 1 = 0 := by
    rw [u0, u2, w1] at e0
    linarith
  refine Prod.ext ?_ ?_ <;> funext i <;> fin_cases i
  exacts [u0, u1, u2, w0, w1, w2]

def x0 : E3 := (![2, 1, 1], ![0, 1, 0])

lemma x0a : x0.1 0 ≠ 0 := by simp [x0]
lemma x0b : x0.1 2 ≠ 0 := by simp [x0]

end CCSLRefute

open CCSLRefute in
theorem BR.solution : ¬ Goal := by
  intro h
  obtain ⟨v, hv0, hva, hvd⟩ := h 3 (le_refl 3) (1 : Fin 3) {1}
    ⟨x0, fun i => by fin_cases i <;> simp [x0], fun i hi => by
      simp at hi
      subst hi
      simp [x0], inj x0 x0a x0b⟩
    0 1 (by decide) (by decide) (by decide) (by decide) x0 (by simp [x0]; norm_num)
  exact hv0 (inj x0 x0a x0b v hva hvd)
