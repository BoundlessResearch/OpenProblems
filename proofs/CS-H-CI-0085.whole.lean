import Boundless.Problems.Curated.CS_H_CI_0085
-- Bin Huang (@benny108), ORCID 0009-0003-6759-8393. Assisted by OpenAI Codex.
namespace Boundless.Curated.CS_H_CI_0085
namespace Clip
open Real
noncomputable section
variable {X : Type} [Fintype X]
def affinity (p q : X → ℝ) := ∑ i, √(p i) * √(q i)
end
end Clip
namespace Clip
open Real
noncomputable section
lemma prob (n : ℕ) (p : ℝ) (hp : 0 ≤ p) (hu : p ≤ 1) :
    (∀ x, 0 ≤ iid n p x) ∧ (∑ x, iid n p x = 1) := by
  constructor
  · intro x
    unfold iid
    apply Finset.prod_nonneg
    intro i _
    unfold coin
    split
    · exact hp
    · exact sub_nonneg.mpr hu
  · have h : ∑ b, coin p b = 1 := by simp [coin]
    simpa only [iid,h,Finset.prod_const_one] using
      (Fintype.prod_sum (κ:=fun _ : Fin n => Bool) (fun _ => coin p)).symm
lemma tensor (n : ℕ) (p q : ℝ) (hp : 0 ≤ p) (hu : p ≤ 1)
    (hq : 0 ≤ q) (hv : q ≤ 1) :
    affinity (iid n p) (iid n q) = (√p*√q+√(1-p)*√(1-q))^n := by
  have aux (z : ℝ) (a : 0 ≤ z) (b : z ≤ 1) (x : Fin n → Bool) :
      √(iid n z x) = ∏ i, √(coin z (x i)) := by
    unfold iid
    rw [Real.sqrt_prod]
    intro i _
    unfold coin
    split <;> linarith
  unfold affinity
  simp only [aux p hp hu,aux q hq hv,← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (κ:=fun _ : Fin n => Bool) (fun _ b => √(coin p b)*√(coin q b))]
  simp [coin]
end
end Clip
namespace Robust
noncomputable section
open Marginal
variable {n : ℕ}
lemma mono (x : Fin n → ℝ) {s t : ℝ} (h : s ≤ t) : hits x s ≤ hits x t := by
  apply Finset.sum_le_sum
  intro i _
  unfold cut
  split <;> split <;> linarith
variable (τ : Set.Ioo (0:ℝ) 1)
lemma existsCross (hn : 0 < n) (x : Fin n → ℝ) : (crosses τ x).Nonempty := by
  obtain ⟨i,_,h⟩ := Finset.exists_max_image Finset.univ x ⟨⟨0,hn⟩,Finset.mem_univ _⟩
  refine ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩⟩
  have k (j : Fin n) : cut (x j) (x i) = 1 := by simp [cut,h j (Finset.mem_univ _)]
  simp only [hits,k,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
  exact mul_le_of_le_one_right (by positivity) τ.property.2.le
theorem iffHits (hn : 0 < n) (x : Fin n → ℝ) (t : ℝ) :
    med τ hn x ≤ t ↔ (n:ℝ)*τ.val ≤ hits x t := by
  rw [med,dite_eq_left (existsCross τ hn x),Finset.inf'_le_iff]
  constructor
  · rintro ⟨i,hi,le⟩
    exact ((Finset.mem_filter.mp hi).2).trans (mono x le)
  intro k
  let s := Finset.univ.filter (fun i => x i ≤ t)
  have ne : s.Nonempty := by
    by_contra h
    have e (i : Fin n) : cut (x i) t = 0 := by
      have a : ¬x i ≤ t := fun b => h ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,b⟩⟩
      simp [cut,a]
    simp only [hits,e,Finset.sum_const_zero] at k
    have np : (0:ℝ) < n := by exact_mod_cast hn
    exact (mul_pos np τ.property.1).not_ge k
  obtain ⟨i,hi,lo⟩ := Finset.exists_max_image s x ne
  refine ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,k.trans ?_⟩,(Finset.mem_filter.mp hi).2⟩
  apply Finset.sum_le_sum
  intro j _
  by_cases h : x j ≤ t
  · simp [cut,h,lo j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)]
  · simp [cut,h];split <;> norm_num
theorem symmetric (hn : 0 < n) (x : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) :
    med τ hn (x ∘ σ) = med τ hn x := by
  have eq (t : ℝ) : hits (x ∘ σ) t = hits x t := Equiv.sum_comp σ (fun i => cut (x i) t)
  apply le_antisymm
  · rw [iffHits τ,eq,← iffHits τ hn]
  · rw [iffHits τ,← eq,← iffHits τ hn]
theorem bracket (hn : 0 < n) (x : Fin n → ℝ) (F : ℝ → ℝ) (m h b : ℝ)
    (gap : margin τ F m h b)
    (l : |hits x (m-h)/n-F (m-h)| < b) (u : |hits x (m+h)/n-F (m+h)| < b) :
    |med τ hn x-m| ≤ h := by
  have np : (0:ℝ) < n := by exact_mod_cast hn
  have a : m-h < med τ hn x := by
    rw [← not_le,iffHits τ,not_le]
    have z := (div_lt_iff₀ np).mp (show hits x (m-h)/n < τ.val by linarith [(abs_lt.mp l).2,gap.1])
    linarith
  have c : med τ hn x ≤ m+h := by
    rw [iffHits τ]
    have z := (lt_div_iff₀ np).mp (show τ.val < hits x (m+h)/n by linarith [(abs_lt.mp u).1,gap.2])
    linarith
  rw [abs_le];constructor <;> linarith
end
end Robust
namespace Robust
open MeasureTheory Marginal
noncomputable section
variable {n : ℕ} {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable (A : Arm μ n)
def Z (t : ℝ) (i : Fin n) (ω : Ω) := cut (A.X ω i) t
lemma prodInt (t : ℝ) (i j : Fin n) :
    Integrable (fun ω => Z A t i ω * Z A t j ω) μ ∧
    (∫ ω, Z A t i ω * Z A t j ω ∂μ) = if i=j then A.F t else (A.F t)^2 := by
  let S := {ω | A.X ω i ≤ t ∧ A.X ω j ≤ t}
  have hs : MeasurableSet S := (measurableSet_le (A.meas i) measurable_const).inter
    (measurableSet_le (A.meas j) measurable_const)
  have eq : (fun ω => Z A t i ω * Z A t j ω) = S.indicator (fun _ => (1:ℝ)) := by
    funext ω
    simp only [Z,cut,S,Set.indicator,Set.mem_ofPred_eq]
    split <;> split <;> simp_all
  rw [eq]
  refine ⟨(integrable_const _).indicator hs,?_⟩
  change (∫ ω, S.indicator 1 ω ∂μ) = _
  rw [integral_indicator_one hs]
  split
  · subst j;simp [S,A.prob]
  · exact A.pair i j (by assumption) t
lemma first (t : ℝ) (i : Fin n) :
    Integrable (Z A t i) μ ∧ (∫ ω, Z A t i ω ∂μ) = A.F t := by
  have h := prodInt A t i i
  have e : (fun ω => Z A t i ω * Z A t i ω) = Z A t i := by
    funext ω;unfold Z cut;split <;> simp
  rw [e,ite_eq_left rfl] at h
  exact h
def centered (t : ℝ) (i : Fin n) (ω : Ω) := Z A t i ω - A.F t
lemma cov (t : ℝ) (i j : Fin n) :
    Integrable (fun ω => centered A t i ω * centered A t j ω) μ ∧
    (∫ ω, centered A t i ω * centered A t j ω ∂μ) =
      if i=j then A.F t-(A.F t)^2 else 0 := by
  have e : (fun ω => centered A t i ω * centered A t j ω) =
      fun ω => Z A t i ω * Z A t j ω - A.F t * Z A t i ω - A.F t * Z A t j ω + (A.F t)^2 := by
    funext ω;unfold centered;ring
  obtain ⟨p,h⟩ := prodInt A t i j
  obtain ⟨a,b⟩ := first A t i
  obtain ⟨c,d⟩ := first A t j
  have l : Integrable (fun ω => Z A t i ω * Z A t j ω - A.F t * Z A t i ω) μ := p.sub (a.const_mul (A.F t))
  have m : Integrable (fun ω => Z A t i ω * Z A t j ω - A.F t * Z A t i ω - A.F t * Z A t j ω) μ := l.sub (c.const_mul (A.F t))
  rw [e]
  refine ⟨m.add (integrable_const _),?_⟩
  rw [integral_add m (integrable_const _),integral_sub l (c.const_mul _),
    integral_sub p (a.const_mul _),integral_const_mul,integral_const_mul,h,b,d]
  simp only [integral_const,probReal_univ,one_smul]
  split <;> ring
theorem second (t : ℝ) :
    Integrable (fun ω => (hits (A.X ω) t-n*A.F t)^2) μ ∧
    (∫ ω, (hits (A.X ω) t-n*A.F t)^2 ∂μ) = n*(A.F t-(A.F t)^2) := by
  have eq : (fun ω => (hits (A.X ω) t-n*A.F t)^2) =
      fun ω => ∑ i, ∑ j, centered A t i ω * centered A t j ω := by
    funext ω
    simp only [← Finset.mul_sum,← Finset.sum_mul,centered,Z,hits,Finset.sum_sub_distrib,
      Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,sq]
  rw [eq]
  have l (i : Fin n) : Integrable (fun ω => ∑ j, centered A t i ω * centered A t j ω) μ :=
    integrable_finsetSum _ fun j _ => (cov A t i j).1
  refine ⟨integrable_finsetSum _ (fun i _ => l i),?_⟩
  rw [integral_finsetSum _ (fun i _ => l i)]
  have e (i : Fin n) : (∫ ω, ∑ j, centered A t i ω * centered A t j ω ∂μ) =
      A.F t-(A.F t)^2 := by
    rw [integral_finsetSum _ (fun j _ => (cov A t i j).1)]
    simp [(fun j => (cov A t i j).2)]
  simp [e,mul_sub]
end
end Robust
namespace Robust
open MeasureTheory Marginal
noncomputable section
variable {n : ℕ} {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
def bad (A : Arm μ n) (t b : ℝ) := {ω | b ≤ |hits (A.X ω) t/n-A.F t|}
lemma mark (S : Set Ω) (ms : MeasurableSet S) (f : Ω → ℝ) (k : Integrable f μ) (c : ℝ)
    (e : ∀ ω, c * S.indicator (fun _ => (1:ℝ)) ω ≤ f ω) :
    c * μ.real S ≤ ∫ ω, f ω ∂μ := by
  have h : Integrable (fun ω => c * S.indicator (fun _ => (1:ℝ)) ω) μ :=
    ((integrable_const (1:ℝ)).indicator ms).const_mul c
  have r := integral_mono h k e
  rw [integral_const_mul] at r
  have eq : (∫ ω, S.indicator (fun _ => (1:ℝ)) ω ∂μ) = μ.real S := integral_indicator_one ms
  rw [eq] at r
  exact r
lemma tail (A : Arm μ n) (hn : 0 < n) (t b : ℝ) (hb : 0 < b)
    (size : 16 ≤ n*b^2) : μ.real (bad A t b) ≤ 1/64 := by
  have np : (0:ℝ) < n := by exact_mod_cast hn
  have m : Measurable (fun ω => hits (A.X ω) t) := by
    unfold hits
    apply Finset.measurable_fun_sum
    intro i _
    exact Measurable.ite (measurableSet_le (A.meas i) measurable_const) measurable_const measurable_const
  have ms : MeasurableSet (bad A t b) :=
    measurableSet_le measurable_const (continuous_abs.measurable.comp ((m.div_const (n:ℝ)).sub_const (A.F t)))
  have e : (fun ω => (n*b)^2 * (bad A t b).indicator (fun _ => (1:ℝ)) ω) ≤
      (fun ω => (hits (A.X ω) t-n*A.F t)^2) := by
    intro ω
    dsimp only
    by_cases h : ω ∈ bad A t b
    · rw [Set.indicator_of_mem h,mul_one]
      change b ≤ |hits (A.X ω) t/n-A.F t| at h
      rw [show hits (A.X ω) t/n-A.F t = (hits (A.X ω) t-n*A.F t)/n by field_simp,
        abs_div,abs_of_pos np,le_div_iff₀ np,mul_comm] at h
      simpa using pow_le_pow_left₀ (mul_pos np hb).le h 2
    · rw [Set.indicator_of_notMem h,mul_zero];exact sq_nonneg _
  obtain ⟨k,s⟩ := second A t
  have r := mark _ ms _ k (((n:ℝ)*b)^2) e
  rw [s,mul_pow] at r
  apply le_of_mul_le_mul_left _ (show 0 < (n:ℝ)^2*b^2 by positivity)
  apply r.trans
  have e1 := mul_le_mul_of_nonneg_left size np.le
  have e2 := mul_nonneg np.le (sq_nonneg (A.F t-1/2))
  linarith only [e1,e2]
variable (τ : Set.Ioo (0:ℝ) 1)
lemma medianTail (A : Arm μ n) (hn : 0 < n) (m h b : ℝ) (hb : 0 < b)
    (size : 16 ≤ n*b^2) (gap : margin τ A.F m h b) :
    μ.real {ω | h < |med τ hn (A.X ω)-m|} ≤ 1/32 := by
  have sub : {ω | h < |med τ hn (A.X ω)-m|} ⊆ bad A (m-h) b ∪ bad A (m+h) b := by
    intro ω he
    by_contra hn'
    have s := not_or.mp hn'
    exact (bracket τ hn _ _ _ _ _ gap (lt_of_not_ge s.1) (lt_of_not_ge s.2)).not_gt he
  apply (measureReal_mono sub).trans
  apply (measureReal_union_le _ _).trans
  linarith [tail A hn (m-h) b hb size,tail A hn (m+h) b hb size]
end
end Robust
namespace Robust
open MeasureTheory Real
noncomputable section
variable {n : ℕ} {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
lemma combine (X Y : Ω → ℝ) (x y h b : ℝ)
    (hx : μ.real {ω | h < |X ω-x|} ≤ b) (hy : μ.real {ω | h < |Y ω-y|} ≤ b) :
    μ.real {ω | 2*h < |X ω-Y ω-(x-y)|} ≤ 2*b := by
  have sub : {ω | 2*h < |X ω-Y ω-(x-y)|} ⊆
      {ω | h < |X ω-x|} ∪ {ω | h < |Y ω-y|} := by
    intro ω e
    change 2*h < |X ω-Y ω-(x-y)| at e
    change h < |X ω-x| ∨ h < |Y ω-y|
    by_contra! c
    obtain ⟨l,u⟩ := abs_le.mp c.1
    obtain ⟨a,d⟩ := abs_le.mp c.2
    exact e.not_ge (abs_le.mpr ⟨by linarith,by linarith⟩)
  exact (measureReal_mono sub).trans ((measureReal_union_le _ _).trans (by linarith))
lemma scale (hn : 0 < n) : 0 < eps n ∧ 16 ≤ n*(eps n)^2 := by
  have np : (0:ℝ) < n := by exact_mod_cast hn
  unfold eps
  refine ⟨by positivity,?_⟩
  rw [div_pow,sq_sqrt np.le,mul_div_cancel₀ _ np.ne']
  norm_num
theorem dte (A B : Arm μ n) (hn : 0 < n) (t : ℝ) :
    μ.real {ω | 2*eps n < |hits (A.X ω) t/n-hits (B.X ω) t/n-(A.F t-B.F t)|} ≤ 1/32 := by
  have k (C : Arm μ n) : μ.real {ω | eps n < |hits (C.X ω) t/n-C.F t|} ≤ 1/64 :=
    (measureReal_mono (show {ω | eps n < |hits (C.X ω) t/n-C.F t|} ⊆ bad C t (eps n) from fun ω h => (show eps n < |hits (C.X ω) t/n-C.F t| from h).le)).trans
      (tail C hn t _ (scale hn).1 (scale hn).2)
  simpa only [show (2:ℝ)*(1/64) = 1/32 by norm_num] using
    combine (fun ω => hits (A.X ω) t/n) (fun ω => hits (B.X ω) t/n) _ _ _ _ (k A) (k B)
variable (τ : Set.Ioo (0:ℝ) 1)
theorem qte (A B : Arm μ n) (hn : 0 < n) (x y h : ℝ)
    (ha : margin τ A.F x h (eps n)) (hb : margin τ B.F y h (eps n)) :
    μ.real {ω | 2*h < |med τ hn (A.X ω)-med τ hn (B.X ω)-(x-y)|} ≤ 1/16 := by
  have k := combine (fun ω => med τ hn (A.X ω)) (fun ω => med τ hn (B.X ω)) x y h (1/32)
    (medianTail τ A hn x h _ (scale hn).1 (scale hn).2 ha)
    (medianTail τ B hn y h _ (scale hn).1 (scale hn).2 hb)
  exact k.trans_eq (by norm_num)
lemma edgePos : 0 < edge τ := lt_min τ.property.1 (sub_pos.mpr τ.property.2)
theorem rates (A B : Arm μ n) (hn : 0 < n) (small : eps n ≤ edge τ) (x y : ℝ) (flat : Bool)
    (ha : regular τ A.F x (if flat then 2 else 1)) (hb : regular τ B.F y (if flat then 2 else 1)) :
    μ.real {ω | 2*radius n flat < |med τ hn (A.X ω)-med τ hn (B.X ω)-(x-y)|}
      ≤ 1/16 := by
  have ep := (scale hn).1
  have k : (radius n flat)^(if flat then 2 else 1 : ℕ)/4 = eps n := by
    cases flat
    · simp [radius]
    · change (√(4*eps n))^2/4 = eps n;rw [sq_sqrt (by positivity)];ring
  have pos : 0 < radius n flat := by unfold radius;split <;> positivity
  have up := k.le.trans small
  apply qte τ A B hn
  · rw [← k];exact ha _ pos up
  · rw [← k];exact hb _ pos up
end
end Robust
namespace Robust
open Clip Real
noncomputable section
variable {n : ℕ}
lemma rootPair (a u v : ℝ) (ha : 0 ≤ a) (hu : 0 ≤ u) (b : u ≤ a*v)
    (hv : v ≤ 1) :
    a*(1-v^2) ≤ √(a+u)*√(a-u) := by
  have l : 0 ≤ a-u := by nlinarith
  have r := pow_le_pow_left₀ hu b 2
  have t := sq_sqrt (show 0 ≤ a+u by positivity)
  have w := sq_sqrt l
  let z := √(a+u)*√(a-u)
  have k : z^2 = a^2-u^2 := by unfold z;rw [mul_pow,t,w];ring
  have p : 0 ≤ z := by unfold z;positivity
  have q : z ≤ a := by nlinarith [sq_nonneg u]
  change _ ≤ z
  by_cases h : a = 0
  · simp [h,p]
  apply le_of_mul_le_mul_left _ (lt_of_le_of_ne ha (Ne.symm h))
  nlinarith [mul_le_mul_of_nonneg_left q p]
variable (τ : Set.Ioo (0:ℝ) 1)
theorem test (v : ℝ) (hu : 0 < v) (up : v ≤ 1/4) (small : n*v^2 ≤ 1/16)
    (g : (Fin n → Bool) → ℝ) (x y h : ℝ) (gap : 2*h < |x-y|) :
    1/8 ≤ max (fail (τ.val+edge τ*v) g x h) (fail (τ.val-edge τ*v) g y h) := by
  let u := edge τ*v
  let p := τ.val+u
  let q := τ.val-u
  have l : u ≤ τ.val*v := mul_le_mul_of_nonneg_right (min_le_left _ _) hu.le
  have r : u ≤ (1-τ.val)*v := mul_le_mul_of_nonneg_right (min_le_right _ _) hu.le
  have e := τ.property.1
  have f := τ.property.2
  have o : 0 < u := mul_pos (edgePos τ) hu
  have pl : 0 ≤ p := by unfold p;linarith
  have pu : p ≤ 1 := by unfold p;nlinarith
  have ql : 0 ≤ q := by unfold q;nlinarith
  have qu : q ≤ 1 := by unfold q;linarith
  have a : 3/4 ≤ affinity (iid n p) (iid n q) := by
    rw [tensor n p q pl pu ql qu]
    let z := √p*√q+√(1-p)*√(1-q)
    have b : 1-v^2 ≤ z := by
      have c := rootPair _ _ _ e.le o.le l (by linarith)
      have d := rootPair _ _ _ (sub_nonneg.mpr f.le) o.le r (by linarith)
      unfold z p q
      rw [show 1-(τ.val+u)=1-τ.val-u by ring,show 1-(τ.val-u)=1-τ.val+u by ring]
      nlinarith
    have t := one_add_mul_le_pow (show (-2:ℝ) ≤ z-1 by nlinarith) n
    rw [show 1+(z-1) = z by ring] at t
    apply le_trans _ t
    nlinarith [mul_le_mul_of_nonneg_left b (Nat.cast_nonneg (α:=ℝ) n)]
  obtain ⟨pn,ps⟩ := prob n p pl pu
  obtain ⟨qn,qs⟩ := prob n q ql qu
  have k (z : Fin n → Bool) :
      4*(√(iid n p z)*√(iid n q z)) ≤ iid n p z + iid n q z +
      4*((if h < |g z-x| then iid n p z else 0)+(if h < |g z-y| then iid n q z else 0)) := by
    have v := sq_nonneg (2*√(iid n p z)-√(iid n q z))
    have w := sq_nonneg (√(iid n p z)-2*√(iid n q z))
    have e := sq_sqrt (pn z)
    have f := sq_sqrt (qn z)
    have or : h < |g z-x| ∨ h < |g z-y| := by
      by_contra! c
      have r := abs_sub_le x (g z) y
      rw [abs_sub_comm x (g z)] at r
      linarith only [r,gap,c.1,c.2]
    split <;> split <;> first | tauto | nlinarith [pn z,qn z]
  have t := Finset.sum_le_sum (s:=Finset.univ) fun z _ => k z
  rw [← Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_add_distrib,ps,qs,
    ← Finset.mul_sum,Finset.sum_add_distrib] at t
  change 4*affinity (iid n p) (iid n q) ≤ 1+1+4*(fail p g x h+fail q g y h) at t
  change (1:ℝ)/8 ≤ max (fail p g x h) (fail q g y h)
  linarith [le_max_left (fail p g x h) (fail q g y h),le_max_right (fail p g x h) (fail q g y h)]
end
end Robust
namespace Robust
open Clip Real Marginal
noncomputable section
variable (τ : Set.Ioo (0:ℝ) 1)
lemma formula (d p t : ℝ) : dist d p t =
    p * (if 0 ≤ t then 1 else 0)+(1-p)*(if d ≤ t then 1 else 0) := by
  simp [dist,coin,outcome,cut]
lemma medians (d u : ℝ) (hd : 0 < d) (hu : 0 < u) :
    quantileAt τ (dist d (τ.val+u)) 0 ∧ quantileAt τ (dist d (τ.val-u)) d := by
  have e := τ.property.1
  have f := τ.property.2
  unfold quantileAt
  simp_rw [formula]
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩
  · simp [not_le.mpr hd,hu.le]
  · intro t ht
    simp [not_le.mpr ht,not_le.mpr (ht.trans hd),e]
  · simp [hd.le];linarith
  · intro t ht
    rw [ite_eq_right (not_le.mpr ht)]
    split <;> linarith
lemma margins (d u : ℝ) (k : ℕ) (hd : 0 < d) (_hu : 0 < u)
    (eq : d^k = 4*u) :
    regular τ (dist d (τ.val+u)) 0 k ∧ regular τ (dist d (τ.val-u)) d k ∧
    regular τ (dist 0 1) 0 k := by
  have l : edge τ ≤ τ.val := min_le_left τ.val (1-τ.val)
  have r : edge τ ≤ 1-τ.val := min_le_right τ.val (1-τ.val)
  constructor
  · intro h p b
    unfold margin
    simp only [formula,zero_sub,zero_add,ite_eq_right (show ¬0 ≤ -h by linarith),
      ite_eq_right (show ¬d ≤ -h by linarith),ite_eq_left p.le]
    split
    · constructor <;> linarith
    · rename_i e
      have v := pow_le_pow_left₀ p.le (le_of_not_ge e) k
      constructor <;> linarith
  constructor
  · intro h p b
    unfold margin
    simp only [formula,ite_eq_right (show ¬d ≤ d-h by linarith),
      ite_eq_left (show 0 ≤ d+h by linarith),ite_eq_left (show d ≤ d+h by linarith)]
    split
    · rename_i e
      have v := pow_le_pow_left₀ p.le (show h ≤ d by linarith) k
      constructor <;> linarith
    · constructor <;> linarith
  · intro h p b
    unfold margin
    simp only [formula,zero_sub,zero_add,ite_eq_right (show ¬0 ≤ -h by linarith),ite_eq_left p.le]
    constructor <;> linarith
lemma scales {n : ℕ} (hn : 0 < n) (flat : Bool) :
    0 < tilt n ∧ tilt n ≤ 1/4 ∧ n*(tilt n)^2 ≤ 1/16 ∧
    0 < sep τ n flat ∧ sep τ n flat ≤ 1 ∧
    (sep τ n flat)^(if flat then 2 else 1 : ℕ) = 4*(edge τ*tilt n) := by
  have np : (0:ℝ) < n := by exact_mod_cast hn
  have s : 1 ≤ √(n:ℝ) := by
    have h : (1:ℝ) ≤ n := by exact_mod_cast hn
    nlinarith [sqrt_nonneg (n:ℝ),sq_sqrt np.le]
  have l : 0 < tilt n := by unfold tilt;positivity
  have b : tilt n ≤ 1/4 := by
    unfold tilt;apply one_div_le_one_div_of_le (by norm_num);linarith
  have m := edgePos τ
  have w : edge τ ≤ 1 := (min_le_left _ _).trans τ.property.2.le
  have j := mul_le_mul_of_nonneg_right w l.le
  refine ⟨l,b,?_,?_,?_,?_⟩
  · unfold tilt
    rw [div_pow,mul_pow,sq_sqrt np.le];field_simp;norm_num
  · unfold sep;split <;> positivity
  · unfold sep;split
    · nlinarith [sq_sqrt (show 0 ≤ 4*(edge τ*tilt n) by positivity)]
    · linarith
  · cases flat
    · simp [sep]
    · exact sq_sqrt (by positivity)
end
end Robust
namespace Robust
open Clip Real
noncomputable section
variable {n : ℕ}
variable (τ : Set.Ioo (0:ℝ) 1)
theorem lower (hn : 0 < n) (d : ℝ) (hd : 0 < d) (db : d ≤ 1)
    (g : (Fin n → ℝ) → (Fin n → ℝ) → ℝ) : hard τ n d g := by
  obtain ⟨a,b,c,_⟩ := scales τ hn false
  obtain ⟨l,r⟩ := medians τ d (edge τ*tilt n) hd (mul_pos (edgePos τ) a)
  refine ⟨?_,⟨?_,?_⟩,l,r,test τ _ a b c (feed g d) 0 d (d/4) ?_⟩
  · intro i
    cases i <;> simp [outcome,abs_of_pos hd,db]
  · simpa [formula] using τ.property.2.le
  · intro t ht
    simpa [formula,not_le.mpr ht] using τ.property.1
  · rw [zero_sub,abs_neg,abs_of_pos hd];linarith
theorem matched (hn : 0 < n) (flat : Bool)
    (g : (Fin n → ℝ) → (Fin n → ℝ) → ℝ) :
    let d := sep τ n flat
    let k := if flat then 2 else 1
    hard τ n d g ∧ regular τ (dist d (τ.val+edge τ*tilt n)) 0 k ∧
    regular τ (dist d (τ.val-edge τ*tilt n)) d k ∧ regular τ (dist 0 1) 0 k := by
  obtain ⟨a,_,_,p,b,e⟩ := scales τ hn flat
  exact ⟨lower τ hn _ p b g,margins τ _ _ _ p (mul_pos (edgePos τ) a) e⟩
theorem unrestricted (hn : 0 < n) (g : (Fin n → ℝ) → (Fin n → ℝ) → ℝ) :
    hard τ n 1 g := lower τ hn 1 zero_lt_one le_rfl g
theorem dteLower (hn : 0 < n) (g : (Fin n → ℝ) → (Fin n → ℝ) → ℝ) :
    let u := edge τ*tilt n
    1/8 ≤ max (fail (τ.val+u) (feed g 1) (dist 1 (τ.val+u) 0 - dist 0 1 0) (u/2))
      (fail (τ.val-u) (feed g 1) (dist 1 (τ.val-u) 0 - dist 0 1 0) (u/2)) := by
  obtain ⟨a,b,c,_⟩ := scales τ hn false
  have e := mul_pos (edgePos τ) a
  apply test τ _ a b c
  norm_num [formula]
  exact lt_of_lt_of_le (by linarith) (le_abs_self _)
end
end Robust
namespace Robust
open Clip Marginal
noncomputable section
variable {n : ℕ}
lemma missed (p : ℝ) (hp : 0 < p) (small : n*p ≤ 1/4) (up : p ≤ 1)
    (g : (Fin n → Bool × ℝ × ℝ) → ℝ) (x y : ℝ) (gap : 1/2 < |x-y|) :
    3/4 ≤ max (conditionalRisk p 0 x g) (conditionalRisk p 1 y g) := by
  let z : Fin n → Bool := fun _ => false
  have eq : observed 0 z = observed 1 z := by funext i;simp [observed,z]
  have mass : 3/4 ≤ iid n p z := by
    have h := one_add_mul_le_pow (show (-2:ℝ) ≤ -p by linarith) n
    simp [iid,z,coin,sub_eq_add_neg]
    linarith
  have k (d a : ℝ) (bad : 1/4 < |g (observed d z)-a|) :
      3/4 ≤ conditionalRisk p d a g := by
    apply mass.trans
    unfold conditionalRisk
    have r := Finset.single_le_sum (f:=fun w => if 1/4 < |g (observed d w)-a| then iid n p w else 0)
      (fun w _ => by split;exact (prob n p hp.le up).1 w;exact le_rfl) (Finset.mem_univ z)
    simpa only [ite_eq_left bad] using r
  by_cases b : 1/4 < |g (observed 0 z)-x|
  · exact le_max_of_le_left (k _ _ b)
  apply le_max_of_le_right
  apply k
  rw [eq] at b
  have r := abs_sub_le x (g (observed 1 z)) y
  rw [abs_sub_comm x (g (observed 1 z))] at r
  linarith
theorem rare (τ : Set.Ioo (0:ℝ) 1) (p : ℝ) (hp : 0 < p) (small : n*p ≤ 1/4) (up : p ≤ 1)
    (g : (Fin n → Bool × ℝ × ℝ) → ℝ) :
    (∀ d : ℝ, quantileAt τ (cut d) d ∧ ∀ k, regular τ (cut d) d k) ∧
    3/4 ≤ max (conditionalRisk p 0 (0-0) g) (conditionalRisk p 1 (1-0) g) ∧
    3/4 ≤ max (conditionalRisk p 0 (cut 0 0-cut 0 0) g)
      (conditionalRisk p 1 (cut 1 0-cut 0 0) g) := by
  refine ⟨?_,missed p hp small up g _ _ (by norm_num),missed p hp small up g _ _ (by norm_num [cut])⟩
  intro d
  refine ⟨⟨by simpa [cut] using τ.property.2.le,?_⟩,?_⟩
  · intro t ht
    simpa [cut,not_le.mpr ht] using τ.property.1
  · intro k h pos b
    obtain ⟨u,v⟩ := le_min_iff.mp b
    unfold margin cut
    rw [ite_eq_right (show ¬d ≤ d-h by linarith),ite_eq_left (show d ≤ d+h by linarith)]
    constructor <;> linarith
end
end Robust
end Boundless.Curated.CS_H_CI_0085
open Boundless.Curated.CS_H_CI_0085.Robust
theorem BR.solution : Boundless.Curated.CS_H_CI_0085.OpenProblem := by
  exact ⟨@symmetric,@dte,@rates,@matched,@unrestricted,@dteLower,@rare⟩
#print axioms BR.solution
