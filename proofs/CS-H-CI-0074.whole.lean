import Boundless.Problems.Curated.CS_H_CI_0074
-- Bin Huang (@benny108), ORCID 0009-0003-6759-8393. Assisted by OpenAI Codex.
open Boundless.Curated.CS_H_CI_0074
-- Nonnegative feasibility alternative for finite screening LPs.
namespace Screen253
variable {I D : Type} [Fintype I]

lemma extend (a b : I → ℝ) (neg : ∀ i, a i ≤ 0 → b i ≤ 0)
    (pair : ∀ i j, 0 < a i → a j < 0 → (-a j)*b i + a i*b j ≤ 0) :
    ∃ t : ℝ, 0 ≤ t ∧ ∀ i, b i ≤ a i*t := by
  classical
  let S := (Finset.univ.filter fun i => 0 < a i).image fun i => b i / a i
  let T := insert (0 : ℝ) S
  have ht : T.Nonempty := ⟨0, Finset.mem_insert_self _ _⟩
  refine ⟨T.max' ht, Finset.le_max' _ _ (Finset.mem_insert_self _ _), ?_⟩
  intro j
  rcases lt_trichotomy (a j) 0 with hj|hj|hj
  · rw [mul_comm, ← le_div_iff_of_neg hj]
    apply Finset.max'_le
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl|hx
    · exact div_nonneg_of_nonpos (neg j hj.le) hj.le
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    have h := (Finset.mem_filter.mp hi).2
    rw [le_div_iff_of_neg hj, div_mul_eq_mul_div, le_div_iff₀ h]
    nlinarith [pair i j h hj]
  · rw [hj, zero_mul]
    exact neg j hj.le
  · rw [mul_comm, ← div_le_iff₀ hj]
    have hm : b j / a j ∈ S :=
      (Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩, rfl⟩)
    exact Finset.le_max' T _ (Finset.mem_insert_of_mem hm)


lemma transfer {R : Type} [Fintype R] (u : R → ℝ) (B : R → I → ℝ) (v : I → ℝ) :
    dot (fun i => ∑ r, u r * B r i) v = dot u (fun r => dot (B r) v) := by
  unfold dot
  simp_rw [Finset.sum_mul, Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm]

theorem alternative (s : Finset D) :
    ∀ {J : Type} [Fintype J] (A : D → J → ℝ) (b : J → ℝ),
    (∀ w : J → ℝ, (∀ j, 0 ≤ w j) → (∀ d ∈ s, dot w (A d) ≤ 0) →
      dot w b ≤ 0) →
    ∃ x : D → ℝ, (∀ d, 0 ≤ x d) ∧ ∀ j, b j ≤ ∑ d ∈ s, A d j * x d := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro J inst A b h
    refine ⟨fun _ => 0, fun _ => le_rfl, fun i => ?_⟩
    have g := h (fun j => if j = i then 1 else 0)
      (by intro j; split <;> simp) (by simp)
    simpa [dot] using g
  | @insert d s hd ih =>
    intro J inst A b h
    let a := A d
    let e (i : J) (j : J) : ℝ := if j = i then 1 else 0
    let B : J ⊕ (J × J) → J → ℝ := Sum.elim
      (fun i j => if a i ≤ 0 then e i j else 0)
      (fun p j => if 0 < a p.1 ∧ a p.2 < 0 then
        (-a p.2)*e p.1 j + a p.1*e p.2 j else 0)
    have pos (r) (j) : 0 ≤ B r j := by
      have he (i) : 0 ≤ e i j := by unfold e; split <;> simp
      rcases r with i|⟨i,k⟩
      · simp only [B, Sum.elim_inl]; split; exact he _; exact le_rfl
      · simp only [B, Sum.elim_inr]; split
        · rename_i hh
          exact add_nonneg (mul_nonneg (neg_nonneg.mpr hh.2.le) (he _))
            (mul_nonneg hh.1.le (he _))
        · exact le_rfl
    have single (v : J → ℝ) (i) (hi : a i ≤ 0) :
        dot (B (.inl i)) v = v i := by simp [dot, B, hi, e]
    have two (v : J → ℝ) (i k) (hi : 0 < a i) (hk : a k < 0) :
        dot (B (.inr (i,k))) v = -a k*v i + a i*v k := by
      simp [dot, B, hi, hk, e, add_mul, Finset.sum_add_distrib]
    have non (r) : dot (B r) a ≤ 0 := by
      rcases r with i|⟨i,k⟩
      · by_cases hi : a i ≤ 0
        · rw [single a i hi]; exact hi
        · simp [dot, B, hi]
      · by_cases hh : 0 < a i ∧ a k < 0
        · rw [two a i k hh.1 hh.2]; linarith
        · simp [dot, B, hh]
    obtain ⟨x,hx,hs⟩ := ih (fun l r => dot (B r) (A l)) (fun r => dot (B r) b)
      (by
        intro u hu hc
        rw [← transfer]
        apply h
        · intro j; exact Finset.sum_nonneg fun r _ => mul_nonneg (hu r) (pos r j)
        intro l hl
        rw [transfer]
        rcases Finset.mem_insert.mp hl with rfl|hl
        · exact Finset.sum_nonpos fun r _ => mul_nonpos_of_nonneg_of_nonpos (hu r) (non r)
        · exact hc l hl)
    let rem (j) := b j - ∑ l ∈ s, A l j * x l
    obtain ⟨t,ht,hh⟩ := extend a rem (by
      intro i hi
      have g := hs (.inl i)
      simp only [single _ i hi] at g
      exact sub_nonpos.mpr g) (by
      intro i k hi hk
      have g := hs (.inr (i,k))
      simp only [two _ i k hi hk, add_mul, Finset.sum_add_distrib, mul_assoc,
        ← Finset.mul_sum] at g
      unfold rem
      linarith)
    refine ⟨fun l => if l = d then t else x l, ?_, ?_⟩
    · intro l; dsimp only; split; exact ht; exact hx l
    intro j
    dsimp only
    rw [Finset.sum_insert hd, ite_eq_left rfl]
    have g : (∑ l ∈ s, A l j * (if l = d then t else x l)) =
        ∑ l ∈ s, A l j * x l := by
      apply Finset.sum_congr rfl
      intro l hl
      rw [ite_eq_right (show l ≠ d from fun eq => hd (eq ▸ hl))]
    rw [g]
    exact sub_le_iff_le_add.mp (hh j)
end Screen253
-- Bin Huang (@benny108), ORCID 0009-0003-6759-8393. OpenAI Codex assisted.
namespace Proxy
open Screen253
variable {Z W : Type} [Fintype Z] [Fintype W]
lemma cancel (P : Z → W → ℝ) (c : Z → ℝ) (hc : annihilates P c)
    (h : W → ℝ) : ∑ z, c z * dot (P z) h = 0 := by
  unfold dot
  simp_rw [Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul, show ∀ w, (∑ z, c z * P z w) = 0 from hc]
  simp

theorem test (P : Z → W → ℝ) (b r : Z → ℝ) (hr : ∀ z, 0 ≤ r z) :
    compatible P b r ↔
    ∀ c : Z → ℝ, annihilates P c → |dot c b| ≤ ∑ z, |c z| * r z := by
  constructor
  · rintro ⟨h,hh⟩ c hc
    have eq : dot c b = ∑ z, c z * (b z - dot (P z) h) := by
      simp only [mul_sub,Finset.sum_sub_distrib,cancel P c hc h,sub_zero]; rfl
    rw [eq]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun z _ => by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hh z) (abs_nonneg _))
  intro h
  let A (d : Bool × W) (i : Bool × Z) :=
    if d.1 = i.1 then P i.2 d.2 else -P i.2 d.2
  let B (i : Bool × Z) := (if i.1 then b i.2 else -b i.2) - r i.2
  obtain ⟨u,_,g⟩ := alternative Finset.univ A B (by
    intro v hv H
    let c (z : Z) := v (true,z) - v (false,z)
    have hc : annihilates P c := by
      intro w
      have ht := H (true,w) (Finset.mem_univ _)
      have hf := H (false,w) (Finset.mem_univ _)
      simp [dot,A,Fintype.sum_prod_type,Finset.sum_neg_distrib] at ht hf
      simp only [c,sub_mul,Finset.sum_sub_distrib]
      linarith
    have e : dot v B = dot c b - ∑ z, (v (true,z)+v (false,z))*r z := by
      simp only [dot,B,Fintype.sum_prod_type,Fintype.sum_bool,c,← Finset.sum_add_distrib,
        ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro z _
      simp
      ring
    rw [e,sub_nonpos]
    apply (le_abs_self _).trans
    apply (h c hc).trans
    apply Finset.sum_le_sum
    intro z _
    apply mul_le_mul_of_nonneg_right _ (hr z)
    unfold c
    rw [abs_le]
    constructor <;> linarith [hv (true,z),hv (false,z)])
  refine ⟨fun w => u (true,w)-u (false,w),fun z => ?_⟩
  have ht := g (true,z)
  have hf := g (false,z)
  simp [A,B,Fintype.sum_prod_type,Finset.sum_neg_distrib] at ht hf
  simp only [dot,mul_sub,Finset.sum_sub_distrib,abs_le]
  constructor <;> linarith
end Proxy
namespace Proxy
open Screen253
variable {Z W : Type} [Fintype Z] [Fintype W]
theorem boundedTest (P : Z → W → ℝ) (b r : Z → ℝ) (B : W → ℝ)
    (hr : ∀ z, 0 ≤ r z) (hB : ∀ w, 0 ≤ B w) :
    bounded P b r B ↔ ∀ c, score P b r B c ≤ 0 := by
  classical
  let Q : Z ⊕ W → W → ℝ := Sum.elim P (fun i w => if i = w then 1 else 0)
  let y : Z ⊕ W → ℝ := Sum.elim b (fun _ => 0)
  let t : Z ⊕ W → ℝ := Sum.elim r B
  have ht (i) : 0 ≤ t i := by cases i with
    | inl z => exact hr z
    | inr w => exact hB w
  have bridge : bounded P b r B ↔ compatible Q y t := by
    constructor
    · rintro ⟨h,e,g⟩
      refine ⟨h,?_⟩
      rintro (z|w)
      · exact e z
      · simpa [y,Q,t,dot] using g w
    · rintro ⟨h,e⟩
      refine ⟨h,fun z => e (.inl z),fun w => ?_⟩
      simpa [y,Q,t,dot] using e (.inr w)
  have ann (u : Z ⊕ W → ℝ) : annihilates Q u ↔
      ∀ w, u (.inr w) = -(∑ z, u (.inl z) * P z w) := by
    simp only [annihilates,Fintype.sum_sum_type,Q,Sum.elim_inl,Sum.elim_inr]
    simp [add_comm,eq_neg_iff_add_eq_zero]
  have calcS (u : Z ⊕ W → ℝ) (hu : annihilates Q u) :
      |dot u y| ≤ (∑ i, |u i| * t i) ↔ score P b r B (fun z => u (.inl z)) ≤ 0 := by
    have e := (ann u).mp hu
    simp only [score,dot,Fintype.sum_sum_type,t,y,Sum.elim_inl,Sum.elim_inr,
      mul_zero,Finset.sum_const_zero,add_zero,e,abs_neg]
    constructor <;> intro h <;> linarith
  rw [bridge,test Q y t ht]
  constructor
  · intro h c
    let u : Z ⊕ W → ℝ := Sum.elim c (fun w => -(∑ z, c z * P z w))
    have hu : annihilates Q u := (ann u).mpr (fun _ => rfl)
    exact (calcS u hu).mp (h u hu)
  · intro h u hu
    exact (calcS u hu).mpr (h _)
end Proxy
namespace Proxy
open Screen253
variable {Z W : Type} [Fintype Z] [Fintype W]
omit [Fintype Z] in
theorem stable (P Q : Z → W → ℝ) (b y d : Z → ℝ) (D : Z → W → ℝ)
    (B h : W → ℝ) (eq : ∀ z, b z = dot (P z) h) (bh : ∀ w, |h w| ≤ B w)
    (ey : ∀ z, |y z - b z| ≤ d z) (ep : ∀ z w, |P z w - Q z w| ≤ D z w) :
    bounded Q y (tolerance d D B) B := by
  refine ⟨h,fun z => ?_,bh⟩
  have e : y z - dot (Q z) h =
      (y z - b z) + ∑ w, (P z w - Q z w)*h w := by
    rw [eq]
    simp only [dot,sub_mul,Finset.sum_sub_distrib]
    ring
  rw [e]
  apply (abs_add_le _ _).trans
  apply add_le_add (ey z)
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro w _
  rw [abs_mul]
  exact mul_le_mul (ep z w) (bh w) (abs_nonneg _) ((abs_nonneg _).trans (ep z w))

theorem safe (P Q : Z → W → ℝ) (b y d : Z → ℝ) (D : Z → W → ℝ)
    (B h : W → ℝ) (eq : ∀ z, b z = dot (P z) h) (bh : ∀ w, |h w| ≤ B w)
    (ey : ∀ z, |y z - b z| ≤ d z) (ep : ∀ z w, |P z w - Q z w| ≤ D z w) :
    ∀ c, score Q y (tolerance d D B) B c ≤ 0 := by
  have hb (w) := (abs_nonneg _).trans (bh w)
  have ht (z) : 0 ≤ tolerance d D B z :=
    add_nonneg ((abs_nonneg _).trans (ey z)) (Finset.sum_nonneg fun w _ =>
      mul_nonneg ((abs_nonneg _).trans (ep z w)) (hb w))
  exact (boundedTest Q y _ B ht hb).mp (stable P Q b y d D B h eq bh ey ep)
end Proxy
-- Bin Huang (@benny108), ORCID 0009-0003-6759-8393. OpenAI Codex assisted.
namespace Proxy
open Screen253
variable {Z W U : Type} [Fintype Z] [Fintype W] [Fintype U]

omit [Fintype Z] in
theorem observable (e : Latent U Z W) (z : Z) :
    outcome e z = dot (matrix e z) e.h := by
  unfold outcome matrix dot
  simp_rw [e.bridge,dot,Finset.mul_sum,Finset.sum_mul,mul_assoc]
  rw [Finset.sum_comm]

variable {Ω K : Type} [Fintype Ω] [Fintype K]
open scoped Classical

def residual (Q : Z → W → ℝ) (y : Z → ℝ) (h : W → ℝ) (z : Z) :=
  y z - dot (Q z) h

theorem family (μ : Ω → ℝ) (pos : ∀ o, 0 ≤ μ o) (Q : Ω → K → Z → W → ℝ)
    (y : Ω → K → Z → ℝ) (B h : K → W → ℝ) (bh : ∀ k w, |h k w| ≤ B k w)
    (t : ℝ) (ht : 0 < t) (V : K → Z → ℝ)
    (risk : ∀ k z, ∑ o, μ o * residual (Q o k) (y o k) (h k) z ^ 2 ≤ V k z) :
    (∑ o, if ∃ k, reject (Q o k) (y o k) (B k) t then μ o else 0) ≤
      (∑ k, ∑ z, V k z) / t^2 := by
  rw [le_div_iff₀ (by positivity : 0 < t^2),Finset.sum_mul]
  calc
    _ ≤ ∑ o, ∑ k, ∑ z, μ o * residual (Q o k) (y o k) (h k) z ^ 2 := by
      apply Finset.sum_le_sum
      intro o _
      have nn (k : K) (z : Z) := mul_nonneg (pos o)
        (sq_nonneg (residual (Q o k) (y o k) (h k) z))
      split
      · rename_i bad
        obtain ⟨k,c,hc⟩ := bad
        have fail : ∃ z, t < |residual (Q o k) (y o k) (h k) z| := by
          by_contra! hh
          have g := (boundedTest (Q o k) (y o k) (fun _ => t) (B k)
            (fun _ => ht.le) (fun w => (abs_nonneg _).trans (bh k w))).mp
              ⟨h k,hh,bh k⟩ c
          exact hc.not_ge g
        obtain ⟨z,hz⟩ := fail
        apply le_trans _ (Finset.single_le_sum (fun i _ =>
          Finset.sum_nonneg fun j _ => nn i j) (Finset.mem_univ k))
        apply le_trans _ (Finset.single_le_sum (fun j _ => nn k j) (Finset.mem_univ z))
        apply mul_le_mul_of_nonneg_left _ (pos o)
        simpa only [sq_abs] using pow_le_pow_left₀ ht.le hz.le 2
      · rw [zero_mul]
        exact Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun z _ => nn k z
    _ ≤ _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_le_sum
      intro k _
      rw [Finset.sum_comm]
      exact Finset.sum_le_sum fun z _ => risk k z
end Proxy

namespace Proxy
open Screen253
variable {Ω K Z W : Type} [Fintype Ω] [Fintype K] [Fintype Z] [Fintype W]
open scoped Classical
lemma averageRisk (μ : Ω → ℝ) (n : ℕ) (hn : 0 < n) (X : Ω → Fin n → ℝ)
    (V : ℝ) (diag : ∀ i, ∑ o, μ o * (X o i)^2 ≤ V)
    (off : ∀ i j, i ≠ j → ∑ o, μ o * (X o i * X o j) = 0) :
    ∑ o, μ o * ((∑ i, X o i) / (n : ℝ))^2 ≤ V/n := by
  have hp : (0:ℝ) < n := by exact_mod_cast hn
  have eq (o : Ω) : μ o * ((∑ i, X o i) / (n : ℝ))^2 =
      (∑ i, ∑ j, μ o * (X o i * X o j)) * ((n : ℝ)^2)⁻¹ := by
    simp only [← Finset.mul_sum, ← Finset.sum_mul, div_eq_mul_inv]
    ring
  simp_rw [eq]
  rw [← Finset.sum_mul, ← div_eq_mul_inv, div_le_iff₀ (by positivity : (0:ℝ) < (n:ℝ)^2)]
  rw [Finset.sum_comm]
  calc
    _ ≤ ∑ _ : Fin n, V := by
      apply Finset.sum_le_sum
      intro i _
      rw [Finset.sum_comm,Finset.sum_eq_single i]
      · simpa only [sq] using diag i
      · exact fun j _ h => off i j (Ne.symm h)
      · simp
    _ = _ := by
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
      field_simp

theorem sample (μ : Ω → ℝ) (pos : ∀ o, 0 ≤ μ o) (n : ℕ) (hn : 0 < n)
    (Q : Ω → K → Z → W → ℝ) (y : Ω → K → Z → ℝ)
    (B h : K → W → ℝ) (bh : ∀ k w, |h k w| ≤ B k w)
    (t : ℝ) (ht : 0 < t) (V : K → Z → ℝ)
    (X : K → Z → Ω → Fin n → ℝ)
    (avg : ∀ k z o, residual (Q o k) (y o k) (h k) z =
      (∑ i, X k z o i) / (n : ℝ))
    (diag : ∀ k z i, ∑ o, μ o * (X k z o i)^2 ≤ V k z)
    (off : ∀ k z i j, i ≠ j → ∑ o, μ o * (X k z o i * X k z o j) = 0) :
    (∑ o, if ∃ k, reject (Q o k) (y o k) (B k) t then μ o else 0) ≤
      (∑ k, ∑ z, V k z / n) / t^2 := by
  apply family μ pos Q y B h bh t ht (fun k z => V k z / n)
  intro k z
  simp_rw [avg]
  exact averageRisk μ n hn (X k z) (V k z) (diag k z) (off k z)
end Proxy

namespace Proxy
open Screen253
variable {Ω K Z W : Type} [Fintype Ω] [Fintype K] [Fintype Z] [Fintype W]
  [DecidableEq W] {n : ℕ}
open scoped Classical

omit [Fintype K] [Fintype Z] [Fintype Ω] in
lemma empiricalEq (w : K → Z → Ω → Fin n → W) (y : K → Z → Ω → Fin n → ℝ)
    (o : Ω) (k : K) (z : Z) (h : W → ℝ) :
    residual (empirical w o k) (response y o k) h z =
      (∑ i, (y k z o i - h (w k z o i))) / (n:ℝ) := by
  unfold residual empirical response dot
  rw [Finset.sum_sub_distrib,sub_div]
  congr 1
  simp_rw [div_mul_eq_mul_div]
  simp only [div_eq_mul_inv,← Finset.sum_mul]
  congr 1
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  simp [ite_mul]

theorem screen (μ : Ω → ℝ) (pos : ∀ o, 0 ≤ μ o) (hn : 0 < n)
    (w : K → Z → Ω → Fin n → W) (y : K → Z → Ω → Fin n → ℝ)
    (B h : K → W → ℝ) (bh : ∀ k j, |h k j| ≤ B k j)
    (t : ℝ) (ht : 0 < t) (V : K → Z → ℝ)
    (diag : ∀ k z i, ∑ o, μ o * (y k z o i - h k (w k z o i))^2 ≤ V k z)
    (off : ∀ k z i j, i ≠ j → ∑ o, μ o *
      ((y k z o i - h k (w k z o i)) * (y k z o j - h k (w k z o j))) = 0) :
    (∑ o, if ∃ k, reject (empirical w o k) (response y o k) (B k) t then μ o else 0) ≤
      (∑ k, ∑ z, V k z / n) / t^2 :=
  sample μ pos n hn _ _ B h bh t ht V (fun k z o i => y k z o i - h k (w k z o i))
    (fun k z o => empiricalEq w y o k z (h k)) diag off
end Proxy
namespace Proxy.Pair
theorem indistinguishable :
    (∀ b z u w y, 0 < law b z u w y) ∧
    (∀ b z u w, ∑ y, law b z u w y = kernel z u * kernel u w) ∧
    (∀ b z, ∑ u, ∑ w, ∑ y, law b z u w y = 1) ∧
    obs false = obs true ∧ valid false ∧ ¬ valid true ∧
    ¬ ∃ rule : (Bool → Bool → Bool → ℝ) → Prop, ∀ b, rule (obs b) ↔ valid b := by
  have eq : obs false = obs true := by
    funext z w y
    cases z <;> cases w <;> cases y <;> norm_num [obs, Fintype.sum_bool, law, kernel]
  have yes : valid false := by
    intro u
    refine ⟨1/2, ?_⟩
    intro z
    cases z <;> cases u <;> norm_num [Fintype.sum_bool, law, kernel]
  have no : ¬ valid true := by
    intro h
    obtain ⟨m, hm⟩ := h false
    have h0 := hm false
    have h1 := hm true
    norm_num [Fintype.sum_bool, law, kernel] at h0 h1
    linarith
  refine ⟨?_, ?_, ?_, eq, yes, no, ?_⟩
  · intro b z u w y
    cases b <;> cases z <;> cases u <;> cases w <;> cases y <;> norm_num [law, kernel]
  · intro b z u w
    cases b <;> cases z <;> cases u <;> cases w <;> norm_num [Fintype.sum_bool, law, kernel]
  · intro b z
    cases b <;> cases z <;> norm_num [Fintype.sum_bool, law, kernel]
  · rintro ⟨rule, hr⟩
    have h := (hr false).mpr yes
    rw [eq] at h
    exact no ((hr true).mp h)
end Proxy.Pair
theorem BR.solution : Boundless.Curated.CS_H_CI_0074.OpenProblem := by
  refine ⟨?_, ?_, ?_, ?_, ?_, Proxy.Pair.indistinguishable⟩
  · intros; apply Proxy.observable
  · intros; apply Proxy.test; assumption
  · intros; apply Proxy.boundedTest <;> assumption
  · intros; apply Proxy.safe <;> assumption
  · intros; apply Proxy.screen <;> assumption
#print axioms BR.solution
