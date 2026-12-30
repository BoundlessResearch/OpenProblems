import Boundless.Problems.Curated.CS_J_FAIR_0049

/- CS-J-FAIR-0049. Bin Huang (@benny108), assisted by OpenAI Codex. -/
noncomputable section
namespace Boundless.Curated.CS_J_FAIR_0049.Proof
open Finset
variable {G : Type} [Fintype G] {P : ℝ} {n : G → ℝ} {j : G} {e c b : ℝ}
  {R : G → ℝ → ℝ → Prop} {a : G → ℝ → ℝ}

def curve (P N m e c : ℝ) : Prop :=
  ∀ F, rate F → ∃ u, rate u ∧
    P*(1-u) + m*(u*F) + (N-m)*max 0 (u*F-e) ≤ m*F+c

theorem prod {x y : ℝ} (hx : rate x) (hy : rate y) : rate (x*y) := by
  refine ⟨mul_nonneg hx.1 hy.1,?_⟩
  nlinarith [hx.2,hy.1,hy.2]

theorem mass (hn : ∀ i, 0 < n i) (k : G) : n k ≤ ∑ i, n i :=
  single_le_sum (f := n) (fun i _ => (hn i).le) (mem_univ k)

theorem two [DecidableEq G] (n : G → ℝ) (k : G) (x y : ℝ) :
    ∑ i, n i * (if i=k then x else y) = n k * x + ((∑ i, n i)-n k)*y := by
  have h (i : G) : n i * (if i=k then x else y) =
      (if i=k then n i * (x-y) else 0) + n i*y := by
    split <;> ring
  simp only [h, sum_add_distrib, sum_ite_eq', mem_univ, ite_true, ← sum_mul]
  ring

theorem fixed [Nonempty G] (hn : ∀ i, 0 < n i) (hR : model R a) (he : rate e) :
    feasible P n R e b ↔
      ∃ t, rate t ∧ ∃ k, (∀ i, a i t ≤ a k t) ∧
        loss P n t (fun i => max (a i t) (a k t - e)) ≤ b := by
  constructor
  · rintro ⟨t,ht,f,hf,hg,h⟩
    obtain ⟨k,_,hk⟩ := exists_max_image univ (fun i => a i t) univ_nonempty
    have l (i : G) := ((hR i t ht).2.2.1 _ (hf i)).1
    refine ⟨t,ht,k,fun i => hk i (mem_univ i),le_trans ?_ h⟩
    apply add_le_add le_rfl
    exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (max_le (l i)
      (by linarith only [l k,hg k i])) (hn i).le
  · rintro ⟨t,ht,k,hk,h⟩
    refine ⟨t,ht,fun i => max (a i t) (a k t - e),?_,?_,h⟩
    · intro i
      exact (hR i t ht).2.2.2.1 _ (le_max_left _ _)
        (max_le (hR i t ht).2.1 (by linarith [(hR k t ht).2.1,he.1]))
    · intro i l
      have u : max (a i t) (a k t-e) ≤ a k t :=
        max_le (hk i) (by linarith [he.1])
      linarith only [u,le_max_right (a l t) (a k t-e)]

end Boundless.Curated.CS_J_FAIR_0049.Proof

namespace Boundless.Curated.CS_J_FAIR_0049.Proof
open Finset
variable {G : Type} [Fintype G] {P : ℝ} {n : G → ℝ} {j : G} {e c b : ℝ}
  {R : G → ℝ → ℝ → Prop} {a : G → ℝ → ℝ}

theorem uniformUp (hP : 0 < P) (hn : ∀ i, 0 < n i) (hj : ∀ i, n j ≤ n i)
    (he : rate e) (hc : curve P (∑ i, n i) (n j) e c) : uniformCost P n e c := by
  classical
  have : Nonempty G := ⟨j⟩
  rintro R a hR b ⟨t,ht,f,hf,_,hb⟩
  obtain ⟨k,_,hk⟩ := exists_max_image univ (fun i => a i t) univ_nonempty
  let F := a k t
  have hF : rate F := ⟨(hR k t ht).1, (hR k t ht).2.1.trans ht.2⟩
  have h (i : G) : a i t ≤ f i := ((hR i t ht).2.2.1 _ (hf i)).1
  have h0 (i : G) := (hR i t ht).1.trans (h i)
  have h1 : n j * F ≤ b := by
    have z := mul_le_mul (hj k) (h k) hF.1 (hn k).le
    have r : n k * f k ≤ ∑ i, n i * f i := single_le_sum (f := fun i => n i*f i)
      (fun i _ => mul_nonneg (hn i).le (h0 i)) (mem_univ k)
    exact (z.trans r).trans ((le_add_of_nonneg_left
      (mul_nonneg hP.le (sub_nonneg.mpr ht.2))).trans hb)
  obtain ⟨u,hu,hc⟩ := hc F hF
  let v := max 0 (u*F-e)
  have hv : 0 ≤ v := le_max_left _ _
  have hv' : v ≤ u*F := max_le (prod hu hF).1 (by linarith [he.1])
  have hut := prod hu ht
  obtain ⟨l,_,hl⟩ := exists_max_image univ (fun i => a i (u*t)) univ_nonempty
  apply (fixed hn hR he).mpr
  refine ⟨u*t,hut,l,fun i => hl i (mem_univ i),?_⟩
  have hl' : a l (u*t) ≤ u*F :=
    ((hR l t ht).2.2.2.2 u hu).trans (mul_le_mul_of_nonneg_left
      (hk l (mem_univ l)) hu.1)
  have h2 (i : G) : max (a i (u*t)) (a l (u*t)-e) ≤
      u*f i + (if i=k then 0 else v) := by
    have z := ((hR i t ht).2.2.2.2 u hu).trans (mul_le_mul_of_nonneg_left (h i) hu.1)
    apply max_le
    · exact z.trans (le_add_of_nonneg_right (by split <;> first | exact hv | exact le_rfl))
    · by_cases eq : i=k
      · subst i
        rw [ite_eq_left rfl,add_zero]
        exact (sub_le_self _ he.1).trans (hl'.trans (mul_le_mul_of_nonneg_left (h k) hu.1))
      · rw [ite_eq_right eq]
        exact (sub_le_sub_right hl' e).trans ((le_max_right 0 _).trans
          (le_add_of_nonneg_left (mul_nonneg hu.1 (h0 i))))
  have lift : ∑ i, n i * max (a i (u*t)) (a l (u*t)-e) ≤
      ∑ i, n i * (u*f i + (if i=k then 0 else v)) :=
    sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (h2 i) (hn i).le)
  have sc : ∑ i, n i * (u*f i) = u * ∑ i, n i * f i := by
    rw [mul_sum]
    exact sum_congr rfl (fun i _ => mul_left_comm _ _ _)
  simp only [mul_add, sum_add_distrib] at lift
  rw [sc, two] at lift
  change P*(1-u)+n j*(u*F)+((∑ i,n i)-n j)*v ≤ n j*F+c at hc
  unfold loss at hb ⊢
  linarith only [lift,hc,mul_le_mul_of_nonneg_left hb hu.1,
    mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr hu.2),
    mul_le_mul_of_nonneg_right (hj k) hv]

end Boundless.Curated.CS_J_FAIR_0049.Proof

namespace Boundless.Curated.CS_J_FAIR_0049.Proof
open Finset
variable {G : Type} [Fintype G] {P : ℝ} {n : G → ℝ} {j : G} {e c b : ℝ}
  {R : G → ℝ → ℝ → Prop} {a : G → ℝ → ℝ}

/-- A binary score. Positives always score one. Negatives score one with
probability z i. The rule predicts positive with probability t on score one,
and with probability v on score zero. -/
def binary (z : G → ℝ) (i : G) (t f : ℝ) : Prop :=
  ∃ v, rate v ∧ f = t*z i + (1-z i)*v

omit [Fintype G] in
theorem binaryModel (z : G → ℝ) (hz : ∀ i, rate (z i)) :
    model (binary z) (fun i t => t*z i) := by
  intro i t ht
  have lo := (hz i).1
  have hi := (hz i).2
  have zt : t*z i ≤ t := by simpa using mul_le_mul_of_nonneg_left hi ht.1
  refine ⟨mul_nonneg ht.1 lo,zt,?_,?_,?_⟩
  · rintro f ⟨v,hv,rfl⟩
    constructor
    · exact le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr hi) hv.1)
    · linarith only [mul_le_mul_of_nonneg_right ht.2 lo,
        mul_le_mul_of_nonneg_left hv.2 (sub_nonneg.mpr hi)]
  · intro f l h
    rcases hi.eq_or_lt with eq|lt
    · refine ⟨0,⟨le_rfl,by norm_num⟩,?_⟩
      simp only [eq] at l ⊢
      linarith
    · have pos := sub_pos.mpr lt
      refine ⟨(f-t*z i)/(1-z i),⟨div_nonneg (sub_nonneg.mpr l) pos.le,
        (div_le_iff₀ pos).mpr ?_⟩,?_⟩
      · linarith only [h,mul_le_mul_of_nonneg_left ht.2 pos.le]
      · field_simp
        ring
  · intro u _
    exact (mul_assoc u t (z i)).le

theorem uniformLo (hn : ∀ i, 0 < n i) (j : G)
    (hc : uniformCost P n e c) : curve P (∑ i, n i) (n j) e c := by
  classical
  intro F hF
  let z := fun i => if i=j then F else (0:ℝ)
  have hz (i : G) : rate (z i) := by
    unfold z
    split
    · exact hF
    · exact ⟨le_rfl,by norm_num⟩
  have q : feasible P n (binary z) 1 (n j*F) := by
    refine ⟨1,⟨by norm_num,le_rfl⟩,z,?_,?_,?_⟩
    · intro i
      exact ⟨0,⟨le_rfl,by norm_num⟩,by ring⟩
    · intro i k
      linarith only [(hz i).2,(hz k).1]
    · unfold loss z
      rw [two]
      simp
  have m := binaryModel z hz
  obtain ⟨u,hu,f,hf,hg,h⟩ := hc _ _ m _ q
  refine ⟨u,hu,?_⟩
  have low (i : G) : u*z i ≤ f i := ((m i u hu).2.2.1 _ (hf i)).1
  have l : u*F ≤ f j := by simpa [z] using low j
  have y (i : G) : (if i=j then u*F else max 0 (u*F-e)) ≤ f i := by
    split
    · next r => exact r.symm ▸ l
    · exact max_le ((mul_nonneg hu.1 (hz i).1).trans (low i)) (by linarith only [l,hg j i])
  have k : ∑ i, n i * (if i=j then u*F else max 0 (u*F-e)) ≤ ∑ i, n i*f i :=
    sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (y i) (hn i).le)
  rw [two] at k
  unfold loss at h
  linarith only [h,k]

end Boundless.Curated.CS_J_FAIR_0049.Proof

namespace Boundless.Curated.CS_J_FAIR_0049.Proof
open Finset
variable {G : Type} [Fintype G] {P : ℝ} {n : G → ℝ} {j : G} {e c b : ℝ}
  {R : G → ℝ → ℝ → Prop} {a : G → ℝ → ℝ}

theorem test {N m : ℝ} (hP : 0 < P) (hm : m ≤ N)
    (he : rate e) : curve P N m e c ↔
    0 ≤ c ∧ ∀ F, e ≤ F → F ≤ 1 → m*F ≤ P →
      (N-m)*(F-e) ≤ c ∨ (P-m*F)*(F-e) ≤ c*F := by
  constructor
  · intro h
    constructor
    · obtain ⟨u,hu,h⟩ := h 0 ⟨le_rfl,by norm_num⟩
      linarith only [h,mul_nonneg hP.le (sub_nonneg.mpr hu.2),
        mul_nonneg (sub_nonneg.mpr hm) (le_max_left 0 (u*0-e))]
    intro F le hf1 hf
    have hF : rate F := ⟨he.1.trans le,hf1⟩
    obtain ⟨u,hu,h⟩ := h F hF
    rcases le_total (N*F) P with a|a
    · left
      linarith only [h,mul_nonneg (sub_nonneg.mpr a) (sub_nonneg.mpr hu.2),
        mul_le_mul_of_nonneg_left (le_max_right 0 (u*F-e)) (sub_nonneg.mpr hm)]
    right
    have k := mul_le_mul_of_nonneg_right h hF.1
    rcases le_total (u*F) e with z|z
    · linarith only [k,mul_nonneg (sub_nonneg.mpr hf) (sub_nonneg.mpr z),
        mul_nonneg (mul_nonneg (sub_nonneg.mpr hm) (le_max_left 0 (u*F-e))) hF.1]
    · rw [max_eq_right (sub_nonneg.mpr z)] at k
      linarith only [k,mul_nonneg (sub_nonneg.mpr a) (sub_nonneg.mpr z)]
  · rintro ⟨hc,h⟩ F hF
    rcases le_total F e with l|l
    · exact ⟨1,⟨by norm_num,le_rfl⟩, by
        rw [one_mul,max_eq_left (sub_nonpos.mpr l)]
        linarith⟩
    rcases le_total P (m*F) with z|z
    · refine ⟨0,⟨le_rfl,by norm_num⟩,?_⟩
      rw [zero_mul,max_eq_left (sub_nonpos.mpr he.1)]
      linarith
    rcases h F l hF.2 z with b|b
    · exact ⟨1,⟨by norm_num,le_rfl⟩,by
        rw [one_mul,max_eq_right (sub_nonneg.mpr l)]
        linarith⟩
    rcases hF.1.eq_or_lt with eq|pos
    · refine ⟨1,⟨by norm_num,le_rfl⟩,?_⟩
      rw [one_mul,← eq,max_eq_left (sub_nonpos.mpr he.1)]
      linarith
    refine ⟨e/F,⟨div_nonneg he.1 pos.le,(div_le_iff₀ pos).mpr (by linarith)⟩,?_⟩
    rw [div_mul_cancel₀ _ pos.ne',sub_self,max_self]
    field_simp
    linarith

theorem strictPrice {N m : ℝ} (hP : 0 < P) (hN : 0 < N) (hm : 0 < m) (h : m ≤ N) :
    curve P N m 0 c ↔ (N-m) * (min P N / N) ≤ c := by
  let v := min P N / N
  have hv : rate v := ⟨div_nonneg (le_min hP.le hN.le) hN.le,
    (div_le_iff₀ hN).mpr (by simp)⟩
  have eq : N*v = min P N := by unfold v; field_simp
  have h1 : N*v ≤ P := eq.le.trans (min_le_left _ _)
  constructor
  · intro g
    obtain ⟨u,hu,k⟩ := g v hv
    rw [sub_zero,max_eq_right (prod hu hv).1] at k
    change (N-m)*v ≤ c
    linarith only [k,mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr hu.2)]
  · intro hc F hF
    change (N-m)*v ≤ c at hc
    rcases le_total F v with a|a
    · refine ⟨1,⟨by norm_num,le_rfl⟩,?_⟩
      rw [one_mul,sub_zero,max_eq_right hF.1]
      linarith only [hc,mul_le_mul_of_nonneg_left a (sub_nonneg.mpr h)]
    rcases le_total P N with r|r
    · refine ⟨0,⟨le_rfl,by norm_num⟩,?_⟩
      rw [zero_mul,sub_zero,sub_zero,max_self]
      rw [min_eq_left r] at eq
      linarith only [eq,hc,mul_le_mul_of_nonneg_left a hm.le]
    · refine ⟨1,⟨by norm_num,le_rfl⟩,?_⟩
      rw [one_mul,sub_zero,max_eq_right hF.1]
      have v1 : v = 1 := by unfold v; rw [min_eq_right r, div_self hN.ne']
      rw [v1] at hc
      linarith only [hc,mul_le_mul_of_nonneg_left hF.2 (sub_nonneg.mpr h)]

end Boundless.Curated.CS_J_FAIR_0049.Proof

open Boundless.Curated.CS_J_FAIR_0049
theorem BR.solution : Boundless.Curated.CS_J_FAIR_0049.OpenProblem := by
  intro G _ P n j hP hn _ hj
  have : Nonempty G := ⟨j⟩
  have h := Proof.mass hn j
  have q (e : ℝ) (he : rate e) (c : ℝ) : uniformCost P n e c ↔
      Proof.curve P (∑ i, n i) (n j) e c :=
    ⟨Proof.uniformLo hn j, Proof.uniformUp hP hn hj he⟩
  exact ⟨fun _ _ hR _ he _ => Proof.fixed hn hR he,
    fun e he c => (q e he c).trans (Proof.test hP h he),
    fun c => (q 0 ⟨le_rfl, by norm_num⟩ c).trans
      (Proof.strictPrice hP ((hn j).trans_le h) (hn j) h)⟩
#print axioms BR.solution

