import Boundless.Problems.Curated.CS_A_ARCH_0049
/- Bin Huang (@benny108), ORCID 0009-0003-6759-8393. Assisted by OpenAI Codex. -/
namespace Boundless.Curated.CS_A_ARCH_0049
namespace Power
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
theorem optimum (m v a b c mem : K) (hm : 0 ≤ m) (hv : 0 ≤ v) :
    let z := choice m v a b c
    0 ≤ z ∧ z ≤ m ∧ z ≤ v ∧
    ∀ t, 0 ≤ t → t ≤ m → t ≤ v →
      max mem (cost m v a b c z) ≤ max mem (cost m v a b c t) := by
  unfold choice
  split
  · rename_i h
    refine ⟨le_min hm hv,min_le_left _ _,min_le_right _ _,?_⟩
    intro t _ l r
    apply max_le_max le_rfl
    unfold cost
    nlinarith [mul_nonneg (sub_nonneg.mpr (le_min l r)) (sub_nonneg.mpr h)]
  · rename_i h
    refine ⟨le_rfl,hm,hv,?_⟩
    intro t ht _ _
    apply max_le_max le_rfl
    unfold cost
    nlinarith [mul_nonneg ht (sub_nonneg.mpr (le_of_not_ge h))]

theorem certificate (m v a b c z u w : K) (hm : z ≤ m) (hv : z ≤ v)
    (hz : 0 ≤ z) (ha : u ≤ a) (hb : w ≤ b) (hc : u+w ≤ c) :
    m*u+v*w ≤ cost m v a b c z := by
  unfold cost
  nlinarith [mul_nonneg (sub_nonneg.mpr hm) (sub_nonneg.mpr ha),
    mul_nonneg (sub_nonneg.mpr hv) (sub_nonneg.mpr hb),
    mul_nonneg hz (sub_nonneg.mpr hc)]

theorem tight (m v a b c : K) :
    ∃ u w, u ≤ a ∧ w ≤ b ∧ u+w ≤ c ∧
      m*u+v*w = cost m v a b c (choice m v a b c) := by
  unfold choice cost
  split
  · rename_i h
    rcases le_total m v with l|l
    · rw [min_eq_left l]
      exact ⟨c-b,b,by linarith,le_rfl,by linarith,by ring⟩
    · rw [min_eq_right l]
      exact ⟨a,c-a,le_rfl,by linarith,by linarith,by ring⟩
  · rename_i h
    exact ⟨a,b,le_rfl,le_rfl,by linarith,by ring⟩
end Power
namespace Cross
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
theorem pair (c b d a x : K) (hx : 0 < x) :
    time c b x < time d a x ↔
    (c < d ∨ c*x < a) ∧ (b < d*x ∨ b < a) := by
  unfold time
  rw [max_lt_iff,lt_max_iff,lt_max_iff,lt_div_iff₀ hx,div_lt_iff₀ hx,div_lt_div_iff_of_pos_right hx]

theorem switches :
    fused (1/2) < separate (1/2) ∧ separate 1 < fused 1 ∧
    fused 2 < separate 2 ∧ separate 4 < fused 4 := by
  norm_num [fused,separate,time,min_def,max_def]
theorem intervals (x : ℚ) (hx : 0 < x) :
    fused x < separate x ↔ x < 3/5 ∨ (5/3 < x ∧ x < 7/2) := by
  unfold fused separate
  rw [min_lt_iff,lt_min_iff,lt_min_iff]
  simp only [pair _ _ _ _ _ hx]
  norm_num
  constructor
  · intro h
    rcases h with a|b
    · left; linarith
    · right; constructor <;> linarith
  · rintro (h|⟨h,g⟩)
    · left; constructor <;> linarith
    · right; repeat' constructor <;> linarith
end Cross
namespace Fluid
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
theorem reciprocal (a b c t : K) (ha : 0 < a) (hb : 0 < b)
    (ht : 0 ≤ t) (hu : t ≤ 1) (h : t*a+(1-t)*b ≤ c) :
    1/c ≤ t/a+(1-t)/b := by
  have hm : 0 < t*a+(1-t)*b := by
    rcases lt_or_eq_of_le ht with p|p
    · exact add_pos_of_pos_of_nonneg (mul_pos p ha) (mul_nonneg (sub_nonneg.mpr hu) hb.le)
    · rw [← p]; simpa
  apply le_trans (one_div_le_one_div_of_le hm h)
  rw [div_add_div _ _ ha.ne' hb.ne',div_le_div_iff₀ hm (mul_pos ha hb)]
  nlinarith [mul_nonneg (mul_nonneg ht (sub_nonneg.mpr hu)) (sq_nonneg (a-b))]

theorem collapse (f : Clock K) {x y p} (h : Mix f x y p) :
    f.allowed x y ∧ 1/f.freq x y ≤ p := by
  induction h with
  | point a => exact ⟨a,le_rfl⟩
  | @merge x y u v p q t _ _ ht hu a b =>
    refine ⟨f.convex _ _ _ _ _ a.1 b.1 ht hu,?_⟩
    have e := reciprocal _ _ _ _ (f.pos _ _ a.1) (f.pos _ _ b.1) ht hu
      (f.concave _ _ _ _ _ a.1 b.1 ht hu)
    rw [← mul_one_div t, ← mul_one_div (1-t)] at e
    exact e.trans (add_le_add (mul_le_mul_of_nonneg_left a.2 ht)
      (mul_le_mul_of_nonneg_left b.2 (sub_nonneg.mpr hu)))

theorem deadline (f : Clock K) (m v mem T : K) :
    (∃ C p : K, 0 < C ∧ Mix f (m/C) (v/C) p ∧ max mem (C*p) ≤ T) ↔
    ∃ C : K, 0 < C ∧ f.allowed (m/C) (v/C) ∧
      max mem (C*(1/f.freq (m/C) (v/C))) ≤ T := by
  constructor
  · rintro ⟨C,p,hc,h,b⟩
    obtain ⟨ok,le⟩ := collapse f h
    exact ⟨C,hc,ok,(max_le_max le_rfl (mul_le_mul_of_nonneg_left le hc.le)).trans b⟩
  · rintro ⟨C,hc,ok,b⟩
    exact ⟨C,_,hc,.point ok,b⟩

theorem tangent (a b t z : K) (hb : 0 ≤ b)
    (hs : (a-2*b*t)*(z-t) ≤ 0) :
    z*(a-b*z) ≤ t*(a-b*t) := by
  nlinarith [mul_nonneg hb (sq_nonneg (z-t))]

theorem peak (a b c d t L : K) (hb : 0 ≤ b) (hd : 0 ≤ d)
    (he : t*(a-b*t) = t*(c-d*t)) (hl : 0 ≤ a-2*b*t)
    (hr : c-2*d*t ≤ 0 ∨ t = L) (z : K) (hz : z ≤ L) :
    min (z*(a-b*z)) (z*(c-d*z)) ≤ t*(a-b*t) := by
  rcases le_total z t with l|r
  · exact (min_le_left _ _).trans (tangent _ _ _ _ hb
      (mul_nonpos_of_nonneg_of_nonpos hl (sub_nonpos.mpr l)))
  · rw [he]
    apply (min_le_right _ _).trans
    apply tangent _ _ _ _ hd
    rcases hr with h|h
    · exact mul_nonpos_of_nonpos_of_nonneg h (sub_nonneg.mpr r)
    · rw [le_antisymm (hz.trans_eq h.symm) r,sub_self,mul_zero]
end Fluid
namespace Guard
theorem sharp (y r : ℚ) (hr : 0 ≤ r) :
    (∀ x, |y-x| ≤ r → good y x) ↔ (y = 0 ∧ r = 0) ∨ (2^52+1)*r < |y| := by
  constructor
  · intro h
    by_cases b : |y| ≤ r
    · have z := h 0 (by simpa using b)
      have e : y = 0 := by
        rcases z with a|a
        · exact a.1
        · rw [abs_zero] at a
          have t := abs_nonneg (y-0)
          linarith
      subst y
      have g := h r (by simp [abs_of_nonneg hr])
      left
      refine ⟨rfl,?_⟩
      rcases g with g|g
      · exact g.2
      · simp [abs_of_nonneg hr] at g
        linarith
    right
    rcases le_total 0 y with s|s
    · rw [abs_of_nonneg s] at b ⊢
      have g := h (y-r) (by rw [sub_sub_cancel,abs_of_nonneg hr])
      rcases g with g|g
      · linarith [g.1]
      · rw [sub_sub_cancel,abs_of_nonneg hr,abs_of_nonneg (by linarith : 0 ≤ y-r)] at g
        linarith
    · rw [abs_of_nonpos s] at b ⊢
      have g := h (y+r) (by simp [abs_of_nonneg hr])
      rcases g with g|g
      · linarith [g.1]
      · rw [show y-(y+r) = -r by linarith,abs_neg,abs_of_nonneg hr,
          abs_of_nonpos (by linarith : y+r ≤ 0)] at g
        linarith
  · rintro (⟨rfl,rfl⟩|g) x hx
    · left
      simpa using hx
    right
    have t := abs_add_le (y-x) x
    rw [sub_add_cancel] at t
    linarith

-- Units of 2^(-1075). Every finite binary64 is an even integer here.
theorem halfQuantum (k : ℤ) : ¬ good (2*(k:ℚ)) 1 := by
  rintro (a|a)
  · norm_num at a
  rw [abs_of_pos (show (0:ℚ) < 1 by norm_num)] at a
  rcases le_or_gt k 0 with l|l
  · have h : (k:ℚ) ≤ 0 := by exact_mod_cast l
    linarith [neg_le_abs (2*(k:ℚ)-1)]
  · have h : (1:ℚ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
    linarith [le_abs_self (2*(k:ℚ)-1)]
end Guard
namespace Bell
open Finset
variable {S A : Type} [Fintype S]
theorem optimal (m : Model S A) (v w : S → ℚ)
    (lower : ∀ s a, m.legal s a → v s ≤ step m v s a)
    (policy : ∀ s, ∃ a, m.legal s a ∧ w s = step m w s a) :
    ∀ s, v s ≤ w s := by
  suffices ∀ n : ℕ, ∀ s, m.rank s < n → v s ≤ w s from
    fun s => this (m.rank s+1) s (Nat.lt_succ_self _)
  intro n
  induction n with
  | zero => intro s h; exact (Nat.not_lt_zero _ h).elim
  | succ n ih =>
    intro s h
    obtain ⟨a,ok,e⟩ := policy s
    rw [e]
    apply (lower s a ok).trans
    unfold step
    apply add_le_add le_rfl
    apply sum_le_sum
    intro t _
    rcases (m.nonneg s a t).eq_or_lt with z|pos
    · rw [← z,zero_mul,zero_mul]
    exact mul_le_mul_of_nonneg_left (ih t (lt_of_lt_of_le (m.next s a t pos)
      (Nat.le_of_lt_succ h))) pos.le
end Bell
namespace Panel
theorem optimal (h : HW) (f : Bool) (x : ℚ) (ok : (menu h f).Nonempty) :
    ∃ t, legal h f t ∧ ∀ u, legal h f u → score h f x t ≤ score h f x u := by
  obtain ⟨t,ht,l⟩ := Finset.exists_min_image (menu h f) (score h f x) ok
  exact ⟨t,(Finset.mem_filter.mp ht).2,fun u hu => l u
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hu⟩)⟩
theorem realize (h : HW) (f : Bool) (x : ℚ) (t : Tile h)
    (hm : 0 ≤ matrix h) (hv : 0 ≤ vector h t) :
    ∃ z, valid h f t z ∧ run h f x t z = score h f x t ∧
      ∀ w, valid h f t w → score h f x t ≤ run h f x t w := by
  cases f
  · refine ⟨0,⟨le_rfl,hm,hv,fun _ => rfl⟩,rfl,?_⟩
    intro w hw
    rw [hw.2.2.2 rfl]
    exact le_rfl
  · obtain ⟨a,b,c,l⟩ := Power.optimum _ _ h.soloM h.soloV h.dual
      (traffic h true t / h.l1Ratio) hm hv
    exact ⟨_,⟨a,b,c,by simp⟩,rfl,fun w hw =>
      max_le_max (l w hw.1 hw.2.1 hw.2.2.1) le_rfl⟩

theorem global (h : HW) (f : Bool) (x : ℚ) (ok : (menu h f).Nonempty)
    (hm : 0 ≤ matrix h) (hv : ∀ t, 0 ≤ vector h t) :
    ∃ t z, legal h f t ∧ valid h f t z ∧ run h f x t z = score h f x t ∧
      ∀ u w, legal h f u → valid h f u w → run h f x t z ≤ run h f x u w := by
  obtain ⟨t,ht,l⟩ := optimal h f x ok
  obtain ⟨z,hz,e,_⟩ := realize h f x t hm (hv t)
  refine ⟨t,z,ht,hz,e,?_⟩
  intro u w hu hw
  obtain ⟨_,_,_,b⟩ := realize h f x u hm (hv u)
  rw [e]
  exact (l u hu).trans (b w hw)

theorem window (h : HW) (x : ℚ) (hx : 0 < x) (t u : Tile h)
    (ft : legal h true t) (lu : legal h false u)
    (a : ∀ i, legal h true i → score h true x t ≤ score h true x i)
    (b : ∀ j, legal h false j → score h false x u ≤ score h false x j) :
    score h true x t < score h false x u ↔
    ∃ i, legal h true i ∧ ∀ j, legal h false j →
      (floorTime h true i < floorTime h false j ∨ floorTime h true i*x < traffic h false j) ∧
      (traffic h true i < floorTime h false j*x ∨ traffic h true i < traffic h false j) := by
  constructor
  · intro win
    exact ⟨t,ft,fun j hj => (Cross.pair _ _ _ _ _ hx).mp (lt_of_lt_of_le win (b j hj))⟩
  · rintro ⟨i,hi,c⟩
    exact lt_of_le_of_lt (a i hi) ((Cross.pair _ _ _ _ _ hx).mpr (c u lu))
end Panel
namespace Bell
open Finset
variable {S A : Type} [Fintype S] [Fintype A]
theorem attain (m : Model S A) (live : ∀ s, ∃ a, m.legal s a) :
    ∃ v : S → ℚ, (∀ s a, m.legal s a → v s ≤ step m v s a) ∧
      (∀ s, ∃ a, m.legal s a ∧ v s = step m v s a) ∧
      ∀ w, (∀ s, ∃ a, m.legal s a ∧ w s = step m w s a) → ∀ s, v s ≤ w s := by
  classical
  let L := fun s => univ.filter (m.legal s)
  have ne (s) : (L s).Nonempty := by
    obtain ⟨a,h⟩ := live s
    exact ⟨a,mem_filter.mpr ⟨mem_univ _,h⟩⟩
  have build (n : ℕ) : ∃ v : S → ℚ, ∀ s, m.rank s < n →
      (∀ a, m.legal s a → v s ≤ step m v s a) ∧
      ∃ a, m.legal s a ∧ v s = step m v s a := by
    induction n with
    | zero => exact ⟨fun _ => 0,fun s h => (Nat.not_lt_zero _ h).elim⟩
    | succ n ih =>
      obtain ⟨w,hw⟩ := ih
      let a := fun s => (exists_min_image (L s) (step m w s) (ne s)).choose
      have opt (s) : a s ∈ L s ∧ ∀ b ∈ L s, step m w s (a s) ≤ step m w s b :=
        (exists_min_image (L s) (step m w s) (ne s)).choose_spec
      let v := fun s => step m w s (a s)
      have stable (s) (h : m.rank s < n) : v s = w s := by
        obtain ⟨lo,b,hb,e⟩ := hw s h
        exact le_antisymm ((opt s).2 b (mem_filter.mpr ⟨mem_univ _,hb⟩) |>.trans_eq e.symm)
          (lo _ (mem_filter.mp (opt s).1).2)
      refine ⟨v,?_⟩
      intro s hs
      have eq (b) : step m v s b = step m w s b := by
        unfold step
        congr 1
        apply sum_congr rfl
        intro t _
        rcases (m.nonneg s b t).eq_or_lt with z|p
        · rw [← z,zero_mul,zero_mul]
        rw [stable t (lt_of_lt_of_le (m.next s b t p) (Nat.le_of_lt_succ hs))]
      refine ⟨?_,a s,(mem_filter.mp (opt s).1).2,(eq (a s)).symm⟩
      intro b hb
      rw [eq]
      exact (opt s).2 b (mem_filter.mpr ⟨mem_univ _,hb⟩)
  obtain ⟨v,hv⟩ := build (univ.sup m.rank + 1)
  have h (s) := hv s (Nat.lt_succ_of_le (le_sup (f := m.rank) (mem_univ s)))
  exact ⟨v,fun s => (h s).1,fun s => (h s).2,fun w => optimal m v w (fun s => (h s).1)⟩
end Bell
theorem combined : OpenProblem :=
  ⟨(fun _ _ _ _ => Power.certificate),
   (fun _ _ _ _ => Power.tight),
   Cross.intervals,
   (fun _ _ _ _ => Fluid.deadline),
   (fun _ _ _ _ => Fluid.peak),
   Guard.sharp,
   Guard.halfQuantum,
   Panel.global,
   Panel.window,
   (fun _ _ _ _ => Bell.attain)⟩
end Boundless.Curated.CS_A_ARCH_0049

theorem BR.solution : Boundless.Curated.CS_A_ARCH_0049.OpenProblem := Boundless.Curated.CS_A_ARCH_0049.combined
