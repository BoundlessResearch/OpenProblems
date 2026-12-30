import Boundless.Problems.Curated.CS_H_CI_0064
/- CS-H-CI-0064. Bin Huang (@benny108), assisted by OpenAI Codex. -/
noncomputable section
namespace Boundless.Curated.CS_H_CI_0064
open Finset
variable {I : Type} [LinearOrder I]

variable [Fintype I]
variable {G H x y : ℝ}
theorem basic (hg : 1 ≤ G) (hx : 0 ≤ x) : x/G ≤ x ∧ x ≤ G*x := by
  exact ⟨div_le_self hx hg,le_mul_of_one_le_left hx hg⟩

theorem inc (hg : 1 ≤ G) (h : x ≤ y) : band G (y-x) (hi G y-hi G x) := by
  have e := basic hg (sub_nonneg.mpr h)
  unfold hi band
  rw [sub_div]
  rcases le_total (G*x) (1-(1-x)/G) with a|a <;>
    rcases le_total (G*y) (1-(1-y)/G) with b|b <;>
    simp only [min_eq_left a,min_eq_right a,min_eq_left b,min_eq_right b] <;>
    constructor <;> simp only [div_eq_mul_inv] at * <;> linarith

theorem origin (hg : 1 ≤ G) : hi G 0 = 0 ∧ hi G 1 = 1 := by
  simp [hi,min_eq_right hg, show G⁻¹ ≤ 1 by simpa using (basic hg zero_le_one).1]

def envelope (G : ℝ) (f : ℝ → ℝ) :=
  f 0 = 0 ∧ f 1 = 1 ∧ ∀ x y, x ≤ y → band G (y-x) (f y-f x)

theorem topEnv (hg : 1 ≤ G) : envelope G (hi G) :=
  ⟨(origin hg).1,(origin hg).2,fun _ _ h => inc hg h⟩
theorem botEnv (hg : 1 ≤ G) : envelope G (lo G) := by
  refine ⟨by simp [lo,(origin hg).2],by simp [lo,(origin hg).1],?_⟩
  intro x y h
  have e := inc hg (show 1-y ≤ 1-x by linarith)
  rw [show 1-x-(1-y) = y-x by ring] at e
  unfold lo
  rwa [show 1-hi G (1-y)-(1-hi G (1-x)) = hi G (1-x)-hi G (1-y) by ring]

theorem blend {f g : ℝ → ℝ} (hf : envelope G f) (hg : envelope G g)
    {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1) :
    envelope G (fun x => (1-t)*f x+t*g x) := by
  refine ⟨by simp [hf.1,hg.1],by simp [hf.2.1,hg.2.1],?_⟩
  intro x y h
  obtain ⟨a,b⟩ := hf.2.2 x y h
  obtain ⟨c,d⟩ := hg.2.2 x y h
  constructor
  · linarith [mul_le_mul_of_nonneg_left a (sub_nonneg.mpr hu),mul_le_mul_of_nonneg_left c ht]
  · linarith [mul_le_mul_of_nonneg_left b (sub_nonneg.mpr hu),mul_le_mul_of_nonneg_left d ht]

variable {w p q : I → ℝ}
omit [Fintype I] in
theorem realize (hg : 1 ≤ G) (hp : tails p) {f : ℝ → ℝ} (hf : envelope G f) :
    model G p (fun i => f (p i)) := by
  have mon : Monotone f := fun x y h => sub_nonneg.mp
    ((div_nonneg (sub_nonneg.mpr h) (show 0 ≤ G by linarith)).trans (hf.2.2 x y h).1)
  refine ⟨⟨mon.comp hp.1,fun i => ?_⟩,fun i => ?_,fun i j h => hf.2.2 _ _ (hp.1 h)⟩
  · exact ⟨hf.1 ▸ mon (hp.2 i).1,hf.2.1 ▸ mon (hp.2 i).2⟩
  · constructor
    · simpa only [hf.1,sub_zero] using hf.2.2 _ _ (hp.2 i).1
    · simpa only [hf.2.1] using hf.2.2 _ _ (hp.2 i).2

theorem bounds (hw : ∀ i, 0 ≤ w i) (hq : model G p q) :
    lower w p G ≤ shift w p q ∧ shift w p q ≤ upper w p G := by
  constructor
  · apply sum_le_sum
    intro i _
    apply mul_le_mul_of_nonneg_left _ (hw i)
    obtain ⟨⟨a,_⟩,⟨_,b⟩⟩ := hq.2.1 i
    dsimp only [lo,hi]
    rw [show 1-(1-p i) = p i by ring]
    have e : 1-q i ≤ min (G*(1-p i)) (1-p i/G) := le_min b (by linarith)
    linarith
  · apply sum_le_sum
    intro i _
    apply mul_le_mul_of_nonneg_left _ (hw i)
    have e : q i ≤ hi G (p i) := le_min (hq.2.1 i).1.2 (by linarith [(hq.2.1 i).2.1])
    linarith

theorem sharp (hg : 1 ≤ G) (hp : tails p) (hw : ∀ i, 0 ≤ w i) (d : ℝ) :
    (∃ q, model G p q ∧ shift w p q = d) ↔ lower w p G ≤ d ∧ d ≤ upper w p G := by
  constructor
  · rintro ⟨q,hq,rfl⟩
    exact bounds hw hq
  intro hd
  let f := fun t : ℝ => shift w p (fun i => (1-t)*lo G (p i)+t*hi G (p i))
  have hc : Continuous f := by
    unfold f shift
    apply continuous_finsetSum
    intro i _
    exact continuous_const.mul (((continuous_const.sub continuous_id).mul continuous_const).add
      (continuous_id.mul continuous_const) |>.sub continuous_const)
  have hv : d ∈ Set.Icc (f 0) (f 1) := by simpa [f,lower,upper] using hd
  obtain ⟨t,ht,e⟩ := intermediate_value_Icc zero_le_one hc.continuousOn hv
  exact ⟨_,realize hg hp (blend (botEnv hg) (topEnv hg) ht.1 ht.2),e⟩

theorem widen (hp : tails p) (hw : ∀ i, 0 ≤ w i) (hg : 1 ≤ G) (h : G ≤ H) :
    width w p G ≤ width w p H := by
  have up (x : ℝ) (hx : x ∈ Set.Icc (0:ℝ) 1) : hi G x ≤ hi H x := by
    have v := div_le_div_of_nonneg_left (sub_nonneg.mpr hx.2) (show 0 < G by linarith) h
    exact min_le_min (mul_le_mul_of_nonneg_right h hx.1) (by linarith)
  apply sub_le_sub
  · apply sum_le_sum
    intro i _
    apply mul_le_mul_of_nonneg_left _ (hw i)
    linarith [up _ (hp.2 i)]
  · apply sum_le_sum
    intro i _
    apply mul_le_mul_of_nonneg_left _ (hw i)
    dsimp only [lo]
    linarith [up (1-p i) ⟨sub_nonneg.mpr (hp.2 i).2,by linarith [(hp.2 i).1]⟩]

omit [LinearOrder I] in
theorem calibratedLeast (w p : I → ℝ) (a b : ℝ) (hv : ∃ G, covers w p a b G) :
    ∃ G, covers w p a b G ∧ ∀ H, covers w p a b H → G ≤ H := by
  let s := {G | covers w p a b G}
  have c (x : ℝ) : Continuous (fun g : ℝ => hi (max 1 g) x) := by
    have m : Continuous (fun g : ℝ => max 1 g) := continuous_const.max continuous_id
    exact (m.mul continuous_const).min (continuous_const.sub (continuous_const.div m
      (fun g => ne_of_gt (lt_of_lt_of_le one_pos (le_max_left _ _)))))
  have l : Continuous (fun g : ℝ => lower w p (max 1 g)) :=
    continuous_finsetSum _ fun i _ => continuous_const.mul
      ((continuous_const.sub (c (1-p i))).sub continuous_const)
  have u : Continuous (fun g : ℝ => upper w p (max 1 g)) :=
    continuous_finsetSum _ fun i _ => continuous_const.mul ((c (p i)).sub continuous_const)
  have e : s = Set.Ici 1 ∩ ({g | lower w p (max 1 g) ≤ a} ∩ {g | b ≤ upper w p (max 1 g)}) := by
    ext g
    by_cases h : 1 ≤ g <;> simp [s,covers,h]
  have hs : IsClosed s := by
    rw [e]
    exact isClosed_Ici.inter ((isClosed_le l continuous_const).inter (isClosed_le continuous_const u))
  have hb : BddBelow s := ⟨1,fun _ h => h.1⟩
  exact ⟨sInf s,hs.csInf_mem hv hb,fun _ h => csInf_le hb h⟩

theorem strictly (hp : tails p) (hw : ∀ i, 0 ≤ w i) (hg : 1 ≤ G) (h : G < H)
    (hn : ∃ i, 0 < w i ∧ 0 < p i ∧ p i < 1) : upper w p G < upper w p H := by
  obtain ⟨j,hj,ha,hb⟩ := hn
  apply sum_lt_sum
  · intro i _
    apply mul_le_mul_of_nonneg_left _ (hw i)
    have v := div_le_div_of_nonneg_left (sub_nonneg.mpr (hp.2 i).2) (show 0 < G by linarith) h.le
    have e : hi G (p i) ≤ hi H (p i) :=
      min_le_min (mul_le_mul_of_nonneg_right h.le (hp.2 i).1) (by linarith)
    linarith
  · refine ⟨j,mem_univ _,mul_lt_mul_of_pos_left ?_ hj⟩
    have v := div_lt_div_of_pos_left (sub_pos.mpr hb) (show 0 < G by linarith) h
    have e : hi G (p j) < hi H (p j) := by
      unfold hi
      apply lt_min
      · exact lt_of_le_of_lt (min_le_left _ _) (mul_lt_mul_of_pos_right h ha)
      · exact lt_of_le_of_lt (min_le_right _ _) (by linarith)
    linarith

theorem odds (hg : 1 ≤ G) (hy : 0 < y) : band G x y ↔ 1/G ≤ x/y ∧ x/y ≤ G := by
  have h : 0 < G := by linarith
  rw [band,div_le_iff₀ h,le_div_iff₀ hy,div_le_iff₀ hy,div_mul_eq_mul_div,one_mul,
      div_le_iff₀ h]
  constructor <;> rintro ⟨a,b⟩ <;> constructor <;> linarith

omit [LinearOrder I] in
theorem baseWidth (w p : I → ℝ) : width w p 1 = 0 := by
  simp [width,lower,upper,lo,hi,shift]


end Boundless.Curated.CS_H_CI_0064
open Boundless.Curated.CS_H_CI_0064 in
theorem BR.solution : Boundless.Curated.CS_H_CI_0064.OpenProblem := by
  refine ⟨fun _ _ _ hg hy => odds hg hy,?_⟩
  intro J _ _ w p hp hw
  refine ⟨fun G hg => ⟨realize hg hp (botEnv hg),realize hg hp (topEnv hg),
    sharp hg hp hw⟩,baseWidth w p,fun _ _ hg h => widen hp hw hg h,?_,?_⟩
  · intro a b _ hv
    obtain ⟨G,hg,hm⟩ := calibratedLeast w p a b hv
    refine ⟨G,hg,?_,fun H h => ⟨hm H h,widen hp hw hg.1 (hm H h)⟩⟩
    intro d hd
    exact (sharp hg.1 hp hw d).mpr ⟨hg.2.1.trans hd.1,hd.2.trans hg.2.2⟩
  intro hn G H hg h
  have hh := hg.trans h.le
  exact ⟨_,realize hh hp (topEnv hh),strictly hp hw hg h hn⟩

#print axioms BR.solution
