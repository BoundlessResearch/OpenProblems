import Boundless.Problems.Curated.CS_H_CI_0101
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/- CS-H-CI-0101. Bin Huang (@benny108), assisted by OpenAI Codex. -/
noncomputable section
namespace Boundless.Curated.CS_H_CI_0101.Proof
open Set
variable {W Q Y T : Type}
variable [Fintype T]
def mixed (A : W → T → ℝ) : Prop :=
  ∃ π : T → ℝ, (∀ t, 0 ≤ π t) ∧ (∑ t, π t) = 1 ∧ ∀ w, (∑ t, π t * A w t) ≤ 0

def bad (A : W → T → ℝ) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (v : I → W) (a : I → ℝ),
    (∀ i, 0 ≤ a i) ∧ (∑ i, a i) = 1 ∧ ∀ t, 0 < ∑ i, a i * A (v i) t

def down (A : W → T → ℝ) : Set (T → ℝ) :=
  {x | ∃ y ∈ convexHull ℝ (range A), ∀ t, x t < y t}

theorem openDown (A : W → T → ℝ) : IsOpen (down A) := by
  have e : down A = ⋃ y ∈ convexHull ℝ (range A), ⋂ t, {x : T → ℝ | x t < y t} := by
    ext x; simp [down]
  rw [e]
  exact isOpen_iUnion fun y => isOpen_iUnion fun _ =>
    isOpen_iInter_of_finite fun t => isOpen_lt (continuous_apply t) continuous_const

omit [Fintype T] in
theorem convexDown (A : W → T → ℝ) : Convex ℝ (down A) := by
  rintro x ⟨u,hu,hx⟩ y ⟨v,hv,hy⟩ a b ha hb eq
  refine ⟨_,convex_convexHull ℝ _ hu hv ha hb eq,fun t => ?_⟩
  change a*x t + b*y t < a*u t + b*v t
  rcases ha.eq_or_lt with rfl|h
  · simp_all
  · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left (hx t) h)
      (mul_le_mul_of_nonneg_left (hy t).le hb)

omit [Fintype T] in
theorem downWitness (A : W → T → ℝ) (h : (0 : T → ℝ) ∈ down A) : bad A := by
  obtain ⟨y,hy,hp⟩ := h
  obtain ⟨I,fi,a,z,ha,sa,hz,e⟩ := mem_convexHull_iff_exists_fintype.mp hy
  choose v hv using (show ∀ i, ∃ w, A w = z i from hz)
  refine ⟨I,fi,v,a,ha,sa,fun t => ?_⟩
  rw [← e] at hp
  simpa only [hv,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] using hp t

theorem badExcludes (A : W → T → ℝ) (h : bad A) : ¬ mixed A := by
  obtain ⟨I,fi,v,a,ha,_,e⟩ := h
  rintro ⟨π,hp,sp,ok⟩
  have pos : ∃ t, 0 < π t := by
    by_contra! q
    have z : ∑ t, π t ≤ 0 := Finset.sum_nonpos fun i _ => q i
    linarith
  obtain ⟨t,ht⟩ := pos
  have contradiction : 0 < ∑ t, π t * ∑ i, a i * A (v i) t :=
    Finset.sum_pos' (fun i _ => mul_nonneg (hp i) (e i).le) ⟨t,Finset.mem_univ _,mul_pos ht (e t)⟩
  simp only [Finset.mul_sum] at contradiction
  rw [Finset.sum_comm] at contradiction
  apply (not_le_of_gt contradiction)
  refine Finset.sum_nonpos fun i _ => ?_
  simpa only [Finset.mul_sum,mul_left_comm (a i)] using mul_nonpos_of_nonneg_of_nonpos (ha i) (ok (v i))

theorem expansion [DecidableEq T] (f : StrongDual ℝ (T → ℝ)) (x : T → ℝ) :
    f x = ∑ t, f (Pi.single t 1) * x t := by
  have e : (∑ t, x t • (Pi.single t 1 : T → ℝ)) = x := by
    funext t
    simp [Finset.sum_apply,Pi.single_apply]
  calc
    f x = f (∑ t, x t • (Pi.single t 1 : T → ℝ)) := congrArg f e.symm
    _ = _ := by simp only [map_sum,map_smul,smul_eq_mul,mul_comm]

theorem alternative [Nonempty T] (A : W → T → ℝ) : (¬ mixed A) ↔ bad A := by
  classical
  refine ⟨fun no => ?_,badExcludes A⟩
  by_cases hw : Nonempty W
  case neg =>
    exfalso
    apply no
    let t := Classical.arbitrary T
    exact ⟨fun x => if x=t then 1 else 0,by intro x; dsimp; split <;> norm_num,by simp,
      fun w => (hw ⟨w⟩).elim⟩
  by_cases h : (0 : T → ℝ) ∈ down A
  · exact downWitness A h
  exfalso
  apply no
  obtain ⟨f,hf⟩ := geometric_hahn_banach_open_point (convexDown A) (openDown A) h
  rw [map_zero] at hf
  let u : T → ℝ := fun _ => 1
  have shift (w : W) (r : ℝ) (hr : 0 < r) : f (A w) < r * f u := by
    have h' : A w - r • u ∈ down A := by
      refine ⟨A w,subset_convexHull ℝ _ (mem_range_self w),fun t => ?_⟩
      simpa [u] using hr
    simpa only [map_sub,map_smul,smul_eq_mul,sub_neg] using hf _ h'
  let w₀ := Classical.arbitrary W
  let x := A w₀ - u
  have xm : x ∈ down A := by
    refine ⟨A w₀,subset_convexHull ℝ _ (mem_range_self w₀),fun t => ?_⟩
    simp [x,u]
  have hx := hf x xm
  let b := fun t => f (Pi.single t 1)
  have sign (t : T) : 0 ≤ b t := by
    by_contra! lt
    let r := f x / b t
    have hr : 0 < r := div_pos_of_neg_of_neg hx lt
    have hm : x - r • Pi.single t 1 ∈ down A := by
      obtain ⟨z,hz,hxz⟩ := xm
      refine ⟨z,hz,fun j => lt_of_le_of_lt ?_ (hxz j)⟩
      simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
      exact sub_le_self _ (mul_nonneg hr.le (by simp [Pi.single_apply]; split <;> norm_num))
    have eq := hf _ hm
    rw [map_sub,map_smul,smul_eq_mul] at eq
    change f x - f x / b t * b t < 0 at eq
    rw [div_mul_cancel₀ _ lt.ne,sub_self] at eq
    exact lt_irrefl _ eq
  have sum : ∑ t, b t = f u := by simpa [b,u] using (expansion f u).symm
  have pos : 0 < f u := by
    rw [← sum]
    refine Finset.sum_pos' (fun i _ => sign i) ?_
    by_contra! hn
    have zero (t : T) : b t = 0 := le_antisymm (hn t (Finset.mem_univ _)) (sign t)
    rw [expansion] at hx
    change (∑ t, b t * x t) < 0 at hx
    simp [zero] at hx
  refine ⟨fun i => b i / f u,fun i => div_nonneg (sign i) pos.le,?_,fun w => ?_⟩
  · simp only [div_eq_mul_inv,← Finset.sum_mul,sum,mul_inv_cancel₀ pos.ne']
  · have le : f (A w) ≤ 0 := by
      by_contra! gt
      have z := shift w _ (div_pos gt pos)
      rw [div_mul_cancel₀ _ pos.ne'] at z
      exact lt_irrefl _ z
    simp only [div_mul_eq_mul_div]
    simp only [div_eq_mul_inv,← Finset.sum_mul]
    apply mul_nonpos_of_nonpos_of_nonneg _ (inv_nonneg.mpr pos.le)
    exact (expansion f (A w)).symm.le.trans le
end Boundless.Curated.CS_H_CI_0101.Proof

namespace Boundless.Curated.CS_H_CI_0101.Proof
open Set
variable {W Q Y T : Type}
variable [Fintype Q] [Fintype Y] [Nonempty Q]
variable (M : Model W Q Y) (L : W → Bool) (α β : ℝ) {I : Type} [Fintype I] (v : I → W)

def risk (n : ℕ) (h : History Q Y) (a : I → ℝ) (t : Tree Q Y n) : ℝ :=
  ∑ i, a i * loss M L α β (v i) n h t

omit [Fintype Q] [Nonempty Q] in
theorem splitRisk (n : ℕ) (h : History Q Y) (a : I → ℝ) (q : Q) (d : Y → Tree Q Y n) :
    risk M L α β v (n+1) h a (q,d) =
      ∑ y, risk M L α β v n ((q,y)::h) (fun i => a i * M.prob (v i) h q y) (d y) := by
  simp only [risk,loss,Finset.mul_sum,mul_assoc]
  exact Finset.sum_comm

theorem recursion (n : ℕ) (h : History Q Y) (a : I → ℝ) :
    (∀ t, bayes M L α β v n h a ≤ risk M L α β v n h a t) ∧
    ∃ t, bayes M L α β v n h a = risk M L α β v n h a t := by
  induction n generalizing h a with
  | zero =>
    change (∀ t : Bool, min _ _ ≤ risk M L α β v 0 h a t) ∧
      ∃ t : Bool, min _ _ = risk M L α β v 0 h a t
    constructor
    · intro t
      cases t
      · exact min_le_left _ _
      · exact min_le_right _ _
    · rcases le_total (risk M L α β v 0 h a false) (risk M L α β v 0 h a true) with lt|lt
      · exact ⟨false,min_eq_left lt⟩
      · exact ⟨true,min_eq_right lt⟩
  | succ n ih =>
    let b := fun q : Q => ∑ y, bayes M L α β v n ((q,y)::h) (fun i => a i * M.prob (v i) h q y)
    constructor
    · rintro ⟨q,d⟩
      rw [bayes,splitRisk]
      apply le_trans (Finset.inf'_le b (Finset.mem_univ q))
      exact Finset.sum_le_sum fun y _ => (ih _ _).1 _
    · obtain ⟨q,_,eq⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty b
      choose d hd using (fun y => (ih ((q,y)::h) (fun i => a i * M.prob (v i) h q y)).2)
      refine ⟨(q,d),?_⟩
      rw [bayes,splitRisk]
      exact eq.trans (Finset.sum_congr rfl fun y _ => hd y)

omit [Fintype Q] [Fintype Y] in
theorem existsTree (Q Y : Type) [Nonempty Q] (n : ℕ) : Nonempty (Tree Q Y n) := by
  induction n with
  | zero => exact ⟨false⟩
  | succ n ih => exact ⟨(Classical.arbitrary Q,fun _ => Classical.choice ih)⟩

theorem certificate (n : ℕ) : (¬ feasible M L α β n) ↔ obstruction M L α β n := by
  have : Nonempty (Tree Q Y n) := existsTree _ _ n
  change (¬ mixed (fun w t => loss M L α β w n [] t)) ↔ _
  rw [alternative]
  constructor
  · rintro ⟨J,f,u,c,hc,sc,ok⟩
    obtain ⟨t,e⟩ := (recursion M L α β u n [] c).2
    exact ⟨J,f,u,c,hc,sc,e.symm ▸ (show 0 < risk M L α β u n [] c t from ok t)⟩
  · rintro ⟨J,f,u,c,hc,sc,ok⟩
    exact ⟨J,f,u,c,hc,sc,fun t => lt_of_lt_of_le ok ((recursion M L α β u n [] c).1 t)⟩
end Boundless.Curated.CS_H_CI_0101.Proof

namespace Boundless.Curated.CS_H_CI_0101.Proof
open Set
variable {W Q Y T : Type}
variable [Fintype Q] [Fintype Y] [Nonempty Q]
variable (M : Model W Q Y) (L : W → Bool) (α β : ℝ)

omit [Fintype Q] [Nonempty Q] in
theorem pairSum (u v : W) (e : path M u = path M v) (hu : L u = true) (hv : L v = false)
    (n : ℕ) (h : History Q Y) (t : Tree Q Y n) :
    path M u h * loss M L α β u n h t + path M v h * loss M L α β v n h t =
      path M u h * (1-α-β) := by
  induction n generalizing h with
  | zero =>
    change path M u h * excess α β (L u) t + path M v h * excess α β (L v) t = _
    change Bool at t
    cases t <;> simp [e,hu,hv,excess] <;> ring
  | succ n ih =>
    obtain ⟨q,d⟩ := t
    simp only [loss,Finset.mul_sum,← Finset.sum_add_distrib]
    calc
      _ = ∑ y, path M u ((q,y)::h) * (1-α-β) := by
        apply Finset.sum_congr rfl
        intro y _
        simpa only [path,mul_assoc] using ih ((q,y)::h) (d y)
      _ = _ := by simp only [path,← Finset.sum_mul,← Finset.mul_sum,M.total,mul_one]

def fixed (Q Y : Type) [Nonempty Q] (d : Bool) : (n : ℕ) → Tree Q Y n
  | 0 => d
  | n+1 => (Classical.arbitrary Q,fun _ => fixed Q Y d n)

omit [Fintype Q] in
theorem fixedLoss (w : W) (d : Bool) (n : ℕ) (h : History Q Y) :
    loss M L α β w n h (fixed Q Y d n) = excess α β (L w) d := by
  induction n generalizing h with
  | zero => rfl
  | succ n ih =>
    simp only [fixed,loss,ih]
    rw [← Finset.sum_mul,M.total,one_mul]

theorem blind (n : ℕ) (ha : α ∈ Icc (0 : ℝ) 1) (h : 1 ≤ α+β) :
    feasible M L α β n := by
  classical
  let b (d : Bool) (t : Tree Q Y n) := if t = fixed Q Y d n then (1:ℝ) else 0
  have norm (d : Bool) : ∑ t, b d t = 1 := by simp [b]
  have score (w : W) (d : Bool) :
      (∑ t, b d t * loss M L α β w n [] t) = excess α β (L w) d := by
    simp [b,ite_mul,fixedLoss]
  have nn (d : Bool) (t : Tree Q Y n) : 0 ≤ b d t := by unfold b; split <;> simp
  refine ⟨fun t => α * b true t + (1-α)*b false t,
    fun t => add_nonneg (mul_nonneg ha.1 (nn _ _)) (mul_nonneg (sub_nonneg.mpr ha.2) (nn _ _)),?_,?_⟩
  · rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,norm,norm]; ring
  · intro w
    simp only [add_mul,mul_assoc,Finset.sum_add_distrib,← Finset.mul_sum,score]
    cases e : L w <;> simp [excess] <;> nlinarith

omit [Nonempty Q] in
theorem incompatible (u v : W) (e : path M u = path M v) (hu : L u = true) (hv : L v = false)
    (n : ℕ) (h : feasible M L α β n) : 1 ≤ α + β := by
  obtain ⟨π,_,sp,ok⟩ := h
  have z := add_nonpos (ok u) (ok v)
  rw [← Finset.sum_add_distrib] at z
  have eq (t : Tree Q Y n) : loss M L α β u n [] t + loss M L α β v n [] t = 1-α-β := by
    simpa [path] using pairSum M L α β u v e hu hv n [] t
  simp only [← mul_add,eq] at z
  rw [← Finset.sum_mul,sp,one_mul] at z
  linarith

theorem strict (ha : α ∈ Icc (0 : ℝ) 1) (n : ℕ) (S : W → Set ℝ) (hs : sameTarget M S)
    (w : W) (l r : ℝ) (id : identified M w = Icc l r)
    (ne : (S w).Nonempty) (proper : S w ⊂ Icc l r) :
    feasible M (inside M S) α β n ↔ 1 ≤ α+β := by
  refine ⟨?_,blind M _ α β n ha⟩
  obtain ⟨x,hx⟩ := ne
  obtain ⟨sub,y,hy,notin⟩ := Set.ssubset_iff_exists.mp proper
  obtain ⟨u,eu,pu⟩ := (show x ∈ identified M w by rw [id]; exact sub hx)
  obtain ⟨v,ev,pv⟩ := (show y ∈ identified M w by rw [id]; exact hy)
  apply incompatible M (inside M S) α β u v (eu.trans ev.symm) _ _ n
  · simp [inside,hs u w eu,pu,hx]
  · simp [inside,hs v w ev,pv,notin]
theorem oracle {D : Type} (obs : W → D) (θ : W → ℝ) (S : D → Set ℝ)
    (ha : α ∈ Icc (0 : ℝ) 1) (hb : β ∈ Icc (0 : ℝ) 1) :
    oracleTest obs θ S α β ↔ 1 ≤ α + β ∨
      ∀ u v, obs u = obs v → θ u ∈ S (obs u) → θ v ∈ S (obs v) := by
  classical
  constructor
  · rintro ⟨r,_,h⟩
    by_cases t : 1 ≤ α+β
    · exact Or.inl t
    right
    intro u v eq yes
    by_contra no
    have a := (h u).1 yes
    rw [eq] at a
    linarith [(h v).2 no]
  · rintro (h|h)
    · exact ⟨fun _ => α,fun _ => ha,fun _ => ⟨fun _ => by dsimp; linarith,fun _ => le_rfl⟩⟩
    let E (d : D) := ∃ w, obs w = d ∧ θ w ∈ S (obs w)
    refine ⟨fun d => if E d then 1 else 0,?_,?_⟩
    · intro d; dsimp; split <;> simp
    intro w
    constructor
    · intro yes
      have t : E (obs w) := ⟨w,rfl,yes⟩
      simpa [t] using hb.1
    · intro no
      have t : ¬ E (obs w) := by
        rintro ⟨u,eq,yes⟩
        exact no (h u w eq yes)
      simpa [t] using ha.1

end Boundless.Curated.CS_H_CI_0101.Proof

namespace Boundless.Curated.CS_H_CI_0101.Proof
open Set
variable {W Q Y T : Type}
namespace Width
structure State (δ : ℝ) where
  w : ℝ
  t : ℝ
  valid : w ∈ Icc (0:ℝ) 1
  hidden : t ∈ Icc (0:ℝ) w
  gap : w = 0 ∨ δ ≤ w

abbrev Rate := Icc (0:ℝ) 1
variable {δ : ℝ} (r : Q → Rate)
def rate (s : State δ) (q : Q) := s.w * (r q).val
theorem rateBounds (s : State δ) (q : Q) : rate r s q ∈ Icc (0:ℝ) s.w :=
  ⟨mul_nonneg s.valid.1 (r q).property.1,mul_le_of_le_one_right s.valid.1 (r q).property.2⟩

def model (δ : ℝ) (r : Q → Rate) : Model (State δ) Q Bool where
  param s := s.t
  prob s _ q y := if y then rate r s q else 1 - rate r s q
  nonneg s _ q y := by
    cases y
    · exact sub_nonneg.mpr ((rateBounds r s q).2.trans s.valid.2)
    · exact (rateBounds r s q).1
  total s _ q := by simp

def wide (s : State δ) : Bool := decide (0 < s.w)
def zero (δ : ℝ) : State δ := ⟨0,0,by simp,by simp,Or.inl rfl⟩
def edge (δ : ℝ) (h : δ ∈ Ioc (0:ℝ) 1) : State δ :=
  ⟨δ,0,⟨h.1.le,h.2⟩,⟨le_rfl,h.1.le⟩,Or.inr le_rfl⟩

theorem interval (s : State δ) (q : Q) (hq : (r q).val = 1) :
    identified (model δ r) s = Icc 0 s.w := by
  ext x
  constructor
  · rintro ⟨v,e,rfl⟩
    have same := congrFun e [(q,true)]
    simp [path,model,rate,hq] at same
    change v.t ∈ Icc (0:ℝ) _
    rw [← same]
    exact v.hidden
  · intro hx
    refine ⟨{s with t:=x,hidden:=hx},?_,rfl⟩
    funext h
    induction h with
    | nil => rfl
    | cons a h ih =>
      obtain ⟨i,j⟩ := a
      rw [path,path,ih]
      rfl

variable (α β : ℝ)
abbrev cost (s : State δ) (n : ℕ) (h : History Q Bool) (t : Tree Q Bool n) :=
  loss (model δ r) wide α β s n h t

theorem step (s : State δ) (n : ℕ) (h : History Q Bool) (q : Q) (d : Bool → Tree Q Bool n) :
    cost r α β s (n+1) h (q,d) =
      rate r s q * cost r α β s n ((q,true)::h) (d true) +
      (1-rate r s q) * cost r α β s n ((q,false)::h) (d false) := by
  simp only [cost,loss,Fintype.sum_bool]
  rfl

theorem missNN (s : State δ) (hs : 0 < s.w) (n : ℕ) (h : History Q Bool) (t : Tree Q Bool n) :
    0 ≤ cost r α β s n h t + β := by
  induction n generalizing h with
  | zero =>
    change 0 ≤ excess α β (wide s) t + β
    change Bool at t
    cases t <;> simp [excess,wide,hs]
  | succ n ih =>
    obtain ⟨q,d⟩ := t
    have hn := rateBounds r s q
    have a := mul_nonneg hn.1 (ih ((q,true)::h) (d true))
    have b := mul_nonneg (sub_nonneg.mpr (hn.2.trans s.valid.2)) (ih ((q,false)::h) (d false))
    rw [step]
    linarith

theorem trade (hd : δ ∈ Ioc (0:ℝ) 1) (n : ℕ) (h : History Q Bool) (t : Tree Q Bool n) :
    (1-δ)^n * (1-α-cost r α β (zero δ) n h t) ≤ cost r α β (edge δ hd) n h t + β := by
  induction n generalizing h with
  | zero =>
    change (1-δ)^0 * (1-α-excess α β (wide (zero δ)) t) ≤ excess α β (wide (edge δ hd)) t + β
    change Bool at t
    cases t <;> simp [zero,edge,wide,hd.1,excess]
  | succ n ih =>
    obtain ⟨q,d⟩ := t
    have le : rate r (edge δ hd) q ≤ δ := (rateBounds r _ _).2
    have a := mul_nonneg (rateBounds r (edge δ hd) q).1
      (missNN r α β (edge δ hd) hd.1 n ((q,true)::h) (d true))
    have b := mul_nonneg (sub_nonneg.mpr le)
      (missNN r α β (edge δ hd) hd.1 n ((q,false)::h) (d false))
    have c := mul_le_mul_of_nonneg_left (ih ((q,false)::h) (d false)) (sub_nonneg.mpr hd.2)
    have z : rate r (zero δ) q = 0 := by simp [rate,zero]
    rw [step,step,z,pow_succ]
    linarith

variable [Nonempty Q]
def detect (q : Q) : (n : ℕ) → Tree Q Bool n
  | 0 => false
  | n+1 => (q,fun y => if y then fixed Q Bool true n else detect q n)

theorem detectCost (s : State δ) (q : Q) (hq : (r q).val = 1)
    (n : ℕ) (h : History Q Bool) :
    cost r α β s n h (detect q n) =
      if wide s then (1-s.w)^n - β else -α := by
  induction n generalizing h with
  | zero => cases e : wide s <;> simp [cost,detect,loss,excess,e]
  | succ n ih =>
    rw [detect,step]
    have eq (l : History Q Bool) : cost r α β s n l (fixed Q Bool true n) =
        excess α β (wide s) true := fixedLoss _ _ _ _ _ _ _ _
    have z : rate r s q = s.w := by simp [rate,hq]
    simp only [Bool.false_eq_true,↓reduceIte,ih,z,eq,pow_succ]
    cases e : wide s with
    | false =>
      have w : s.w = 0 := by
        simp [wide] at e
        exact le_antisymm e s.valid.1
      simp [excess,w]
    | true => simp [excess]; ring

variable [Fintype Q]
omit [Nonempty Q] in
theorem lower (hd : δ ∈ Ioc (0:ℝ) 1) (n : ℕ) (h : feasible (model δ r) wide α β n) :
    (1-α)*(1-δ)^n ≤ β := by
  obtain ⟨π,hπ,sp,ok⟩ := h
  have e := Finset.sum_le_sum (s:=Finset.univ) fun t _ =>
    mul_le_mul_of_nonneg_left (trade r α β hd n [] t) (hπ t)
  have a := ok (zero δ)
  have b := ok (edge δ hd)
  have id (t : Tree Q Bool n) :
      π t * ((1-δ)^n * (1-α-cost r α β (zero δ) n [] t)) =
      (1-δ)^n * (π t * (1-α) - π t * cost r α β (zero δ) n [] t) := by ring
  simp only [id,← Finset.mul_sum,Finset.sum_sub_distrib,mul_add,Finset.sum_add_distrib,
    ← Finset.sum_mul,sp,one_mul] at e
  unfold cost at e
  have c := mul_nonpos_of_nonneg_of_nonpos (pow_nonneg (sub_nonneg.mpr hd.2) n) a
  linarith

theorem exactWidth (hd : δ ∈ Ioc (0:ℝ) 1) (ha : α ∈ Icc (0:ℝ) 1)
    (n : ℕ) (q : Q) (hq : (r q).val = 1) :
    feasible (model δ r) wide α β n ↔ (1-α)*(1-δ)^n ≤ β := by
  classical
  refine ⟨lower r α β hd n,fun bound => ?_⟩
  let u := fixed Q Bool true n
  let v := detect q n
  let atom := fun (d t : Tree Q Bool n) => if t = d then (1:ℝ) else 0
  have mass (d : Tree Q Bool n) : ∑ t, atom d t = 1 := by simp [atom]
  have value (s : State δ) (d : Tree Q Bool n) :
      (∑ t, atom d t * loss (model δ r) wide α β s n [] t) = cost r α β s n [] d := by
    simp [atom,cost,ite_mul]
  have nn (d t : Tree Q Bool n) : 0 ≤ atom d t := by unfold atom; split <;> simp
  refine ⟨fun t => α * atom u t + (1-α)*atom v t,
    fun t => add_nonneg (mul_nonneg ha.1 (nn _ _)) (mul_nonneg (sub_nonneg.mpr ha.2) (nn _ _)),?_,?_⟩
  · rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,mass,mass]; ring
  intro s
  have a : cost r α β s n [] u = excess α β (wide s) true := fixedLoss _ _ _ _ _ _ _ _
  simp only [add_mul,mul_assoc,Finset.sum_add_distrib,← Finset.mul_sum,value,a,v,detectCost r α β s q hq]
  cases e : wide s with
  | false => simp [excess]; linarith
  | true =>
    have large : δ ≤ s.w := by
      simp [wide] at e
      exact s.gap.resolve_left e.ne'
    have c := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (sub_nonneg.mpr s.valid.2) (sub_le_sub_left large 1) n)
      (sub_nonneg.mpr ha.2)
    simp [excess]
    linarith

end Width
end Boundless.Curated.CS_H_CI_0101.Proof

open Boundless.Curated.CS_H_CI_0101
theorem BR.solution : Boundless.Curated.CS_H_CI_0101.OpenProblem := by
  constructor
  · intro W D obs θ S α β ha hb
    exact Proof.oracle α β obs θ S ha hb
  · intro W Q Y _ _ _ _ M α β ha _ n
    exact ⟨fun L => Proof.certificate M L α β n,Proof.strict M α β ha n⟩
#print axioms BR.solution
