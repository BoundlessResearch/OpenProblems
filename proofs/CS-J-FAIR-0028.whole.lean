import Boundless.Problems.Curated.CS_J_FAIR_0028

/- CS-J-FAIR-0028. Bin Huang (@benny108), assisted by OpenAI Codex. -/
noncomputable section
namespace Boundless.Curated.CS_J_FAIR_0028
namespace Proof
open MeasureTheory
variable {n : ℕ}

theorem mixDiag (p a : ℝ) : mix p a a = a := by unfold mix; ring

theorem mixLe {a b c d : ℝ} (p : UnitScore) (h : a ≤ c) (k : b ≤ d) :
    mix p.val a b ≤ mix p.val c d :=
  add_le_add (mul_le_mul_of_nonneg_left h (sub_nonneg.mpr p.property.2))
    (mul_le_mul_of_nonneg_left k p.property.1)

theorem mixIn {a b : ℝ} (p : UnitScore) (h : a ∈ Set.Icc (0 : ℝ) 1)
    (k : b ∈ Set.Icc (0 : ℝ) 1) : mix p.val a b ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨(mixDiag p 0).symm.le.trans (mixLe p h.1 k.1),(mixLe p h.2 k.2).trans (mixDiag p 1).le⟩

abbrev Tab (n : ℕ) := Hist Bool n → ℝ
def cut (b : Bool) (f : Tab (n+1)) : Tab n := fun x => f (push b x)
def ordered : (n : ℕ) → Tab n → Prop
  | 0, _ => ∀ x y : Hist Bool 0, x = y
  | n+1, f => cut false f ≤ cut true f ∧ ∀ b, ordered n (cut b f)

theorem coinLe (p : Profile) {f g : Tab n} (h : f ≤ g) : coin p n f ≤ coin p n g := by
  induction n with
  | zero => exact h _
  | succ n ih =>
    rw [coin,coin]
    exact mixLe (p n) (ih fun x => h (push false x)) (ih fun x => h (push true x))

theorem coinMix (p : Profile) (a : ℝ) (f g : Tab n) :
    coin p n (fun x => mix a (f x) (g x)) = mix a (coin p n f) (coin p n g) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [coin,ih]
    unfold mix
    ring

-- Replace an inverted adjacent pair by its common null-weighted mean.
def pool (p : UnitScore) (b : Bool) (a c : ℝ) : ℝ :=
  if b then max c (mix p.val a c) else min a (mix p.val a c)

theorem poolLe (p : UnitScore) (b : Bool) {a c d e : ℝ} (h : a ≤ d) (k : c ≤ e) :
    pool p b a c ≤ pool p b d e := by
  cases b
  · exact min_le_min h (mixLe p h k)
  · exact max_le_max k (mixLe p h k)

theorem poolDiag (p : UnitScore) (b : Bool) (a : ℝ) : pool p b a a = a := by
  simp [pool,mixDiag]

theorem poolCoin (p q : UnitScore) (a c : ℝ) (h : p ≤ q) :
    mix q.val a c ≤ mix q.val (pool p false a c) (pool p true a c) ∧
    mix p.val (pool p false a c) (pool p true a c) = mix p.val a c := by
  change p.val ≤ q.val at h
  simp only [pool,Bool.false_eq_true,↓reduceIte]
  rcases le_total a c with ac|ca
  · have l := (mixDiag p a).symm.le.trans (mixLe p le_rfl ac)
    have r := (mixLe p ac le_rfl).trans (mixDiag p c).le
    rw [min_eq_left l,max_eq_left r]
    exact ⟨le_rfl,rfl⟩
  · have l := (mixDiag p c).symm.le.trans (mixLe p ca le_rfl)
    have r := (mixLe p le_rfl ca).trans (mixDiag p a).le
    rw [min_eq_right r,max_eq_right l,mixDiag,mixDiag]
    exact ⟨by unfold mix; nlinarith [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr ca)],rfl⟩

def pooled (p : UnitScore) (f : Tab (n+1)) (b : Bool) : Tab n :=
  fun x => pool p b (cut false f x) (cut true f x)
def iron (p : Profile) : (n : ℕ) → Tab n → Tab n
  | 0, f => f
  | n+1, f => fun x => iron p n (pooled (p n) f (x 0)) (past x)

theorem decomp {A : Type} (x : Hist A (n+1)) : push (x 0) (past x) = x :=
  Fin.cons_self_tail x
@[simp] theorem pastPush {A : Type} (a : A) (x : Hist A n) : past (push a x) = x := by
  funext i
  simp [past,push]
@[simp] theorem headPush {A : Type} (a : A) (x : Hist A n) : push a x 0 = a := Fin.cons_zero _ _
theorem ironCut (p : Profile) (f : Tab (n+1)) (b : Bool) :
    cut b (iron p (n+1) f) = iron p n (pooled (p n) f b) := by
  funext x
  simp [cut,iron]

theorem ironLe (p : Profile) {f g : Tab n} (h : f ≤ g) : iron p n f ≤ iron p n g := by
  induction n with
  | zero => exact h
  | succ n ih =>
    intro x
    rw [iron,iron]
    exact ih (fun y => poolLe _ _ (h (push false y)) (h (push true y))) _

theorem ironOrdered (p : Profile) (f : Tab n) : ordered n (iron p n f) := by
  induction n with
  | zero => exact fun x y => Subsingleton.elim x y
  | succ n ih =>
    rw [ordered,ironCut,ironCut]
    refine ⟨ironLe p (fun x => ?_),fun b => ?_⟩
    · exact (min_le_right _ _).trans (le_max_right _ _)
    · rw [ironCut]; exact ih _

theorem ironValid (p : Profile) {r : Rule Bool} (hr : valid r) :
    valid (fun n => iron p n (r n)) := by
  have const (n : ℕ) (a : ℝ) : iron p n (fun _ => a) = fun _ => a := by
    induction n with
    | zero => rfl
    | succ n ih =>
      funext x
      have eq (b : Bool) : pooled (n:=n) (p n) (fun _ => a) b = fun _ => a := funext fun _ => poolDiag _ _ _
      simp only [iron,eq,ih]
  constructor
  · intro n x
    have hlo : (fun _ => (0 : ℝ)) ≤ r n := fun y => (hr.1 n y).1
    have hhi : r n ≤ (fun _ => (1 : ℝ)) := fun y => (hr.1 n y).2
    exact ⟨by simpa only [const] using ironLe p hlo x,by simpa only [const] using ironLe p hhi x⟩
  · intro n x a
    change iron p n _ x ≤ cut a (iron p (n+1) _) x
    rw [ironCut]
    refine ironLe p (fun y => ?_) x
    exact (poolDiag (p n) a (r n y)).symm.le.trans
      (poolLe _ _ (hr.2 n y false) (hr.2 n y true))
theorem ironPower (p q : Profile) (h : p ≤ q) (f : Tab n) :
    coin q n f ≤ coin q n (iron p n f) ∧ coin p n (iron p n f) = coin p n f := by
  induction n with
  | zero => exact ⟨le_rfl,rfl⟩
  | succ n ih =>
    have step (r : Profile) (g : Tab (n+1)) :
        coin r (n+1) g = coin r n (fun x => mix (r n) (cut false g x) (cut true g x)) :=
      (coinMix r _ _ _).symm
    constructor
    · rw [step,coin]
      refine le_trans (coinLe q (g:=fun x => mix (q n) (pooled (p n) f false x)
        (pooled (p n) f true x)) (fun x => (poolCoin _ _ _ _ (h n)).1)) ?_
      rw [coinMix]
      change _ ≤ mix _ (coin q n (cut false (iron p (n+1) f))) (coin q n (cut true (iron p (n+1) f)))
      rw [ironCut,ironCut]
      exact mixLe (q n) (ih _).1 (ih _).1
    · rw [step,step]
      simp only [ironCut]
      rw [coinMix,(ih _).2,(ih _).2,← coinMix]
      exact congrArg (coin p n) (funext fun x => (poolCoin (p n) (p n) _ _ le_rfl).2)

theorem zIn (x : PairScore) : z x ∈ Set.Icc (0 : ℝ) 1 := by
  unfold z
  constructor <;> linarith [x.1.property.1,x.1.property.2,x.2.property.1,x.2.property.2]

theorem payMix {f g : Hist PairScore n → ℝ} (hf : payoff f) (hg : payoff g) :
    payoff (n:=n+1) (fun x => mix (z (x 0)) (f (past x)) (g (past x))) := by
  have h : Measurable (past (A:=PairScore) (n:=n)) :=
    measurable_pi_iff.mpr (fun i => measurable_pi_apply i.succ)
  have hz : Measurable (fun x : Hist PairScore (n+1) => z (x 0)) := by
    have h0 : Measurable (fun x : Hist PairScore (n+1) => x 0) := measurable_pi_apply _
    exact ((measurable_const.add h0.fst.subtype_coe).sub h0.snd.subtype_coe).div_const _
  exact ⟨((measurable_const.sub hz).mul (hf.1.comp h)).add (hz.mul (hg.1.comp h)),
    fun x => mixIn ⟨_,zIn (x 0)⟩ (hf.2 _) (hg.2 _)⟩

def extend : (n : ℕ) → Tab n → Hist PairScore n → ℝ
  | 0, f, _ => f Fin.elim0
  | n+1, f, x => mix (z (x 0))
      (extend n (cut false f) (past x)) (extend n (cut true f) (past x))

theorem extPay {f : Tab n} (hf : ∀ x, f x ∈ Set.Icc (0 : ℝ) 1) : payoff (extend n f) := by
  induction n with
  | zero => exact ⟨measurable_const,fun _ => hf _⟩
  | succ n ih =>
    exact payMix (ih (f:=cut false f) fun x => hf _) (ih (f:=cut true f) fun x => hf _)

theorem extLe {f g : Tab n} (h : f ≤ g) : extend n f ≤ extend n g := by
  induction n with
  | zero => exact fun _ => h _
  | succ n ih =>
    intro x
    exact mixLe ⟨_,zIn (x 0)⟩ (ih (f:=cut false f) (g:=cut false g) (fun y => h _) _)
      (ih (f:=cut true f) (g:=cut true g) (fun y => h _) _)

theorem extValid {r : Rule Bool} (h : valid r) : valid (fun n => extend n (r n)) := by
  refine ⟨fun n => (extPay (h.1 n)).2,?_⟩
  intro n x a
  have l (b : Bool) : r n ≤ cut b (r (n+1)) := fun y => h.2 n y b
  simp only [extend,headPush,pastPush]
  exact (mixDiag (z a) _).symm.le.trans
    (mixLe ⟨_,zIn a⟩ (extLe (l false) x) (extLe (l true) x))

theorem extBound (u : Bool) (p : Profile) {μ : Measure (Hist PairScore n)}
    (hm : law u p n μ) {f : Tab n} (ho : ordered n f)
    (hf : ∀ x, f x ∈ Set.Icc (0 : ℝ) 1) :
    cmp u (∫ x, extend n f x ∂μ) (coin p n f) := by
  induction n with
  | zero =>
    have : IsProbabilityMeasure μ := hm
    simp [coin,extend,cmp]
  | succ n ih =>
    rw [law] at hm
    obtain ⟨_,ν,hν,step⟩ := hm
    rw [ordered] at ho
    have b (i : Bool) (x : Hist Bool n) : cut i f x ∈ Set.Icc (0 : ℝ) 1 := hf _
    have one := step _ _ (extPay (b false)) (extPay (b true)) (extLe ho.1)
    have lo := ih hν (ho.2 false) (b false)
    have hi := ih hν (ho.2 true) (b true)
    cases u
    · exact le_trans (mixLe (p n) lo hi) one
    · exact le_trans one (mixLe (p n) lo hi)

theorem implement {p : Profile} {α : ℝ} {target : ℕ → Profile → ℝ}
    (h : binary p α target) : attainable p α target := by
  obtain ⟨r,hr,size,power⟩ := h
  have ok := ironValid p hr
  refine ⟨fun n => extend n (iron p n (r n)),extValid ok,fun n => (extPay (ok.1 n)).1,?_,?_⟩
  · intro n μ hm
    exact le_trans (extBound true p hm (ironOrdered p _) (ok.1 n))
      ((ironPower p p le_rfl (r n)).2.le.trans (size n))
  · intro n q hq μ hm
    exact ((power n q hq).trans (ironPower p q hq _).1).trans
      (extBound false q hm (ironOrdered p _) (ok.1 n))

def endpoint (b : Bool) : PairScore :=
  if b then (⟨1,by simp⟩,⟨0,by simp⟩) else (⟨0,by simp⟩,⟨1,by simp⟩)
def embed (x : Hist Bool n) : Hist PairScore n := fun i => endpoint (x i)
theorem embedPush (b : Bool) (x : Hist Bool n) :
    embed (push b x) = push (endpoint b) (embed x) := by
  funext i
  cases i using Fin.cases <;> simp [embed,push]

theorem pushMeas (a : PairScore) : Measurable (push (n:=n) a) := by
  apply measurable_pi_iff.mpr
  intro i
  cases i using Fin.cases with
  | zero => simp only [headPush]; exact measurable_const
  | succ i =>
    simp only [push,Fin.cons_succ]
    exact measurable_pi_apply i

theorem integrablePay {μ : Measure (Hist PairScore n)} [IsFiniteMeasure μ]
    {f : Hist PairScore n → ℝ} (h : payoff f) : Integrable f μ :=
  (integrable_const (1 : ℝ)).mono' h.1.aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => by rw [Real.norm_of_nonneg (h.2 x).1]; exact (h.2 x).2)

def toss (p : UnitScore) (μ : Measure (Hist PairScore n)) : Measure (Hist PairScore (n+1)) :=
  ENNReal.ofReal (1-p.val) • μ.map (push (endpoint false)) +
    ENNReal.ofReal p.val • μ.map (push (endpoint true))

theorem tossProb (p : UnitScore) (μ : Measure (Hist PairScore n)) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (toss p μ) := by
  constructor
  simp only [toss,add_apply,smul_apply,smul_eq_mul,
    Measure.map_apply (pushMeas _) MeasurableSet.univ,Set.preimage_univ,measure_univ,mul_one]
  rw [← ENNReal.ofReal_add (sub_nonneg.mpr p.property.2) p.property.1,sub_add_cancel,ENNReal.ofReal_one]

theorem tossPay (p : UnitScore) (μ : Measure (Hist PairScore n)) [IsProbabilityMeasure μ]
    {f : Hist PairScore (n+1) → ℝ} (hf : payoff f) :
    (∫ x, f x ∂toss p μ) = mix p.val
      (∫ x, f (push (endpoint false) x) ∂μ) (∫ x, f (push (endpoint true) x) ∂μ) := by
  have fin (a : PairScore) (c : ℝ) :
      IsFiniteMeasure (ENNReal.ofReal c • μ.map (push a)) := by
    constructor
    simp [Measure.map_apply (pushMeas _)]
  have int (a : PairScore) (c : ℝ) :
      Integrable f (ENNReal.ofReal c • μ.map (push a)) := by
    have := fin a c
    exact integrablePay hf
  unfold toss mix
  rw [integral_add_measure (int _ _) (int _ _),integral_smul_measure,integral_smul_measure,
      ENNReal.toReal_ofReal p.property.1, ENNReal.toReal_ofReal (sub_nonneg.mpr p.property.2),
      integral_map (pushMeas _).aemeasurable hf.1.aestronglyMeasurable,
      integral_map (pushMeas _).aemeasurable hf.1.aestronglyMeasurable]
  rfl

theorem hard (u : Bool) (p : Profile) (n : ℕ) :
    ∃ μ : Measure (Hist PairScore n), IsProbabilityMeasure μ ∧ law u p n μ ∧
      ∀ f, payoff f → (∫ x, f x ∂μ) = coin p n (fun y => f (embed y)) := by
  induction n with
  | zero =>
    refine ⟨Measure.dirac (embed Fin.elim0),inferInstance,?_,?_⟩
    · rw [law]; infer_instance
    · intro f _
      rw [integral_dirac,coin]
  | succ n ih =>
    obtain ⟨ν,pr,hν,ih⟩ := ih
    have prob := tossProb (p n) ν
    refine ⟨toss (p n) ν,prob,?_,?_⟩
    · rw [law]
      refine ⟨prob,ν,hν,?_⟩
      intro f g hf hg _
      rw [tossPay _ _ (payMix hf hg)]
      have e0 : z (endpoint false) = 0 := by norm_num [z,endpoint]
      have e1 : z (endpoint true) = 1 := by norm_num [z,endpoint]
      simp [headPush,pastPush,e0,e1,mix,cmp]
    · intro f hf
      have h (b : Bool) : payoff (n:=n) (fun x => f (push (endpoint b) x)) :=
        ⟨hf.1.comp (pushMeas _),fun x => hf.2 _⟩
      rw [tossPay _ _ hf,ih _ (h false),ih _ (h true),coin]
      simp only [embedPush]

theorem restrictAudit {p : Profile} {α : ℝ} {target : ℕ → Profile → ℝ}
    (h : attainable p α target) : binary p α target := by
  obtain ⟨r,hr,meas,size,power⟩ := h
  refine ⟨fun n x => r n (embed x),⟨fun n x => hr.1 n _,?_⟩,?_,?_⟩
  · intro n x a
    simp only [embedPush]
    exact hr.2 _ _ _
  · intro n
    obtain ⟨μ,_,hm,eq⟩ := hard true p n
    exact (eq _ ⟨meas n,hr.1 n⟩).symm.le.trans (size n μ hm)
  · intro n q hq
    obtain ⟨μ,_,hm,eq⟩ := hard false q n
    exact (power n q hq μ hm).trans (eq _ ⟨meas n,hr.1 n⟩).le

-- Wait for exactly n pairs, then preserve the cumulative decision forever.
def waitFor (f : Tab n) : (k : ℕ) → Tab k
  | 0 => if e : 0 = n then e.symm ▸ f else fun _ => 0
  | k+1 => if e : k+1 = n then e.symm ▸ f else fun x => waitFor f k (past x)

theorem atTime (f : Tab n) : waitFor f n = f := by
  cases n <;> simp [waitFor]

theorem early (f : Tab n) (k : ℕ) (h : k < n) : waitFor f k = fun _ => 0 := by
  induction k with
  | zero => simp [waitFor,h.ne]
  | succ k ih => simp [waitFor,h.ne,ih (by omega)]

theorem waitValid (f : Tab n) (hf : ∀ x, f x ∈ Set.Icc (0 : ℝ) 1) :
    valid (waitFor f) := by
  constructor
  · intro k
    induction k with
    | zero =>
      by_cases e : 0 = n
      · subst n; rw [atTime]; exact hf
      · simp [waitFor,e]
    | succ k ih =>
      by_cases e : k+1 = n
      · subst n; rw [atTime]; exact hf
      · rw [waitFor,dite_eq_right e]; exact fun x => ih _
  · intro k x a
    by_cases e : k+1 = n
    · subst n; rw [early f k (by omega),atTime]; exact (hf _).1
    · simp only [waitFor,dite_eq_right e,pastPush,le_refl]

theorem waitSize (p : Profile) (f : Tab n) {α : ℝ} (h : 0 ≤ α) (bound : coin p n f ≤ α)
    (k : ℕ) : coin p k (waitFor f k) ≤ α := by
  induction k with
  | zero =>
    by_cases e : 0 = n
    · subst n; rw [atTime]; exact bound
    · simpa [waitFor,e,coin] using h
  | succ k ih =>
    by_cases e : k+1 = n
    · subst n; rw [atTime]; exact bound
    · simpa only [waitFor,dite_eq_right e,coin,pastPush,mixDiag] using ih

theorem single (p q : Profile) (hq : p ≤ q) (α β : ℝ) (hα : 0 ≤ α) (k : ℕ) :
    deadline p q α β k ↔ finiteTest p q α β k := by
  constructor
  · rintro ⟨r,hr,m,size,pow⟩
    obtain ⟨μ,_,hm,eq⟩ := hard true p k
    obtain ⟨ν,_,hn,eq'⟩ := hard false q k
    exact ⟨fun y => r k (embed y),fun y => hr.1 _ _,
      (eq _ ⟨m k,hr.1 k⟩).symm.le.trans (size k μ hm),
      (pow ν hn).trans (eq' _ ⟨m k,hr.1 k⟩).le⟩
  · rintro ⟨f,hf,size,pow⟩
    have ok := ironValid p (waitValid f hf)
    refine ⟨fun i => extend i (iron p i (waitFor f i)),extValid ok,fun i => (extPay (ok.1 i)).1,?_,?_⟩
    · intro i μ hm
      exact le_trans (extBound true p hm (ironOrdered p _) (ok.1 i))
        ((ironPower p p le_rfl _).2.le.trans (waitSize p f hα size i))
    · intro μ hm
      have base : β ≤ coin q k (waitFor f k) := by rw [atTime]; exact pow
      exact (base.trans (ironPower p q hq _).1).trans (extBound false q hm (ironOrdered p _) (ok.1 k))

-- A two-deadline slice. A success at the first look is the first argument.
def twoFeasible (u v : ℝ) : Prop :=
  ∃ (f : Bool → ℝ) (g : Bool → Bool → ℝ),
    (∀ b, f b ∈ Set.Icc (0 : ℝ) 1) ∧
    (∀ b c, g b c ∈ Set.Icc (0 : ℝ) 1 ∧ f b ≤ g b c) ∧
    mix (1/2) (mix (1/2) (g false false) (g false true))
      (mix (1/2) (g true false) (g true true)) ≤ 1/4 ∧
    u ≤ mix (3/4) (f false) (f true) ∧
    v ≤ mix (3/4) (mix (3/4) (g false false) (g false true))
      (mix (3/4) (g true false) (g true true))

theorem twoFrontier (u v : ℝ) (hu : 0 ≤ u) :
    twoFeasible u v ↔ u ≤ 3/8 ∧ 8*u + 16*v ≤ 9 := by
  constructor
  · rintro ⟨f,g,hf,hg,sz,a,b⟩
    unfold mix at sz a b
    have h := (hf false).1
    have ff := (hg false false).2
    have ft := (hg false true).2
    have tf := (hg true false).2
    have tt := (hg true true).2
    constructor <;> linarith
  · rintro ⟨a,b⟩
    let x := 4*u/3
    have hx : 0 ≤ x := by unfold x; linarith
    have he : x ≤ 1/2 := by unfold x; linarith
    refine ⟨fun i => if i then x else 0,
      fun i j => if i then (if j then 1-x else x) else 0,?_,?_,?_,?_,?_⟩
    · intro i; cases i <;> simp; constructor <;> linarith
    · intro i j
      cases i <;> cases j <;> simp <;> (repeat' apply And.intro) <;> linarith
    · simp [mix]; linarith
    · simp [mix,x]
    · simp [mix,x]; linarith

end Proof
end Boundless.Curated.CS_J_FAIR_0028
open Boundless.Curated.CS_J_FAIR_0028

theorem BR.solution : Boundless.Curated.CS_J_FAIR_0028.OpenProblem := by
  intro p α ha
  exact ⟨fun _ => ⟨Proof.restrictAudit,Proof.implement⟩,
    fun q hq β n => Proof.single p q hq α β ha.1 n⟩
#print axioms BR.solution

/- Homogeneous-profile count compression, CS-J-FAIR-0028. -/
namespace Boundless.Curated.CS_J_FAIR_0028
open MeasureTheory
variable {n : ℕ}
namespace Counts
open Proof

def ones : {m : ℕ} → Hist Bool m → ℕ
  | 0, _ => 0
  | _+1, x => if x 0 then (ones (past x))+1 else ones (past x)
theorem onesLe (x : Hist Bool n) : ones x ≤ n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih => rw [ones]; have := ih (past x); split <;> omega

def mass (f : Tab n) (k : ℕ) : ℝ := ∑ x, if ones x = k then f x else 0
def inheritRow (a : ℕ → ℝ) : ℕ → ℝ
  | 0 => a 0
  | k+1 => a k + a (k+1)

theorem branches (f : Tab (n+1)) :
    (∑ x, f x) = (∑ x, f (push true x)) + ∑ x, f (push false x) := by
  rw [← (Fin.consEquiv (fun _ : Fin (n+1) => Bool)).sum_comp f,Fintype.sum_prod_type,Fintype.sum_bool]
  rfl

theorem propagate (f : Tab n) :
    mass (n:=n+1) (fun x => f (past x)) = inheritRow (mass f) := by
  funext k
  cases k <;> unfold mass <;> rw [branches] <;>
    simp only [ones,headPush,pastPush,↓reduceIte,Nat.succ_ne_zero,
      Nat.succ.injEq,Bool.false_eq_true,Finset.sum_const_zero,zero_add,inheritRow]

theorem capacity (n k : ℕ) : mass (n:=n) (fun _ => 1) k = (n.choose k : ℝ) := by
  induction n generalizing k with
  | zero =>
    cases k <;> simp [mass,ones]
  | succ n ih =>
    rw [propagate (n:=n) (fun _ => 1)]
    cases k <;> simp [inheritRow,ih,Nat.choose_succ_succ]

theorem leMass {f g : Tab n} (h : f ≤ g) : mass f ≤ mass g := by
  intro k
  apply Finset.sum_le_sum
  intro x _
  split
  · exact h x
  · exact le_rfl

def weight (p : ℝ) (m k : ℕ) := p^k * (1-p)^(m-k)
def power (p : ℝ) (m : ℕ) (a : ℕ → ℝ) :=
  ∑ k ∈ Finset.range (m+1), weight p m k * a k

theorem wordPay (p : UnitScore) (f : Tab n) :
    coin (fun _ => p) n f = ∑ x, weight p n (ones x) * f x := by
  induction n with
  | zero =>
    rw [coin,Fintype.sum_unique]
    simp only [weight,ones,pow_zero,mul_one,one_mul,Nat.sub_zero]
    exact congrArg f (Subsingleton.elim _ _)
  | succ n ih =>
    rw [coin,ih,ih,branches]
    unfold mix
    rw [Finset.mul_sum,Finset.mul_sum,add_comm]
    congr 1
    · apply Finset.sum_congr rfl
      intro x _
      simp only [ones,headPush,pastPush,↓reduceIte,weight,Nat.add_sub_add_right,pow_succ]
      ring
    · apply Finset.sum_congr rfl
      intro x _
      have h := onesLe x
      simp only [ones,headPush,pastPush,Bool.false_eq_true,↓reduceIte,weight,
        show n+1-ones x=n-ones x+1 by omega,pow_succ]
      ring

theorem readPower (p : UnitScore) (f : Tab n) :
    coin (fun _ => p) n f = power p n (mass f) := by
  rw [wordPay]
  unfold power mass
  simp only [Finset.mul_sum,mul_ite,mul_zero]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.sum_ite_eq,ite_eq_left (Finset.mem_range.mpr (Nat.lt_succ_of_le (onesLe x)))]

end Counts
namespace Counts
open Proof

def triangle (a : ℕ → ℕ → ℝ) : Prop :=
  (∀ n k, 0 ≤ a n k ∧ a n k ≤ (n.choose k : ℝ)) ∧
  ∀ n, inheritRow (a n) ≤ a (n+1)

def ratio (r a c : ℝ) : ℝ := if r < c then (a-r)/(c-r) else 0

theorem ratioLaw (r a c : ℝ) (lo : r ≤ a) (hi : a ≤ c) :
    ratio r a c ∈ Set.Icc (0 : ℝ) 1 ∧ r + ratio r a c * (c-r) = a := by
  unfold ratio
  split
  next h =>
    have pos := sub_pos.mpr h
    refine ⟨⟨div_nonneg (by linarith) pos.le,(div_le_one pos).mpr (by linarith)⟩,?_⟩
    rw [div_mul_cancel₀ _ pos.ne']
    ring
  next h =>
    exact ⟨by simp,by linarith⟩

def increase (f : Tab n) (t : ℕ → ℝ) : Tab n :=
  fun x => f x + t (ones x) * (1-f x)

theorem increased (f : Tab n) (t : ℕ → ℝ) (k : ℕ) :
    mass (increase f t) k = mass f k + t k * ((n.choose k : ℝ) - mass f k) := by
  rw [← capacity n k]
  unfold mass
  rw [← Finset.sum_sub_distrib,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x _
  by_cases h : ones x = k <;> simp [increase,h]

def raiseTo (f : Tab n) (a : ℕ → ℝ) :=
  increase f fun k => ratio (mass f k) (a k) (n.choose k)

theorem fill {f : Tab n} {a : ℕ → ℝ} (b : ∀ x, f x ∈ Set.Icc (0 : ℝ) 1)
    (lo : mass f ≤ a) (hi : ∀ k, a k ≤ (n.choose k : ℝ)) :
    (∀ x, raiseTo f a x ∈ Set.Icc (0 : ℝ) 1) ∧ mass (raiseTo f a) = a ∧ f ≤ raiseTo f a := by
  let t := fun k => ratio (mass f k) (a k) (n.choose k)
  have spec (k : ℕ) : t k ∈ Set.Icc (0 : ℝ) 1 ∧ mass f k + t k * ((n.choose k : ℝ)-mass f k) = a k :=
    ratioLaw _ _ _ (lo k) (hi k)
  have lower (x : Hist Bool n) : f x ≤ raiseTo f a x :=
    le_add_of_nonneg_right (mul_nonneg (spec _).1.1 (sub_nonneg.mpr (b x).2))
  refine ⟨fun x => ⟨(b x).1.trans (lower x),?_⟩,?_,lower⟩
  · change f x + t (ones x) * (1-f x) ≤ 1
    have := mul_le_mul_of_nonneg_right (spec (ones x)).1.2 (sub_nonneg.mpr (b x).2)
    linarith
  · funext k
    unfold raiseTo
    rw [increased]
    exact (spec k).2

def build (a : ℕ → ℕ → ℝ) : Rule Bool
  | 0 => raiseTo (fun _ => 0) (a 0)
  | i+1 => raiseTo (fun x => build a i (past x)) (a (i+1))

theorem realize {a : ℕ → ℕ → ℝ} (h : triangle a) :
    valid (build a) ∧ ∀ i, mass (build a i) = a i := by
  have step (i : ℕ) : (∀ x, build a i x ∈ Set.Icc (0 : ℝ) 1) ∧ mass (build a i) = a i := by
    induction i with
    | zero =>
      have t := fill (n:=0) (f:=fun _ => 0) (a:=a 0) (by simp)
        (by intro k; simpa [mass] using (h.1 0 k).1) (fun k => (h.1 0 k).2)
      exact ⟨t.1,t.2.1⟩
    | succ i ih =>
      have t := fill (n:=i+1) (f:=fun x => build a i (past x)) (a:=a (i+1))
        (fun x => ih.1 _) (by rw [propagate,ih.2]; exact h.2 i) (fun k => (h.1 _ k).2)
      exact ⟨t.1,t.2.1⟩
  refine ⟨⟨fun i => (step i).1,?_⟩,fun i => (step i).2⟩
  intro i x b
  have t := fill (n:=i+1) (f:=fun y => build a i (past y)) (a:=a (i+1))
    (fun y => (step i).1 _) (by rw [propagate,(step i).2]; exact h.2 i) (fun k => (h.1 _ k).2)
  change _ ≤ raiseTo (n:=i+1) (fun y => build a i (past y)) (a (i+1)) (push b x)
  simpa only [pastPush] using t.2.2 (push b x)

theorem compress {r : Rule Bool} (h : valid r) : triangle (fun i => mass (r i)) := by
  constructor
  · intro i k
    constructor
    · exact Finset.sum_nonneg fun x _ => by split; exact (h.1 i x).1; exact le_rfl
    · rw [← capacity i k]
      exact leMass (fun x => (h.1 i x).2) k
  · intro i
    rw [← propagate]
    apply leMass
    intro x
    simpa only [decomp] using h.2 i (past x) (x 0)

end Counts
namespace Counts
open Proof

def guarantees (p : UnitScore) (α : ℝ) (b : ℕ → UnitScore → ℝ) : Prop :=
  ∃ r : Rule PairScore, valid r ∧ (∀ n, Measurable (r n)) ∧
    (∀ n μ, law true (fun _ => p) n μ → (∫ x, r n x ∂μ) ≤ α) ∧
    ∀ n q, p ≤ q → ∀ μ, law false (fun _ => q) n μ → b n q ≤ ∫ x, r n x ∂μ

def program (p : UnitScore) (α : ℝ) (b : ℕ → UnitScore → ℝ) : Prop :=
  ∃ a : ℕ → ℕ → ℝ, triangle a ∧ (∀ n, power p n (a n) ≤ α) ∧
    ∀ n q, p ≤ q → b n q ≤ power q n (a n)

theorem countCriterion (p : UnitScore) (α : ℝ) (b : ℕ → UnitScore → ℝ) :
    guarantees p α b ↔ program p α b := by
  constructor
  · rintro ⟨r,hr,m,size,pow⟩
    let t : Rule Bool := fun i x => r i (embed x)
    have ok : valid t := by
      refine ⟨fun i x => hr.1 _ _,?_⟩
      intro i x v
      simp only [t,embedPush]
      exact hr.2 _ _ _
    refine ⟨fun n => mass (t n),compress ok,?_,?_⟩
    · intro n
      obtain ⟨μ,_,hm,eq⟩ := hard true (fun _ => p) n
      rw [← readPower]
      exact (eq _ ⟨m n,hr.1 n⟩).symm.le.trans (size n μ hm)
    · intro n q hq
      obtain ⟨μ,_,hm,eq⟩ := hard false (fun _ => q) n
      rw [← readPower]
      exact (pow n q hq μ hm).trans (eq _ ⟨m n,hr.1 n⟩).le
  · rintro ⟨a,ha,size,pow⟩
    obtain ⟨hr,he⟩ := realize ha
    let s : Profile := fun _ => p
    have ok := ironValid s hr
    refine ⟨fun n => extend n (iron s n (build a n)),extValid ok,
      fun n => (extPay (ok.1 n)).1,?_,?_⟩
    · intro n μ hm
      refine le_trans (extBound true s hm (ironOrdered s _) (ok.1 n))
        ((ironPower s s le_rfl _).2.le.trans ?_)
      unfold s
      rw [readPower,he]
      exact size n
    · intro n q hq μ hm
      have h : s ≤ fun _ => q := fun _ => hq
      refine le_trans ?_ (extBound false _ hm (ironOrdered s _) (ok.1 n))
      refine le_trans ?_ (ironPower s _ h _).1
      rw [readPower,he]
      exact pow n q hq

#print axioms countCriterion
end Counts
end Boundless.Curated.CS_J_FAIR_0028

noncomputable section
namespace Boundless.Curated.CS_J_FAIR_0028.Online
open Proof Counts MeasureTheory
variable {n : ℕ}
structure Gate where
  k : ℕ
  t : UnitScore

def fire (g : Gate) (a : ℝ) (j : ℕ) :=
  if j < g.k then a else if g.k < j then 1 else mix g.t.val a 1

def applyGate (g : Gate) (f : Tab n) : Tab n := fun x => fire g (f x) (ones x)

theorem fireRange (g : Gate) {a : ℝ} (ha : a ≤ 1) (j : ℕ) :
    a ≤ fire g a j ∧ fire g a j ≤ 1 := by
  unfold fire
  split
  · exact ⟨le_rfl,ha⟩
  split
  · exact ⟨ha,le_rfl⟩
  exact ⟨(mixDiag g.t a).symm.le.trans (mixLe g.t le_rfl ha),
    (mixLe g.t ha le_rfl).trans (mixDiag g.t 1).le⟩

theorem fireLe (g : Gate) {a b : ℝ} (hab : a ≤ b) (hb : b ≤ 1)
    {i j : ℕ} (hij : i ≤ j) : fire g a i ≤ fire g b j := by
  by_cases h : i < g.k
  · rw [fire,ite_eq_left h]
    exact hab.trans (fireRange g hb _).1
  by_cases h' : g.k < j
  · conv_rhs => unfold fire; rw [ite_eq_right (by omega),ite_eq_left h']
    exact (fireRange g (hab.trans hb) _).2
  simp only [fire,ite_eq_right h,ite_eq_right h',ite_eq_right (show ¬g.k < i by omega),
    ite_eq_right (show ¬j < g.k by omega)]
  exact mixLe g.t hab le_rfl

theorem constant (p : Profile) (n : ℕ) (a : ℝ) : coin p n (fun _ => a) = a := by
  induction n with
  | zero => rfl
  | succ n ih => rw [coin,ih,mixDiag]

def above (f : Tab n) (k : ℕ) : Tab n := fun x => if ones x < k then f x else 1

theorem bracket (v : ℕ → ℝ) (a : ℝ) (h : a ≤ v 0) (m : ℕ) (l : v (m+1) ≤ a) :
    ∃ k, v (k+1) ≤ a ∧ a ≤ v k := by
  induction m with
  | zero => exact ⟨0,l,h⟩
  | succ m ih =>
    rcases le_total a (v (m+1)) with z|z
    · exact ⟨m+1,l,z⟩
    exact ih z

theorem calibrate (p : Profile) (f : Tab n) (a : ℝ) (lo : coin p n f ≤ a) (hi : a ≤ 1) :
    ∃ g, coin p n (applyGate g f) = a := by
  let v := fun k => coin p n (above f k)
  have high : a ≤ v 0 := by simpa [v,show above f 0 = fun _ => 1 by funext x; simp [above],constant] using hi
  have low : v (n+1) ≤ a := by
    have eq : above f (n+1) = f := by
      funext x
      exact ite_eq_left (Nat.lt_succ_of_le (onesLe x))
    unfold v
    rw [eq]
    exact lo
  obtain ⟨k,l,h⟩ := bracket v a high n low
  obtain ⟨t,e⟩ := ratioLaw _ _ _ l h
  let g : Gate := ⟨k,⟨_,t⟩⟩
  refine ⟨g,?_⟩
  have eq : applyGate g f = fun x => mix g.t.val (above f (k+1) x) (above f k x) := by
    funext x
    unfold applyGate fire above
    change (if ones x < k then _ else if k < ones x then _ else _) = _
    split_ifs <;> first | omega | rfl | exact (mixDiag _ _).symm
  rw [eq,coinMix]
  change mix (ratio (v (k+1)) a (v k)) (v (k+1)) (v k) = a
  unfold mix
  linarith

def pick (p : Profile) (f : Tab n) (a : ℝ) : Gate := by
  classical
  exact if h : ∃ g, coin p n (applyGate g f) = a then h.choose else ⟨0,0⟩

def carry (f : Tab n) : Tab (n+1) := fun x => f (past x)
theorem carried (p : Profile) (f : Tab n) : coin p (n+1) (carry f) = coin p n f := by
  simp only [coin,carry,pastPush,mixDiag]

def plan (p : Profile) (a : ℕ → ℝ) : Rule Bool
  | 0 => fun _ => a 0
  | i+1 => let f := carry (plan p a i)
           applyGate (pick p f (a (i+1))) f

def gates (p : Profile) (a : ℕ → ℝ) (i : ℕ) : Gate :=
  pick p (carry (plan p a i)) (a (i+1))

theorem step (p : Profile) (a : ℕ → ℝ) (i : ℕ) :
    plan p a (i+1) = applyGate (gates p a i) (carry (plan p a i)) := by
  rw [plan]; rfl

theorem exactSize (p : Profile) {a : ℕ → ℝ} (ha : Monotone a) (hu : ∀ i, a i ≤ 1)
    (i : ℕ) : coin p i (plan p a i) = a i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have e := calibrate p (carry (plan p a i)) (a (i+1))
      (by rw [carried,ih]; exact ha (Nat.le_succ i)) (hu _)
    rw [step,gates,pick,dite_eq_left e]
    exact e.choose_spec

theorem rangePlan (p : Profile) {a : ℕ → ℝ} (h : a 0 ∈ Set.Icc (0 : ℝ) 1)
    (i : ℕ) (x : Hist Bool i) : plan p a i x ∈ Set.Icc (0 : ℝ) 1 := by
  induction i with
  | zero => exact h
  | succ i ih =>
    rw [step]
    have b := ih (past x)
    have l := fireRange (gates p a i) b.2 (ones x)
    exact ⟨b.1.trans l.1,l.2⟩

theorem validPlan (p : Profile) {a : ℕ → ℝ} (h : a 0 ∈ Set.Icc (0 : ℝ) 1) :
    valid (plan p a) := by
  refine ⟨rangePlan p h,?_⟩
  intro i x b
  rw [step,applyGate,carry,pastPush]
  exact (fireRange _ (rangePlan p h i x).2 _).1

theorem onesMono {x y : Hist Bool n} (h : x ≤ y) : ones x ≤ ones y := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    have prev := ih (x:=past x) (y:=past y) (fun i => h i.succ)
    have b := h 0
    rw [ones,ones]
    cases e : x 0 <;> cases d : y 0 <;> rw [e,d] at b <;> first | simp only [Bool.false_eq_true,↓reduceIte]; omega | exact False.elim ((by decide : ¬true ≤ false) b)

theorem pushLe {x y : Hist Bool n} {b c : Bool} (h : x ≤ y) (l : b ≤ c) :
    push b x ≤ push c y := by
  intro i
  cases i using Fin.cases with
  | zero => simpa using l
  | succ i => exact h i

theorem toOrder {f : Tab n} (h : Monotone f) : ordered n f := by
  induction n with
  | zero => exact fun _ _ => Subsingleton.elim _ _
  | succ n ih =>
    rw [ordered]
    exact ⟨fun _ => h (pushLe le_rfl (by decide : false ≤ true)),
      fun b => ih (fun _ _ l => h (pushLe l (le_refl b)))⟩

theorem planOrder (p : Profile) {a : ℕ → ℝ} (h : a 0 ∈ Set.Icc (0 : ℝ) 1)
    (i : ℕ) : ordered i (plan p a i) := by
  apply toOrder
  induction i with
  | zero => exact fun _ _ _ => le_rfl
  | succ i ih =>
    intro x y l
    rw [step]
    exact fireLe _ (ih (show past x ≤ past y from fun j => l j.succ))
      (rangePlan p h i _).2 (onesMono l)

def gap (p : Profile) (f g : Tab n) (w : ℕ → ℝ) :=
  coin p n fun x => w (ones x) * (f x - g x)

theorem center (p : Profile) (f g : Tab n) (w : ℕ → ℝ) (c : ℝ) :
    gap p f g (fun j => w j - c) = gap p f g w - c * (coin p n f - coin p n g) := by
  suffices aux : ∀ (i : ℕ) (a b t : Tab i),
      coin p i (fun x => (t x - c)*(a x - b x)) =
      coin p i (fun x => t x*(a x - b x)) - c*(coin p i a - coin p i b) from
    aux n f g (fun x => w (ones x))
  intro i
  induction i with
  | zero => intros; simp only [coin]; ring
  | succ i ih =>
    intro a b t
    simp only [coin,ih]
    unfold mix
    ring

theorem localGain (g : Gate) (w : ℕ → ℝ) (hw : Monotone w) (j : ℕ)
    (a b c : ℝ) (l : b ≤ c) (u : c ≤ 1) :
    min (w j - w g.k) 0 * (a - b) ≤ (w j - w g.k) * (fire g a j - c) := by
  rcases lt_trichotomy j g.k with h|h|h
  · have neg := sub_nonpos.mpr (hw h.le)
    rw [min_eq_left neg,fire,ite_eq_left h]
    exact mul_le_mul_of_nonpos_left (sub_le_sub_left l _) neg
  · simp [h]
  · have pos := sub_nonneg.mpr (hw h.le)
    rw [min_eq_right pos,zero_mul,fire,ite_eq_right (not_lt.mpr h.le),ite_eq_left h]
    exact mul_nonneg pos (sub_nonneg.mpr u)

theorem extendGap (p : Profile) (f g : Tab n) (w : ℕ → ℝ) :
    gap p (carry f) (carry g) w =
      mix (p n).val (gap p f g w) (gap p f g (fun j => w (j+1))) := by
  simp only [gap,coin,carry,ones,headPush,pastPush,Bool.false_eq_true,↓reduceIte]

theorem dominate (p : Profile) {a : ℕ → ℝ} {r : Rule Bool} (hr : valid r)
    (eq : ∀ i, coin p i (plan p a i) = coin p i (r i))
    (i : ℕ) (w : ℕ → ℝ) (hw : Monotone w) : 0 ≤ gap p (plan p a i) (r i) w := by
  induction i generalizing w with
  | zero =>
    have z := eq 0
    simp only [coin] at z
    simp only [gap,coin,z,sub_self,mul_zero,le_refl]
  | succ i ih =>
    let g := gates p a i
    let v := fun j => min (w j - w g.k) 0
    have hv : Monotone v := fun _ _ h => min_le_min (sub_le_sub (hw h) le_rfl) le_rfl
    have h0 : 0 ≤ gap p (carry (plan p a i)) (carry (r i)) v := by
      rw [extendGap]
      exact (mixDiag (p i) 0).symm.le.trans
        (mixLe (p i) (ih v hv) (ih _ (fun _ _ h => hv (Nat.succ_le_succ h))))
    have e := center p (plan p a (i+1)) (r (i+1)) w (w g.k)
    rw [eq,sub_self,mul_zero,sub_zero] at e
    rw [← e,step]
    refine h0.trans (coinLe p ?_)
    intro x
    have l : r i (past x) ≤ r (i+1) x := by
      simpa only [decomp] using hr.2 i (past x) (x 0)
    exact localGain g w hw (ones x) _ _ _ l (hr.1 _ _).2

-- Factors for a failure and a success, with a common per-time normalizer.
def tilt (p q : Profile) : Prop :=
  ∃ l h : ℝ, 0 ≤ l ∧ l ≤ h ∧ ∀ i, ∃ c : ℝ, 0 ≤ c ∧
    (1-(q i).val) = (1-(p i).val)*(c*l) ∧ (q i).val = (p i).val*(c*h)

theorem fixedTilt (p q : UnitScore) (hp : 0 < p.val) (hp' : p.val < 1) (h : p ≤ q) :
    tilt (fun _ => p) (fun _ => q) := by
  have pos := sub_pos.mpr hp'
  refine ⟨(1-q.val)/(1-p.val),q.val/p.val,div_nonneg (sub_nonneg.mpr q.property.2) pos.le,
    (div_le_div_iff₀ pos hp).mpr ?_,fun _ => ⟨1,zero_le_one,?_,?_⟩⟩
  · change p.val ≤ q.val at h
    nlinarith
  · rw [one_mul,mul_div_cancel₀ _ pos.ne']
  · rw [one_mul,mul_div_cancel₀ _ hp.ne']

theorem scaleGap (p : Profile) (f g : Tab n) (w : ℕ → ℝ) (c : ℝ) :
    gap p f g (fun j => c * w j) = c * gap p f g w := by
  have aux : ∀ i (t : Tab i), coin p i (fun x => c*t x) = c * coin p i t := by
    intro i
    induction i with
    | zero => intro t; rfl
    | succ i ih => intro t; simp only [coin,ih]; unfold mix; ring
  simp only [gap,mul_assoc,aux]

theorem likelihood {p q : Profile} (ht : tilt p q) (i : ℕ) :
    ∃ w : ℕ → ℝ, Monotone w ∧ ∀ f g : Tab i, gap p f g w = coin q i f - coin q i g := by
  obtain ⟨l,h,hl,lh,r⟩ := ht
  let C := fun j => (r j).choose
  let D := fun m : ℕ => ∏ i ∈ Finset.range m, C i
  let W := fun (m j : ℕ) => D m * (h^j * l^(m-j))
  have dp (m : ℕ) : 0 ≤ D m := Finset.prod_nonneg fun j _ => (r j).choose_spec.1
  have hh := hl.trans lh
  have mono (m : ℕ) : Monotone (fun j => W m (min j m)) := by
    apply monotone_nat_of_le_succ
    intro j
    by_cases z : j < m
    · rw [min_eq_left z.le,min_eq_left z]
      unfold W
      apply mul_le_mul_of_nonneg_left _ (dp m)
      rw [show m-j=m-(j+1)+1 by omega,pow_succ,pow_succ]
      have u := mul_le_mul_of_nonneg_left lh (mul_nonneg (pow_nonneg hh j)
        (pow_nonneg hl (m-(j+1))))
      linarith
    · rw [min_eq_right (by omega : m ≤ j),min_eq_right (by omega : m ≤ j+1)]
  refine ⟨_,mono i,?_⟩
  have main : ∀ m (f g : Tab m), gap p f g (W m) = coin q m f - coin q m g := by
    intro m
    induction m with
    | zero => intro f g; simp [gap,coin,W,D,ones]
    | succ m ih =>
      intro f g
      have br (b : Bool) (x : Hist Bool m) : W (m+1) (ones (push b x)) =
          C m * (if b then h else l) * W m (ones x) := by
        have z := onesLe x
        cases b <;> simp only [W,D,Finset.prod_range_succ,ones,headPush,pastPush,
          Bool.false_eq_true,↓reduceIte,Nat.add_sub_add_right,show m+1-ones x=m-ones x+1 by omega,
          pow_succ] <;> ring
      have formula : gap p f g (W (m+1)) =
          mix (p m).val (gap p (cut false f) (cut false g) (fun j => C m * l * W m j))
            (gap p (cut true f) (cut true g) (fun j => C m * h * W m j)) := by
        simp only [gap,coin,br,cut,Bool.false_eq_true,↓reduceIte]
      obtain ⟨_,u,v⟩ := (r m).choose_spec
      change 1 - (q m).val = (1-(p m).val)*(C m*l) at u
      change (q m).val = (p m).val*(C m*h) at v
      rw [formula,scaleGap p _ _ (W m) (C m*l),scaleGap p _ _ (W m) (C m*h),ih,ih,coin,coin]
      unfold cut mix
      rw [u,v]
      ring
  intro f g
  rw [← main]
  unfold gap
  congr 1
  funext x
  simp only [min_eq_left (onesLe x)]

def audit (p : Profile) (a : ℕ → ℝ) : Rule PairScore := fun i => Proof.extend i (plan p a i)

def nominal (p : Profile) (r : Rule PairScore) (i : ℕ) :=
  coin p i fun x => r i (embed x)

theorem interpolate (f : Tab n) (x : Hist Bool n) : Proof.extend n f (embed x) = f x := by
  induction n with
  | zero =>
    rw [Proof.extend]
    exact congrArg f (Subsingleton.elim _ _)
  | succ n ih =>
    conv_lhs => rw [← decomp x,embedPush,Proof.extend,headPush,pastPush,ih,ih]
    unfold cut
    have eq := decomp x
    cases e : x 0 <;> rw [e] at eq <;> simp [eq,mix,z,endpoint]

theorem compareNominal (p : Profile) {a : ℕ → ℝ} (ha : Monotone a)
    (h : ∀ i, a i ∈ Set.Icc (0 : ℝ) 1) (r : Rule PairScore) (hr : valid r)
    (he : nominal p r = a) (q : Profile) (ht : tilt p q) (i : ℕ) :
    nominal q r i ≤ coin q i (plan p a i) := by
  let t : Rule Bool := fun j x => r j (embed x)
  have ok : valid t := by
    refine ⟨fun j x => hr.1 _ _,?_⟩
    intro j x v
    simp only [t,embedPush]
    exact hr.2 _ _ _
  obtain ⟨w,hw,ew⟩ := likelihood ht i
  have e (j : ℕ) : coin p j (plan p a j) = coin p j (t j) :=
    (exactSize p ha (fun k => (h k).2) j).trans (congrFun he j).symm
  have u := dominate p ok e i w hw
  rw [ew] at u
  exact sub_nonneg.mp u

-- At each deadline the least favorable alternative works for every competing
-- audit with the same nominal spending, even one using both original scores.
theorem optimal (p : Profile) {a : ℕ → ℝ} (ha : Monotone a)
    (h : ∀ i, a i ∈ Set.Icc (0 : ℝ) 1) :
    valid (audit p a) ∧ (∀ i, Measurable (audit p a i)) ∧ nominal p (audit p a) = a ∧
    (∀ i μ, law true p i μ → (∫ x, audit p a i x ∂μ) ≤ a i) ∧
    ∀ q, tilt p q → ∀ i, ∃ ν, law false q i ν ∧
      (∫ x, audit p a i x ∂ν) = coin q i (plan p a i) ∧
      (∀ μ, law false q i μ → (∫ x, audit p a i x ∂ν) ≤ ∫ x, audit p a i x ∂μ) ∧
      ∀ r : Rule PairScore, valid r → (∀ j, Measurable (r j)) → nominal p r = a →
        (∫ x, r i x ∂ν) ≤ ∫ x, audit p a i x ∂ν := by
  have b := rangePlan p (h 0)
  have m (i : ℕ) : payoff (audit p a i) := extPay (b i)
  have ep (q : Profile) (i : ℕ) : nominal q (audit p a) i = coin q i (plan p a i) := by
    simp only [nominal,audit,interpolate]
  have z := exactSize p ha (fun k => (h k).2)
  refine ⟨extValid (validPlan p (h 0)),fun i => (m i).1,funext fun i => (ep p i).trans (z i),?_,?_⟩
  · intro i μ hm
    exact le_trans (extBound true _ hm (planOrder p (h 0) i) (b i)) (z i).le
  intro q ht i
  obtain ⟨ν,_,hn,e⟩ := hard false q i
  have eq := (e _ (m i)).trans (ep q i)
  refine ⟨ν,hn,eq,?_,?_⟩
  · intro μ hm
    exact eq.le.trans (extBound false q hm (planOrder p (h 0) i) (b i))
  intro r hr mr he
  exact (e _ ⟨mr i,hr.1 i⟩).le.trans
    ((compareNominal p ha h r hr he q ht i).trans eq.symm.le)

#print axioms optimal
#print axioms fixedTilt

theorem spending (p : Profile) (r : Rule PairScore) (hr : valid r) :
    Monotone (nominal p r) ∧ ∀ i, nominal p r i ∈ Set.Icc (0 : ℝ) 1 := by
  let t : Rule Bool := fun i x => r i (embed x)
  constructor
  · apply monotone_nat_of_le_succ
    intro i
    change coin p i (t i) ≤ coin p (i+1) (t (i+1))
    rw [← carried]
    apply coinLe
    intro x
    have l := hr.2 i (embed (past x)) (endpoint (x 0))
    rw [← embedPush,decomp] at l
    exact l
  intro i
  exact ⟨(constant p i 0).symm.le.trans (coinLe p (fun _ => (hr.1 _ _).1)),
    (coinLe p (fun _ => (hr.1 _ _).2)).trans (constant p i 1).le⟩

-- Two independent bits, a single deadline and two different locations of
-- the raised success probability. The first bit indexes the outer mixture.
def pairPay (p q : ℝ) (f : Bool → Bool → ℝ) : ℝ :=
  mix p (mix q (f false false) (f false true)) (mix q (f true false) (f true true))

def crossed (u v : ℝ) : Prop :=
  ∃ f : Bool → Bool → ℝ, (∀ i j, f i j ∈ Set.Icc (0 : ℝ) 1) ∧
    pairPay (1/2) (1/2) f ≤ 1/2 ∧
    u ≤ pairPay (3/4) (1/2) f ∧ v ≤ pairPay (1/2) (3/4) f

theorem frontier (u v : ℝ) : crossed u v ↔ u ≤ 3/4 ∧ v ≤ 3/4 ∧ u+v ≤ 5/4 := by
  constructor
  · rintro ⟨f,h,l,a,b⟩
    unfold pairPay mix at l a b
    have ff := (h false false).1
    have ft := (h false true).1
    have tf := (h true false).1
    have tt := (h true true).2
    constructor
    · linarith
    constructor <;> linarith
  rintro ⟨a,b,c⟩
  let x := max 0 (4*u-2)
  have l : 0 ≤ x := le_max_left _ _
  have m : 4*u-2 ≤ x := le_max_right _ _
  have h : x ≤ 1 := max_le (by norm_num) (by linarith)
  have w : x ≤ 3-4*v := max_le (by linarith) (by linarith)
  refine ⟨fun i j => if i then (if j then 1 else x) else (if j then 1-x else 0),?_,?_,?_,?_⟩
  · intro i j
    cases i <;> cases j <;> simp <;> (repeat' apply And.intro) <;> linarith
  all_goals simp only [pairPay,mix,Bool.false_eq_true,↓reduceIte]; linarith

#print axioms frontier

end Boundless.Curated.CS_J_FAIR_0028.Online
