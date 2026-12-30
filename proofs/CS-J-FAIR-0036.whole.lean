import Boundless.Problems.Curated.CS_J_FAIR_0036
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp

/- CS-J-FAIR-0036. Bin Huang (@benny108), assisted by OpenAI Codex. -/
noncomputable section
namespace Boundless.Curated.CS_J_FAIR_0036
namespace Proof
open Set
variable {n m g : ℕ} (M : Model n m g)

theorem refPolicy : policy M.ref := ⟨fun x y => (M.refPos x y).le,M.refSum⟩

theorem normPos (f : Table n m) (x : Fin n) : 0 < partition M f x := by
  have h : Nonempty (Fin m) := by
    by_contra! hem
    have e := M.refSum x
    simp at e
  exact Finset.sum_pos (fun y _ => mul_pos (M.refPos x y) (Real.exp_pos _)) Finset.univ_nonempty

theorem tiltedPos (f : Table n m) (x : Fin n) (y : Fin m) : 0 < gibbs M f x y :=
  div_pos (mul_pos (M.refPos x y) (Real.exp_pos _)) (normPos M f x)

theorem tiltedPolicy (f : Table n m) : policy (gibbs M f) := by
  refine ⟨fun x y => (tiltedPos M f x y).le,?_⟩
  intro x
  simp only [gibbs,div_eq_mul_inv,← Finset.sum_mul]
  exact mul_inv_cancel₀ (normPos M f x).ne'

theorem entropyEdge {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) :
    x - y ≤ x * Real.log x - x * Real.log y := by
  rcases hx.eq_or_lt with e|h
  · subst x; simp; exact hy.le
  have a := mul_le_mul_of_nonneg_right (Real.self_sub_one_le_mul_log (div_nonneg hx hy.le)) hy.le
  rw [Real.log_div h.ne' hy.ne',sub_mul,div_mul_cancel₀ _ hy.ne',one_mul,
    mul_right_comm,div_mul_cancel₀ _ hy.ne',mul_sub] at a
  exact a

theorem klNonneg (p q : Table n m) (hp : policy p) (hq : policy q) (pos : ∀ x y, 0 < q x y) :
    0 ≤ kl M p q := by
  apply Finset.sum_nonneg
  intro x _
  apply mul_nonneg (M.promptPos x).le
  have a := Finset.sum_le_sum (s:=Finset.univ) (fun y _ => entropyEdge (hp.1 x y) (pos x y))
  rw [Finset.sum_sub_distrib,hp.2,hq.2,sub_self] at a
  exact a

theorem partitionIdentity (p f : Table n m) (hp : policy p) :
    (∑ x, M.prompt x * Real.log (partition M f x)) =
      expect M p f - kl M p M.ref + kl M p (gibbs M f) := by
  unfold expect kl
  rw [← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro x _
  rw [← mul_sub,← mul_add]
  congr 1
  conv_lhs => rw [← one_mul (Real.log _),← hp.2 x,Finset.sum_mul]
  rw [← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro y _
  rw [gibbs,Real.log_div (mul_pos (M.refPos x y) (Real.exp_pos _)).ne' (normPos M f x).ne',
    Real.log_mul (M.refPos x y).ne' (Real.exp_pos _).ne',Real.log_exp]
  ring

theorem linear (p : Table n m) (η : ℝ) (τ : Option ℝ) (z : Index g → ℝ) :
    expect M p (adjusted M η τ z) =
      η * expect M p (utility M) + ∑ i, z i * expect M p (feature M τ i) := by
  unfold expect adjusted
  simp only [mul_add,Finset.mul_sum,Finset.sum_add_distrib]
  congr 1
  · apply Finset.sum_congr rfl; intro x _
    apply Finset.sum_congr rfl; intro y _
    ring
  · rw [Finset.sum_comm (f:=fun i x => ∑ y, z i * (M.prompt x * (p x y * feature M τ i x y)))]
    refine Finset.sum_congr rfl ?_
    intro x _
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl ?_
    intro i _
    refine Finset.sum_congr rfl ?_
    intro y _
    ring

theorem gap (η ε : ℝ) (τ : Option ℝ) (p : Table n m) (hp : policy p) (z : Index g → ℝ) :
    dual M η ε τ z = objective M η p + residual M η ε τ p z := by
  unfold dual objective residual
  rw [partitionIdentity M p _ hp,linear]
  simp only [slack,mul_add,Finset.sum_add_distrib]
  ring

theorem weak (η ε : ℝ) (τ : Option ℝ) (p : Table n m) (hp : feasible M ε τ p)
    (z : Index g → ℝ) (hz : ∀ i, 0 ≤ z i) :
    objective M η p ≤ dual M η ε τ z := by
  rw [gap M η ε τ p hp.1]
  apply le_add_of_nonneg_right
  exact add_nonneg (klNonneg M p _ hp.1 (tiltedPolicy M _) (tiltedPos M _))
    (Finset.sum_nonneg (fun i _ => mul_nonneg (hz i) (hp.2 i)))

theorem attained (η ε : ℝ) (τ : Option ℝ) (z : Index g → ℝ) :
    ∃ p, policy p ∧ dual M η ε τ z = objective M η p + ∑ i, z i * slack M ε τ p i := by
  let p := gibbs M (adjusted M η τ z)
  have hp : policy p := tiltedPolicy M _
  refine ⟨p,hp,?_⟩
  rw [gap M η ε τ p hp]
  have h : kl M p p = 0 := by simp [kl]
  change _ = _
  simp only [residual,← show p = gibbs M (adjusted M η τ z) from rfl,h,zero_add]
end Proof
end Boundless.Curated.CS_J_FAIR_0036
namespace Boundless.Curated.CS_J_FAIR_0036
namespace Proof
open Set
variable {n m g : ℕ} (M : Model n m g)

def mix (a b : ℝ) (p q : Table n m) : Table n m :=
  fun x y => a*p x y + b*q x y

theorem policyMix {p q : Table n m} (hp : policy p) (hq : policy q) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b=1) : policy (mix a b p q) := by
  refine ⟨fun x y => add_nonneg (mul_nonneg ha (hp.1 x y)) (mul_nonneg hb (hq.1 x y)),?_⟩
  intro x
  simp only [mix,Finset.sum_add_distrib,← Finset.mul_sum,hp.2,hq.2,mul_one,hab]

theorem exMix (p q f : Table n m) (a b : ℝ) :
    expect M (mix a b p q) f = a*expect M p f+b*expect M q f := by
  simp only [expect,mix,add_mul,Finset.sum_add_distrib,mul_add,Finset.mul_sum]
  congr 1 <;> apply Finset.sum_congr rfl <;> intro x _ <;> apply Finset.sum_congr rfl <;> intro y _ <;> ring

theorem slackMix (ε : ℝ) (τ : Option ℝ) (p q : Table n m) (a b : ℝ) (hab : a+b=1) (i : Index g) :
    slack M ε τ (mix a b p q) i = a*slack M ε τ p i + b*slack M ε τ q i := by
  unfold slack; rw [exMix]
  linear_combination -(offset ε τ i) * hab

theorem strictKL {p q : Table n m} (hp : policy p) (hq : policy q) (hne : p ≠ q)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a+b=1) :
    kl M (mix a b p q) M.ref < a*kl M p M.ref + b*kl M q M.ref := by
  have h (x : Fin n) (y : Fin m) := Real.convexOn_mul_log.2
    (show p x y ∈ Ici (0:ℝ) from hp.1 x y) (show q x y ∈ Ici (0:ℝ) from hq.1 x y) ha.le hb.le hab
  have cliff : ∃ x y, p x y ≠ q x y := by
    by_contra! e
    exact hne (funext fun x => funext (e x))
  obtain ⟨x,y,hxy⟩ := cliff
  have ht := Real.strictConvexOn_mul_log.2
    (show p x y ∈ Ici (0:ℝ) from hp.1 x y) (show q x y ∈ Ici (0:ℝ) from hq.1 x y) hxy ha hb hab
  let H := fun (r : Table n m) i j => r i j * Real.log (r i j) - r i j * Real.log (M.ref i j)
  have e (i : Fin n) (j : Fin m) :
      H (mix a b p q) i j ≤ a*H p i j + b*H q i j := by
    have u := h i j
    simp only [smul_eq_mul] at u
    unfold H mix; linarith
  have t : H (mix a b p q) x y < a*H p x y + b*H q x y := by
    simp only [smul_eq_mul] at ht
    unfold H mix; linarith
  have per (i : Fin n) :
      (∑ j, H (mix a b p q) i j) ≤ a*(∑ j, H p i j) + b*(∑ j, H q i j) := by
    rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
    exact Finset.sum_le_sum (fun j _ => e i j)
  have one : (∑ j, H (mix a b p q) x j) < a*(∑ j, H p x j) + b*(∑ j, H q x j) := by
    rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
    exact Finset.sum_lt_sum (fun j _ => e x j) ⟨y,Finset.mem_univ _,t⟩
  unfold kl
  rw [Finset.mul_sum,Finset.mul_sum _ _ b,← Finset.sum_add_distrib]
  apply Finset.sum_lt_sum
  · intro i _
    have := mul_le_mul_of_nonneg_left (per i) (M.promptPos i).le
    unfold H at this
    linarith
  · refine ⟨x,Finset.mem_univ _,?_⟩
    have := mul_lt_mul_of_pos_left one (M.promptPos x)
    unfold H at this; linarith

theorem objMix (η : ℝ) {p q : Table n m} (hp : policy p) (hq : policy q)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b=1) :
    a*objective M η p + b*objective M η q ≤ objective M η (mix a b p q) := by
  rcases ha.eq_or_lt with rfl|ha
  · simp at hab; subst b; simp [show mix 0 1 p q = q by funext x y; simp [mix]]
  rcases hb.eq_or_lt with rfl|hb
  · simp at hab; subst a; simp [show mix 1 0 p q = p by funext x y; simp [mix]]
  by_cases e : p=q
  · subst q
    have u : mix a b p p = p := by funext x y; unfold mix; rw [← add_mul,hab,one_mul]
    rw [u,← add_mul,hab,one_mul]
  unfold objective
  rw [exMix]; linarith [strictKL M hp hq e ha hb hab]

theorem compactPolicy : IsCompact {p : Table n m | policy p} := by
  have closed : IsClosed {p : Table n m | policy p} := by
    unfold policy
    rw [ofPred_and]
    apply IsClosed.inter
    · simp only [ofPred_forall]; apply isClosed_iInter; intro x; apply isClosed_iInter; intro y
      exact isClosed_le continuous_const (by fun_prop)
    · rw [ofPred_forall]
      exact isClosed_iInter (fun x => isClosed_eq (by fun_prop) continuous_const)
  apply IsCompact.of_isClosed_subset (isCompact_Icc (a:=(0:Table n m)) (b:=(fun _ _ => 1))) closed
  intro p hp
  change policy p at hp
  refine ⟨hp.1,?_⟩
  intro x y
  have := Finset.single_le_sum (f:=p x) (fun j _ => hp.1 x j) (Finset.mem_univ y)
  exact this.trans_eq (hp.2 x)

theorem objCont (η : ℝ) : Continuous (objective M η) := by
  have k : Continuous (fun p => kl M p M.ref) := by
    unfold kl
    apply continuous_finsetSum
    intro x _
    apply Continuous.const_mul
    apply continuous_finsetSum
    intro y _
    exact ((Real.continuous_mul_log.comp (show Continuous (fun p : Table n m => p x y) by fun_prop))).sub
      (by fun_prop)
  unfold objective expect
  apply Continuous.sub _ k
  fun_prop

theorem slackCont (ε : ℝ) (τ : Option ℝ) (i : Index g) :
    Continuous (fun p => slack M ε τ p i) := by
  unfold slack expect; fun_prop

theorem best (η ε : ℝ) (τ : Option ℝ) (h : ∃ p, feasible M ε τ p) :
    ∃! p, optimal M η ε τ p := by
  have c : IsCompact {p | feasible M ε τ p} := by
    unfold feasible; rw [ofPred_and,ofPred_forall]
    exact compactPolicy.inter_right (isClosed_iInter (fun i => isClosed_le continuous_const (slackCont M ε τ i)))
  obtain ⟨p,hp,hm⟩ := c.exists_isMaxOn h (objCont M η).continuousOn
  change feasible M ε τ p at hp
  refine ⟨p,⟨hp,fun q hq => hm hq⟩,?_⟩
  intro q hq
  by_contra hne
  have a : (0:ℝ) < 1/2 := by norm_num
  have b : (1:ℝ)/2+1/2 = 1 := by norm_num
  have f : feasible M ε τ (mix (1/2) (1/2) q p) := by
    refine ⟨policyMix hq.1.1 hp.1 a.le a.le b,fun i => ?_⟩
    rw [slackMix M _ _ _ _ _ _ b]
    exact add_nonneg (mul_nonneg a.le (hq.1.2 i)) (mul_nonneg a.le (hp.2 i))
  have x := hq.2 p hp
  have y := hq.2 _ f
  have z := strictKL M hq.1.1 hp.1 hne a a b
  have d : objective M η (mix (1/2) (1/2) q p) ≤ objective M η p := hm f
  unfold objective at x d
  rw [exMix] at d
  linarith
end Proof
end Boundless.Curated.CS_J_FAIR_0036
namespace Boundless.Curated.CS_J_FAIR_0036
namespace Proof
open Set
open scoped Pointwise
variable {n m g : ℕ} (M : Model n m g)
abbrev Vec (g : ℕ) := Option (Index g) → ℝ

def vector (η ε : ℝ) (τ : Option ℝ) (r : ℝ) (p : Table n m) : Vec g
  | none => objective M η p - r
  | some i => slack M ε τ p i

def region (η ε : ℝ) (τ : Option ℝ) (r : ℝ) : Set (Vec g) :=
  {v | ∃ p, policy p ∧ v ≤ vector M η ε τ r p}

theorem closedRegion (η ε : ℝ) (τ : Option ℝ) (r : ℝ) :
    IsClosed (region M η ε τ r) := by
  have c : Continuous (vector M η ε τ r) := by
    apply continuous_pi
    rintro (_|i)
    · exact (objCont M η).sub continuous_const
    · exact slackCont M ε τ i
  have e : region M η ε τ r = (vector M η ε τ r '' {p | policy p}) + Iic 0 := by
    ext v
    rw [Set.mem_add]
    constructor
    · rintro ⟨p,hp,h⟩
      exact ⟨_,⟨p,hp,rfl⟩,v-vector M η ε τ r p,sub_nonpos.mpr h,add_sub_cancel _ _⟩
    · rintro ⟨_,⟨p,hp,rfl⟩,b,hb,rfl⟩
      exact ⟨p,hp,add_le_of_nonpos_right hb⟩
  rw [e]
  exact isClosed_Iic.add_left_of_isCompact (compactPolicy.image c)

theorem convexRegion (η ε : ℝ) (τ : Option ℝ) (r : ℝ) :
    Convex ℝ (region M η ε τ r) := by
  rintro u ⟨p,hp,hu⟩ v ⟨q,hq,hv⟩ a b ha hb hab
  refine ⟨mix a b p q,policyMix hp hq ha hb hab,?_⟩
  intro i
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  apply le_trans (add_le_add (mul_le_mul_of_nonneg_left (hu i) ha) (mul_le_mul_of_nonneg_left (hv i) hb))
  cases i with
  | none =>
    simp only [vector]
    have z := objMix M η hp hq ha hb hab
    have := congrArg (fun x : ℝ => x*r) hab
    linarith
  | some j => simp only [vector,slackMix M ε τ p q a b hab,le_refl]

theorem weights (f : StrongDual ℝ (Vec g)) (u : Vec g) :
    f u = ∑ i, f (Pi.single i 1) * u i := by
  have h : (∑ i, u i • (Pi.single i 1 : Vec g)) = u := by
    funext j
    simp [Finset.sum_apply,Pi.single_apply]
  calc
    f u = f (∑ i, u i • (Pi.single i 1 : Vec g)) := congrArg f h.symm
    _ = _ := by simp only [map_sum,map_smul,smul_eq_mul,mul_comm]

theorem nonneg (η ε : ℝ) (τ : Option ℝ) (r : ℝ)
    (f : StrongDual ℝ (Vec g)) (h : ∀ v ∈ region M η ε τ r, f v < 0)
    (i : Option (Index g)) : 0 ≤ f (Pi.single i 1) := by
  let u := vector M η ε τ r M.ref
  let e : Vec g := Pi.single i 1
  have hu : f u < 0 := h u ⟨M.ref,refPolicy M,le_rfl⟩
  by_contra! he
  change f e < 0 at he
  let t := f u / f e
  have ht : 0 < t := div_pos_of_neg_of_neg hu he
  have v : u-t • e ≤ u := by
    apply sub_le_self
    intro j
    simp only [Pi.smul_apply,smul_eq_mul,e,Pi.single_apply,Pi.zero_apply]
    split <;> simp [ht.le]
  have b := h _ ⟨M.ref,refPolicy M,v⟩
  rw [map_sub,map_smul,smul_eq_mul,show t*f e = f u from div_mul_cancel₀ _ he.ne,sub_self] at b
  exact lt_irrefl _ b

-- A separating weight on the objective can vanish if the constraints are infeasible.
theorem normalize (a b B : ℝ) (ha : 0 ≤ a) (hb : b < 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ x y : ℝ, x ≤ B → a*x+y < b → x+y/c < 0 := by
  by_cases h : 0 < a
  · refine ⟨a,h,?_⟩
    intro x y _ e
    apply (mul_lt_mul_iff_left₀ h).mp
    rw [zero_mul,add_mul,div_mul_cancel₀ _ h.ne']
    linarith
  have z : a=0 := by linarith
  subst a
  let c := -b/(|B|+1)
  have hp : 0 < |B|+1 := by positivity
  have hc : 0 < c := div_pos (by linarith) hp
  refine ⟨c,hc,?_⟩
  intro x y hx hy
  have t := mul_le_mul_of_nonneg_right (hx.trans (le_abs_self B)) hc.le
  have m : c*(|B|+1) = -b := div_mul_cancel₀ _ hp.ne'
  apply (mul_lt_mul_iff_left₀ hc).mp
  rw [zero_mul,add_mul,div_mul_cancel₀ _ hc.ne']
  linarith


theorem converse (η ε : ℝ) (τ : Option ℝ) (r : ℝ)
    (no : ¬ ∃ p, feasible M ε τ p ∧ r ≤ objective M η p) :
    ∃ z : Index g → ℝ, (∀ i, 0 ≤ z i) ∧ dual M η ε τ z < r := by
  have out : (0:Vec g) ∉ region M η ε τ r := by
    rintro ⟨p,hp,h⟩
    exact no ⟨p,⟨hp,fun i => h (some i)⟩,sub_nonneg.mp (h none)⟩
  obtain ⟨f,u,sep,hu⟩ := geometric_hahn_banach_closed_point
    (convexRegion M η ε τ r) (closedRegion M η ε τ r) out
  rw [map_zero] at hu
  have sign := nonneg M η ε τ r f (fun v hv => (sep v hv).trans hu)
  obtain ⟨B,hB⟩ := compactPolicy.bddAbove_image (objCont M η).continuousOn
  obtain ⟨c,hc,cut⟩ := normalize _ _ (B-r) (sign none) hu
  let z := fun i : Index g => f (Pi.single (some i) 1)/c
  refine ⟨z,fun i => div_nonneg (sign _) hc.le,?_⟩
  obtain ⟨p,hp,he⟩ := attained M η ε τ z
  have t := sep (vector M η ε τ r p) ⟨p,hp,le_rfl⟩
  rw [weights,Fintype.sum_option] at t
  simp only [vector] at t
  have b : objective M η p ≤ B := hB ⟨p,hp,rfl⟩
  have v := cut _ _ (show objective M η p - r ≤ B-r by linarith) t
  have eq : (∑ i, z i * slack M ε τ p i) =
      (∑ i, f (Pi.single (some i) 1) * slack M ε τ p i)/c := by
    simp only [z,div_eq_mul_inv,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [he,eq]
  linarith

theorem threshold (η ε : ℝ) (τ : Option ℝ) (r : ℝ) :
    (∃ p, feasible M ε τ p ∧ r ≤ objective M η p) ↔
      ∀ z : Index g → ℝ, (∀ i, 0 ≤ z i) → r ≤ dual M η ε τ z := by
  constructor
  · rintro ⟨p,hp,h⟩ z hz
    exact h.trans (weak M η ε τ p hp z hz)
  · intro h
    by_contra bad
    obtain ⟨z,hz,lt⟩ := converse M η ε τ r bad
    exact (h z hz).not_gt lt

theorem characterization (η ε : ℝ) (τ : Option ℝ) (p : Table n m) (hp : feasible M ε τ p) :
    optimal M η ε τ p ↔ ∀ t : ℝ, 0 < t → ∃ z : Index g → ℝ,
      (∀ i, 0 ≤ z i) ∧ residual M η ε τ p z < t := by
  constructor
  · intro h t ht
    have no : ¬ ∃ q, feasible M ε τ q ∧ objective M η p + t ≤ objective M η q := by
      rintro ⟨q,hq,u⟩
      linarith [h.2 q hq]
    obtain ⟨z,hz,lt⟩ := converse M η ε τ _ no
    rw [gap M η ε τ p hp.1] at lt
    exact ⟨z,hz,by linarith⟩
  · intro h
    refine ⟨hp,?_⟩
    intro q hq
    apply le_of_forall_pos_le_add
    intro t ht
    obtain ⟨z,hz,u⟩ := h t ht
    have b := weak M η ε τ q hq z hz
    rw [gap M η ε τ p hp.1] at b
    linarith

end Proof
end Boundless.Curated.CS_J_FAIR_0036
open Boundless.Curated.CS_J_FAIR_0036
theorem BR.solution : Boundless.Curated.CS_J_FAIR_0036.OpenProblem := by
  intro n m g _ _ _ M η ε _ _ τ
  exact ⟨Proof.threshold M η ε τ,Proof.best M η ε τ,Proof.characterization M η ε τ⟩
#print axioms BR.solution
