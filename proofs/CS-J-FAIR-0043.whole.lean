import Boundless.Problems.Curated.CS_J_FAIR_0043
import Mathlib.Analysis.Convex.Radon
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/- CS-J-FAIR-0043. Bin Huang (@benny108), assisted by OpenAI Codex. -/
noncomputable section
namespace Boundless.Curated.CS_J_FAIR_0043.Proof
open Set
open scoped Pointwise
variable {W S T G Y O I U : Type} {m : ℕ} [Fintype S]

def score (k r : Kernel S m) := ∑ s, ∑ h, k s h * r s h

def pure (f : S → Model m) : Kernel S m := fun s h => if f s = h then 1 else 0

omit [Fintype S] in
theorem pureValid (f : S → Model m) : valid (pure f) := by
  constructor
  · intro s h; unfold pure; split <;> norm_num
  intro s; simp [pure]

theorem pureScore (f : S → Model m) (r : Kernel S m) :
    score (pure f) r = ∑ s, r s (f s) := by simp [pure,score]

omit [Fintype S] in
theorem simplexCompact : IsCompact {k : Kernel S m | valid k} := by
  have closed : IsClosed {k : Kernel S m | valid k} := by
    unfold valid
    rw [ofPred_and]
    apply IsClosed.inter
    · simp only [ofPred_forall]
      exact isClosed_iInter fun s => isClosed_iInter fun h =>
        isClosed_le continuous_const (by fun_prop)
    rw [ofPred_forall]
    exact isClosed_iInter fun s => isClosed_eq (by fun_prop) continuous_const
  apply IsCompact.of_isClosed_subset (isCompact_Icc (a:=(0 : Kernel S m)) (b:=1)) closed
  intro k hk
  change valid k at hk
  refine ⟨hk.1,?_⟩
  intro s h
  exact (Finset.single_le_sum (f:=k s) (fun j _ => hk.1 s j) (Finset.mem_univ h)).trans_eq (hk.2 s)

omit [Fintype S] in
theorem simplexConvex : Convex ℝ {k : Kernel S m | valid k} := by
  rintro k ⟨hk,sk⟩ l ⟨hl,sl⟩ a b ha hb eq
  constructor
  · intro s h; exact add_nonneg (mul_nonneg ha (hk s h)) (mul_nonneg hb (hl s h))
  intro s
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_add_distrib,
    ← Finset.mul_sum,sk,sl,mul_one,eq]

theorem mixScore (k l r : Kernel S m) (a b : ℝ) :
    score (a • k + b • l) r = a * score k r + b * score l r := by
  simp only [score,Pi.add_apply,Pi.smul_apply,smul_eq_mul,add_mul,
    mul_assoc,Finset.sum_add_distrib,Finset.mul_sum]

theorem scoreCont (r : Kernel S m) : Continuous (fun k => score k r) := by
  unfold score
  fun_prop

def feasible (A : U → Kernel S m) : Prop :=
  ∃ k, valid k ∧ ∀ u, score k (A u) ≤ 0

def proj (k : Kernel S m) (v : S × Fin m) := k v.1 (some v.2)

omit [Fintype S] in
theorem recover {k l : Kernel S m} (hk : valid k) (hl : valid l)
    (e : proj k = proj l) : k = l := by
  have eq (s : S) (h : Fin m) : k s (some h) = l s (some h) := congrFun e (s,h)
  funext s h
  cases h with
  | some i => exact eq s i
  | none =>
    have v := (hk.2 s).trans (hl.2 s).symm
    simp only [Model,Fintype.sum_option,eq] at v
    exact add_right_cancel v

def face (r : Kernel S m) := proj '' {k | valid k ∧ score k r ≤ 0}

theorem compactFace (r : Kernel S m) : IsCompact (face r) := by
  have c : Continuous (proj (S:=S) (m:=m)) := by unfold proj; fun_prop
  exact (simplexCompact.inter_right (isClosed_le (scoreCont r) continuous_const)).image c

theorem convexFace (r : Kernel S m) : Convex ℝ (face r) := by
  rintro _ ⟨k,⟨hk,ek⟩,rfl⟩ _ ⟨l,⟨hl,el⟩,rfl⟩ a b ha hb eq
  refine ⟨a • k + b • l,⟨simplexConvex hk hl ha hb eq,?_⟩,rfl⟩
  rw [mixScore]
  exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos ha ek) (mul_nonpos_of_nonneg_of_nonpos hb el)

theorem small (A : U → Kernel S m) (hn : ¬ feasible A) :
    ∃ J : Finset U, J.card ≤ Fintype.card S * m + 1 ∧ ¬ feasible (fun u : J => A u.val) := by
  classical
  by_contra! h
  have inter : (⋂ u, face (A u)).Nonempty := by
    apply Convex.helly_theorem_compact' (𝕜:=ℝ) (fun u => convexFace _) (fun u => compactFace _)
    intro J hj
    simp only [Module.finrank_pi,Fintype.card_prod,Fintype.card_fin] at hj
    obtain ⟨k,hk,e⟩ := h J hj
    exact ⟨proj k,mem_iInter₂.mpr fun u hu => ⟨k,⟨hk,e ⟨u,hu⟩⟩,rfl⟩⟩
  apply hn
  obtain ⟨v,hv⟩ := inter
  by_cases hu : Nonempty U
  · obtain ⟨k,⟨hk,_⟩,rfl⟩ := mem_iInter.mp hv (Classical.arbitrary U)
    refine ⟨k,hk,?_⟩
    intro u
    obtain ⟨l,⟨hl,e⟩,eq⟩ := mem_iInter.mp hv u
    rwa [← recover hl hk eq]
  exact ⟨_,pureValid (fun _ => none),fun u => (hu ⟨u⟩).elim⟩

end Boundless.Curated.CS_J_FAIR_0043.Proof

namespace Boundless.Curated.CS_J_FAIR_0043.Proof
open Set
open scoped Pointwise
variable {W S T G Y O I U : Type} {m : ℕ} [Fintype S]

variable [Fintype I] (A : I → Kernel S m)

def vector (k : Kernel S m) (i : I) := score k (A i)
def upper : Set (I → ℝ) := {v | ∃ k, valid k ∧ vector A k ≤ v}

omit [Fintype I] in
theorem closedUpper : IsClosed (upper A) := by
  have eq : upper A = (vector A '' {k | valid k}) + Ici 0 := by
    ext v
    rw [Set.mem_add]
    constructor
    · rintro ⟨x,hx,h⟩
      exact ⟨_,⟨x,hx,rfl⟩,v-vector A x,sub_nonneg.mpr h,add_sub_cancel _ _⟩
    · rintro ⟨_,⟨x,hx,rfl⟩,c,hc,rfl⟩
      exact ⟨x,hx,le_add_of_nonneg_right hc⟩
  rw [eq]
  exact isClosed_Ici.add_left_of_isCompact
    (simplexCompact.image (continuous_pi fun i => scoreCont (A i)))

omit [Fintype I] in
theorem convexUpper : Convex ℝ (upper A) := by
  rintro _ ⟨x,hx,ux⟩ _ ⟨y,hy,uy⟩ a b ha hb eq
  refine ⟨a • x + b • y,simplexConvex hx hy ha hb eq,?_⟩
  intro i
  rw [vector,mixScore]
  exact add_le_add (mul_le_mul_of_nonneg_left (ux i) ha) (mul_le_mul_of_nonneg_left (uy i) hb)

theorem expansion [DecidableEq I] (f : StrongDual ℝ (I → ℝ)) (x : I → ℝ) :
    f x = ∑ t, f (Pi.single t 1) * x t := by
  have e : (∑ t, x t • (Pi.single t 1 : I → ℝ)) = x := by
    funext t
    simp [Finset.sum_apply,Pi.single_apply]
  calc
    f x = f (∑ t, x t • (Pi.single t 1 : I → ℝ)) := congrArg f e.symm
    _ = _ := by simp only [map_sum,map_smul,smul_eq_mul,mul_comm]

theorem separate (hn : ¬ feasible A) :
    ∃ a : I → ℝ, (∀ i, 0 ≤ a i) ∧ (∑ i, a i) = 1 ∧
      ∀ k, valid k → 0 < ∑ i, a i * score k (A i) := by
  classical
  have out : (0 : I → ℝ) ∉ upper A := fun e => hn e
  obtain ⟨f,u,hb,sep⟩ := geometric_hahn_banach_point_closed
    (convexUpper A) (closedUpper A) out
  rw [map_zero] at hb
  let y := vector A (pure fun _ => none)
  have h := sep y ⟨_,pureValid _,le_rfl⟩
  let w := fun i => f (Pi.single i 1)
  have sign (i : I) : 0 ≤ w i := by
    let e : I → ℝ := Pi.single i 1
    by_contra! he
    change f e < 0 at he
    let t := (u-f y)/f e
    have ht : 0 < t := div_pos_of_neg_of_neg (sub_neg.mpr h) he
    have v : y ≤ y + t • e := by
      apply le_add_of_nonneg_right
      intro j
      simp only [Pi.smul_apply,smul_eq_mul,e,Pi.single_apply,Pi.zero_apply]
      split <;> simp [ht.le]
    have k := sep _ ⟨_,pureValid _,v⟩
    rw [map_add,map_smul,smul_eq_mul,show t*f e = u-f y from div_mul_cancel₀ _ he.ne] at k
    linarith
  have pos : 0 < ∑ i, w i := by
    refine Finset.sum_pos' (fun i _ => sign i) ?_
    by_contra! he
    have zero (i : I) : w i = 0 := le_antisymm (he i (Finset.mem_univ i)) (sign i)
    have bad := hb.trans h
    rw [expansion] at bad
    change 0 < ∑ i, w i * y i at bad
    simp [zero] at bad
  refine ⟨fun i => w i / ∑ j, w j,fun i => div_nonneg (sign i) pos.le,?_,?_⟩
  · simp only [div_eq_mul_inv,← Finset.sum_mul,mul_inv_cancel₀ pos.ne']
  intro k hk
  have p := hb.trans (sep (vector A k) ⟨k,hk,le_rfl⟩)
  rw [expansion] at p
  simp only [div_mul_eq_mul_div]; simp only [div_eq_mul_inv,← Finset.sum_mul]
  exact mul_pos p (inv_pos.mpr pos)

end Boundless.Curated.CS_J_FAIR_0043.Proof

namespace Boundless.Curated.CS_J_FAIR_0043.Proof
open Set
open scoped Pointwise
variable {W S T G Y O I U : Type} {m : ℕ} [Fintype S]

variable [Fintype I] (A : I → Kernel S m) (a : I → ℝ)

def cell (s : S) (h : Model m) := ∑ i, a i * A i s h
def bayes := ∑ s, Finset.univ.inf' Finset.univ_nonempty (cell A a s)

theorem exchange (k : Kernel S m) :
    (∑ i, a i * score k (A i)) = score k (cell A a) := by
  simp only [score,cell,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s _
  rw [Finset.sum_comm]
  simp only [mul_left_comm]

theorem response :
    (∀ k : Kernel S m, valid k → bayes A a ≤ ∑ i, a i * score k (A i)) ∧
    ∃ f : S → Model m, bayes A a = ∑ i, a i * score (pure f) (A i) := by
  constructor
  · intro k ok
    rw [exchange]
    apply Finset.sum_le_sum
    intro s _
    let v := Finset.univ.inf' Finset.univ_nonempty (cell A a s)
    calc
      v = ∑ h, k s h * v := by rw [← Finset.sum_mul,ok.2,one_mul]
      _ ≤ _ := Finset.sum_le_sum fun h _ => mul_le_mul_of_nonneg_left
        (Finset.inf'_le _ (Finset.mem_univ h)) (ok.1 _ _)
  choose f _ e using fun s => Finset.exists_mem_eq_inf' Finset.univ_nonempty (cell A a s)
  exact ⟨f,by rw [exchange,pureScore]; exact Finset.sum_congr rfl fun s _ => e s⟩

theorem certificate (B : U → Kernel S m) :
    (¬ feasible B) ↔
    ∃ (J : Type) (_ : Fintype J) (u : J → U) (p : J → ℝ),
      Fintype.card J ≤ Fintype.card S * m + 1 ∧
      (∀ j, 0 ≤ p j) ∧ (∑ j, p j) = 1 ∧ 0 < bayes (fun j => B (u j)) p := by
  constructor
  · intro hn
    obtain ⟨J,bound,no⟩ := small B hn
    let F := fun j : J => B j.val
    obtain ⟨p,hp,sp,e⟩ := separate F no
    obtain ⟨f,eq⟩ := (response F p).2
    exact ⟨J,inferInstance,Subtype.val,p,by simpa using bound,hp,sp,
      (e _ (pureValid f)).trans_eq eq.symm⟩
  rintro ⟨J,_,u,p,_,hp,_,gt⟩ ⟨k,hk,ok⟩
  exact gt.not_ge (((response (fun j => B (u j)) p).1 k hk).trans
    (Finset.sum_nonpos fun i _ => mul_nonpos_of_nonneg_of_nonpos (hp i) (ok _)))

end Boundless.Curated.CS_J_FAIR_0043.Proof

namespace Boundless.Curated.CS_J_FAIR_0043.Proof
open Set
open scoped Pointwise
variable {W S T G Y O I U : Type} {m : ℕ} [Fintype S]

variable (P : Problem W S T G Y O m)

theorem adjust (w : W) (k : Kernel S m) (hk : valid k) (f : Kernel S m) (c : ℝ) :
    score k (fun s h => P.prob w s * (f s h - c)) = avg P w k f - c := by
  have e (s : S) : ∑ h, k s h * (P.prob w s * c) = P.prob w s * c := by
    rw [← Finset.sum_mul,hk.2,one_mul]
  simp only [score,avg,mul_sub,Finset.sum_sub_distrib,e,← Finset.sum_mul,P.total,one_mul]

variable [Fintype O] [DecidableEq O]

def part (w : W) (t : T) (k : Kernel S m) (o : O) (c : Contrast G Y) :=
  avg P w k fun s h => if P.report s h = o then gap P w t c h else 0

theorem gather (w : W) (t : T) (k : Kernel S m) (f : O → Contrast G Y) :
    (∑ o, part P w t k o (f o)) =
      avg P w k (fun s h => gap P w t (f (P.report s h)) h) := by
  unfold part avg
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro h _
  simp [mul_ite]

variable [Fintype G] [Nonempty G] [Fintype Y] [Nonempty Y]

theorem allReports (w : W) (t : T) (k : Kernel S m) (r : ℝ) :
    disparity P w t k ≤ r ↔
    ∀ f : O → Contrast G Y, avg P w k (fun s h => gap P w t (f (P.report s h)) h) ≤ r := by
  constructor
  · intro h f
    rw [← gather]
    exact (Finset.sum_le_sum fun o _ => Finset.le_sup' (part P w t k o)
      (Finset.mem_univ (f o))).trans h
  intro h
  choose f _ e using fun o => Finset.exists_mem_eq_sup' Finset.univ_nonempty (part P w t k o)
  have v := h f
  rw [← gather] at v
  exact (Finset.sum_congr rfl fun o _ => e o).le.trans v

theorem connection (b : Budget T) : reachable P b ↔ feasible (excess P b) := by
  have e (w : W) (t : T) (k : Kernel S m) (hk : valid k) :
      score k (excess P b (w,t,none)) = avg P w k (fun _ => P.err w t) - b (t,false) :=
    adjust P w k hk (fun _ => P.err w t) _
  have d (w : W) (t : T) (k : Kernel S m) (hk : valid k) (f : O → Contrast G Y) :
      score k (excess P b (w,t,some f)) =
        avg P w k (fun s h => gap P w t (f (P.report s h)) h) - b (t,true) :=
    adjust P w k hk (fun s h => gap P w t (f (P.report s h)) h) _
  constructor
  · rintro ⟨k,hk,r⟩
    refine ⟨k,hk,?_⟩
    rintro ⟨w,t,(_|f)⟩
    · rw [e w t k hk]
      exact sub_nonpos.mpr (r w t).1
    rw [d w t k hk]
    exact sub_nonpos.mpr ((allReports P w t k _).mp (r w t).2 f)
  rintro ⟨k,hk,r⟩
  refine ⟨k,hk,fun w t => ⟨?_,(allReports P w t k _).mpr ?_⟩⟩
  · have a := r (w,t,none)
    rw [e w t k hk] at a
    exact sub_nonpos.mp a
  intro f
  have a := r (w,t,some f)
  rw [d w t k hk] at a
  exact sub_nonpos.mp a

theorem reach (b : Budget T) : reachable P b ↔ ¬ obstructed P b := by
  rw [connection]
  exact (not_not.symm.trans (not_congr (certificate (excess P b))))

theorem frontier (b : Budget T) :
    efficient P b ↔ ¬ obstructed P b ∧ ∀ b' : Budget T, b' < b → obstructed P b' := by
  constructor
  · rintro ⟨h,e⟩
    refine ⟨(reach P b).mp h,?_⟩
    intro b' l
    by_contra no
    exact l.not_ge (e b' l.le ((reach P b').mpr no))
  rintro ⟨h,e⟩
  refine ⟨(reach P b).mpr h,?_⟩
  intro b' l f
  by_contra no
  exact (reach P b').mp f (e b' (lt_of_le_not_ge l no))

end Boundless.Curated.CS_J_FAIR_0043.Proof

namespace Boundless.Curated.CS_J_FAIR_0043.Proof
open Set
open scoped Pointwise
variable {W S T G Y O I U : Type} {m : ℕ} [Fintype S]

namespace Tight
abbrev World (n m : ℕ) := Option (Fin n × Fin m)
variable {n : ℕ}

def budget (n : ℕ) : Budget Bool := fun u =>
  if u.1 then (if u.2 then 0 else 1 - (n : ℝ)⁻¹) else 0

def mass (w : World n m) (s : Fin n) : ℝ :=
  match w with
  | none => (n : ℝ)⁻¹
  | some (i,_) => if i = s then 1 else 0

def hit (w : World n m) (t g : Bool) (h : Model m) : ℝ :=
  match w with
  | none => 0
  | some (_,j) => if t = false ∧ g = true ∧ h = some j then 1 else 0

def exampleP (hn : 0 < n) (m : ℕ) : Problem (World n m) (Fin n) Bool Bool Unit Unit m where
  prob := mass
  nonneg := by
    rintro (_|⟨i,j⟩) s
    · simp [mass]
    simp [mass]; split <;> norm_num
  total := by
    rintro (_|⟨i,j⟩)
    · have v : (n : ℝ) ≠ 0 := by positivity
      simp [mass,v]
    simp [mass]
  err := fun w t h => if w = none ∧ t = true ∧ h = none then 1 else 0
  errRange := by intros; split <;> norm_num
  rate := fun w t _ g h => hit w t g h
  rateRange := by
    rintro (_|⟨i,j⟩) t y g h
    · simp [hit]
    simp only [hit]; split <;> norm_num
  report := fun _ _ => ()

def meets (hn : 0 < n) (k : Kernel (Fin n) m) (w : World n m) : Prop :=
  ∀ t, avg (exampleP hn m) w k (fun _ => (exampleP hn m).err w t) ≤ budget n (t,false) ∧
    disparity (exampleP hn m) w t k ≤ budget n (t,true)

theorem atSite (hn : 0 < n) (k : Kernel (Fin n) m) (i : Fin n) (j : Fin m) :
    meets hn k (some (i,j)) ↔ k i (some j) ≤ 0 ∧ 0 ≤ k i (some j) := by
  have h : (n : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hn)
  constructor
  · intro e
    have b := (allReports _ _ _ _ _).mp (e false).2
    constructor
    · simpa [avg,gap,exampleP,mass,hit,budget,mul_ite] using b (fun _ => ((),true,false))
    simpa [avg,gap,exampleP,mass,hit,budget,mul_ite] using b (fun _ => ((),false,true))
  rintro ⟨l,u⟩ t
  constructor
  · cases t <;> simp [avg,exampleP,budget,sub_nonneg,h]
  apply (allReports _ _ _ _ _).mpr
  intro f
  have eq := le_antisymm l u
  cases t <;> cases a : (f ()).2.1 <;> cases b : (f ()).2.2 <;>
    simp [avg,gap,exampleP,mass,hit,budget,mul_ite,a,b,eq]

theorem atBase (hn : 0 < n) (k : Kernel (Fin n) m) :
    meets hn k none ↔ (∑ s, k s none * (n : ℝ)⁻¹) ≤ 1 - (n : ℝ)⁻¹ := by
  constructor
  · intro e
    simpa [avg,exampleP,mass,budget,mul_ite] using (e true).1
  intro h t
  constructor
  · cases t <;> simp [avg,exampleP,mass,budget,mul_ite,h]
  apply (allReports _ _ _ _ _).mpr
  intro f
  cases t <;> simp [avg,gap,exampleP,hit,budget]

end Tight

end Boundless.Curated.CS_J_FAIR_0043.Proof

namespace Boundless.Curated.CS_J_FAIR_0043.Proof
open Set
open scoped Pointwise
variable {W S T G Y O I U : Type} {m : ℕ} [Fintype S]

namespace Tight
variable {n : ℕ}

theorem impossible (hn : 0 < n) (m : ℕ) : ¬ reachable (exampleP hn m) (budget n) := by
  rintro ⟨k,hk,h⟩
  have z (s : Fin n) (j : Fin m) : k s (some j) = 0 := by
    have e := (atSite hn k s j).mp (h _)
    exact le_antisymm e.1 e.2
  have d (s : Fin n) : k s none = 1 := by
    simpa [Model,Fintype.sum_option,z] using hk.2 s
  have b := (atBase hn k).mp (h none)
  have pos : 0 < (n : ℝ) := by exact_mod_cast hn
  simp [d,pos.ne'] at b
  linarith [inv_pos.mpr pos]

theorem omitOne (hn : 0 < n) (w : World n m) :
    ∃ k : Kernel (Fin n) m, valid k ∧ ∀ v, v ≠ w → meets hn k v := by
  cases w with
  | none =>
    refine ⟨_,pureValid (fun _ => none),?_⟩
    rintro (_|⟨i,j⟩) h
    · exact (h rfl).elim
    rw [atSite]; simp [pure]
  | some e =>
    obtain ⟨i,j⟩ := e
    let f := fun s : Fin n => if i = s then some j else none
    refine ⟨_,pureValid f,?_⟩
    rintro (_|⟨a,b⟩) h
    · rw [atBase]
      have e (s : Fin n) : pure f s none = 1 - if i = s then 1 else 0 := by
        by_cases l : i = s <;> simp [pure,f,l]
      have pos : (n : ℝ) ≠ 0 := by positivity
      simp [e,sub_mul,Finset.sum_sub_distrib,pos,ite_mul]
    rw [atSite]
    have e : f a ≠ some b := by
      by_cases u : i = a
      · subst a
        simp [f]
        intro z; subst b; exact h rfl
      simp [f,u]
    simp [pure,e]

theorem sharp (hn : 0 < n) (m : ℕ) :
    ∃ (P : Problem (World n m) (Fin n) Bool Bool Unit Unit m) (b : Budget Bool),
      ¬ reachable P b ∧
      ∀ (I : Type) [Fintype I] (v : I → World n m), Fintype.card I < n * m + 1 →
        ∃ k : Kernel (Fin n) m, valid k ∧ ∀ i t,
          avg P (v i) k (fun _ => P.err (v i) t) ≤ b (t,false) ∧
          disparity P (v i) t k ≤ b (t,true) := by
  refine ⟨exampleP hn m,budget n,impossible hn m,?_⟩
  intro I _ v size
  have e : ¬ Function.Surjective v := by
    intro h
    have l := Fintype.card_le_of_surjective v h
    simp only [World,Fintype.card_option,Fintype.card_prod,Fintype.card_fin] at l
    exact size.not_ge l
  unfold Function.Surjective at e
  push Not at e
  obtain ⟨w,hw⟩ := e
  obtain ⟨k,hk,h⟩ := omitOne hn w
  exact ⟨k,hk,fun i => h _ (hw i)⟩

end Tight

end Boundless.Curated.CS_J_FAIR_0043.Proof

open Boundless.Curated.CS_J_FAIR_0043
theorem BR.solution : Boundless.Curated.CS_J_FAIR_0043.OpenProblem := by
  constructor
  · intro W S T G Y O _ _ _ _ _ _ _ _ _ _ m P b
    exact ⟨Proof.reach P b,Proof.frontier P b⟩
  · intro n hn m
    exact Proof.Tight.sharp hn m
#print axioms BR.solution
