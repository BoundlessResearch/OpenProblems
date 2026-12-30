import Boundless.Problems.Curated.CS_J_FAIR_0041

noncomputable section
/- Fair OP-B3. Bin Huang (@benny108), assisted by OpenAI Codex. -/
namespace Boundless.Curated.CS_J_FAIR_0041
namespace Data
open Set
open scoped Pointwise
variable {V R I : Type} [Fintype V] [Fintype R] [Fintype I] (A : Data V R I)

def upper : Set (I → ℝ) := {b | ∃ x ∈ Icc (0 : V → ℝ) 1, A.costs x ≤ b}

omit [Fintype I] in
theorem cont (i : I) : Continuous (fun x => A.costs x i) := by
  apply continuous_finsetSum
  intro r _
  have c : Continuous (fun x => A.res x r) := (A.lin r).continuous_of_finiteDimensional.sub continuous_const
  exact continuous_const.mul (c.pow 2)

omit [Fintype I] in
theorem closedUpper : IsClosed A.upper := by
  have eq : A.upper = (A.costs '' Icc 0 1) + Ici 0 := by
    ext b
    rw [Set.mem_add]
    constructor
    · rintro ⟨x,hx,h⟩
      exact ⟨_,⟨x,hx,rfl⟩,b-A.costs x,sub_nonneg.mpr h,add_sub_cancel _ _⟩
    · rintro ⟨_,⟨x,hx,rfl⟩,c,hc,rfl⟩
      exact ⟨x,hx,le_add_of_nonneg_right hc⟩
  rw [eq]
  exact isClosed_Ici.add_left_of_isCompact (isCompact_Icc.image (continuous_pi (A.cont)))

theorem sqMix (a b u v : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a+b=1) :
    (a*u+b*v)^2 ≤ a*u^2+b*v^2 := by
  have e : a*u^2+b*v^2-(a*u+b*v)^2 = a*b*(u-v)^2 := by
    rw [show b=1-a by linarith]
    ring
  exact sub_nonneg.mp (e.symm ▸ mul_nonneg (mul_nonneg ha hb) (sq_nonneg _))

omit [Fintype V] [Fintype I] in
theorem convexUpper (hc : ∀ i r, 0 ≤ A.coeff i r) : Convex ℝ A.upper := by
  rintro _ ⟨x,hx,ux⟩ _ ⟨y,hy,uy⟩ a b ha hb h
  refine ⟨a • x + b • y,convex_Icc _ _ hx hy ha hb h,?_⟩
  intro i
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left (ux i) ha)
    (mul_le_mul_of_nonneg_left (uy i) hb))
  unfold costs
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro r _
  have e : A.res (a • x + b • y) r = a*A.res x r + b*A.res y r := by
    simp only [res,map_add,map_smul,smul_eq_mul]
    rw [show b=1-a by linarith]
    ring
  rw [e]
  linarith [mul_le_mul_of_nonneg_left (sqMix a b (A.res x r) (A.res y r) ha hb h) (hc i r)]

theorem expand {T : Type} [Fintype T] [DecidableEq T]
    (f : (T → ℝ) →ₗ[ℝ] ℝ) (x : T → ℝ) :
    f x = ∑ t, f (Pi.single t 1) * x t := by
  have e : (∑ t, x t • (Pi.single t 1 : T → ℝ)) = x := by
    funext t
    simp [Finset.sum_apply,Pi.single_apply]
  calc
    f x = f (∑ t, x t • (Pi.single t 1 : T → ℝ)) := congrArg f e.symm
    _ = _ := by simp only [map_sum,map_smul,smul_eq_mul,mul_comm]

theorem separate (hc : ∀ i r, 0 ≤ A.coeff i r) (b : I → ℝ) (hn : b ∉ A.upper) :
    ∃ z : I → ℝ, (∀ i, 0 ≤ z i) ∧ ∀ x ∈ Icc (0 : V → ℝ) 1,
      (∑ i, z i * b i) < ∑ i, z i * A.costs x i := by
  classical
  obtain ⟨f,u,hb,sep⟩ := geometric_hahn_banach_point_closed
    (A.convexUpper hc) A.closedUpper hn
  refine ⟨fun i => f (Pi.single i 1),?_,?_⟩
  · intro i
    let e : I → ℝ := Pi.single i 1
    let y := A.costs 0
    have h0 : (0 : V → ℝ) ∈ Icc 0 1 := ⟨le_rfl,zero_le_one⟩
    have h := sep y ⟨0,h0,le_rfl⟩
    by_contra! he
    change f e < 0 at he
    let t := (u-f y)/f e
    have ht : 0 < t := div_pos_of_neg_of_neg (sub_neg.mpr h) he
    have m : y ≤ y + t • e := by
      apply le_add_of_nonneg_right
      intro j
      simp only [Pi.smul_apply,smul_eq_mul,e,Pi.single_apply,Pi.zero_apply]
      split <;> simp [ht.le]
    have k := sep _ ⟨0,h0,m⟩
    rw [map_add,map_smul,smul_eq_mul,show t*f e = u-f y from div_mul_cancel₀ _ he.ne] at k
    linarith
  intro x hx
  have h := hb.trans (sep (A.costs x) ⟨x,hx,le_rfl⟩)
  change f.toLinearMap b < f.toLinearMap (A.costs x) at h
  rw [expand,expand f.toLinearMap (A.costs x)] at h
  exact h

end Data
end Boundless.Curated.CS_J_FAIR_0041

namespace Boundless.Curated.CS_J_FAIR_0041
namespace Data
open Set
open scoped Pointwise
variable {V R I : Type} [Fintype V] [Fintype R] [Fintype I] (A : Data V R I)

def risk (z : I → ℝ) (x : V → ℝ) := ∑ i, z i * A.costs x i

def tangent (z : I → ℝ) (s : R → ℝ) (x : V → ℝ) :=
  ∑ i, z i * ∑ r, A.coeff i r * (2*s r*A.res x r - (s r)^2)

omit [Fintype V] in
theorem below (hc : ∀ i r, 0 ≤ A.coeff i r) (z : I → ℝ) (hz : ∀ i, 0 ≤ z i)
    (s : R → ℝ) (x : V → ℝ) : A.tangent z s x ≤ A.risk z x := by
  apply Finset.sum_le_sum
  intro i _
  apply mul_le_mul_of_nonneg_left _ (hz i)
  apply Finset.sum_le_sum
  intro r _
  apply mul_le_mul_of_nonneg_left _ (hc i r)
  nlinarith [sq_nonneg (A.res x r - s r)]

omit [Fintype V] in
theorem segment (z : I → ℝ) (x y : V → ℝ) (t : ℝ) :
    A.risk z ((1-t) • x + t • y) =
      (1-t)*A.risk z x + t*A.tangent z (A.res x) y +
      t^2*(A.risk z y - A.tangent z (A.res x) y) := by
  unfold risk costs tangent
  simp only [Finset.mul_sum,← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro r _
  simp only [res,map_add,map_smul,smul_eq_mul]
  ring

theorem firstOrder (u v w : ℝ)
    (h : ∀ t : ℝ, 0 < t → t ≤ 1 → u ≤ (1-t)*u + t*v + t^2*w) : u ≤ v := by
  apply le_of_forall_pos_le_add
  intro ε he
  have den : 0 < |w| + ε := by positivity
  let t := ε / (|w| + ε)
  have ht : 0 < t := div_pos he den
  have hu : t ≤ 1 := (div_le_one den).mpr (le_add_of_nonneg_left (abs_nonneg w))
  have eq : t * (|w| + ε) = ε := div_mul_cancel₀ _ den.ne'
  have b : t*w ≤ ε := (mul_le_mul_of_nonneg_left
    ((le_abs_self w).trans (le_add_of_nonneg_right he.le)) ht.le).trans_eq eq
  apply (mul_le_mul_iff_right₀ ht).mp
  linarith [h t ht hu,mul_le_mul_of_nonneg_left b ht.le]

theorem support (z : I → ℝ) :
    ∃ x ∈ Icc (0 : V → ℝ) 1, ∀ y ∈ Icc (0 : V → ℝ) 1,
      A.risk z x ≤ A.tangent z (A.res x) y := by
  have c : Continuous (A.risk z) :=
    continuous_finsetSum _ (fun i _ => continuous_const.mul (A.cont i))
  obtain ⟨x,hx,m⟩ := (isCompact_Icc (a:=(0 : V → ℝ)) (b:=1)).exists_isMinOn
    ⟨0,le_rfl,zero_le_one⟩ c.continuousOn
  refine ⟨x,hx,?_⟩
  intro y hy
  refine firstOrder _ _ (A.risk z y - A.tangent z (A.res x) y) ?_
  intro t ht hu
  rw [← A.segment]
  exact m (convex_Icc _ _ hx hy (sub_nonneg.mpr hu) ht.le (sub_add_cancel 1 t))

end Data
end Boundless.Curated.CS_J_FAIR_0041

namespace Boundless.Curated.CS_J_FAIR_0041
namespace Data
open Set
open scoped Pointwise
variable {V R I : Type} [Fintype V] [Fintype R] [Fintype I] (A : Data V R I)

variable [DecidableEq V]

omit [Fintype V] [DecidableEq V] in
theorem formula (z : I → ℝ) (s : R → ℝ) (x : V → ℝ) :
    A.tangent z s x =
      (∑ i, z i * ∑ r, A.coeff i r * (-2*s r*A.ref r - (s r)^2)) + A.slope z s x := by
  simp only [tangent,slope,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,
    Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro r _
  unfold res
  ring

theorem boxMin (z : I → ℝ) (s : R → ℝ) :
    (∀ x ∈ Icc (0 : V → ℝ) 1, A.lower z s ≤ A.tangent z s x) ∧
    ∃ y ∈ Icc (0 : V → ℝ) 1, A.lower z s = A.tangent z s y := by
  let w := fun v => A.slope z s (Pi.single v 1)
  constructor
  · intro x hx
    rw [formula,expand (A.slope z s) x,lower]
    apply add_le_add le_rfl
    apply Finset.sum_le_sum
    intro v _
    change min 0 (w v) ≤ w v * x v
    rcases le_total 0 (w v) with h|h
    · exact (min_le_left _ _).trans (mul_nonneg h (hx.1 v))
    have b : x v ≤ 1 := hx.2 v
    exact (min_le_right _ _).trans (by nlinarith)
  let y := fun v => if w v < 0 then (1 : ℝ) else 0
  refine ⟨y,?_,?_⟩
  · constructor <;> intro v <;> simp only [y,Pi.zero_apply,Pi.one_apply] <;> split <;> norm_num
  rw [formula,expand (A.slope z s) y,lower]
  congr 1
  apply Finset.sum_congr rfl
  intro v _
  change min 0 (w v) = w v * (if w v < 0 then 1 else 0)
  split
  next h => rw [min_eq_right h.le,mul_one]
  next h => rw [min_eq_left (not_lt.mp h),mul_zero]

theorem eliminate (hc : ∀ i r, 0 ≤ A.coeff i r) (b : I → ℝ) :
    b ∈ A.upper ↔ A.passes b := by
  constructor
  · rintro ⟨x,hx,h⟩ z hz s
    refine ((A.boxMin z s).1 x hx).trans ((A.below hc z hz s x).trans ?_)
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (hz i)
  intro hp
  by_contra hn
  obtain ⟨z,hz,sep⟩ := A.separate hc b hn
  obtain ⟨x,hx,cut⟩ := A.support z
  obtain ⟨y,hy,eq⟩ := (A.boxMin z (A.res x)).2
  have h := (cut y hy).trans (eq.symm.le.trans (hp z hz _))
  exact (sep x hx).not_ge h

end Data
end Boundless.Curated.CS_J_FAIR_0041

namespace Boundless.Curated.CS_J_FAIR_0041
variable {n d g : ℕ} (P : Population n d g)

abbrev Cell (n g : ℕ) := (Fin g × Fin g) × Edge n

def active (C : Flow n g) : Finset (Cell n g) :=
  Finset.univ.filter fun u => C u.1 u.2 ≠ 0

theorem finitePlans : {C | rigid P C}.Finite := by
  apply Set.Finite.of_injOn (f:=active) (Set.mapsTo_univ _ _) _ Set.finite_univ
  intro C hc D hd eq
  apply hd.2 C hc.1
  intro j e h
  by_contra ne
  have y : (j,e) ∈ active C := Finset.mem_filter.mpr ⟨Finset.mem_univ _,ne⟩
  rw [eq] at y
  exact (Finset.mem_filter.mp y).2 h

def move (C A B : Flow n g) (t : ℝ) : Flow n g :=
  fun j e => C j e + t * (A j e - B j e)

theorem balance {A B : Flow n g} (ha : coupling P A) (hb : coupling P B) (hne : A ≠ B) :
    ∃ j e, A j e < B j e := by
  by_contra! h
  apply hne
  funext j e
  apply le_antisymm _ (h j e)
  by_contra! v
  have l := Finset.sum_lt_sum (s:=Finset.univ)
    (fun y _ => h j (e.1,y)) ⟨e.2,Finset.mem_univ _,v⟩
  rw [ha.2.1,hb.2.1] at l
  exact (lt_irrefl _) l

theorem shrink {C A B : Flow n g} (hc : coupling P C) (ha : coupling P A) (hb : coupling P B)
    (hne : A ≠ B) (ha0 : ∀ j e, C j e = 0 → A j e = 0)
    (hb0 : ∀ j e, C j e = 0 → B j e = 0) :
    ∃ t : ℝ, 0 < t ∧ coupling P (move C A B t) ∧ active (move C A B t) ⊂ active C := by
  let S := Finset.univ.filter fun u : Cell n g => A u.1 u.2 < B u.1 u.2
  obtain ⟨j,e,h⟩ := balance P ha hb hne
  have ne : S.Nonempty := ⟨(j,e),Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩⟩
  let ratio := fun u : Cell n g => C u.1 u.2 / (B u.1 u.2 - A u.1 u.2)
  obtain ⟨u,hu,m⟩ := Finset.exists_min_image S ratio ne
  have l : A u.1 u.2 < B u.1 u.2 := (Finset.mem_filter.mp hu).2
  have c : 0 < C u.1 u.2 := by
    apply lt_of_le_of_ne (hc.1 _ _)
    intro eq
    rw [ha0 _ _ eq.symm,hb0 _ _ eq.symm] at l
    exact (lt_irrefl _) l
  have pos : 0 < ratio u := div_pos c (sub_pos.mpr l)
  let t := ratio u
  have z (a b) (h0 : C a b = 0) : move C A B t a b = 0 := by
    simp [move,h0,ha0 _ _ h0,hb0 _ _ h0]
  refine ⟨t,pos,⟨?_,?_,?_⟩,?_⟩
  · intro a b
    unfold move
    rcases lt_or_ge (A a b) (B a b) with w|w
    · have d : t ≤ C a b / (B a b - A a b) :=
        m (a,b) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,w⟩)
      linarith [(le_div_iff₀ (sub_pos.mpr w)).mp d]
    exact add_nonneg (hc.1 _ _) (mul_nonneg pos.le (sub_nonneg.mpr w))
  · intro a x
    simp only [move,Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_sub_distrib,
      hc.2.1,ha.2.1,hb.2.1,sub_self,mul_zero,add_zero]
  · intro a y
    simp only [move,Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_sub_distrib,
      hc.2.2,ha.2.2,hb.2.2,sub_self,mul_zero,add_zero]
  refine (Finset.ssubset_iff_of_subset ?_).mpr ⟨u,Finset.mem_filter.mpr
    ⟨Finset.mem_univ _,c.ne'⟩,?_⟩
  swap
  · intro k
    have q : t * (B u.1 u.2 - A u.1 u.2) = C u.1 u.2 :=
      div_mul_cancel₀ _ (sub_pos.mpr l).ne'
    apply (Finset.mem_filter.mp k).2
    unfold move
    linarith
  · intro v k
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun w => (Finset.mem_filter.mp k).2 (z _ _ w)⟩

end Boundless.Curated.CS_J_FAIR_0041

namespace Boundless.Curated.CS_J_FAIR_0041
variable {n d g : ℕ} (P : Population n d g)

theorem moveCosts (C A B : Flow n g) (t : ℝ) (x : Site n d → ℝ) (i : Index n) :
    (rows P (move C A B t)).costs x i = (rows P C).costs x i +
      t * ((rows P A).costs x i - (rows P B).costs x i) := by
  unfold Data.costs
  rw [← Finset.sum_sub_distrib,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro r _
  have coef : (rows P (move C A B t)).coeff i r = (rows P C).coeff i r +
      t * ((rows P A).coeff i r - (rows P B).coeff i r) := by
    rcases i with (b|a)
    · cases b <;> rcases r with (v|⟨e,k⟩) <;> simp only [rows,sub_self,mul_zero,add_zero]
      rw [← Finset.sum_sub_distrib,Finset.mul_sum,← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      unfold move
      ring
    rcases r with (v|⟨e,k⟩) <;> simp [rows]
  rw [coef]
  have eq (D : Flow n g) : (rows P D).res x r = (rows P C).res x r := rfl
  rw [eq (move C A B t),eq A,eq B]
  ring

theorem orderedCosts (A B : Flow n g) (x : Site n d → ℝ)
    (h : (rows P A).costs x (.inl true) ≤ (rows P B).costs x (.inl true)) :
    (rows P A).costs x ≤ (rows P B).costs x := by
  intro i
  rcases i with (b|a)
  · cases b
    · apply le_of_eq; apply Finset.sum_congr rfl; intro r _; cases r <;> rfl
    exact h
  apply le_of_eq; apply Finset.sum_congr rfl; intro r _; cases r <;> rfl

theorem reduceFlow (x : Site n d → ℝ) {D : Flow n g} (hd : coupling P D) :
    ∃ C, rigid P C ∧ (rows P C).costs x ≤ (rows P D).costs x := by
  classical
  let eligible := fun k : ℕ => ∃ C, coupling P C ∧ (rows P C).costs x ≤ (rows P D).costs x ∧
    (active C).card = k
  have h : ∃ k, eligible k := ⟨_,D,hd,le_rfl,rfl⟩
  obtain ⟨C,hc,l,m⟩ := Nat.find_spec h
  refine ⟨C,⟨hc,?_⟩,l⟩
  intro E he hz
  by_contra ne
  have fail (A B : Flow n g) (ha : coupling P A) (hb : coupling P B) (u : A ≠ B)
      (a : ∀ j e, C j e = 0 → A j e = 0) (b : ∀ j e, C j e = 0 → B j e = 0)
      (le : (rows P A).costs x (.inl true) ≤ (rows P B).costs x (.inl true)) : False := by
    obtain ⟨t,ht,hy,v⟩ := shrink P hc ha hb u a b
    have improve : (rows P (move C A B t)).costs x ≤ (rows P C).costs x := by
      intro i
      rw [moveCosts]
      exact add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos ht.le
        (sub_nonpos.mpr (orderedCosts P A B x le i)))
    have k : eligible (active (move C A B t)).card := ⟨_,hy,improve.trans l,rfl⟩
    exact (Finset.card_lt_card v).not_ge (m.le.trans (Nat.find_min' h k))
  rcases le_total ((rows P C).costs x (.inl true)) ((rows P E).costs x (.inl true)) with u|u
  · exact fail C E hc he (Ne.symm ne) (fun _ _ => id) hz u
  exact fail E C he hc ne hz (fun _ _ => id) u

end Boundless.Curated.CS_J_FAIR_0041

namespace Boundless.Curated.CS_J_FAIR_0041
variable {n d g : ℕ} (P : Population n d g)

theorem validRows {C : Flow n g} (h : coupling P C) (i : Index n) (r : Row n d) :
    0 ≤ (rows P C).coeff i r := by
  rcases i with (b|a)
  · cases b <;> rcases r with (v|⟨e,k⟩) <;> simp only [rows,le_refl]
    · exact Finset.sum_nonneg fun j _ => mul_nonneg (P.positive j).le (P.nonneg _ _)
    · exact Finset.sum_nonneg fun j _ => mul_nonneg
        (mul_nonneg (P.positive _).le (P.positive _).le) (h.1 _ _)
  rcases r with (v|⟨e,k⟩)
  · exact le_rfl
  simp only [rows]
  split <;> norm_num

theorem region (B : Index n → ℝ) : compatible P B ↔ criterion P B := by
  constructor
  · rintro ⟨x,C,hx,hc,h⟩
    obtain ⟨D,hd,l⟩ := reduceFlow P x hc
    exact ⟨D,hd,((rows P D).eliminate (validRows P hd.1) B).mp ⟨x,hx,l.trans h⟩⟩
  rintro ⟨C,hc,h⟩
  obtain ⟨x,hx,l⟩ := ((rows P C).eliminate (validRows P hc.1) B).mpr h
  exact ⟨x,C,hx,hc.1,l⟩

theorem exclude (B : Index n → ℝ) : (¬ compatible P B) ↔
    ∀ C, rigid P C → ∃ z : Index n → ℝ, (∀ j, 0 ≤ z j) ∧ ∃ s : Row n d → ℝ,
        (∑ j, z j * B j) < (rows P C).lower z s := by
  rw [region]
  unfold criterion Data.passes
  push Not
  rfl

theorem monotoneCaps {scale : Edge n → ℝ} (h : 0 ≤ scale) :
    Monotone (caps scale) := by
  intro a b l i
  rcases i with (j|e)
  · cases j
    · exact l 0
    · exact l 1
  exact mul_le_mul_of_nonneg_right (l 2) (h e)

theorem efficient (scale : Edge n → ℝ) (h : 0 ≤ scale) (b : Fin 3 → ℝ) :
    frontier P scale b ↔ boundary P scale b := by
  constructor
  · rintro ⟨hb,hc,m⟩
    refine ⟨hb,(region P _).mp hc,?_⟩
    intro i t ht hu
    apply (exclude P _).mp
    intro ha
    have l : 0 ≤ Function.update b i t := by
      intro j
      by_cases e : j = i
      · subst j; simpa using ht
      simpa [Function.update_of_ne e] using (show 0 ≤ b j from hb j)
    have u : Function.update b i t ≤ b := by
      intro j
      by_cases e : j = i
      · subst j; simpa using hu.le
      simp [Function.update_of_ne e]
    have e := m _ l u ha i
    rw [Function.update_self] at e
    exact hu.not_ge e
  rintro ⟨hb,hc,m⟩
  refine ⟨hb,(region P _).mpr hc,?_⟩
  rintro a ha l ⟨x,C,hx,ok,e⟩ i
  by_contra! bad
  have sub : a ≤ Function.update b i (a i) := by
    intro j
    by_cases f : j = i
    · subst j; simp
    simpa [Function.update_of_ne f] using l j
  exact (exclude P _).mpr (m i _ (ha i) bad) ⟨x,C,hx,ok,e.trans (monotoneCaps h sub)⟩

end Boundless.Curated.CS_J_FAIR_0041
open Boundless.Curated.CS_J_FAIR_0041

theorem BR.solution : Boundless.Curated.CS_J_FAIR_0041.OpenProblem := by
  intro n d g _ _ _ P
  exact ⟨finitePlans P,region P,efficient P⟩

#print axioms BR.solution
