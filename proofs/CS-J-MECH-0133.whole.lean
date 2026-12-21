import Boundless.Problems.Curated.CsJMech0112IsThereAnOmegaSqrtNLowerBoundForRando
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.Order.Floor.Ring
open Finset Boundless.Problems.Curated.ObnoxiousFacilityMinUtilitySqrtLowerBound
noncomputable section
namespace Hole
variable {n : ℕ} {p l r h : ℝ}
abbrev I := UnitInterval
abbrev P := UnitProbDist
abbrev U := UnitProfile


-- Fixed and movable affine pieces of the expected distance function.
structure Params (p l r : ℝ) : Prop where
  pos : 0 < p
  sm : p ≤ 1/8
  ll : 2*p ≤ l
  lr : l ≤ 1-2*p
  rl : 2*p ≤ r
  rr : r ≤ 1-2*p

def A (p l : ℝ) := p*(1-l)/(1-p)
def B (p r : ℝ) := 1-p*r/(1-p)
def C (l r : ℝ) := min l ((l+r)/2)
def D (l r : ℝ) := max r ((l+r)/2)

lemma bounds (s : Params p l r) :
    0 ≤ A p l ∧ A p l ≤ 2*p ∧ 2*p ≤ C l r ∧ C l r ≤ D l r ∧
    D l r ≤ 1-2*p ∧ 1-2*p ≤ B p r ∧ B p r ≤ 1 := by
  obtain ⟨a,b,c,d,e,f⟩ := s
  have t : 0 < 1-p := by linarith
  unfold A B C D
  refine ⟨div_nonneg (mul_nonneg a.le (by linarith)) t.le, (div_le_iff₀ t).mpr ?_,
    le_min c (by linarith),(min_le_right _ _).trans (le_max_right _ _),
    max_le f (by linarith),?_,sub_le_self _ (div_nonneg (mul_nonneg a.le (by linarith)) t.le)⟩
  · nlinarith
  · rw [le_sub_comm,div_le_iff₀ t]
    nlinarith

def law (s : Params p l r) : P :=
  let v := bounds s
  let a : I := ⟨A p l,v.1,by linarith [v.2.1,s.sm]⟩
  let b : I := ⟨B p r,by linarith [v.2.2.2.2.2.1,s.sm],v.2.2.2.2.2.2⟩
  let c : I := ⟨C l r,by linarith [v.2.2.1,s.pos],by linarith [v.2.2.2.1,v.2.2.2.2.1,s.pos]⟩
  let d : I := ⟨D l r,by linarith [v.2.2.1,v.2.2.2.1,s.pos],by linarith [v.2.2.2.2.1,s.pos]⟩
  { expect := fun f => ((1-p)*(f a + f b)+p*(f c + f d))/2
    expect_const_one := by simp;ring
    expect_add := by intros; simp;ring
    expect_smul := by intros; simp;ring
    expect_nonneg := by
      intro f hf
      exact div_nonneg (add_nonneg
        (mul_nonneg (by linarith [s.sm]) (add_nonneg (hf a) (hf b)))
        (mul_nonneg s.pos.le (add_nonneg (hf c) (hf d)))) (by norm_num) }

def val (p l r t : ℝ) := max (max (1/2-t) (t-1/2))
  (1/2-p+p*max 0 (max (l-t) (t-r)))

lemma envelope (s : Params p l r) (t : ℝ) :
    (law s).expect (distCont t) = val p l r t := by
  change ((1-p)*(|t-A p l| + |t-B p r|)+p*(|t-C l r|+|t-D l r|))/2 = _
  obtain ⟨a,b,c,d,e,f,g⟩ := bounds s
  have w : 0 < 1-p := by linarith [s.sm]
  have ax : (1-p)*A p l = p*(1-l) := mul_div_cancel₀ _ w.ne'
  have bx : (1-p)*B p r = 1-p-p*r := by unfold B;rw [mul_sub,mul_one,mul_div_cancel₀ _ w.ne']
  have mid : C l r + D l r = l+r := by
    unfold C D
    rcases le_total l r with u|u
    · rw [min_eq_left (by linarith),max_eq_left (by linarith)]
    · rw [min_eq_right (by linarith),max_eq_right (by linarith)];ring
  have pm := congrArg (fun x => p*x) mid

  have pair : |t-C l r|+|t-D l r| = r-l+2*max 0 (max (l-t) (t-r)) := by
    unfold C D
    rcases le_total l r with u|u
    · rw [min_eq_left (by linarith),max_eq_left (by linarith)]
      rw [abs_eq_max_neg,abs_eq_max_neg];grind
    · rw [min_eq_right (by linarith),max_eq_right (by linarith)]
      rw [abs_eq_max_neg];grind
  unfold val
  have b1 := b.trans c
  have b2 := e.trans f
  rcases le_total t (A p l) with u|u
  · rw [abs_of_nonpos (by linarith),abs_of_nonpos (by linarith),
      abs_of_nonpos (by linarith),abs_of_nonpos (by linarith)]
    rw [abs_of_nonpos (by linarith),abs_of_nonpos (by linarith)] at pair
    have eq := congrArg (fun x => p*x) pair

    rw [max_eq_left (show t-1/2 ≤ 1/2-t by linarith [s.sm]),max_eq_left (by nlinarith [mul_le_mul_of_nonneg_left u w.le])]
    linarith
  rcases le_total (B p r) t with v|v
  · rw [abs_of_nonneg (by linarith),abs_of_nonneg (by linarith),
      abs_of_nonneg (by linarith),abs_of_nonneg (by linarith)]
    rw [abs_of_nonneg (by linarith),abs_of_nonneg (by linarith)] at pair
    have eq := congrArg (fun x => p*x) pair

    rw [max_eq_right (show 1/2-t ≤ t-1/2 by linarith [s.sm]),max_eq_left (by nlinarith [mul_le_mul_of_nonneg_left v w.le])]
    linarith
  rw [abs_of_nonneg (by linarith),abs_of_nonpos (by linarith),pair]
  have a1 := mul_le_mul_of_nonneg_left u w.le
  have a2 := mul_le_mul_of_nonneg_left v w.le
  rw [max_eq_right (max_le (by nlinarith [mul_le_mul_of_nonneg_left (show l-t ≤ max 0 (max (l-t) (t-r)) from le_max_of_le_right (le_max_left _ _)) s.pos.le])
    (by nlinarith [mul_le_mul_of_nonneg_left (show t-r ≤ max 0 (max (l-t) (t-r)) from le_max_of_le_right (le_max_right _ _)) s.pos.le]))]
  linarith


def pay (x : U n) (Q : P) := Q.expect (minDistCont x)
lemma char (x : U n) (y a : ℝ) : a ≤ minDist x y ↔ a ≤ 1 ∧ ∀ i, a ≤ |x i-y| := by
  have aux (l : List (Fin n)) (t : ℝ) :
      a ≤ l.foldl (fun b i => min b |x i-y|) t ↔ a ≤ t ∧ ∀ i ∈ l, a ≤ |x i-y| := by
    induction l generalizing t with
    | nil => simp
    | cons i l ih => simp [ih,le_min_iff,and_assoc]
  simp [minDist,aux]
lemma nn (x : U n) (y : ℝ) : 0 ≤ minDist x y :=
  (char _ _ _).mpr ⟨zero_le_one,fun _ => abs_nonneg _⟩
lemma pn (x : U n) (Q : P) : 0 ≤ pay x Q := Q.expect_nonneg _ fun _ => nn _ _
lemma lip (x : U n) (y z : ℝ) : minDist x y - |y-z| ≤ minDist x z := by
  obtain ⟨a,b⟩ := (char x y _).mp le_rfl
  exact (char _ _ _).mpr ⟨by linarith [abs_nonneg (y-z)], fun i => by
    linarith [b i,abs_sub_le (x i) z y,abs_sub_comm z y]⟩

structure Scale (p h : ℝ) : Prop where
  pos : 0 < p
  sm : p ≤ 1/8
  hp : 0 < h
  le : h ≤ p

-- A report can open a test only where the new lines are below the constant piece.
def live (p h : ℝ) (x : U n) (S : Finset ℝ) :=
  S.filter fun z => 3*p ≤ z ∧ z ≤ 1-3*p ∧ h ≤ minDist x z

def L (p h : ℝ) (W : Finset ℝ) := insert (2*p) (W.image fun z => z-h)
def R (p h : ℝ) (W : Finset ℝ) := insert (1-2*p) (W.image fun z => z+h)
def left (p h : ℝ) (W : Finset ℝ) := (L p h W).max' (insert_nonempty _ _)
def right (p h : ℝ) (W : Finset ℝ) := (R p h W).min' (insert_nonempty _ _)

lemma ok (s : Scale p h) (x : U n) (S : Finset ℝ) :
    Params p (left p h (live p h x S)) (right p h (live p h x S)) := by
  obtain ⟨a,b,c,d⟩ := s
  refine ⟨a,b,le_max' _ _ (mem_insert_self _ _),?_,?_,min'_le _ _ (mem_insert_self _ _)⟩
  · apply max'_le
    intro z hz
    rcases mem_insert.mp hz with e|e
    · linarith
    obtain ⟨y,hy,rfl⟩ := mem_image.mp e
    obtain ⟨_,_,u,_⟩ := mem_filter.mp hy
    linarith
  · apply le_min'
    intro z hz
    rcases mem_insert.mp hz with e|e
    · linarith
    obtain ⟨y,hy,rfl⟩ := mem_image.mp e
    obtain ⟨_,u,_⟩ := mem_filter.mp hy
    linarith

def probe (s : Scale p h) (S : Finset ℝ) (x : U n) := law (ok s x S)

lemma sp (s : Scale p h) (S : Finset ℝ) : IsStrategyproof (n:=n) (probe s S) := by
  intro x _ i v _ _
  let y : U n := fun j => if j=i then v else x j
  let W := live p h x S
  let Z := live p h y S
  have new (z) (hz : z ∈ Z) : z ∈ W ∨ |x i-z| ≤ h := by
    obtain ⟨m,a,b,c⟩ := mem_filter.mp hz
    obtain ⟨e,f⟩ := (char _ _ _).mp c
    by_cases k : |x i-z| ≤ h
    · exact .inr k
    refine .inl (mem_filter.mpr ⟨m,a,b,(char _ _ _).mpr ⟨e,?_⟩⟩)
    intro j
    by_cases u : j = i
    · subst j; exact le_of_not_ge k
    · simpa [y,u] using f j
  change (probe s S y).expect (distCont (x i)) ≤ (probe s S x).expect (distCont (x i))
  unfold probe
  rw [envelope,envelope]
  unfold val
  apply max_le_max le_rfl
  apply add_le_add le_rfl
  apply mul_le_mul_of_nonneg_left _ s.pos.le
  apply max_le (le_max_left _ _)
  apply max_le
  · have mem : left p h Z ∈ L p h Z := max'_mem _ _
    rcases mem_insert.mp mem with e|e
    · exact le_max_of_le_right (le_max_of_le_left (sub_le_sub_right (e.le.trans (le_max' _ _ (mem_insert_self _ _))) _))
    obtain ⟨z,hz,e⟩ := mem_image.mp e
    rcases new z hz with m|m
    · have w : z-h ≤ left p h W := le_max' (L p h W) (z-h) (mem_insert_of_mem (mem_image.mpr ⟨z,m,rfl⟩))
      exact le_max_of_le_right (le_max_of_le_left (sub_le_sub_right (e.ge.trans w) _))
    · apply le_max_of_le_left
      change left p h Z - x i ≤ 0
      linarith [(abs_le.mp m).1]
  · have mem : right p h Z ∈ R p h Z := min'_mem _ _
    rcases mem_insert.mp mem with e|e
    · exact le_max_of_le_right (le_max_of_le_right (sub_le_sub_left ((min'_le _ _ (mem_insert_self _ _)).trans e.ge) _))
    obtain ⟨z,hz,e⟩ := mem_image.mp e
    rcases new z hz with m|m
    · have w : right p h W ≤ z+h := min'_le (R p h W) (z+h) (mem_insert_of_mem (mem_image.mpr ⟨z,m,rfl⟩))
      exact le_max_of_le_right (le_max_of_le_right (sub_le_sub_left (w.trans e.le) _))
    · apply le_max_of_le_left
      change x i - right p h Z ≤ 0
      linarith [(abs_le.mp m).2]

-- Two surviving tests straddle a location and place mass p at their midpoint.
lemma hit (s : Scale p h) (S : Finset ℝ) (x : U n) (z : ℝ)
    (e : live p h x S = {z-2*h,z+2*h}) :
    p * minDist x z ≤ pay x (probe s S x) := by
  have m1 : z-2*h ∈ live p h x S := by rw [e]; simp
  have m2 : z+2*h ∈ live p h x S := by rw [e]; simp
  have u := (mem_filter.mp m1).2.1
  have v := (mem_filter.mp m2).2.2.1
  have hh := s.hp
  have a := s.pos
  have el : left p h (live p h x S) = z+h := by
    rw [e]
    apply le_antisymm
    · apply max'_le
      intro y hy
      simp [L] at hy
      rcases hy with rfl|rfl|rfl <;> linarith
    · apply le_max'
      exact mem_insert_of_mem (mem_image.mpr ⟨z+2*h,by simp,by ring⟩)
  have er : right p h (live p h x S) = z-h := by
    rw [e]
    apply le_antisymm
    · apply min'_le
      exact mem_insert_of_mem (mem_image.mpr ⟨z-2*h,by simp,by ring⟩)
    · apply le_min'
      intro y hy
      simp [R] at hy
      rcases hy with rfl|rfl|rfl <;> linarith
  let l := left p h (live p h x S)
  let r := right p h (live p h x S)
  change p * minDist x z ≤ ((1-p)*(minDist x (A p l)+minDist x (B p r))+
    p*(minDist x (C l r)+minDist x (D l r)))/2
  unfold l r
  rw [el,er,show C (z+h) (z-h) = z by unfold C;rw [min_eq_right (by linarith)];ring,
    show D (z+h) (z-h) = z by unfold D;rw [max_eq_right (by linarith)];ring]
  linarith [mul_nonneg (show 0 ≤ 1-p by linarith [s.sm])
    (add_nonneg (nn x (A p (z+h))) (nn x (B p (z-h))))]


variable {α : Type}

def avg (S : Finset α) (ne : S.Nonempty) (f : α → P) : P :=
  { expect := fun g => (∑ i ∈ S, (f i).expect g)/S.card
    expect_const_one := by
      have a : (0:ℝ) < S.card := by exact_mod_cast card_pos.mpr ne
      simp only [UnitProbDist.expect_const_one,sum_const,nsmul_eq_mul,mul_one,div_self a.ne']
    expect_add := by intros; simp [UnitProbDist.expect_add,sum_add_distrib,add_div]
    expect_smul := by intros; simp [UnitProbDist.expect_smul,← mul_sum,mul_div_assoc]
    expect_nonneg := by
      intro g h
      exact div_nonneg (sum_nonneg fun i _ => (f i).expect_nonneg _ h) (by positivity) }

def point (z : ℝ) : P :=
  let i : I := ⟨max 0 (min 1 z),le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩
  { expect := fun f => f i
    expect_const_one := rfl
    expect_add := by intros; rfl
    expect_smul := by intros; rfl
    expect_nonneg := fun _ h => h _ }

def mix (Q T : P) : P :=
  { expect := fun f => (Q.expect f + T.expect f)/2
    expect_const_one := by rw [Q.expect_const_one,T.expect_const_one];norm_num
    expect_add := by intros;rw [Q.expect_add,T.expect_add];ring
    expect_smul := by intros;rw [Q.expect_smul,T.expect_smul];ring
    expect_nonneg := fun _ h => div_nonneg (add_nonneg (Q.expect_nonneg _ h)
      (T.expect_nonneg _ h)) (by norm_num) }

lemma splitPay (x : U n) (Q T : P) : pay x (mix Q T) = (pay x Q + pay x T)/2 := rfl

lemma paid (x : U n) (S : Finset α) (ne : S.Nonempty) (f : α → P) :
    (S.card:ℝ) * pay x (avg S ne f) = ∑ i ∈ S, pay x (f i) :=
  mul_div_cancel₀ _ (by exact_mod_cast (card_pos.mpr ne).ne')

lemma charge (x : U n) (S : Finset α) (ne : S.Nonempty) (f : α → P)
    {T : Finset α} {v : ℝ} (ts : T ⊆ S) (a : ∀ i ∈ T, v ≤ pay x (f i)) :
    (T.card:ℝ)*v ≤ (S.card:ℝ)*pay x (avg S ne f) := by
  rw [paid,← nsmul_eq_mul,← sum_const]
  exact (sum_le_sum a).trans (sum_le_sum_of_subset_of_nonneg ts (fun _ _ _ => pn _ _))

def clip (G : Finset ℝ) := insert 0 G
def blind (G : Finset ℝ) := avg (clip G) (insert_nonempty _ _) point

lemma blindBound (x : U n) (G T : Finset ℝ) {v : ℝ} (ts : T ⊆ G)
    (a : ∀ z ∈ T, 0 ≤ z ∧ z ≤ 1 ∧ v ≤ minDist x z) :
    (T.card:ℝ)*v ≤ ((G.card:ℝ)+1)*pay x (blind G) := by
  have le : ((clip G).card:ℝ) ≤ (G.card:ℝ)+1 := by exact_mod_cast card_insert_le 0 G
  refine le_trans ?_ (mul_le_mul_of_nonneg_right le (pn _ _))
  apply charge x (clip G) _ point (ts.trans (subset_insert _ _))
  intro z hz
  obtain ⟨u,w,t⟩ := a z hz
  change v ≤ minDist x (max 0 (min 1 z))
  rwa [min_eq_right w,max_eq_right u]

def toss (s : Scale p h) (G : Finset ℝ) (x : U n) :=
  avg G.powerset ⟨∅,mem_powerset.mpr (empty_subset _)⟩ (fun S => probe s S x)

lemma truthful (s : Scale p h) (G H J : Finset ℝ) :
    IsStrategyproof (n:=n) (fun x => mix (mix (blind G) (blind H)) (mix (blind J) (toss s G x))) := by
  intro x hx i v hv w
  apply div_le_div_of_nonneg_right _ (by norm_num : (0:ℝ) ≤ 2)
  apply add_le_add le_rfl
  apply div_le_div_of_nonneg_right _ (by norm_num : (0:ℝ) ≤ 2)
  apply add_le_add le_rfl
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg G.powerset.card)
  exact sum_le_sum fun S _ => sp s S x hx i v hv w

-- Isolate the desired pair. Choices outside the live set are immaterial.
lemma win (s : Scale p h) (G : Finset ℝ) (x : U n) (z : ℝ)
    (good : {z-2*h,z+2*h} ⊆ live p h x G) :
    p*minDist x z ≤ (2:ℝ)^(live p h x G).card * pay x (toss s G x) := by
  let W := live p h x G
  let E : Finset ℝ := {z-2*h,z+2*h}
  let T := (G \ W).powerset.image fun u => E ∪ u
  have wg : W ⊆ G := filter_subset _ _
  have eg := good.trans wg
  have ts : T ⊆ G.powerset := by
    intro a ha
    obtain ⟨u,hu,rfl⟩ := mem_image.mp ha
    exact mem_powerset.mpr (union_subset eg ((mem_powerset.mp hu).trans sdiff_subset))
  have tc : T.card = 2^(G \ W).card := by
    unfold T
    rw [card_image_of_injOn,card_powerset]
    intro a ha b hb e
    have t (u : Finset ℝ) (hu : u ∈ (G \ W).powerset) : (E ∪ u) \ W = u := by
      ext y
      simp only [mem_sdiff,mem_union]
      constructor
      · rintro ⟨m,no⟩
        exact m.resolve_left fun a => no (good a)
      · intro m
        exact ⟨.inr m,(mem_sdiff.mp (mem_powerset.mp hu m)).2⟩
    exact (t a ha).symm.trans ((congrArg (fun u => u \ W) e).trans (t b hb))
  have wc : (G.powerset.card:ℝ) = (T.card:ℝ)*2^W.card := by
    rw [tc,card_powerset]
    push_cast
    rw [← pow_add,card_sdiff_add_card_eq_card wg]
  have b : (T.card:ℝ)*(p*minDist x z) ≤ (G.powerset.card:ℝ)*pay x (toss s G x) := by
    apply charge x _ _ _ ts
    intro a ha
    obtain ⟨u,hu,rfl⟩ := mem_image.mp ha
    apply hit
    ext y
    change y ∈ live p h x (E ∪ u) ↔ y ∈ E
    constructor
    · intro t
      obtain ⟨a,c⟩ := mem_filter.mp t
      exact (mem_union.mp a).resolve_right fun j =>
        (mem_sdiff.mp (mem_powerset.mp hu j)).2 (mem_filter.mpr ⟨(mem_sdiff.mp (mem_powerset.mp hu j)).1,c⟩)
    · exact fun m => mem_filter.mpr ⟨mem_union_left _ m,(mem_filter.mp (good m)).2⟩
  rw [wc,mul_assoc] at b
  exact le_of_mul_le_mul_left b (by rw [tc]; positivity)


def grid (N : ℕ) (h : ℝ) := (range (N+1)).image (fun i : ℕ => i*h)
lemma gr {N : ℕ} {z : ℝ} : z ∈ grid N h ↔ ∃ i : ℕ, i ≤ N ∧ (i:ℝ)*h = z := by
  simp [grid]
lemma gc (N : ℕ) (hh : 0 < h) : (grid N h).card = N+1 := by
  unfold grid
  rw [card_image_of_injective,card_range]
  intro i j e
  exact Nat.cast_injective (mul_right_cancel₀ hh.ne' e)

variable {N : ℕ}
lemma gu (a : (N:ℝ)*h = 1) (hh : 0 < h) {z} (m : z ∈ grid N h) :
    0 ≤ z ∧ z ≤ 1 := by
  obtain ⟨i,hi,rfl⟩ := gr.mp m
  exact ⟨by positivity,(mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi) hh.le).trans a.le⟩

-- At least n of the fine grid points are far from all reports.
lemma fine (x : U n) (hn : 1 ≤ n) (a : (2*(n:ℝ))*h = 1) (hh : 0 < h) :
    1 ≤ 16*(n:ℝ)*pay x (blind (grid (2*n) h)) := by
  let G := grid (2*n) h
  let T := G.filter fun z => h/2 ≤ minDist x z
  have nh : (1:ℝ) ≤ n := by exact_mod_cast hn
  have he : h ≤ 1 := by nlinarith
  have b (z) (hz : z ∈ G \ T) : ∃ i, |x i-z| < h/2 := by
    obtain ⟨u,w⟩ := mem_sdiff.mp hz
    by_contra! no
    exact w (mem_filter.mpr ⟨u,(char _ _ _).mpr ⟨by linarith,no⟩⟩)
  have witness : ∃ f : ℝ → Fin n, ∀ z ∈ G \ T, |x (f z)-z| < h/2 := by
    classical
    let f := fun z => if hz : z ∈ G \ T then (b z hz).choose else (⟨0,hn⟩ : Fin n)
    refine ⟨f,fun z hz => ?_⟩
    simp only [f,dite_eq_left hz]
    exact (b z hz).choose_spec
  obtain ⟨f,hf⟩ := witness
  have cc : (G \ T).card ≤ (univ : Finset (Fin n)).card := by
    apply card_le_card_of_injOn f (fun _ _ => mem_univ _)
    intro z hz y hy e
    have u := hf z hz
    rw [e] at u
    have v := hf y hy
    obtain ⟨i,_,rfl⟩ := gr.mp (mem_sdiff.mp hz).1
    obtain ⟨j,_,rfl⟩ := gr.mp (mem_sdiff.mp hy).1
    rcases lt_trichotomy i j with l|rfl|l
    · have t : (i:ℝ)+1 ≤ j := by exact_mod_cast l
      linarith [mul_le_mul_of_nonneg_right t hh.le,abs_lt.mp u,abs_lt.mp v]
    · rfl
    · have t : (j:ℝ)+1 ≤ i := by exact_mod_cast l
      linarith [mul_le_mul_of_nonneg_right t hh.le,abs_lt.mp u,abs_lt.mp v]
  rw [card_univ,Fintype.card_fin] at cc
  have e := card_sdiff_add_card_eq_card (show T ⊆ G from filter_subset _ _)
  have g : G.card = 2*n+1 := gc _ hh
  have nt : (n:ℝ) ≤ T.card := by exact_mod_cast (show n ≤ T.card by omega)
  have w : ((2*n:ℕ):ℝ)*h = 1 := by push_cast;exact a
  have d := blindBound x G T (v:=h/2) (filter_subset _ _) (fun z hz =>
    ⟨(gu w hh (mem_filter.mp hz).1).1,(gu w hh (mem_filter.mp hz).1).2,(mem_filter.mp hz).2⟩)
  rw [g] at d
  push_cast at d
  have q := mul_le_mul_of_nonneg_right (show (2:ℝ)*n+1+1 ≤ 4*n by linarith) (pn x (blind G))
  change 1 ≤ 16*(n:ℝ)*pay x (blind G)
  linarith [mul_le_mul_of_nonneg_right nt hh.le]

lemma snap (a : (N:ℝ)*h = 1) (hh : 0 < h) {y : ℝ} (u : 0 ≤ y) (v : y ≤ 1) :
    ∃ z ∈ grid N h, |y-z| ≤ h := by
  let i := ⌊y/h⌋₊
  have l : (i:ℝ)*h ≤ y := (le_div_iff₀ hh).mp (Nat.floor_le (div_nonneg u hh.le))
  have b : y < ((i:ℝ)+1)*h := (div_lt_iff₀ hh).mp (Nat.lt_floor_add_one _)
  have hi : i ≤ N := Nat.cast_le (α:=ℝ) |>.mp (le_of_mul_le_mul_right (by linarith) hh)
  exact ⟨_,gr.mpr ⟨i,hi,rfl⟩,abs_le.mpr ⟨by linarith,by linarith⟩⟩

lemma shift (a : (N:ℝ)*h = 1) (hh : 0 < h) {z} (hz : z ∈ grid N h)
    {i : ℕ} (hi : z+(i:ℝ)*h ≤ 1) : z+(i:ℝ)*h ∈ grid N h := by
  obtain ⟨j,_,rfl⟩ := gr.mp hz
  refine gr.mpr ⟨j+i,?_,by push_cast;ring⟩
  apply Nat.cast_le (α:=ℝ) |>.mp
  apply le_of_mul_le_mul_right _ hh
  push_cast
  linarith
lemma flip (a : (N:ℝ)*h = 1) {z} (hz : z ∈ grid N h) : 1-z ∈ grid N h := by
  obtain ⟨i,hi,rfl⟩ := gr.mp hz
  exact gr.mpr ⟨N-i,by omega,by rw [Nat.cast_sub hi,sub_mul,a]⟩

lemma back (a : (N:ℝ)*h = 1) (hh : 0 < h) {z} (hz : z ∈ grid N h)
    {i : ℕ} (hi : (i:ℝ)*h ≤ z) : z-(i:ℝ)*h ∈ grid N h := by
  have w := flip a (shift a hh (flip a hz) (i:=i) (by linarith))
  rwa [show 1-(1-z+(i:ℝ)*h) = z-i*h by ring] at w

def rim (K : ℕ) (h : ℝ) := grid (5*K) h ∪ (grid (5*K) h).image (fun z => 1-z)
lemma rimCard (K : ℕ) (hh : 0 < h) : (rim K h).card ≤ 10*K+2 := by
  unfold rim
  have e := card_union_le (grid (5*K) h) ((grid (5*K) h).image (fun z => 1-z))
  have b : ((grid (5*K) h).image (fun z => 1-z)).card ≤ (grid (5*K) h).card := card_image_le
  rw [gc _ hh] at b e
  omega
lemma side {K : ℕ} (hh : 0 < h) {z} (hz : z ∈ grid N h)
    (lo : z ≤ 5*((K:ℝ)*h)) : z ∈ grid (5*K) h := by
  obtain ⟨i,_,rfl⟩ := gr.mp hz
  refine gr.mpr ⟨i,?_,rfl⟩
  apply Nat.cast_le (α:=ℝ) |>.mp
  apply le_of_mul_le_mul_right _ hh
  push_cast
  linarith

lemma neighbors {z : ℝ} (a : (N:ℝ)*h = 1) (hh : 0 < h) (hz : z ∈ grid N h)
    (J : ℕ) (sm : (J:ℝ)*h ≤ 1/2) :
    ∃ T ⊆ grid N h, T.card = J ∧ ∀ w ∈ T, |z-w| ≤ (J:ℝ)*h := by
  by_cases e : z ≤ 1/2
  · refine ⟨(range J).image (fun i : ℕ => z+i*h),?_,?_,?_⟩
    · intro w hw
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hw
      have u := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (mem_range.mp hi).le) hh.le
      exact shift a hh hz (by linarith)
    · rw [card_image_of_injective,card_range]
      exact fun _ _ t => Nat.cast_injective (mul_right_cancel₀ hh.ne' (add_left_cancel t))
    · intro w hw
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hw
      rw [show z-(z+i*h) = -((i:ℝ)*h) by ring,abs_neg,abs_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (mem_range.mp hi).le) hh.le
  · refine ⟨(range J).image (fun i : ℕ => z-i*h),?_,?_,?_⟩
    · intro w hw
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hw
      have u := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (mem_range.mp hi).le) hh.le
      exact back a hh hz (by linarith)
    · rw [card_image_of_injective,card_range]
      exact fun _ _ t => Nat.cast_injective (mul_right_cancel₀ hh.ne' (sub_right_injective t))
    · intro w hw
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hw
      rw [sub_sub_cancel,abs_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (mem_range.mp hi).le) hh.le


variable {N J K : ℕ} {x : U n} {y : ℝ}

-- A small grid average bounds both the optimum and the number of active tests.
lemma light (a : (N:ℝ)*h = 1) (hh : 0 < h) (hj : 1 ≤ J)
    (jn : 2*J ≤ N) (uy : 0 < minDist x y)
    {z : ℝ} (hz : z ∈ grid N h) (close : |y-z| ≤ h)
    (bad : 1000*(N:ℝ)*pay x (blind (grid N h)) ≤ (J:ℝ)*minDist x y) :
    (live p h x (grid N h)).card ≤ J*J+J := by
  have j : (1:ℝ) ≤ J := by exact_mod_cast hj
  have q : (2:ℝ)*J ≤ N := by exact_mod_cast jn
  have u : (J:ℝ)*h ≤ 1/2 := by linarith [mul_le_mul_of_nonneg_right q hh.le]
  obtain ⟨T,ts,tc,tw⟩ := neighbors a hh hz J u
  have more (S : Finset ℝ) (ss : S ⊆ grid N h) {v : ℝ} (vs : ∀ w ∈ S, v ≤ minDist x w) :
      (S.card:ℝ)*v ≤ (J:ℝ)*minDist x y/500 := by
    have e := blindBound x _ S ss (v:=v) fun w hw =>
      ⟨(gu a hh (ss hw)).1,(gu a hh (ss hw)).2,vs w hw⟩
    rw [gc N hh] at e
    push_cast at e
    linarith [mul_le_mul_of_nonneg_right (show (N:ℝ)+1+1 ≤ 2*N by linarith)
      (pn x (blind (grid N h)))]
  have lim : minDist x y ≤ 2*((J:ℝ)+1)*h := by
    by_contra! neg
    have e := more T ts (v:=minDist x y/2) fun w hw => by
      linarith [tw w hw,abs_sub_le y z w,lip x y w]
    rw [tc] at e
    linarith [mul_pos (show (0:ℝ)<J by linarith) uy]
  let W := live p h x (grid N h)
  have e := more W (filter_subset _ _) (v:=h) fun _ hw => (mem_filter.mp hw).2.2.2
  apply Nat.cast_le (α:=ℝ) |>.mp
  apply le_of_mul_le_mul_right _ hh
  push_cast
  change (W.card:ℝ)*h ≤ _
  linarith [mul_le_mul_of_nonneg_left lim (Nat.cast_nonneg J),mul_pos (show (0:ℝ)<J by linarith) uy]

lemma force (s : Scale p h) (a : (N:ℝ)*h = 1) (hj : 1 ≤ J)
    (kn : 100*K ≤ N) (kn2 : 100*K*J ≤ N) (kp : p = (K:ℝ)*h) (big : K = 2^(J*J+J)*J)
    {z : ℝ} (hz : z ∈ grid N h) (near : |y-z| ≤ h) (y8 : 8*h ≤ minDist x y)
    (small : (live p h x (grid N h)).card ≤ J*J+J)
    (bad : 1000*(N:ℝ)*pay x (blind (rim K h)) ≤ (J:ℝ)*minDist x y)
    (loss : 1000*(N:ℝ)*pay x (toss s (grid N h) x) ≤ (J:ℝ)*minDist x y) : False := by
  have hh := s.hp
  have u := s.le
  have z1 : minDist x y/2 ≤ minDist x z := by linarith [lip x y z]
  have j : (1:ℝ) ≤ J := by exact_mod_cast hj
  have bk : (K:ℝ) = 2^(J*J+J)*(J:ℝ) := by exact_mod_cast big
  have jk : (J:ℝ) ≤ K := by
    rw [bk]
    exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num))
  have kn' : 100*(K:ℝ) ≤ N := by exact_mod_cast kn
  have y0 : 0 < minDist x y := by linarith
  have jy := mul_pos (show (0:ℝ) < J by linarith) y0
  have away : z ∉ rim K h := by
    intro t
    have v := blindBound x (rim K h) {z} (singleton_subset_iff.mpr t)
      (v:=minDist x z) (by
        intro w hw
        rw [mem_singleton.mp hw]
        exact ⟨(gu a hh hz).1,(gu a hh hz).2,le_rfl⟩)
    rw [card_singleton,Nat.cast_one,one_mul] at v
    have cc : ((rim K h).card:ℝ) ≤ 10*K+2 := by exact_mod_cast rimCard K hh
    have t' : 100*(K:ℝ)*J ≤ N := by exact_mod_cast kn2
    have e := mul_le_mul_of_nonneg_right (show (J:ℝ)*(((rim K h).card:ℝ)+1) ≤ N by
      linarith [mul_le_mul_of_nonneg_left (show ((rim K h).card:ℝ)+1 ≤ 100*K by linarith)
        (Nat.cast_nonneg J)]) (pn x (blind (rim K h)))
    linarith [mul_le_mul_of_nonneg_left v (Nat.cast_nonneg J),
      mul_le_mul_of_nonneg_left z1 (Nat.cast_nonneg J)]
  have lo : 5*p < z := by
    by_contra! no
    exact away (mem_union_left _ (side hh hz (by rw [← kp]; exact no)))
  have hi : z < 1-5*p := by
    by_contra! no
    have m := side (K:=K) hh (flip a hz) (by rw [← kp];linarith)
    exact away (mem_union_right _ (mem_image.mpr ⟨1-z,m,by ring⟩))
  have l : z-2*h ∈ grid N h := by
    simpa using back a hh hz (i:=2) (by norm_num;linarith)
  have r : z+2*h ∈ grid N h := by
    simpa using shift a hh hz (i:=2) (by norm_num;linarith)
  have good : {z-2*h,z+2*h} ⊆ live p h x (grid N h) := by
    intro w hw
    simp only [mem_insert,mem_singleton] at hw
    have e : |z-w| ≤ 2*h := abs_le.mpr (by rcases hw with e|e <;> constructor <;> linarith)
    have m : w ∈ grid N h := by rcases hw with rfl|rfl <;> assumption
    have d := abs_le.mp e
    exact mem_filter.mpr ⟨m,by linarith,by linarith,by linarith [lip x z w]⟩
  have g := win s (grid N h) x z good
  have cp := pow_le_pow_right₀ (show (1:ℝ) ≤ 2 by norm_num) small
  have v := g.trans (mul_le_mul_of_nonneg_right cp (pn _ _))
  have np : (N:ℝ)*p = K := by rw [kp,mul_left_comm,a,mul_one]
  have w := mul_le_mul_of_nonneg_left v (Nat.cast_nonneg N)
  rw [← mul_assoc,np,bk,mul_assoc,mul_left_comm (N:ℝ)] at w
  have e := le_of_mul_le_mul_left w (by positivity)
  linarith [mul_le_mul_of_nonneg_left z1 (Nat.cast_nonneg J)]


lemma smallPay {q t c o : ℝ} (hq : 1 ≤ q) (ht : 0 < t)
    (cq : 4000 ≤ q*c) (a : P) (x : U n) (m : P)
    (w : pay x a ≤ 4 * pay x m) (loss : c*t*pay x m ≤ o) :
    1000*(q*t)*pay x a ≤ q*q*o := by
  have qp : 0 < q := by linarith
  have u := mul_le_mul_of_nonneg_left w (mul_pos qp ht).le
  have v := mul_le_mul_of_nonneg_right cq (mul_nonneg (mul_pos qp ht).le (pn x m))
  have z := mul_le_mul_of_nonneg_left loss (sq_nonneg q)
  linarith

lemma largeGap {q t b o : ℝ} (hq : 1 ≤ q) (ht : 0 < t)
    (a : q*t*h = 1) (f : 1 ≤ 16*(t*t)*b)
    (loss : 1000*(q*t)*b ≤ q*q*o) : 8*h ≤ o := by
  have qp : 0 < q := by linarith
  have u := mul_le_mul_of_nonneg_left loss ht.le
  have v := mul_le_mul_of_nonneg_left f qp.le
  have e := congrArg (fun z => q*z) a
  apply le_of_mul_le_mul_left _ (show 0 < q*q*t by positivity)
  linarith

lemma unsq {c t v o : ℝ} (h : c^2*(t*t)*v^2 ≤ o^2) (p : 0 < o) : c*t*v ≤ o := by
  have : (c*t*v)^2 ≤ o^2 := by linarith
  nlinarith

end Hole
open Hole
-- Choose a square population after the proposed constant and threshold are given.
theorem BR.disproof : ¬ (Boundless.Problems.Curated.ObnoxiousFacilityMinUtilitySqrtLowerBound.Goal) := by
  rintro ⟨c,hc,n₀,hn,H⟩
  obtain ⟨q,hq⟩ := exists_nat_gt (4000/c)
  have cq := (div_lt_iff₀ hc).mp hq
  have qp : 0 < (q:ℝ) := lt_trans (by positivity) hq
  have q1 : 1 ≤ q := by exact_mod_cast (show 0 < q by exact_mod_cast qp)
  let J := q*q
  let K := 2^(J*J+J)*J
  have hj : 1 ≤ J := Nat.mul_pos q1 q1
  have hk : 1 ≤ K := Nat.mul_pos (by positivity) hj
  let t := n₀ + 100*K + 100*K*J + 2*J + 1
  let N := q*t
  have tt : 1 ≤ t := by unfold t;omega
  have tn : t ≤ N := Nat.le_mul_of_pos_left _ q1
  have tn' : t ≤ t*t := Nat.le_mul_of_pos_left _ tt
  have ts : n₀ ≤ t*t := le_trans (show n₀ ≤ t by unfold t;omega) tn'
  have kn : 100*K ≤ N := by unfold t at tn;omega
  have kn2 : 100*K*J ≤ N := by unfold t at tn;omega
  have jn : 2*J ≤ N := by unfold t at tn;omega
  let h := 1/(N:ℝ)
  let p := (K:ℝ)*h
  have tp : (0:ℝ) < t := by exact_mod_cast tt
  have np : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hh : 0 < h := by unfold h;positivity
  have eq : (N:ℝ)*h = 1 := mul_div_cancel₀ _ np.ne'
  have kl : (1:ℝ) ≤ K := by exact_mod_cast hk
  have nk : 100*(K:ℝ) ≤ N := by exact_mod_cast kn
  have s : Scale p h := by
    unfold p
    exact ⟨by positivity,by linarith [mul_le_mul_of_nonneg_right nk hh.le],hh,
      le_mul_of_one_le_left hh.le kl⟩
  let u : ℝ := 1/(2*((t*t:ℕ):ℝ))
  have hu : 0 < u := by unfold u;push_cast;positivity
  let G := grid N h
  let F := grid (2*(t*t)) u
  let W := rim K h
  let M := fun x : U (t*t) => mix (mix (blind G) (blind F)) (mix (blind W) (toss s G x))
  obtain ⟨x,y,_,y0,y1,yo,fail⟩ := H (t*t) ts M (truthful s G F W)
  push_cast at fail
  have loss : c*t*pay x (M x) ≤ minDist x y := by
    change c^2*((t:ℝ)*t)*pay x (M x)^2 ≤ _ at fail
    exact unsq fail yo
  have lo (Q : P) (hQ : pay x Q ≤ 4*pay x (M x)) :
      1000*(N:ℝ)*pay x Q ≤ (J:ℝ)*minDist x y := by
    unfold N J
    push_cast
    exact smallPay (by exact_mod_cast q1) tp cq.le Q x (M x) hQ loss
  have sep : pay x (M x) = ((pay x (blind G)+pay x (blind F))/2+
      (pay x (blind W)+pay x (toss s G x))/2)/2 := rfl
  have g := pn x (blind G)
  have f := pn x (blind F)
  have w := pn x (blind W)
  have b := pn x (toss s G x)
  have eight : 8*h ≤ minDist x y := by
    have a := fine x (show 1 ≤ t*t by omega) (h:=u)
      (mul_div_cancel₀ _ (by push_cast;positivity)) hu
    change 1 ≤ 16*((t*t:ℕ):ℝ)*pay x (blind F) at a
    have v := lo (blind F) (by linarith only [sep,g,f,w,b])
    have en := eq
    unfold N J at v
    unfold N at en
    push_cast at v a en
    exact largeGap (by exact_mod_cast q1) tp en a v
  obtain ⟨z,hz,near⟩ := snap eq hh y0 y1
  have m := light (p:=p) eq hh hj jn yo hz near (lo (blind G) (by linarith only [sep,g,f,w,b]))
  exact force s eq hj kn kn2 rfl rfl hz near eight m
    (lo (blind W) (by linarith only [sep,g,f,w,b])) (lo (toss s G x) (by linarith only [sep,g,f,w,b]))

theorem BR.solution : ¬ (Boundless.Problems.Curated.ObnoxiousFacilityMinUtilitySqrtLowerBound.Goal) := by
  exact BR.disproof
