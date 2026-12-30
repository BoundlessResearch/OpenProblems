import Boundless.Problems.Curated.CS_J_FAIR_0029

/- CS-J-FAIR-0029. Bin Huang (@benny108), assisted by OpenAI Codex. -/
noncomputable section
namespace Boundless.Curated.CS_J_FAIR_0029.Proof
open Finset
variable {X G : Type} [Fintype X] [Fintype G]

omit [Fintype X] in
theorem direction (v : X → G → ℝ) (s : Finset X) (h : Fintype.card G < s.card) :
    ∃ c : X → ℝ, (∑ i ∈ s, c i • v i) = 0 ∧ ∃ i ∈ s, 0 < c i := by
  classical
  have bad : ¬ LinearIndependent ℝ (fun i : s => v i) := by
    intro e
    have y := e.fintype_card_le_finrank
    rw [Module.finrank_pi, Fintype.card_coe] at y
    exact h.not_ge y
  obtain ⟨a,ha,j,hj⟩ := Fintype.not_linearIndependent_iff.mp bad
  let c : X → ℝ := fun i => if u : i ∈ s then a ⟨i,u⟩ else 0
  have k : ∑ i ∈ s, c i • v i = 0 := by
    rw [← sum_attach]
    change (∑ i : s, c i • v i) = 0
    simpa [c] using ha
  have z : c j ≠ 0 := by simpa [c] using hj
  rcases lt_or_gt_of_ne z with u|u
  · exact ⟨fun i => -c i,by simp only [neg_smul, sum_neg_distrib,k,neg_zero],
      j,j.prop,neg_pos.mpr u⟩
  exact ⟨c,k,j,j.prop,u⟩

omit [Fintype X] in
theorem reduce (v : X → G → ℝ) (s : Finset X) (w : X → ℝ) (h : ∀ i ∈ s, 0 ≤ w i) :
    ∃ t : Finset X, t.card ≤ Fintype.card G ∧ ∃ a : X → ℝ,
      (∀ i ∈ t, 0 ≤ a i) ∧ (∑ i ∈ t, a i • v i) = ∑ i ∈ s, w i • v i := by
  classical
  induction s using Finset.strongInductionOn generalizing w with
  | _ s ih =>
    rcases le_or_gt s.card (Fintype.card G) with e|e
    · exact ⟨s,e,w,h,rfl⟩
    obtain ⟨c,hc,j,hj,hp⟩ := direction v s e
    obtain ⟨k,m,r⟩ := exists_min_image (s.filter (fun i => 0 < c i)) (fun i => w i / c i)
      ⟨j,mem_filter.mpr ⟨hj,hp⟩⟩
    obtain ⟨hk,pk⟩ := mem_filter.mp m
    let α := w k / c k
    have pos : 0 ≤ α := div_nonneg (h k hk) pk.le
    let y := fun i => w i - α * c i
    have yn (i : X) (hi : i ∈ s) : 0 ≤ y i := by
      apply sub_nonneg.mpr
      rcases le_or_gt (c i) 0 with l|l
      · exact (mul_nonpos_of_nonneg_of_nonpos pos l).trans (h i hi)
      exact (le_div_iff₀ l).mp (r i (mem_filter.mpr ⟨hi,l⟩))
    have zero : y k = 0 := by unfold y α; rw [div_mul_cancel₀ _ pk.ne',sub_self]
    obtain ⟨t,ht,a,ha,eq⟩ := ih (s.erase k) (erase_ssubset hk) y
      (fun i u => yn i (mem_of_mem_erase u))
    refine ⟨t,ht,a,ha,eq.trans ?_⟩
    rw [sum_erase_eq_sub hk,zero,zero_smul,sub_zero]
    simp only [y, sub_smul, sum_sub_distrib, mul_smul, ← smul_sum, hc, smul_zero, sub_zero]

theorem sparse (v : X → G → ℝ) :
    ∃ (t : Finset X) (z : X → ℝ) (c : ℝ), t.card ≤ Fintype.card G ∧ box z ∧
      (∀ i, i ∉ t → z i = 0) ∧ 0 < c ∧
      (∑ i, z i • v i) = c • ∑ i, v i := by
  classical
  obtain ⟨t,ht,a,ha,e⟩ := reduce v univ (fun _ => 1) (fun _ _ => by norm_num)
  let b := (∑ i ∈ t, a i)+1
  have h : 0 < b := add_pos_of_nonneg_of_pos (sum_nonneg ha) one_pos
  let z := fun i => if i ∈ t then a i / b else 0
  refine ⟨t,z,b⁻¹,ht,?_,fun i u => by simp [z,u],inv_pos.mpr h,?_⟩
  · intro i
    dsimp only [z]
    split
    · next u =>
        have y := single_le_sum ha u
        exact ⟨div_nonneg (ha i u) h.le, (div_le_iff₀ h).mpr (by unfold b; linarith)⟩
    · norm_num
  · simp only [one_smul] at e
    rw [← e,smul_sum,← sum_subset (subset_univ t)
      (show ∀ i ∈ univ, i ∉ t → z i • v i = 0 from fun i _ u => by simp [z,u])]
    apply sum_congr rfl
    intro i u
    simp [z,u,div_eq_mul_inv,mul_comm,smul_smul]

end Boundless.Curated.CS_J_FAIR_0029.Proof

namespace Boundless.Curated.CS_J_FAIR_0029.Proof
open Finset
variable {X G : Type} [Fintype X] [Fintype G]

def move (q r z : X → ℝ) (i : X) := q i + z i * (r i - q i)

omit [Fintype X] in
theorem moveBox {q r z : X → ℝ} (hq : box q) (hr : box r) (hz : box z) :
    box (move q r z) := by
  intro i
  have a := sub_nonneg.mpr (hz i).2
  unfold move
  constructor
  · linarith only [mul_nonneg a (hq i).1,mul_nonneg (hz i).1 (hr i).1]
  · linarith only [mul_le_mul_of_nonneg_left (hq i).2 a,
      mul_le_mul_of_nonneg_left (hr i).2 (hz i).1]

variable [DecidableEq G]
def vec (w p q r : X → ℝ) (A : G → X → Bool) (j : G) (i : X) (g : G) :=
  if g=j then w i * (1-2*p i) * (r i-q i)
  else ((if A g i then w i else 0)*mass w A j -
    (if A j i then w i else 0)*mass w A g) * (r i-q i)

def value (w p q : X → ℝ) (A : G → X → Bool) (j g : G) :=
  if g=j then loss w p q
  else selected w A q g * mass w A j - selected w A q j * mass w A g

omit [Fintype G] in
theorem changeSum (w p q r z : X → ℝ) (A : G → X → Bool) (j g : G) :
    ∑ i, z i * vec w p q r A j i g =
      value w p (move q r z) A j g - value w p q A j g := by
  by_cases h : g = j
  · simp only [vec,value,ite_eq_left h,loss,← sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    unfold move
    ring
  · simp only [vec,value,ite_eq_right h,selected,sum_mul,← sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    unfold move
    split_ifs <;> ring

theorem localOpt [Nonempty G] {w p : X → ℝ} {A : G → X → Bool}
    (ha : ∀ g, 0 < mass w A g) (q : X → ℝ) (hq : fair w A q) :
    optimal w p A q ↔ localTest w p A q := by
  constructor
  · exact fun h _ _ r hr _ => h.2 r hr
  intro test
  refine ⟨hq,?_⟩
  intro r hr
  obtain ⟨j⟩ := ‹Nonempty G›
  obtain ⟨s,z,t,hs,hz,out,ht,e⟩ := sparse (vec w p q r A j)
  have eq (g : G) : value w p (move q r z) A j g - value w p q A j g =
      t * (value w p r A j g - value w p q A j g) := by
    have y := congrFun e g
    have Y (u : X → G → ℝ) : (∑ i, u i) g = ∑ i, u i g := Finset.sum_apply g univ u
    simp only [Y,Pi.smul_apply,smul_eq_mul] at y
    have k := changeSum w p q r (fun _ => 1) A j g
    have u : move q r (fun _ => 1) = r := by ext i; unfold move; ring
    simp only [u,one_mul] at k
    rw [changeSum,k] at y
    exact y
  have ok : fair w A (move q r z) := by
    refine ⟨moveBox hq.1 hr.1 hz, selected w A (move q r z) j / mass w A j,?_⟩
    intro g
    rw [div_mul_eq_mul_div,eq_div_iff (ha j).ne']
    by_cases a : g=j
    · rw [a]
    obtain ⟨_,y,hy⟩ := hq
    obtain ⟨_,b,hb⟩ := hr
    have h := eq g
    simp only [value,ite_eq_right a,hy,hb] at h
    linarith only [h]
  have ne (i : X) (h : i ∉ s) : move q r z i = q i := by simp [move,out i h]
  have y := test s hs _ ok ne
  have k := eq j
  simp [value] at k
  by_contra! b
  linarith only [k,y,mul_neg_of_pos_of_neg ht (sub_neg.mpr b)]

end Boundless.Curated.CS_J_FAIR_0029.Proof

namespace Boundless.Curated.CS_J_FAIR_0029.Proof
open Finset
variable {X G : Type} [Fintype X] [Fintype G]

variable {w p q : X → ℝ} {A : G → X → Bool}

omit [Fintype G] in
theorem constant (w : X → ℝ) (A : G → X → Bool) (c : ℝ) (hc : c ∈ Set.Icc (0:ℝ) 1) :
    fair w A (fun _ => c) := by
  refine ⟨fun _ => hc,c,fun g => ?_⟩
  unfold selected mass
  rw [mul_sum]
  exact sum_congr rfl fun i _ => by split <;> ring

omit [Fintype G] in
theorem contSel (w : X → ℝ) (A : G → X → Bool) (g : G) :
    Continuous (fun q => selected w A q g) := by
  unfold selected
  apply continuous_finsetSum
  intro i _
  by_cases h : A g i = true <;> simp only [h,ite_true,ite_false, Bool.false_eq_true] <;> fun_prop

omit [Fintype G] in
theorem compactFair [Nonempty G] (w : X → ℝ) (A : G → X → Bool)
    (ha : ∀ g, 0 < mass w A g) : IsCompact {q | fair w A q} := by
  obtain ⟨j⟩ := ‹Nonempty G›
  let S := {q | fair w A q}
  have e : S = Set.Icc (0 : X → ℝ) 1 ∩
      ⋂ g, {q | selected w A q g = selected w A q j / mass w A j * mass w A g} := by
    ext q
    simp only [S,fair, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
    constructor
    · rintro ⟨z,t,h⟩
      exact ⟨⟨fun i => (z i).1,fun i => (z i).2⟩,fun g => by
        rw [h g,h j,mul_div_cancel_right₀ _ (ha j).ne']⟩
    · rintro ⟨⟨x,y⟩,h⟩
      exact ⟨fun i => ⟨x i,y i⟩,_,h⟩
  have c : IsCompact S := by
    rw [e]
    exact isCompact_Icc.inter_right (isClosed_iInter fun g =>
      isClosed_eq (contSel w A g) (((contSel w A j).div_const _).mul continuous_const))
  exact c

omit [Fintype G] in
theorem minExists [Nonempty G] (w p : X → ℝ) (A : G → X → Bool)
    (ha : ∀ g, 0 < mass w A g) : ∃ q, optimal w p A q := by
  let S := {q | fair w A q}
  have c : IsCompact S := compactFair w A ha
  have ne : S.Nonempty := ⟨_,constant w A 0 ⟨le_rfl,by norm_num⟩⟩
  have l : Continuous (loss w p) := by unfold loss; fun_prop
  obtain ⟨q,hq,m⟩ := c.exists_isMinOn ne l.continuousOn
  exact ⟨q,hq,fun _ r => m r⟩

omit [Fintype G] in
theorem gap [Nonempty G] (hw : ∀ i, 0 < w i) (hp : box p)
    (ha : ∀ g, 0 < mass w A g) (hq : fair w A q) :
    ∃ r, hard r ∧ fair w A r ∧ loss w p r < loss w p q + (∑ i, w i)/2 := by
  have total : 0 < ∑ i, w i := by
    obtain ⟨j⟩ := ‹Nonempty G›
    exact (ha j).trans_le (sum_le_sum (fun i _ => by split <;> first | exact le_rfl | exact (hw i).le))
  by_cases hardq : hard q
  · exact ⟨q,hardq,hq,by linarith only [total]⟩
  unfold hard at hardq
  push Not at hardq
  obtain ⟨i,lo,hi⟩ := hardq
  have cost (k : X) : 0 ≤ w k * (p k*(1-q k)+(1-p k)*q k) :=
    mul_nonneg (hw k).le (add_nonneg
      (mul_nonneg (hp k).1 (sub_nonneg.mpr (hq.1 k).2))
      (mul_nonneg (sub_nonneg.mpr (hp k).2) (hq.1 k).1))
  have eq : 0 < loss w p q := by
    apply lt_of_lt_of_le _ (single_le_sum (f := fun k => w k * (p k*(1-q k)+(1-p k)*q k))
      (fun k _ => cost k) (mem_univ i))
    apply mul_pos (hw i)
    have x := lt_of_le_of_ne (hq.1 i).1 (Ne.symm lo)
    have y := sub_pos.mpr (lt_of_le_of_ne (hq.1 i).2 hi)
    rcases (hp i).1.eq_or_lt with u|u
    · simpa [← u] using x
    exact add_pos_of_pos_of_nonneg (mul_pos u y) (mul_nonneg (sub_nonneg.mpr (hp i).2) x.le)
  have both : loss w p (fun _ => 0) + loss w p (fun _ => 1) = ∑ i, w i := by
    simp only [loss,← sum_add_distrib]
    exact sum_congr rfl fun i _ => by ring
  rcases le_total (loss w p (fun _ => 0)) (loss w p (fun _ => 1)) with a|a
  · exact ⟨_,fun _ => Or.inl rfl,constant w A 0 ⟨le_rfl,by norm_num⟩,
      by linarith only [eq,both,a]⟩
  exact ⟨_,fun _ => Or.inr rfl,constant w A 1 ⟨by norm_num,le_rfl⟩,
    by linarith only [eq,both,a]⟩

end Boundless.Curated.CS_J_FAIR_0029.Proof

namespace Boundless.Curated.CS_J_FAIR_0029.Proof
open Finset
variable {X G : Type} [Fintype X] [Fintype G]

def sq (q : X → ℝ) := ∑ i, (q i)^2

omit [Fintype G] in
theorem farthest [Nonempty G] (w p : X → ℝ) (A : G → X → Bool) (ha : ∀ g, 0 < mass w A g) :
    ∃ q, optimal w p A q ∧ ∀ r, optimal w p A r → sq r ≤ sq q := by
  obtain ⟨x,hx⟩ := minExists w p A ha
  have c := compactFair w A ha
  have l : Continuous (loss w p) := by unfold loss; fun_prop
  have u := c.inter_right (isClosed_eq l (continuous_const (y := loss w p x)))
  have sc : Continuous (sq (X:=X)) := by unfold sq; fun_prop
  obtain ⟨q,⟨y,h⟩,m⟩ := u.exists_isMaxOn ⟨x,hx.1,rfl⟩ sc.continuousOn
  change loss w p q = loss w p x at h
  exact ⟨q,⟨y,fun r f => h.le.trans (hx.2 r f)⟩,fun r hr =>
    m ⟨hr.1,le_antisymm (hr.2 _ hx.1) (hx.2 _ hr.1)⟩⟩

theorem perturb {q : X → ℝ} (hq : box q) (c : X → ℝ)
    (hc : ∀ i, c i ≠ 0 → 0 < q i ∧ q i < 1) (j : X) (hj : c j ≠ 0) :
    ∃ t : ℝ, 0 < t ∧ ∀ i, |t*c i| ≤ min (q i) (1-q i) := by
  classical
  let m := fun i => min (q i) (1-q i)
  obtain ⟨k,hk,h⟩ := exists_min_image (univ.filter (fun i => c i ≠ 0))
    (fun i => m i / |c i|) ⟨j,mem_filter.mpr ⟨mem_univ _,hj⟩⟩
  have y := (mem_filter.mp hk).2
  have z := hc k y
  have t : 0 < m k / |c k| := div_pos (lt_min z.1 (sub_pos.mpr z.2)) (abs_pos.mpr y)
  refine ⟨_,t,fun i => ?_⟩
  by_cases e : c i = 0
  · rw [e,mul_zero,abs_zero]
    exact le_min (hq i).1 (sub_nonneg.mpr (hq i).2)
  rw [abs_mul,abs_of_pos t]
  exact (le_div_iff₀ (abs_pos.mpr e)).mp (h i (mem_filter.mpr ⟨mem_univ _,e⟩))

theorem vertex [Nonempty G] (w p : X → ℝ) (A : G → X → Bool) (ha : ∀ g, 0 < mass w A g) :
    ∃ q, optimal w p A q ∧ ∃ S : Finset X, S.card < Fintype.card G ∧
      ∀ i, i ∉ S → q i = 0 ∨ q i = 1 := by
  classical
  obtain ⟨q,hq,hmax⟩ := farthest w p A ha
  let S := univ.filter fun i => 0 < q i ∧ q i < 1
  refine ⟨q,hq,S,?_,?_⟩
  case refine_2 =>
    intro i hi
    have y := hq.1.1 i
    by_contra! e
    exact hi (mem_filter.mpr ⟨mem_univ _, lt_of_le_of_ne y.1 (Ne.symm e.1),
      lt_of_le_of_ne y.2 e.2⟩)
  by_contra! bad
  obtain ⟨j⟩ := ‹Nonempty G›
  let T := (univ : Finset G).erase j
  let r := fun i => q i + 1
  let v := fun i (g : T) => vec w p q r A j i g
  have sizeT : Fintype.card T < S.card := by
    rw [Fintype.card_coe]
    exact (card_lt_card (erase_ssubset (mem_univ j))).trans_le (by simpa using bad)
  obtain ⟨a,y,i,hi,pi⟩ := direction v S sizeT
  let c := fun l => if l ∈ S then a l else 0
  have ci : c i ≠ 0 := by simpa [c,hi] using pi.ne'
  have good : ∀ l, c l ≠ 0 → 0 < q l ∧ q l < 1 := by
    intro l ne
    by_cases h : l ∈ S
    · exact (mem_filter.mp h).2
    simp [c,h] at ne
  obtain ⟨t,ht,limit⟩ := perturb hq.1.1 c good i ci
  have okay (b : ℝ) (hb : |b| = t) : fair w A (move q r (fun l => b*c l)) := by
    refine ⟨?_, selected w A (move q r (fun l => b*c l)) j / mass w A j,?_⟩
    · intro l
      have u := limit l
      rw [abs_mul,abs_of_pos ht,← hb,← abs_mul] at u
      have z := abs_le.mp u
      simp only [move,r,add_sub_cancel_left,mul_one,Set.mem_Icc]
      constructor <;> linarith [min_le_left (q l) (1-q l),min_le_right (q l) (1-q l)]
    intro g
    rw [div_mul_eq_mul_div,eq_div_iff (ha j).ne']
    by_cases e : g=j
    · rw [e]
    have u : g ∈ T := mem_erase.mpr ⟨e,mem_univ _⟩
    have yy : ∑ l ∈ S, a l * vec w p q r A j l g = 0 := by
      have m := congrFun y (⟨g,u⟩ : T)
      rw [Finset.sum_apply] at m
      exact m
    have zz : ∑ l, b*c l * vec w p q r A j l g = 0 := by
      simp only [c,mul_ite,mul_zero,ite_mul,zero_mul,← sum_filter,filter_mem_eq_inter,
        univ_inter,mul_assoc,← mul_sum,yy]
    rw [changeSum] at zz
    obtain ⟨_,a',eq⟩ := hq.1
    simp only [value,ite_eq_right e,eq] at zz
    linarith only [zz]
  let plus := move q r (fun l => t*c l)
  let minus := move q r (fun l => -t*c l)
  have fp : fair w A plus := okay t (abs_of_pos ht)
  have fm : fair w A minus := okay (-t) (by rw [abs_neg,abs_of_pos ht])
  have add : loss w p plus + loss w p minus = loss w p q + loss w p q := by
    simp only [loss,← sum_add_distrib]
    exact sum_congr rfl fun l _ => by unfold plus minus move; ring
  have best {z : X → ℝ} (fz : fair w A z) (l : loss w p z ≤ loss w p q) :
      sq z ≤ sq q := hmax _ ⟨fz,fun u fu => l.trans (hq.2 u fu)⟩
  have hi' : sq q + sq q < sq plus + sq minus := by
    simp only [sq,← sum_add_distrib]
    have eq (l : X) : plus l ^ 2 + minus l ^ 2 = q l ^ 2 + q l ^ 2 + 2*(t*c l)^2 := by
      unfold plus minus move r
      ring
    apply sum_lt_sum
    · intro l _
      rw [eq]
      exact le_add_of_nonneg_right (by positivity)
    · exact ⟨i,mem_univ _,by rw [eq]; exact lt_add_of_pos_right _ (by positivity)⟩
  exact hi'.not_ge (add_le_add (best fp (by linarith only [add,hq.2 _ fm]))
    (best fm (by linarith only [add,hq.2 _ fp])))

end Boundless.Curated.CS_J_FAIR_0029.Proof

namespace Boundless.Curated.CS_J_FAIR_0029.Proof
open Finset
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] {n : ℕ}

abbrev Pop (I J : Type) (n : ℕ) := (I × Fin n × Bool) ⊕ J
def groups (n : ℕ) (d : Option J → I) (g : Option J) : Pop I J n → Bool
  | .inl (i,_,_) => decide (i = d g)
  | .inr j => decide (g = some j)

def policy (z : ℝ) : Pop I J n → ℝ
  | .inl (_,_,b) => if b then 1 else 0
  | .inr _ => z

def row (q : Pop I J n → ℝ) (i : I) := ∑ l : Fin n,
  (q (.inl (i,l,true)) + q (.inl (i,l,false)))

omit [Fintype J] in
theorem coreSum (d : Option J → I) (g : Option J) (q : Pop I J n → ℝ) :
    ∑ x : I × Fin n × Bool, (if groups n d g (.inl x) then 1*q (.inl x) else 0) =
      row q (d g) := by
  simp only [Fintype.sum_prod_type,Fintype.sum_bool,groups,decide_eq_true_eq,one_mul]
  rw [sum_eq_single (d g)]
  · simp [row]
  · intro i _ ne
    simp [ne]
  · simp

theorem calcSel (d : Option J → I) (q : Pop I J n → ℝ) (g : Option J) :
    selected (fun _ => 1) (groups n d) q g = row q (d g) + g.elim 0 (fun j => q (.inr j)) := by
  unfold selected
  rw [Fintype.sum_sum_type,coreSum]
  cases g with
  | none => simp [groups]
  | some j => simp [groups]

theorem size (d : Option J → I) (g : Option J) :
    mass (fun _ => 1) (groups n d) g = 2*(n:ℝ) + g.elim 0 (fun _ => 1) := by
  have h := calcSel d (fun _ : Pop I J n => (1:ℝ)) g
  simp only [selected,one_mul,row,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at h
  unfold mass
  rw [h]
  ring

theorem half (d : Option J → I) :
    fair (fun _ => 1) (groups n d) (policy (1/2)) := by
  constructor
  · rintro (⟨i,l,b⟩|j)
    · cases b <;> norm_num [policy]
    · norm_num [policy]
  refine ⟨1/2,fun g => ?_⟩
  rw [calcSel,size]
  cases g <;> simp [row,policy]; ring

omit [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] in
theorem truth : hard (policy (I:=I) (J:=J) (n:=n) 0) := by
  rintro (⟨i,l,b⟩|j)
  · cases b <;> simp [policy]
  · simp [policy]

omit [DecidableEq I] [DecidableEq J] in
theorem halfLoss (n : ℕ) (I J : Type) [Fintype I] [Fintype J] :
    loss (fun _ => 1) (policy (I:=I) (J:=J) (n:=n) 0) (policy (1/2)) =
    (Fintype.card J:ℝ)/2 := by
  simp [loss,Fintype.sum_sum_type,Fintype.sum_prod_type,policy]
  ring

end Boundless.Curated.CS_J_FAIR_0029.Proof

namespace Boundless.Curated.CS_J_FAIR_0029.Proof
open Finset
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] {n : ℕ}

variable {d : Option J → I} {q : Pop I J n → ℝ}
omit [DecidableEq I] [DecidableEq J] [Fintype I] [Fintype J] in
theorem rowBounds (hq : box q) (i : I) : 0 ≤ row q i ∧ row q i ≤ 2*(n:ℝ) := by
  constructor
  · exact sum_nonneg fun l _ => add_nonneg (hq _).1 (hq _).1
  · have y : row q i ≤ ∑ _ : Fin n, (2:ℝ) := sum_le_sum fun l _ =>
      by linarith only [(hq (.inl (i,l,true))).2,(hq (.inl (i,l,false))).2]
    simpa [mul_comm] using y

theorem count (h : hard q) (d : Option J → I) (g : Option J) :
    ∃ a : ℕ, selected (fun _ => 1) (groups n d) q g = (a:ℝ) := by
  classical
  let S := univ.filter (fun i => groups n d g i = true ∧ q i = 1)
  refine ⟨S.card,?_⟩
  unfold selected S
  rw [← sum_boole]
  apply sum_congr rfl
  intro i _
  rcases h i with a|a <;> simp [a]

theorem extremes [Nonempty J] (hn : 0 < n) (h : hard q) (hq : box q)
    {t : ℝ} (e : ∀ g, selected (fun _ => 1) (groups n d) q g =
      t*mass (fun _ => 1) (groups n d) g) : t = 0 ∨ t = 1 := by
  obtain ⟨j⟩ := ‹Nonempty J›
  obtain ⟨a,ha⟩ := count h d none
  obtain ⟨b,hb⟩ := count h d (some j)
  rw [e,size] at hb
  have u := e none
  rw [size] at u
  rw [u] at ha
  rw [calcSel] at u
  simp only [Option.elim,add_zero] at ha hb u
  have ht : t = (b:ℝ)-a := by linarith only [ha,hb]
  have pos : 0 < 2*(n:ℝ) := by positivity
  have r := rowBounds hq (d none)
  have left : 0 ≤ t := by
    by_contra! y
    linarith only [u,r.1,mul_neg_of_neg_of_pos y pos]
  have right : t ≤ 1 := by
    by_contra! y
    linarith only [u,r.2,mul_lt_mul_of_pos_right y pos]
  have m : (a:ℝ) ≤ b := by linarith
  have m' : (b:ℝ) ≤ a+1 := by linarith
  have k : a ≤ b := by exact_mod_cast m
  have k' : b ≤ a+1 := by exact_mod_cast m'
  rcases (show b=a ∨ b=a+1 by omega) with y|y <;> simp [ht,y]

theorem rowCost (hq : box q) (i : I) (g : Option J) (dg : d g = i) {t : ℝ}
    (ht : t = 0 ∨ t = 1)
    (e : selected (fun _ => 1) (groups n d) q g = t * mass (fun _ => 1) (groups n d) g) :
    (n:ℝ) ≤ ∑ l : Fin n, (1-q (.inl (i,l,true))+q (.inl (i,l,false))) := by
  rw [calcSel,size,dg] at e
  have upper := sum_le_sum (s := univ) (fun (l : Fin n) _ => (hq (.inl (i,l,true))).2)
  have low := sum_nonneg (s := univ) (fun (l : Fin n) _ => (hq (.inl (i,l,false))).1)
  simp only [sum_add_distrib,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul,mul_one] at upper ⊢
  simp only [row,sum_add_distrib] at e
  cases g with
  | none =>
    rcases ht with eq|eq <;> simp only [eq,Option.elim] at e <;> linarith
  | some j =>
    have z := hq (.inr j)
    rcases ht with eq|eq <;> simp only [eq,Option.elim] at e <;> linarith [z.1,z.2]

theorem lower [Nonempty J] (hn : 0 < n) (hd : Function.Surjective d)
    (h : hard q) (ff : fair (fun _ => 1) (groups n d) q) :
    (Fintype.card I:ℝ)*n ≤ loss (fun _ => 1) (policy 0) q := by
  obtain ⟨hq,t,e⟩ := ff
  have ht := extremes hn h hq e
  have y : (∑ _ : I, (n:ℝ)) ≤ ∑ i : I, ∑ l : Fin n,
      (1-q (.inl (i,l,true))+q (.inl (i,l,false))) := by
    apply sum_le_sum
    intro i _
    obtain ⟨g,dg⟩ := hd i
    exact rowCost hq i g dg ht (e g)
  have z := sum_nonneg (s := univ) (fun (j : J) _ => (hq (.inr j)).1)
  simpa [loss,Fintype.sum_sum_type,Fintype.sum_prod_type,policy] using add_le_add y z

end Boundless.Curated.CS_J_FAIR_0029.Proof

namespace Boundless.Curated.CS_J_FAIR_0029.Proof
open Finset
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] {n : ℕ}

omit [Fintype I] [Fintype J] in
theorem distinct (n : ℕ) (d : Option J → I) : Function.Injective (groups n d) := by
  intro g h eq
  cases g with
  | none =>
    cases h with
    | none => rfl
    | some j => simpa [groups] using congrFun eq (.inr j)
  | some j =>
    have x := congrFun eq (.inr j)
    simp [groups] at x
    exact x.symm

omit [Fintype I] [Fintype J] in
theorem covers (n : ℕ) {d : Option J → I} (hd : Function.Surjective d) :
    ∀ i, ∃ g, groups n d g i = true := by
  rintro (⟨i,l,b⟩|j)
  · obtain ⟨g,y⟩ := hd i
    exact ⟨g,by simp [groups,y]⟩
  · exact ⟨some j,by simp [groups]⟩

omit [Fintype I] [Fintype J] in
theorem arrangement (hn : 0 < n) (d : Option J → I) (s : Bool)
    (h : if s then ∃ i, ∀ g, d g = i else Function.Injective d) :
    if s then ∃ i, ∀ g, groups n d g i = true
    else ∀ i g k, groups n d g i = true → groups n d k i = true → g=k := by
  cases s with
  | true =>
    obtain ⟨i,hi⟩ := (show ∃ i, ∀ g, d g = i from h)
    exact ⟨.inl (i,⟨0,hn⟩,true),fun g => by simp [groups,hi]⟩
  | false =>
    have y : Function.Injective d := h
    change ∀ i g k, groups n d g i = true → groups n d k i = true → g=k
    rintro (⟨i,l,b⟩|j) g k hg hk
    · simp [groups] at hg hk
      exact y (hg.symm.trans hk)
    · simp [groups] at hg hk
      exact hg.trans hk.symm

theorem exampleFamily [Nonempty I] [Nonempty J] (d : Option J → I) (s : Bool)
    (hd : Function.Surjective d)
    (hs : if s then ∃ i, ∀ g, d g = i else Function.Injective d)
    (m : ℕ) (b : ℝ) (hb : b < 1/2) :
    ∃ n, witness (Option J) (Pop I J n) s m b := by
  have pos : 0 < (1-2*b)*(Fintype.card I:ℝ) := mul_pos (by linarith)
    (by exact_mod_cast Fintype.card_pos)
  obtain ⟨n,h⟩ := exists_nat_gt (max (m:ℝ)
    ((b+1/2)*(Fintype.card J:ℝ)/((1-2*b)*(Fintype.card I:ℝ))))
  obtain ⟨a,z⟩ := max_lt_iff.mp h
  have hn : 0 < n := lt_of_le_of_lt (Nat.zero_le m) (by exact_mod_cast a)
  refine ⟨n,groups n d,policy 0,policy (1/2),distinct n d,covers n hd,?_,
    arrangement hn d s hs,truth,half d,?_⟩
  · intro g
    rw [size]
    cases g <;> simp only [Option.elim] <;> linarith
  · intro q hardq fairq
    apply lt_of_lt_of_le _ (lower hn hd hardq fairq)
    rw [halfLoss]
    simp only [Pop,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,
      Fintype.card_bool,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
    linarith only [(div_lt_iff₀ pos).mp z]

theorem examples (k : ℕ) (hk : 2 ≤ k) (s : Bool) (m : ℕ) (b : ℝ) (hb : b < 1/2) :
    ∃ (X G : Type) (fx : Fintype X) (fg : Fintype G), @Fintype.card G fg = k ∧
       @witness G X fx s m b := by
  let J := Fin (k-1)
  have : NeZero (k-1) := ⟨by omega⟩
  have y : Fintype.card (Option J) = k := by
    simp only [J,Fintype.card_option,Fintype.card_fin]
    omega
  cases s with
  | false =>
    obtain ⟨n,h⟩ := exampleFamily (id : Option J → Option J) false
      Function.surjective_id Function.injective_id m b hb
    exact ⟨_,_,_,_,y,h⟩
  | true =>
    obtain ⟨n,h⟩ := exampleFamily (fun _ : Option J => ()) true
      (fun i => ⟨none,by cases i; rfl⟩) (by simp) m b hb
    exact ⟨_,_,_,_,y,h⟩

end Boundless.Curated.CS_J_FAIR_0029.Proof

open Boundless.Curated.CS_J_FAIR_0029
theorem BR.solution : Boundless.Curated.CS_J_FAIR_0029.OpenProblem := by
  classical
  refine ⟨?_,Proof.examples⟩
  intro X G _ _ _ w p A hw hp ha
  exact ⟨Proof.vertex w p A ha,Proof.localOpt ha,fun _ hq => Proof.gap hw hp ha hq⟩
#print axioms BR.solution

