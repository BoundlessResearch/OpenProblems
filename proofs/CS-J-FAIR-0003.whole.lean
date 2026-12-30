import Boundless.Problems.Curated.CS_J_FAIR_0003
/- CS-J-FAIR-0003. Bin Huang (@benny108), assisted by OpenAI Codex. -/
noncomputable section
namespace Boundless.Curated.CS_J_FAIR_0003
open Finset Polynomial
variable {V : Type} [AddCommGroup V] [Module ℝ V]

theorem roots (k d : ℕ) (p : Polynomial ℝ) (hd : p.natDegree ≤ d)
    (h : ∀ i : Fin (d+1), p.eval (node k d i) = 0) : p = 0 := by
  classical
  by_contra hp
  have inj : Function.Injective (node k d) := by
    intro i j e
    unfold node at e
    have t := (div_left_inj₀ (by positivity : (k:ℝ)*d+1 ≠ 0)).mp e
    exact Fin.ext (by exact_mod_cast t)
  have sub : univ.image (node k d) ⊆ p.roots.toFinset := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hp).mpr (h i))
  have a := (card_le_card sub).trans (p.roots.toFinset_card_le.trans ((card_roots' p).trans hd))
  rw [card_image_of_injective _ inj,card_univ,Fintype.card_fin] at a
  exact Nat.not_succ_le_self d a

theorem extendGrid {f : V → ℝ} {d : ℕ} (hf : degreeAtMost f d)
    (b : V) (F : Finset V) (h : ∀ c, f (sample b F d c) = 0) :
    ∀ c, f (point b F c) = 0 := by
  classical
  have go (I : Finset F) (c : F → ℝ)
      (hc : ∀ i ∉ I, ∃ j, c i = node F.card d j) : f (point b F c) = 0 := by
    induction I using Finset.induction_on generalizing c with
    | empty =>
      choose j hj using fun i => hc i (notMem_empty _)
      rw [funext hj]
      exact h j
    | @insert i I hi ih =>
      let x := b + ∑ j ∈ univ.erase i, c j • j.val
      have e (u : F → ℝ) (hu : ∀ j, j ≠ i → u j = c j) :
          point b F u = x + u i • i.val := by
        unfold point x
        rw [← sum_erase_add univ (fun j : F => u j • j.val) (mem_univ i),← add_assoc]
        congr 2
        exact sum_congr rfl fun j hj => by rw [hu j (mem_erase.mp hj).1]
      obtain ⟨p,hp,eq⟩ := hf x i.val
      have z : p = 0 := by
        apply roots F.card d p hp
        intro j
        let u := Function.update c i (node F.card d j)
        have hh : ∀ k, k ≠ i → u k = c k := fun k hk => Function.update_of_ne hk _ _
        have l := ih u (by
          intro k hk
          by_cases a : k = i
          · subst k; exact ⟨j,Function.update_self _ _ _⟩
          rw [hh k a]
          exact hc k (by simp [a,hk]))
        rw [e u hh,eq,show u i = _ from Function.update_self _ _ _] at l
        exact l
      rw [e c (fun _ _ => rfl),eq,z,eval_zero]
  exact fun c => go univ c (by simp)

theorem inGrid {S : Set V} {b : V} {F : Finset V} (cv : Convex ℝ S) (fr : frame S b F)
    (d : ℕ) (c : F → Fin (d+1)) : sample b F d c ∈ S := by
  let a := fun i => node F.card d (c i)
  have nn (i) : 0 ≤ a i := by unfold a node; positivity
  have small : (∑ i, a i) ≤ 1 := by
    have h (i : F) : a i ≤ (d:ℝ)/((F.card:ℝ)*d+1) :=
      div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_of_lt_succ (c i).isLt) (by positivity)
    refine (sum_le_sum fun i _ => h i).trans ?_
    rw [sum_const,card_univ,Fintype.card_coe,nsmul_eq_mul,← mul_div_assoc]
    exact (div_le_one (by positivity)).mpr (by linarith)
  let w : Option F → ℝ := fun j => j.elim (1-∑ i, a i) a
  let z : Option F → V := fun j => j.elim b (fun i => b+i.val)
  have h : ∑ j, w j • z j ∈ S := by
    apply cv.sum_mem
    · rintro (_|i) _
      · exact sub_nonneg.mpr small
      exact nn i
    · simp [Fintype.sum_option,w]
    · rintro (_|i) _
      · exact fr.1
      exact fr.2.1 i.val i.property
  simp only [Fintype.sum_option,w,z,Option.elim_none,Option.elim_some,smul_add,
    sum_add_distrib,← sum_smul,sub_smul,one_smul] at h
  rw [← add_assoc,sub_add_cancel] at h
  exact h

theorem hasFrame [FiniteDimensional ℝ V] (S : Set V) {b : V} (hb : b ∈ S) :
    ∃ F, frame S b F ∧ F.card ≤ Module.finrank ℝ V := by
  let T := {v | b+v ∈ S}
  obtain ⟨F,hF,hc,e,_⟩ := Submodule.exists_finset_span_eq_linearIndepOn ℝ T
  refine ⟨F,⟨hb,fun _ hi => hF hi,?_⟩,hc.le.trans (Submodule.finrank_le _)⟩
  intro x hx
  rw [e]
  apply Submodule.subset_span
  change b+(x-b) ∈ S
  rwa [add_sub_cancel]

theorem criterion {S : Set V} {b : V} {F : Finset V} {f : V → ℝ} {d : ℕ}
    (cv : Convex ℝ S) (fr : frame S b F) (hf : degreeAtMost f d) :
    (∀ x ∈ S, f x = 0) ↔ ∀ c, f (sample b F d c) = 0 := by
  refine ⟨fun h c => h _ (inGrid cv fr d c),?_⟩
  intro h x hx
  obtain ⟨c,hc⟩ := Submodule.mem_span_iff_of_fintype.mp (fr.2.2 x hx)
  have eq : point b F c = x := (congrArg (fun v => b+v) hc).trans (add_sub_cancel _ _)
  rw [← eq]
  exact extendGrid hf b F h c

variable {T O : Type} [Fintype T]

theorem pairConvex {K : Set (Dist T)} (M : O → T → ℝ) (h : Convex ℝ K) :
    Convex ℝ (pairs K M) := by
  intro x hx y hy a b ha hb e
  refine ⟨h hx.1 hy.1 ha hb e,h hx.2.1 hy.2.1 ha hb e,?_⟩
  have k (p q : Dist T) : obs M (a • p+b • q) = a • obs M p + b • obs M q := by
    funext o
    simp only [obs,Pi.add_apply,Pi.smul_apply,smul_eq_mul,add_mul,sum_add_distrib,mul_sum,mul_assoc]
  simp only [Pi.add_apply,Pi.smul_apply,k,hx.2.2,hy.2.2]

def cross (N D : Dist T → ℝ) (x : Pair T) :=
  N (x false)*D (x true) - N (x true)*D (x false)

omit [Fintype T] in
theorem crossDegree {N D : Dist T → ℝ} {a d : ℕ}
    (hn : degreeAtMost N a) (hd : degreeAtMost D d) : degreeAtMost (cross N D) (a+d) := by
  intro x v
  obtain ⟨p,hp,ep⟩ := hn (x false) (v false)
  obtain ⟨q,hq,eq⟩ := hn (x true) (v true)
  obtain ⟨r,hr,er⟩ := hd (x false) (v false)
  obtain ⟨s,hs,es⟩ := hd (x true) (v true)
  refine ⟨p*s-q*r,(natDegree_sub_le _ _).trans
    (max_le (natDegree_mul_le.trans (Nat.add_le_add hp hs))
      (natDegree_mul_le.trans (Nat.add_le_add hq hr))),?_⟩
  intro t
  simp only [cross,Pi.add_apply,Pi.smul_apply,ep,eq,er,es,eval_sub,eval_mul]

theorem classify {K : Set (Dist T)} {M : O → T → ℝ} (cv : Convex ℝ K)
    {b : Pair T} {F : Finset (Pair T)} (fr : frame (pairs K M) b F)
    {N D : Dist T → ℝ} {a d : ℕ} (hn : degreeAtMost N a) (hd : degreeAtMost D d)
    (nz : ∀ p ∈ K, D p ≠ 0) :
    identified K M (fun p => N p / D p) ↔ check N D b F (a+d) := by
  have h := criterion (pairConvex M cv) fr (crossDegree hn hd)
  simp only [cross,sub_eq_zero] at h
  refine Iff.trans ?_ h
  constructor
  · intro k x hx
    exact (div_eq_div_iff (nz _ hx.1) (nz _ hx.2.1)).mp (k _ hx.1 _ hx.2.1 hx.2.2)
  intro k p hp q hq e
  apply (div_eq_div_iff (nz _ hp) (nz _ hq)).mpr
  exact k (fun i => if i then q else p) ⟨hp,hq,e⟩

theorem linearDeg (g : T → ℝ) : degreeAtMost (expected g) 1 := by
  intro p v
  refine ⟨C (expected g p) + X*C (expected g v),?_,?_⟩
  · exact (natDegree_add_le _ _).trans (max_le (by simp)
      (natDegree_mul_le.trans (by simp)))
  intro t
  simp only [expected,Pi.add_apply,Pi.smul_apply,smul_eq_mul,add_mul,
    sum_add_distrib,mul_sum,mul_assoc,eval_add,eval_mul,eval_C,eval_X]

namespace Binary
def twin (u : Bool) (i : Kind) : ℝ := if (i.1 == i.2) = u then 1/2 else 0

theorem norms (p : Dist Kind) (hp : law p) :
    p (false,false)+p (false,true)+p (true,false)+p (true,true) = 1 := by
  have e := hp.2
  simp [Fintype.sum_prod_type] at e
  linarith

theorem solve (A : Set Kind) (g : Kind → ℝ) :
    identified (types A) readout (expected g) ↔
      (∃ i, i ∉ A) ∨ alternating g = 0 := by
  constructor
  · intro h
    by_cases a : ∃ i, i ∉ A
    · exact Or.inl a
    push Not at a
    have ok (u : Bool) : twin u ∈ types A := by
      refine ⟨⟨?_,?_⟩,fun i hi => (hi (a i)).elim⟩
      · rintro ⟨i,j⟩; cases i <;> cases j <;> cases u <;> norm_num [twin]
      · cases u <;> norm_num [twin,Fintype.sum_prod_type]
    have same : obs readout (twin true) = obs readout (twin false) := by
      funext i
      cases i <;> norm_num [obs,readout,twin,Fintype.sum_prod_type]
    have b := h _ (ok true) _ (ok false) same
    simp [expected,Fintype.sum_prod_type,twin] at b
    right
    unfold alternating
    linarith
  intro h p hp q hq eq
  have a := congrFun eq false
  have b := congrFun eq true
  simp [obs,readout,Fintype.sum_prod_type] at a b
  have c := norms _ hp.1
  have d := norms _ hq.1
  let t := p (true,true)-q (true,true)
  have e : expected g p - expected g q = t * alternating g := by
    have l : p (false,false) = q (false,false)+t := by unfold t; linarith
    have m : p (false,true) = q (false,true)-t := by unfold t; linarith
    have n : p (true,false) = q (true,false)-t := by unfold t; linarith
    have z : p (true,true) = q (true,true)+t := by unfold t; ring
    simp only [expected,Fintype.sum_prod_type,Fintype.sum_bool,l,m,n,z,alternating]
    ring
  apply sub_eq_zero.mp
  rw [e]
  rcases h with ⟨⟨i,j⟩,h⟩|h
  · have pi := hp.2 _ h
    have qi := hq.2 _ h
    have u : t = 0 := by unfold t; cases i <;> cases j <;> linarith
    rw [u,zero_mul]
  rw [h,mul_zero]

theorem flips (A : Set Kind) :
    identified (types A) readout (expected flip) ↔ ∃ i, i ∉ A := by
  rw [solve]
  norm_num [alternating,flip]
end Binary

variable {I : Type} [Fintype I]

theorem certExists (K : Set (Dist T)) (M : O → T → ℝ) (φ : I → Dist T → ℝ) :
    ∃ Z, certificate K M φ Z ∧ Z.card ≤ Fintype.card I ^ 2 := by
  obtain ⟨Z,hz,hc,e,_⟩ := Submodule.exists_finset_span_eq_linearIndepOn ℝ (wedge φ '' pairs K M)
  refine ⟨Z,⟨hz,e⟩,hc.le.trans ((Submodule.finrank_le _).trans ?_)⟩
  rw [Module.finrank_pi,Fintype.card_prod,sq]

omit [Fintype T] in
theorem product (φ : I → Dist T → ℝ) (c d : I → ℝ) (x : Pair T) :
    (∑ j : I × I, c j.1*d j.2*wedge φ x j) =
      feature φ c (x false)*feature φ d (x true)-feature φ c (x true)*feature φ d (x false) := by
  unfold feature
  rw [Fintype.sum_prod_type,sum_mul,sum_mul,← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum,mul_sum,← sum_sub_distrib]
  exact sum_congr rfl fun j _ => by unfold wedge; ring

theorem certTest {K : Set (Dist T)} {M : O → T → ℝ} {φ : I → Dist T → ℝ}
    {Z : Finset (I × I → ℝ)} (h : certificate K M φ Z) (c d : I → ℝ)
    (nz : ∀ p ∈ K, feature φ d p ≠ 0) :
    identified K M (fun p => feature φ c p / feature φ d p) ↔ passes Z c d := by
  constructor
  · intro k z hz
    obtain ⟨x,hx,rfl⟩ := h.1 hz
    rw [product,sub_eq_zero]
    exact (div_eq_div_iff (nz _ hx.1) (nz _ hx.2.1)).mp (k _ hx.1 _ hx.2.1 hx.2.2)
  intro k p hp q hq eq
  let x : Pair T := fun i => if i then q else p
  have hx : x ∈ pairs K M := ⟨hp,hq,eq⟩
  have hz : wedge φ x ∈ Submodule.span ℝ (Z : Set (I × I → ℝ)) := by
    rw [h.2]
    exact Submodule.subset_span ⟨x,hx,rfl⟩
  have van : ∀ z ∈ Submodule.span ℝ (Z : Set (I × I → ℝ)), ∑ j : I × I, c j.1*d j.2*z j = 0 := by
    intro z hZ
    induction hZ using Submodule.span_induction with
    | mem z hz => exact k z hz
    | zero => simp
    | add u v _ _ a b => simp only [Pi.add_apply,mul_add,sum_add_distrib,a,b,add_zero]
    | smul a u _ b =>
      simp only [Pi.smul_apply,smul_eq_mul,mul_left_comm (_ * _) a (u _),← mul_sum,b,mul_zero]
  have r := van _ hz
  rw [product,sub_eq_zero] at r
  exact (div_eq_div_iff (nz _ hp) (nz _ hq)).mpr r

namespace Mediation
variable {H : Type} [Fintype H] [DecidableEq H]

open scoped Classical in
def pureLaw (r : Response H) : Dist (Response H) := fun i => if i = r then 1 else 0

theorem pureOK (r : Response H) : law (pureLaw r) := by
  classical
  exact ⟨fun i => by simp [pureLaw]; split <;> norm_num,by simp [pureLaw]⟩

theorem overlap (p : Bool → Dist H) (a b : Bool) :
    known p a b ↔ ∀ m, p a m = 0 → p b m = 0 := by
  classical
  constructor
  · intro h m hm
    let z : Response H := fun _ => false
    let v : Response H := fun j => decide (j = (a,m))
    have ez (i : Bool) (j : H) : success (pureLaw z) i j = 0 := by
      simp only [success,pureLaw,ite_mul,one_mul,zero_mul,sum_ite_eq',mem_univ,ite_true]; simp [z]
    have ev (i : Bool) (j : H) : success (pureLaw v) i j =
        if (i,j) = (a,m) then 1 else 0 := by
      simp only [success,pureLaw,ite_mul,one_mul,zero_mul,sum_ite_eq',mem_univ,ite_true]; simp [v]
    have e : data p (pureLaw v) = data p (pureLaw z) := by
      funext i j
      rw [data,data,ev,ez]
      split
      · next k =>
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj k
        simp [hm]
      · simp
    have u := h _ _ (pureOK v) (pureOK z) e
    simpa [nested,ev,ez] using u
  intro h q r _ _ eq
  apply sum_congr rfl
  intro m _
  by_cases z : p a m = 0
  · simp [h m z]
  have e := congrFun (congrFun eq a) m
  unfold data at e
  rw [mul_left_cancel₀ z e]
end Mediation
end Boundless.Curated.CS_J_FAIR_0003

open Boundless.Curated.CS_J_FAIR_0003 in
theorem BR.solution : Boundless.Curated.CS_J_FAIR_0003.OpenProblem := by
  refine ⟨?_,?_,fun A => ⟨Binary.solve A,Binary.flips A⟩,fun _ _ _ p _ => Mediation.overlap p⟩
  · intro T O I inst inst' K M φ _
    exact ⟨certExists K M φ,fun _ h => certTest h⟩
  intro T O inst K M _ cv
  exact ⟨fun _ h => hasFrame _ h,fun _ _ fr _ _ _ _ hn hd nz => classify cv fr hn hd nz,linearDeg⟩

#print axioms BR.solution
