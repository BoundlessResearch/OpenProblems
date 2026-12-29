import Boundless.Problems.Curated.ArmstrongCodeFourThree
import ComparatorSolution.Normalize
import ComparatorSolution.Pool

section
-- OddAnchor
open Boundless.Problems.Curated.ArmstrongCodeFourThree Finset
namespace Rows
variable {C : Finset Word}

def link (C : Finset Word) (i j : Col) : ℕ := extra C i j % 2
def paths (C : Finset Word) (i j : Col) : ℕ :=
  ∑ k, link C i k * link C j k

theorem twiceCount (f : Col → Col → ℕ) (sym : ∀ i j, f i j = f j i)
    (zero : ∀ i, f i i = 0) : ∃ r, (∑ i, ∑ j, f i j) = 2*r := by
  let g (i j : Col) := if i < j then f i j else 0
  have e (i j) : f i j = g i j + g j i := by
    rcases lt_trichotomy i j with h|h|h
    · simp [g,h,not_lt.mpr h.le]
    · subst j
      simp [g,zero]
    · simp [g,h,not_lt.mpr h.le,sym i j]
  refine ⟨∑ i, ∑ j, g i j, ?_⟩
  simp_rw [e,sum_add_distrib]
  rw [sum_comm (f:=fun i j => g j i),two_mul]

theorem pathSum (h : IsArmstrong C) (m : C.card = 12) (i : Col) :
    ∑ j, paths C i j = 2 * ∑ j, link C i j := by
  unfold paths
  rw [sum_comm,mul_sum]
  apply sum_congr rfl
  intro k _
  rw [← mul_sum,mul_comm (link C i k)]
  by_cases e : link C i k = 0
  · simp [e]
  have d : extra C k i = 1 := by
    have l := single_le_sum (f:=extra C k) (fun _ _ => Nat.zero_le _) (mem_univ i)
    rw [extraSum h m] at l
    rw [link,symmetric] at e
    omega
  congr 1
  refine Eq.trans ?_ (extraSum h m k)
  apply sum_congr rfl
  intro j _
  rw [link,symmetric]
  by_cases q : j = i
  · rw [q,d]
  have r := extraSum h m k
  rw [← sum_erase_add _ _ (mem_univ i),d] at r
  have a := single_le_sum (f:=extra C k) (fun _ _ => Nat.zero_le _)
    (mem_erase.mpr ⟨q,mem_univ j⟩)
  omega

theorem oddPath (h : IsArmstrong C) (m : C.card = 12) :
    ∃ b z, b ≠ z ∧ paths C b z % 2 = 1 := by
  by_contra! q
  let g (i j : Col) := if i = j then 0 else paths C i j / 2
  have sym (i j) : paths C i j = paths C j i := by
    unfold paths
    apply sum_congr rfl
    exact fun k _ => Nat.mul_comm _ _
  obtain ⟨a,ha⟩ := twiceCount g (by intro i j; simp only [g,sym i j,eq_comm (a:=i) (b:=j)])
    (by intro i; simp [g])
  obtain ⟨d,hd⟩ := twiceCount (fun i j => extra C i j / 2)
    (by intro i j; rw [symmetric]) (by intro i; simp [extra])
  have t (i) : (∑ j, link C i j) + 2 * (∑ j, extra C i j / 2) = 2 := by
    refine Eq.trans ?_ (extraSum h m i)
    rw [mul_sum,← sum_add_distrib]
    apply sum_congr rfl
    intro j _
    unfold link
    omega
  have f (i) : (∑ j, link C i j) = 2 * ∑ j, g i j := by
    have e (j) : paths C i j = (if j = i then paths C i i else 0) + 2 * g i j := by
      by_cases ne : i = j
      · subst j
        simp [g]
      simp only [g,ite_eq_right (Ne.symm ne),zero_add,ite_eq_right ne]
      have := q i j ne
      omega
    have u := pathSum h m i
    rw [sum_congr rfl (fun j _ => e j),sum_add_distrib,← mul_sum] at u
    have w : paths C i i = ∑ j, link C i j := by
      apply sum_congr rfl
      intro j _
      rcases (show link C i j = 0 ∨ link C i j = 1 by unfold link; omega) with p|p <;> simp [p]
    simp only [sum_ite_eq',mem_univ,ite_true,w] at u
    omega
  have e := sum_congr (s₁:=univ) rfl (fun i _ => t i)
  simp only [f,sum_add_distrib,← mul_sum,ha,hd,sum_const,card_univ,smul_eq_mul] at e
  have c : Fintype.card Col = 11 := by simp [Col]
  omega

theorem tightAnchor (h : IsArmstrong C) (m : C.card = 12) :
    ∃ b z a : Col, b ≠ z ∧ b ≠ a ∧ z ≠ a ∧ overlap C b a = 2 ∧ overlap C z a = 2 ∧
      ∀ j : Col, j ≠ a → j ≠ b → j ≠ z → overlap C b j = 2 → overlap C z j ≠ 2 := by
  obtain ⟨b,z,bz,p⟩ := oddPath h m
  have lim : paths C b z ≤ 2 := by
    refine le_trans ?_ (extraSum h m b).le
    apply sum_le_sum
    intro i _
    refine le_trans (Nat.mul_le_mul_left (link C b i) (show link C z i ≤ 1 by unfold link;omega)) ?_
    rw [mul_one]
    exact Nat.mod_le _ _
  have one : ∑ k, link C b k * link C z k = 1 := by change paths C b z = 1;omega
  obtain ⟨a,ha,t⟩ := exists_ne_zero_of_sum_ne_zero (by rw [one];decide :
    ∑ k, link C b k * link C z k ≠ 0)
  have d (i : Col) (ne : link C i a ≠ 0) : i ≠ a ∧ overlap C i a = 2 := by
    have y := single_le_sum (f:=extra C i) (fun _ _ => Nat.zero_le _) (mem_univ a)
    rw [extraSum h m] at y
    rw [link,extra] at ne
    rw [extra] at y
    by_cases r : a = i
    · simp [r] at ne
    rw [ite_eq_right r] at ne y
    exact ⟨Ne.symm r,by omega⟩
  obtain ⟨ba,x⟩ := d b (left_ne_zero_of_mul t)
  obtain ⟨za,y⟩ := d z (right_ne_zero_of_mul t)
  refine ⟨b,z,a,bz,ba,za,x,y,?_⟩
  intro j ja jb jz bj zj
  rw [← sum_erase_add _ _ ha] at one
  have e := single_le_sum (f:=fun k => link C b k * link C z k) (fun _ _ => Nat.zero_le _)
    (mem_erase.mpr ⟨ja,mem_univ j⟩)
  have w : link C b j * link C z j = 1 := by simp [link,extra,jb,jz,bj,zj]
  omega

def cleanTurn (C : Finset Word) (a b z : Col) : Prop :=
  ∀ j, j ≠ a → j ≠ b → j ≠ z → overlap C b j = 2 → overlap C z j ≠ 2

theorem rotateTurn (h : IsArmstrong C) (m : C.card = 12)
    {a b z y : Col} (ab : a ≠ b) (az : a ≠ z) (bz : b ≠ z)
    (ya : y ≠ a) (yb : y ≠ b) (yz : y ≠ z)
    (x : overlap C a b = 2) (w : overlap C a z = 2)
    (good : cleanTurn C a b z) (by2 : overlap C b y = 2) :
    cleanTurn C b a y := by
  intro j jb ja jy aj yj
  have e := rest h m ab x
  have mem : z ∈ (univ.erase a).erase b := by simp [Ne.symm az,Ne.symm bz]
  rw [← sum_erase_add _ _ mem,extra,ite_eq_right (Ne.symm az),w] at e
  by_cases jz : j = z
  · subst j
    apply good y ya yb yz by2
    rw [overlap,inter_comm,← overlap,yj]
  have k := single_le_sum (f:=extra C a) (fun _ _ => Nat.zero_le _)
    (show j ∈ ((univ.erase a).erase b).erase z by simp [jb,ja,jz])
  rw [extra,ite_eq_right ja,aj] at k
  omega

end Rows

end

section
-- Turn27
open Boundless.Problems.Curated.ArmstrongCodeFourThree Finset Rows
namespace Turn27
variable {C : Finset Word} {a b z : Col}

structure Hinge (C : Finset Word) (a b z : Col) : Prop where
  ab : a ≠ b
  az : a ≠ z
  bz : b ≠ z
  first : overlap C a b = 2
  second : overlap C a z = 2
  clean : cleanTurn C a b z

theorem mirror (s : Hinge C a b z) : Hinge C a z b := by
  refine ⟨s.az,s.ab,s.bz.symm,s.second,s.first,?_⟩
  intro j ja jz jb zj bj
  exact s.clean j ja jb jz bj zj

theorem pivot (h : IsArmstrong C) (m : C.card=12) (s : Hinge C a b z)
    {y : Col} (ya : y≠a) (yb : y≠b) (yz : y≠z)
    (e : overlap C b y=2) : Hinge C b a y := by
  refine ⟨s.ab.symm,yb.symm,ya.symm,?_,e,
    rotateTurn h m s.ab s.az s.bz ya yb yz s.first s.second s.clean e⟩
  rw [overlap,inter_comm,← overlap,s.first]

theorem minimum (h : IsArmstrong C) (m : C.card=12) (score : Col → Col → Col → ℕ) :
    ∃ a b z, Hinge C a b z ∧
      (∀ i j k, Hinge C i j k → score a b z ≤ score i j k) ∧
      ∀ y, y≠a → y≠b → y≠z →
        (overlap C b y=2 → score a b z ≤ score b a y ∧ overlap C z y ≠ 2) ∧
        (overlap C z y=2 → score a b z ≤ score z a y ∧ overlap C b y ≠ 2) := by
  classical
  let good (n : ℕ) := ∃ a b z, Hinge C a b z ∧ score a b z=n
  have ex : ∃ n, good n := by
    obtain ⟨b,z,a,bz,ba,za,x,w,c⟩ := tightAnchor h m
    refine ⟨_,a,b,z,⟨ba.symm,za.symm,bz,?_,?_,c⟩,rfl⟩
    · rw [overlap,inter_comm,← overlap,x]
    · rw [overlap,inter_comm,← overlap,w]
  obtain ⟨a,b,z,s,e⟩ := Nat.find_spec ex
  have mn (i j k : Col) (t : Hinge C i j k) : score a b z ≤ score i j k := by
    rw [e]
    exact Nat.find_min' ex ⟨i,j,k,t,rfl⟩
  refine ⟨a,b,z,s,mn,?_⟩
  intro y ya yb yz
  exact ⟨fun f => ⟨mn _ _ _ (pivot h m s ya yb yz f),s.clean y ya yb yz f⟩,
      fun f => ⟨mn _ _ _ (pivot h m (mirror s) ya yz yb f),(mirror s).clean y ya yz yb f⟩⟩
end Turn27

end

section
-- Mark21
open Rows Finset Boundless.Problems.Curated.ArmstrongCodeFourThree Packed Grid Transfer
namespace Mark21
variable {C : Finset Word} {i j k y : Col}

structure Link (C : Finset Word) (i j : Col) : Prop where
  ne : i ≠ j
  two : overlap C i j = 2

theorem flip (e : Link C i j) : Link C j i :=
  ⟨e.ne.symm,by rw [overlap,inter_comm,← overlap,e.two]⟩

def Mark (C : Finset Word) (i : Col) : Prop :=
  ∀ ⦃j k y⦄, Link C i j → Link C i k → j ≠ k → y ≠ i → Link C j y → Link C k y → False

theorem degree (h : IsArmstrong C) (m : C.card = 12)
    (a : Link C i j) (b : Link C i k) (jk : j ≠ k) (c : Link C i y) : y=j ∨ y=k := by
  by_contra! q
  have r := Rows.rest h m a.ne a.two
  have t : k ∈ (univ.erase i).erase j := by simp [jk.symm,b.ne.symm]
  rw [← sum_erase_add _ _ t,extra,ite_eq_right b.ne.symm,b.two] at r
  have v := single_le_sum (f:=extra C i) (fun _ _ => Nat.zero_le _)
    (show y ∈ ((univ.erase i).erase j).erase k by simp [q.1,q.2,c.ne.symm])
  rw [extra,ite_eq_right c.ne.symm,c.two] at v
  omega

theorem inheritMark (h : IsArmstrong C) (m : C.card = 12)
    (a : Link C i j) (p : Mark C i) : Mark C j := by
  intro u v t b c uv tj d e
  rcases degree h m b c uv (flip a) with rfl|rfl
  · exact p a d tj.symm uv.symm c (flip e)
  · exact p a e tj.symm uv b (flip d)

theorem marked (h : IsArmstrong C) (m : C.card = 12) :
    ∃ i j k, Link C i j ∧ Link C i k ∧ j ≠ k ∧ Mark C i := by
  obtain ⟨b,z,a,bz,ba,za,x,w,c⟩ := tightAnchor h m
  have x' := flip (show Link C b a from ⟨ba,x⟩)
  have w' := flip (show Link C z a from ⟨za,w⟩)
  refine ⟨a,b,z,x',w',bz,?_⟩
  intro u v t l r uv ta d e
  rcases degree h m x' w' bz l with rfl|rfl <;>
    rcases degree h m x' w' bz r with eq|eq
  · exact uv eq.symm
  · subst v
    exact c t ta d.ne.symm e.ne.symm d.two e.two
  · subst v
    exact c t ta e.ne.symm d.ne.symm e.two d.two
  · exact uv eq.symm

def name (f : Col → Label) (i : Col) := num (eqPairs (f i))

structure Model (C : Finset Word) (f : Col → Label) : Prop where
  table : goodTable f
  agree : ∀ i j, overlap C i j = meet (f i) (f j)

def Hit (C : Finset Word) (f : Col → Label) (n : ℕ) :=
  ∃ i, Mark C i ∧ name f i = n

def Rep (C : Finset Word) (z : ℕ) := ∃ f, Model C f ∧ Hit C f Slice.a ∧ Hit C f Slice.b ∧ Hit C f z

theorem move {f : Col → Label} (p : Equiv.Perm Index) (s : E)
    (t : Hit C f (code p s)) : Hit C (rename p f) (code id s) := by
  obtain ⟨i,d,e⟩ := t
  have r := inj (labels (f i)) (tiny p s) (e.trans (Transfer.numeric p s).symm)
  have j : send p (eqPairs (rename p f i)) = send p (patt s) :=
    (renEdges p (Equiv.refl Sym) (f i)).trans r
  have k : eqPairs (rename p f i) = patt s := Finset.map_injective _ j
  exact ⟨i,d,(congrArg num k).trans (each s)⟩

theorem route {L R : E} {z : ℕ} {ok : ℕ → Bool} {t : Pass}
    (v : verify L R ok z t = true) (g : Rep C z) :
    ∃ w, ok w = true ∧ Rep C w := by
  simp only [verify,Bool.and_eq_true,beq_iff_eq,List.all_eq_true] at v
  obtain ⟨⟨⟨⟨⟨⟨h,l⟩,r⟩,u⟩,x⟩,y⟩,w⟩ := v
  have e : Function.LeftInverse (readAt t.fromRows) (readAt t.toRows) :=
    fun i => h i (List.mem_finRange i)
  let p := Equiv.ofBijective (readAt t.toRows) (Finite.injective_iff_bijective.mp e.injective)
  obtain ⟨f,q,h1,h2,h3⟩ := g
  have s (a : E) (v : among z (code p a) = true) : Hit C (rename p f) (code id a) := by
    apply move
    simp only [among,Bool.or_eq_true,beq_iff_eq] at v
    rcases v with (k|k)|k
    · rw [k];exact h1
    · rw [k];exact h2
    · rw [k];exact h3
  have d : Model C (rename p f) := by
    refine ⟨renGood p (fun _ => Equiv.refl _) _ q.table,?_⟩
    intro i j
    rw [rename,rename,renMeet,q.agree]
  exact ⟨_,w,rename p f,d,l ▸ s L u,r ▸ s R x,s _ y⟩
end Mark21

end

section
-- Root21
open Rows Finset Boundless.Problems.Curated.ArmstrongCodeFourThree Packed Grid Transfer
open Rows Finset Boundless.Problems.Curated.ArmstrongCodeFourThree Packed Grid Transfer Mark21 Row16
namespace Pick16
variable {C : Finset Word} {i j : Col}
def score (f : Label) := value 0 (num (eqPairs f)) + value 3 (num (eqPairs f))
def Normal (C : Finset Word) (i j : Col) (t : Col → Label) :=
  Model C t ∧ t i = first ∧ t j = second

theorem keep {t : Col → Label} (g : Normal C i j t) (p : Equiv.Perm Index)
    (d : ∀ r, first (p r) = first r ∧ second (p r) = second r) :
    Normal C i j (rename p t) := by
  refine ⟨⟨renGood p (fun _ => Equiv.refl _) _ g.1.table,?_⟩,?_,?_⟩
  · intro a b
    rw [rename,rename,renMeet,g.1.agree]
  · unfold rename
    rw [g.2.1]
    exact funext fun r => (d r).1
  · unfold rename
    rw [g.2.2]
    exact funext fun r => (d r).2

theorem pick (k : Col) (h : ∃ t, Model C t ∧ t i = first ∧ t j = second) :
    ∃ t, Model C t ∧ t i = first ∧ t j = second ∧ ordered (num (eqPairs (t k))) := by
  classical
  let Q (n : ℕ) := ∃ t, Normal C i j t ∧ score (t k) = n
  have a : ∃ n, Q n := by
    obtain ⟨t,u⟩ := h
    exact ⟨_,t,u,rfl⟩
  obtain ⟨t,u,v⟩ := Nat.find_spec a
  have low (p : Equiv.Perm Index)
      (d : ∀ r, first (p r) = first r ∧ second (p r) = second r)
      (d0 : ∀ j ∈ hi, p j = j ∧ 0 < j ∧ p 0 < j)
      (d3 : ∀ j ∈ hi, p j = j ∧ 3 < j ∧ p 3 < j) :
      score (t k) ≤ value (p 0) (num (eqPairs (t k))) + value (p 3) (num (eqPairs (t k))) := by
    rw [v,← action _ p 0 d0,← action _ p 3 d3]
    exact Nat.find_min' a ⟨_,keep u p d,rfl⟩
  refine ⟨t,u.1,u.2.1,u.2.2,?_,?_⟩
  · have b := low (Equiv.swap 0 1) (by decide) (by decide) (by decide)
    rw [score,Equiv.swap_apply_left,show (Equiv.swap (0 : Index) 1) 3 = 3 by decide] at b
    exact Nat.le_of_add_le_add_right b
  · have b := low (Equiv.swap 3 4) (by decide) (by decide) (by decide)
    rw [score,Equiv.swap_apply_left,show (Equiv.swap (3 : Index) 4) 0 = 0 by decide] at b
    exact Nat.le_of_add_le_add_left b
end Pick16

namespace Mark21
variable {C : Finset Word} {f : Col → Label} {a b : Col}

theorem normalize (g : Model C f) (d : Link C a b) :
    ∃ t, Model C t ∧ t a = first ∧ t b = second := by
  have h := g.table
  have ab := d.ne
  have x := (g.agree a b).symm.trans d.two
  have r (i : Sym) := (margins (f a) (f b) i).trans (h.1 a i)
  have s (j : Sym) : ∑ i, tab (f a) (f b) i j = 3 := by
    rw [← h.1 b j,← margins (f b) (f a) j]
    apply sum_congr rfl
    intro i _
    rw [tab,tab,inter_comm]
  obtain ⟨u,v,t⟩ := shape _ r s ((meetFormula _ _).symm.trans x)
  have m (i j : Sym) : tab first second i j =
      tab (fun k => u.symm (f a k)) (fun k => v.symm (f b k)) i j := by
    rw [← t i j]
    simp only [tab,Equiv.symm_apply_eq]
  obtain ⟨p,hp⟩ := pairAlign _ _ _ _ m
  let q := fun i : Col => if i = a then u else v
  have a0 : ren p (q a) (f a) = first := by
    simp only [q,ite_true];exact funext fun i => (hp i).1
  have b0 : ren p (q b) (f b) = second := by
    simp only [q,ite_eq_right ab.symm];exact funext fun i => (hp i).2
  exact ⟨_,⟨renGood p q f h,fun i j => (g.agree i j).trans
    (renMeet p (q i) (q j) _ _).symm⟩,a0,b0⟩

theorem start (h : IsArmstrong C) (m : C.card = 12) :
    ∃ z ∈ Route.reps, Rep C z := by
  obtain ⟨i,j,k,ij,ik,jk,mi⟩ := marked h m
  obtain ⟨r,hr,_⟩ := number h m i
  have g : Model C (fun j t => r t j) := ⟨toTable h m r hr,transportMeet r hr⟩
  obtain ⟨t,s,x,y,ord⟩ := Pick16.pick k (normalize g ij)
  let P := fun l => eqPairs (t l)
  have ph : feasible P := (reprIff P).mpr ⟨t,s.table,fun _ => rfl⟩
  have u := Rows.rest h m ij.ne.symm (flip ij).two
  have l := single_le_sum (f:=extra C j) (fun _ _ => Nat.zero_le _)
    (show k ∈ (univ.erase j).erase i by simp [ik.ne.symm,jk.symm])
  rw [u,extra,ite_eq_right jk.symm,s.agree] at l
  have dom : domainD (P k) := by
    rw [domainD,← x,← y]
    exact ⟨ph.1 k,(s.agree i k).symm.trans ik.two,ph.2.2 j k jk,
      show meet (t j) (t k) ≤ 2 by omega,noThree ph i j k ij.ne ik.ne jk⟩
  have test := (exactD (ph.1 k)).mpr dom
  rw [Grid.anchors.1,Grid.anchors.2] at test
  have a0 : name t i = Slice.a := by rw [name,x]; exact Grid.anchors.1
  have b0 : name t j = Slice.b := by rw [name,y]; exact Grid.anchors.2
  have p : Rep C (num (P k)) := ⟨t,s,⟨i,mi,a0⟩,⟨j,inheritMark h m ij mi,b0⟩,
    k,inheritMark h m ik mi,rfl⟩
  have v := Grid.covered Route.verified (ph.1 k)
  rw [Ordered16.guardD,show testD Slice.a Slice.b (num (P k)) = true from test,
    Bool.not_true,Bool.false_or,show decide (Row16.ordered (num (P k))) = true from decide_eq_true ord,
    Bool.not_true,Bool.false_or] at v
  obtain ⟨w,e,rw'⟩ := route v p
  exact ⟨w,List.contains_iff_mem.mp e,rw'⟩

theorem least (h : IsArmstrong C) (m : C.card = 12) (rank : ℕ → ℕ) :
    ∃ z ∈ Route.reps, Rep C z ∧ ∀ w ∈ Route.reps, Rep C w → rank z ≤ rank w := by
  classical
  let Q (n : ℕ) := ∃ z ∈ Route.reps, Rep C z ∧ rank z = n
  have e : ∃ n, Q n := by
    obtain ⟨z,k,t⟩ := start h m
    exact ⟨_,z,k,t,rfl⟩
  obtain ⟨z,k,t,r⟩ := Nat.find_spec e
  refine ⟨z,k,t,?_⟩
  intro w i u
  rw [r]
  exact Nat.find_min' e ⟨w,i,u,rfl⟩
end Mark21

end

section
-- Step21
open Rows Finset Boundless.Problems.Curated.ArmstrongCodeFourThree Packed Grid Transfer Slice
namespace Mark21
variable {C : Finset Word} {f : Col → Label} {z y d : ℕ}
def adj (x y : ℕ) := x != y && tally 3 (x &&& y) == 2

theorem adjacent {i j : Col} (h : Model C f) (e : adj (name f i) (name f j) = true) :
    Link C i j := by
  simp only [adj,Bool.and_eq_true,bne_iff_ne,beq_iff_eq] at e
  refine ⟨fun eq => e.1 (congrArg _ eq),?_⟩
  have u := e.2
  rw [name,name,mask,Packed.size (sub (labels _))] at u
  rw [h.agree,meet]
  omega

theorem pushHit (h : IsArmstrong C) (m : C.card = 12) (s : Model C f)
    (u : Hit C f d) (v : hits f y) (e : adj d y = true) : Hit C f y := by
  obtain ⟨i,t,rfl⟩ := u
  obtain ⟨j,rfl⟩ := v
  exact ⟨j,inheritMark h m (adjacent s e) t,rfl⟩

theorem square (s : Model C f) (u : Hit C f a) (v : Hit C f b) (w : Hit C f z)
    (hy : hits f y) (az : adj a z = true) (bz : b ≠ z) (ya : y ≠ a)
    (by' : adj b y = true) (zy : adj z y = true) : False := by
  have ab : adj a b = true := by decide
  obtain ⟨i,t,x⟩ := u
  obtain ⟨j,_,p⟩ := v
  obtain ⟨k,_,rfl⟩ := w
  obtain ⟨l,rfl⟩ := hy
  rw [← x,← p] at ab
  rw [← x] at az ya
  rw [← p] at bz by'
  exact t (adjacent s ab) (adjacent s az) (fun e => bz (congrArg _ e))
    (fun e => ya (congrArg (name f) e)) (adjacent s by') (adjacent s zy)

def via (d y : ℕ) (t : Pass) :=
  let p := readAt t.toRows
  let ok := fun x => x == a || x == d || x == y
  (List.finRange 12).all (fun i => readAt t.fromRows (p i) == i) &&
    ok (code p Route.L) && ok (code p Route.R) && ok (code p t.target)

theorem shifted {t : Pass} (s : Model C f) (u : Hit C f a) (v : Hit C f d) (w : Hit C f y)
    (e : via d y t = true) : Rep C (code id t.target) := by
  simp only [via,Bool.and_eq_true,beq_iff_eq,List.all_eq_true] at e
  obtain ⟨⟨⟨h,l⟩,r⟩,g⟩ := e
  have q : Function.LeftInverse (readAt t.fromRows) (readAt t.toRows) :=
    fun i => h i (List.mem_finRange i)
  let p := Equiv.ofBijective (readAt t.toRows) (Finite.injective_iff_bijective.mp q.injective)
  have take' (c : E) (k : (code p c == a || code p c == d || code p c == y) = true) :
      Hit C (rename p f) (code id c) := by
    apply move
    simp only [Bool.or_eq_true,beq_iff_eq] at k
    rcases k with (e|e)|e
    · rw [e]; exact u
    · rw [e]; exact v
    · rw [e]; exact w
  have t' : Model C (rename p f) := by
    refine ⟨renGood p (fun _ => Equiv.refl _) _ s.table,?_⟩
    intro i j
    rw [rename,rename,renMeet,s.agree]
  have hl : code id Route.L = a := by decide
  have hr : code id Route.R = b := by decide
  exact ⟨_,t',hl ▸ take' _ l,hr ▸ take' _ r,take' _ g⟩
end Mark21

end

section
-- Gate21
open Rows Finset Boundless.Problems.Curated.ArmstrongCodeFourThree Packed Grid Transfer Slice
namespace Mark21
variable {C : Finset Word} {f : Col → Label} {z y : ℕ} {rank : ℕ → ℕ}

structure Chosen (C : Finset Word) (rank : ℕ → ℕ) (f : Col → Label) (z : ℕ) : Prop where
  arm : IsArmstrong C
  card : C.card = 12
  s : Model C f
  u : Hit C f a
  v : Hit C f b
  w : Hit C f z
  mem : z ∈ Route.reps
  low : ∀ w ∈ Route.reps, Rep C w → rank z ≤ rank w

theorem choose (g : Goal) (rank : ℕ → ℕ) :
    ∃ C f z, Chosen C rank f z := by
  obtain ⟨C,h,m⟩ := reduction.mp g
  obtain ⟨z,r,⟨f,s,u,v,w⟩,l⟩ := least h m rank
  exact ⟨C,f,z,h,m,s,u,v,w,r,l⟩

inductive Cause where
  | both
  | side (right : Bool) (t : Pass)

def check (rank : ℕ → ℕ) (z y : ℕ) : Cause → Bool
  | .both => adj a z && b != z && y != a && adj b y && adj z y
  | .side r t =>
    let d := if r then z else b
    let w := code id t.target
    adj d y && via d y t && Route.reps.contains w && decide (rank w < rank z)

theorem reject (c : Chosen C rank f z) (reason : Cause)
    (e : check rank z y reason = true) : ¬ hits f y := by
  intro h
  cases reason with
  | both =>
    simp only [check,Bool.and_eq_true,bne_iff_ne] at e
    exact square c.s c.u c.v c.w h e.1.1.1.1 e.1.1.1.2 e.1.1.2 e.1.2 e.2
  | side r t =>
    simp only [check,Bool.and_eq_true,List.contains_iff_mem,decide_eq_true_eq] at e
    have u : Hit C f (if r then z else b) := by split;exact c.w;exact c.v
    have v := pushHit c.arm c.card c.s u h e.1.1.1
    exact (Nat.not_lt_of_ge (c.low _ e.1.2 (shifted c.s c.u u v e.1.1.2))) e.2

def blocked (rank : ℕ → ℕ) (z : ℕ) : List (ℕ × Cause) → ℕ
  | [] => 0
  | (i,r)::l => if check rank z (Bank.column i) r then 2^i ||| blocked rank z l else 0

def Absent (z : ℕ) (rank : ℕ → ℕ) (mask : ℕ) :=
  ∀ C f, Chosen C rank f z → ∀ i, mask.testBit i = true → ¬ hits f (Bank.column i)

theorem sound (l : List (ℕ × Cause)) {n : ℕ} (e : blocked rank z l = n) :
    Absent z rank n := by
  subst n
  intro C f c i
  induction l with
  | nil => simp [blocked]
  | cons t l ih =>
    obtain ⟨j,r⟩ := t
    rw [blocked]
    split
    next q =>
      rw [Nat.testBit_or,Bool.or_eq_true,Nat.testBit_two_pow,decide_eq_true_eq]
      rintro (rfl|h)
      · exact reject c r q
      · exact ih h
    next => simp

theorem join {m n : ℕ} (s : Absent z rank m) (t : Absent z rank n) : Absent z rank (m ||| n) := by
  intro C f c i e
  rw [Nat.testBit_or,Bool.or_eq_true] at e
  exact e.elim (s C f c i) (t C f c i)
end Mark21

end

section
-- Ranks21
namespace Mark21
def weight (z : Nat) : Nat := (if z < 342344087695265800 then (if z < 324488975598223372 then (if z < 183522410699423762 then (if z < 181349621086816258 then (if z < 180514525010722834 then (if z < 180505750224764946 then 19 else 7) else (if z < 180515628783239186 then 35 else (if z < 181345240236689410 then 54 else 66))) else (if z < 182484297842769922 then (if z < 181358398003480578 then 60 else 38) else (if z < 182678539852841090 then 5 else (if z < 182686206306566146 then 18 else 63)))) else (if z < 189230899497811970 then (if z < 184931417653250050 then (if z < 184736097561493506 then 62 else 6) else (if z < 184946789879136258 then 59 else (if z < 185774193366269970 then 57 else 16))) else (if z < 190277780209401874 then (if z < 189433898626711682 then 36 else 46) else (if z < 324476915162284044 then 20 else (if z < 324481296061956108 then 49 else 50))))) else (if z < 329347730197452812 then (if z < 326607764367429896 then (if z < 325952593958354952 then (if z < 324490079370739724 then 9 else 13) else (if z < 325965753335562248 then 10 else (if z < 325965891307126792 then 25 else 24))) else (if z < 326678133111670920 then (if z < 326655043908550664 then 37 else 0) else (if z < 327074378271948812 then 42 else (if z < 328855148958863624 then 65 else 48)))) else (if z < 333420305261283464 then (if z < 329910680184422796 then (if z < 329889106564218892 then 68 else 43) else (if z < 331034372545184140 then 69 else (if z < 333340040384102408 then 11 else 2))) else (if z < 334405475195945356 then (if z < 334392693407350796 then 39 else 55) else (if z < 335528085057181708 then 51 else (if z < 337776603483341196 then 67 else 41)))))) else (if z < 1207035225687983360 then (if z < 434052075400282144 then (if z < 342414605593085960 then (if z < 342344103676084488 then (if z < 342344099414151176 then 77 else 75) else (if z < 342344120880726280 then 15 else (if z < 342414589080633480 then 74 else 73))) else (if z < 342837639470254088 then (if z < 342414609855021192 then 72 else 14) else (if z < 342837656047194120 then 32 else (if z < 343401675584831624 then 34 else 30)))) else (if z < 451488096298008736 then (if z < 436906355641567392 then (if z < 434658971052198048 then 27 else 56) else (if z < 441391246796210208 then 40 else (if z < 451488066369028192 then 3 else 31))) else (if z < 1193757383659095428 then (if z < 1191484027421590532 then 33 else 70) else (if z < 1198239390489904132 then 17 else (if z < 1207035209707947040 then 71 else 78))))) else (if z < 3459107595809194380 then (if z < 1443975496951406596 then (if z < 1441754722909429824 then (if z < 1207035242843079936 then 21 else 79) else (if z < 1441758966873989184 then 26 else (if z < 1441767883360247872 then 28 else 8))) else (if z < 2472484993935493256 then (if z < 2450278190074183688 then 29 else 23) else (if z < 2594251682376583170 then 52 else (if z < 2607586486350251396 then 61 else 53)))) else (if z < 6917864383116744716 then (if z < 4657006790362480644 then (if z < 4650251390384619524 then 58 else 22) else (if z < 4665799730879144192 then 1 else (if z < 4776071805297248392 then 64 else 47))) else (if z < 9516141611473977348 then (if z < 6917865486923334028 then 44 else 45) else (if z < 13835380246549370892 then 4 else (if z < 18483124826186318096 then 12 else 76)))))))
def catalog : List (Nat × Nat) := [(2450278190074183688,0x300380030000000000430003000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200010000000000000000000000000000000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000284000008100000000000000000000000000000000000000000010000000000000000000000000000000),
(343401675584831624,0x214a020000000004000001000000000000000000200021000000000000000041003000000000000000000000000000000000000000000000000000000000000000000090000005a08050804d4ad00020000022000000000000009810000002000000000000000000050000000000000000000000000000000000000000000000000000000000000200800002220007800000000000000000000000000060000000208001000004000000000000000000000000081004000000000000800000000000000000000000810080000a0004000004000000000000000000000),
(4650251390384619524,0x900101003000000000600030000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001a00000024004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000040000000000000000000000000000000000000000000000000000000000000000000000002000040000000000000000000000000000000000),
(434052075400282144,0x3000080000000000000000000000000000000000000000000000000080050000000000000000000000000000000000005040000000000100000000000000000000000006400006040028021500040000000000000000000000000000000020000000000002000000000000000c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b41c100000040000000000000008000000000000001000000200040400400000000000000000000000000800000100000000010000000000000000000000),
(1441758966873989184,0x80202000000000007200000000000000000000000040400000000000084030000000000000000000000000000300000000000000040000000000000000000000000000440000020000000015000140000000000000010000000000000000000000000000000000000000000000000000000008a00004400000000000000000000000000000000800010410418050000002001000000000000040000200000000000000000000000000000000000000000000000800200000000400000000000000000000000000000400002000001000008000000000000000000000),
(325965753335562248,0x800020000000000000000000000000000000000000000200000000008300580400000000000000000000000000080000080800000400000000000000000000000000000088000000c0105010001a04000000000001000000000000000000000000000000002008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020048200004882580001180000000000000000000000003000020400048000080000000000000000000000000608001080010100100000000000000000000000),
(1441754722909429824,0x1c024000000000000800000000000000000000000000000040000000070000000000000000000000000000000000200000900000000002a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000140000000000000000000000000000000000000000000181006200802b020000ac90000900000000000000000000000000000000000000000000000000000000000008000020000400c00000000000000000000000002000000000000000000128000000000000000000000),
(342837656047194120,0x2000000000000000000000100000100000000000000001011100000008800101000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000840000000020041800200000000000004000080c0000000000400001001130020000000000000100001000000050008000280a0000000d0000000000000000000000170010800000262400012000000000000000000000084911001080004988000000000000000000000000009210800c204c332280110000000000000000000000),
(451488096298008736,0x24020030000000000001a40000004000000000000000002000000000000000000200000040010000080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008000000000000490000000003000000100000000000000000000001000000000020040000200000000000000008400400000880000000010000000000000000000001108000002a200000001200000000000000000000002400810a043a1454400010000000000000000000002000008000000133100000000000000000000000000),
(325965891307126792,0x200040000000000004000000000000000000000000000004000000000085000000000000000000000000000000828000400000000000000000000000000000000000000440000802000000000020400000000000000000000000040000004010004004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000808400012e00008000004000000000000000000000000b000000000000000000000000000000000000000082000000100010000008000000000000000000000),
(451488066369028192,0x108800200000000000080000000000000000000000000a00300000000000a0000000000a00000000200000000000000000000000000000000000000000000000000000002000000000020080000000000000010000000000000000220000020400000000000000000000002000000000000000000000000000000000000000000000000000000000000000000800200000000000000000000000000000030000800102000000000000000000000000000000000005200a20a80800000800000000000000000000000003c00000000110000020000000000000000000000),
(342837639470254088,0x8080400000000000008000010000000000000000000010010000000000100500000000000000000000000000000000000000000000000000000000000000000000000000008000000508000800408000000000000000000000000000000000000000000000000000000000000000000000000000000002010000000000000000000001004010000000082000008902008000050000000000000000000000150107c0000020420001800000000000000000000002200200108040450000000000000000000000000002020040082000100000010000000000000000000000),
(1443975496951406596,0x1022400000000000001072d000000000000000000000000480000000002000040000000000000000000000000000008000000000000084502000000000000000000000000440000020000000000014000000000000000000000000001000004020000000080000000000000000000000000000000020000140000000008000000000000000000000004020780022a20040000140000090000140000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000200000110002000000000000a300000000),
(4776071805297248392,0x606400808028012400802030880048040000000000100000b666b30020000000020006082000000000000200000000000000000000000000000000000000000000000023c38800a108830910010840c02800200080000082440081016440d224004100200000080c0000000404000100000022800346005801300708000a50000008002400090000000000000000000000000000000000000000000003f0200000308c80016fc88002042121002090000020b058206ec3b244cc1e47025800000a00000000300029b280401fd833183012802a210008300000620c000),
(329347730197452812,0x77600021978f4900f09ac0304004100043643200000018f97000bd14ed000002002808334881404201200200158089f9c3100036022210000002003301000100402000400c3fdedd78b030532f200220050600802060033e2183000000000000000000000000000000000000000000000000000b00d161fb710517d94c0489000401000238240400003f004bc5f95067c20eac8008285c503500002100000f34042bea54314000d49728000100300240d0000010000000000000000000000000000000000000000001b30b6ad1e3830e00f6a000206501618000008260a0),
(180514525010722834,0x20001402001000100000000000000000001c11204008000784001010c0005000000000000000000000000400408002040010080c102000000000000000000000000000000000008000000000114140000043000007001141f140000400000201c0002180004400001000000000004c7a0600000000000000000000000000000000000000000000890001882882104089c6c0100000100000000010c40b0418800500004006b50400000000000000000000042f11c03c9000f89a21000000040000001000020820000000000000000000000000000000000000000000),
(324476915162284044,0x21070c802580da003000000800800006000000021098420200000048000048000100000000000000030060003310011240000008050880a000000800003001000000000000000000000000000000000000000000000000000000000c305bcc01010034200c781c40000808050f0020300c0680003031600cf0020b14550802000a280300400111040044c103830409228690c0030008300000000c400568002000404200a18508024008000000000000000800100000000000000000000000000000000000000000010400004402141c4017605020280008400000000c09),
(324481296061956108,0xe4940a904a4889050a004048080000000000000800242400000200010040200000000000000000000c820904006d020217040004090000000004010341000000860000000065b02308c01bbbe0e21620000000014003030000d030000000000000000000000000000000000000000000000000001031600cf0020b14100802000a2803004001110400409000020000a086c051001000301000800041112800c800c0c20088000022000000000040008200400040000000000000000000000000000000000000000001002812a6c20090803aa0440400242000400000c2a2),
(2607586486350251396,0x250000be000248200070b00000850110000000000010400c88106e28000040000010890c000030200000000307a10207f10060ea120203000000100004000000043000003000000000000000000000000000000000000000000000080a1b488c8e8002d01124100160940800000350000000000b380065c270005861c5448c020005121030000000010544000d7df02526014418082b80080000000080400e4005e06d941090c0ad201020020000404000000180000000000000000000000000000000000000000001f401092d18810d0014cc0ec2e40c41880000000000),
(337776603483341196,0x29c000a0008252807c06146800000000000020000000001a502067105000c00801000004030000000000000000048000100102001600031200000000000000000004438980000000000000000000000000000000000000000000000811c108008000010001860040000000008c42494d0c20800f3000028086008e67d5000804000002008070101400288142028cb020260a8c8000000200000100000000083081485d28293042f7240010000002800000000000000000000000000000000000000000000000000001c40c10891803060906c0203080007a0800000440a8),
(333420305261283464,0x60085000060600620400400000000000000000000000000002060f8b20008000000000000200000000000004000180215000000000011000000000000000000000000000808200000c020301000010000000000c3040a001000210081400844020000805202098408000000000a00004028a800000000000000000000000000000000000000000000000000000000000000000000000000000000000000033a70004410edc893823480222820000280080000a5b14812854f2025070183000000000000000000000034620254a3540283cc6c20020000000000000000220),
(326607764367429896,0x2030090c400000000280c00e000000000000000000400020002963740000000008110000000000000000000000010000100001000200001800000000000000006092408c00000000000000000000000000000000000000000000000000a88204e61014080002024000000030a000180b8400000d54801c900820204001000000300004000522d0000000000000000000000000000000000000000000000024008020051180249400281024000002040800490106a34000220528b4300032000000000004000000000320c00c03002a0f0120000000100000a8a000000000),
(3459107595809194380,0x800986000000fb082b60408344300000010801008000016021000016b88c0800000a00a0008dc0020000000309040fd944000268c0000986000240068000000300009c4030000000000000000000000000000000000000000000000020004c2680000000e20c110800400000400400042807e008b008006100000805f74000060000000a00103004307b84070e37810426000db800148c800a880098098837b10282e37d023e0002460080e0b0111000880085c0000000000000000000000000000000000000000003f3810023ff00989888c0492001080901084a004000),
(189230899497811970,0x400004000350000470448400000000000000001021808210100f6ee80c041008500000000000000000000000000000190c00404004010001000000000000000000000000000400020010000e01000c1000000000001000000000000000000180000000000080004000000000000000000000000c8002000000800300f845c0000000002000000300000000000000000000000000000000000000000000002f0400c1702ab8833ef5ac040001400000000000000bbf846000f030900c0809004004100000010c000800000000000000000000000000000000000000000000),
(328855148958863624,0x4540003117017510d00120305040000000000000060018f8224094148800000b0000000f0104011000000000190000094600050464020080000000030000010020040058003f088004b140400d21122000000040021400406150000000000000000000000000000000000000000000000000000d54801c9838013052050040083000400004261000000000000000000000000000000000000000000000000b3806c0c5b0296082c31600186000028200000441a10c1cb33c31042403c00000004008a0000000000220c000a0a300820000068c280a800000a90000000000),
(326678133111670920,0x834000020600d00c000080012200c000000000000000000000090fcc2900000000000110000000000030000009440010040000002601960320000001000000000120030180000000000000000000000000000000000000000000000814208c40200a0801200088408001000000e28004038a8006a480340a20000f005001090000c30044021004c400000000000000000000000000000000000000000000335200c10305659b1003482001000000e800084058c6a240102a0428f030203300000000000400000080034807080400213cf008110000000014000000803000),
(334392693407350796,0xb06cb1000008c40001004003000028490004210090300440004bd93704b41089080300000000b006002202a40570804058000080051200800408000004010001000000002f0f02082e0045078030600000002024c00403860030002965d2220040060620608450020008202c040060100800000000000000000000000000000000000000000000000d840c50490f4045832b00000080000008000000a1039500d4dd83e198051d40010400040080010010410500000000000000000000000000000000000000000038be06746185119197c89102400002060200083b294),
(342344099414151176,0xcb567488a9360120026ac0f20002c0088020108040112065c00bd67c0b6501801c00540b5003a081548002482000000000000000000000000000000000000000000000000a3030045831c09adc99441002a2810340800190818910000000000000000000000000000000000000000000000000002a246049ea421b8050020a1aa03c1809610443440042a08c005ad46900cac382142800120884484900b814e222002ff1de44070b80203b4300600298800cc14a04f63656ac55c201408220200508a0068120007234186b65af22e54362e83cc407902ded005e06000190),
(342414605593085960,0x4586326b2439bac01a0038c2180825006040000590a0000230190b08040a600130109400080065010334088220000000000000000000000000000000000000000000000001e9e11fc0883d43e08270000000002464010008615e000000000000000000000000000000000000000000000000000c899d000e95820511340020200389211802004440000ad0017a003cb20e90b8002008100082000101770002de04ebc00d8c810831410402b1c7c4100010c002840032b2569c55a100e02204200108a00e0400007235608a07f8a5841404889408002490c5120800010112),
(329889106564218892,0x850002000204e0510400810000000000001388410001004c000520c000040000000000000000000204800818c203000160002054a0000000000000341000000000000000000e0040280009000002000000000200c0040186003000000000000000000000000000000000000000000000000000450c9000a95420dd5380020020000301008060608001840425050f0248008ba0000000100000240002290070402604ffc09000368001c0000000000007000018000000000000000000000000000000000000000000173c8255a34000f06245c8800080008400400014068),
(4665799730879144192,0x631c211006a0cc5f04365050020400a105005020240c91c0c00ad316903c094094000211005000000902402400000000000000000000000000000000000000000000000000820400a50260fc4081cc1b50000414008210220800008400b0e00c0a842c80f00ca50ca2205011081400008010000821e000700010000080032202400030c00c8000000003008dadc400c2b7841001c00807600042408488a0400000000000000000000000000000000000000000090e6b2d104042000360105002000401080000402002c0440100008b8098650800402188000044a0600040),
(184931417653250050,0xc3600002400290068b0a38850000414400000011342000d030100104bc0090180000080800000002421006006c310690340200546400110210322400d02410010000004015b43f04e0448070012a0001008000844840380181038000000000000000000000000000000000000000000000000000e0c24533ec800c1c75908300808810e000000e00063743006d46a08422000000070000304000001410008b180b202f482988008704508004b1080061250001021f112d76bd0c243c52110313900880403204004010000000000000000000000000000000000000000000),
(2594251682376583170,0x3ef30be13c6077ca13009320000082000000040203415201102504062c0f5141100030020000c100011070a0211950131d00205100200183544000400003c02000000005b0000000000000000000000000000000000000000000000a3045ccc30bcc040002380c7088aacc02210082100000000ccc5d700cc0000f55201a3c80010011000000010000818003160c0cc6269030210000140000000804026060b42002c00e071810214000000040000200144418000080378b058a20002b75430380180019e000004c04000000000000000000000000000000000000000000),
(334405475195945356,0x61c809001640800004060444340003840000000000000028c0029992c00690040410000448020300000000000244808615840000160010860000000101000000000401928182be608066007001210200000000001800c446401020029079c0684000300b021404008000004088c0580c08008000000000000000000000000000000000000000000000a05122c0d9d6a40409c004810400400000008000003f2b3149183e41804020000230020001400080000000000000000000000000000000000000000000000002f43010c218030819f48000301000f0018000088280),
(436906355641567392,0xd40000800a0000040010000420010000000000000000100050003a38240000040000000000400000021000000c0800c040000000221020030000000000000000400248008003400c058008620400014281000000080208000004800000000000000000000000000000000000000000000000000b4dc5160031a02005008006000c0012830000093800000000000000000000000000000000000000000000070001a2895419018097a020a5220001400084a8b4015400800c030c30001b30a02a000002a40000000001320080af60020200300cc000000028000000000088),
(327074378271948812,0x8a5cc30406d0780180e000500081000824134100b08801080005f723004b00048000000000001000200220230b853c8845000007cb14618d00c4090400804180000800000000000000000000000000000000000000000000000000080842e83407002040870c7400014440100200268c8200000a0020001000000084cc048000208030103886446000514406557ea4b5d8353208000081000a824001280037e8024f8f8200d1b550004000c420504c10060485c000000000000000000000000000000000000000000348ec24c4189219199c8d180008002042340101c2f0),
(1191484027421590532,0x365359b80000cfcb33895040000410002428110020011ccb7000001c13342406500018010100800018808c004804042c44000108e000b4ad4a448000800003030000002800000000000000000000000000000000000000000000000c04008fcf00000000db54fa070004000011100000c0400580fc61409340000755c4dc80c00000ccec040c0e00065fa109be1de82b46000a810203108141300018120702d441736381d2184003284011043002200021014200000000000000000000000000000000000000000002c64c0003e800142f8ce20240026c20021221004a0c),
(181349621086816258,0x370b80c00c0043aaa508c4040c000000000040020880200b0807849c040000002000a00000004100040340800c4cb6000c4200442c00010248322000c020900100000052108e20c39031025e15806afe01240009000000030000003000000000000000000000000000000000000000000000000fd03801c0e29821003480000212e080030002002060fc23070f00558208cff08809005002a000a02022c0793529902a4029016c2124608028324400158402004f9c4021c29204926c49110040018021014149801004000000000000000000000000000000000000000000),
(180515628783239186,0x91f816000100d8008000444020000e00000000822a880258c00290e800151000000000000000020c6000000400340800040000000000c08c000cc100010840300c00000005f19600007400c0814006f6100000014960061000d06044701d48848d00b82023301d3404000840100060300817822000000000000000000000000000000000000000000089c3c38b7e82bcc6fde244120000000000000010c4360807902f504680531000984004804800800001402dfe086d0862204064322000008004400000040d8280000000000000000000000000000000000000000000),
(189433898626711682,0xc00a010119141a112a4100100000800000090000c00001080007b503f24008008000000000000002000e22000d108ab010aa0001000d000502c0200000002100000000000010c000008c2004a4800811500000001400f848105001000608001000000045460880040000000020b4820040000200000000000000000000000000000000000000000000bac30080282802427b5e200000000410080800000009000040001501a20fce680000000000000000028e5fd782025f80097482a9444080140000101cc0100048000000000000000000000000000000000000000000),
(342414589080633480,0x6b46b66726bb72d11a00554000020406600020020f400002000d0b480600754132082044000444800933f580200000000000000000000000000000000000000000000000063c2206c86e8fcb00c2da00004224000001080a33d0200f0446c87201c008405210fe000041480341108215c40080000000000000000000000000000000000000000000008abc01bb0036b20c70a00102080180808001101a00115430f583000c84283448880208400020901089400c06aef647d701015340348088801802d00418c04cc56a1725b8a649e0348b1482122400000000003cc406),
(1207035209707947040,0xf673267e60008d7b943201215aa88000600904342218893dc49000f28316800c0d100a003a922004095620620000000000000000000000000000000000000000000000000cdb0cafa000000f27d9039d950018000122b0458009001acc400fce10000000f5ad062f2285a00090e3c80c320a0410000000000000000000000000000000000000000000594fc5c3fac397da0006300820b124120a601000a82a4b2c879a123128c001a1e0c00120410102400000a46e5400b52402da2e1b231202208080320402300883c94b00113a00479e8d512b6021880800440000c002),
(6917865486923334028,0x6036400006805408c00000113000a3000000110000000008400864d5b0921843040b40500085400000000000062304864400000004408009020030000000000082c0000050148940002120500280481000000008800080060030600010068808c1890280100c0100000008284080000c2801a0000000000000000000000000000000000000000000001c80c00520582066feb0000000010400004000000039600000244802062374000180010000004000000000000000000000000000000000000000000000000003ffa008c41083180810840020000000800018000000),
(2472484993935493256,0x340000008c18b033200000020288002940008001000000800000d0c900000030002000062864000002000000000000000000000000000000000000000000000000000000006684005102240040000908800100000100000120002253346a20c060000000084000000e000000008200200040106a0005723c4600201e50000a500000082004000000000000000000000000000000000000000000000000003b908e0ecf00959021c0002082004000000aa002002d300a14af000343cd320000000415000000a010001c6c019ed4c40060f861002a0004a00010040124000),
(183522410699423762,0xe90eac900351cff92738c08c80200001000102010b20003d202b8dfc00008020020000008600c00080850c000148c2e1441000480b3810b21000080104000c8c03c0000000000000000000000000000000000000000000000000000000c32c8900002200c00c438422040a301800040191c0200a10006080d2004300311400003100800018040f0a403c004b00141407883ff124000040000000800028e3224404381a8221181532288800001060020160048015fb432407e004836d0d880170041408330000688020000000000000000000000000000000000000000000),
(18483124826186318096,0x7c57d90047c99844c4d75151220502064010000149000000000000000000000000000000000000000000000007d00807044400068708e0a10a45200514040540000a00c090000000000000000000000000000000000000000000000eb720bf98078075a0bb0062080009024100006351204cc203995f087009a00cc084096490823c80002240000198f55947947801b4863a80454410500080002050004c3ab68d7af95a88b603a090ae2108280800500044408efdbd100823146207921cbb160100d60100046000179c978184100c099968811028600000328020001180),
(6917864383116744716,0xf05260010e8862c020010100000000000000200004000008000cd302e082280600b085082100000000000000091310a0200408040670408a000000000800000200000002a10009080240c080e0d0095002d80020301200000b4008011108d20000040014062000080400020000024140003a40000000000000000000000000000000000000000000001c800650620800609619a00000010400004000000006300300001000407f7d400020000003800000000000000000000000000000000000000000000000000002f44074202402006426482000130400290c20000000),
(335528085057181708,0x208f8301446da87c85f13201249040009188010044020160a000eb03a299301008c44430a0700008081001460512813803040034922a940800020023010000004060000004fa0e085085a0a5292e30000104902095000040016a000000000000000000000000000000000000000000000000000ae0800c370000189d330021081c45a0800404644000c3841bfae902281d4d300800284c0100384000000010b208c005140381d800280000320080012c0000003000000000000000000000000000000000000000000349e4e603a5423926064104180a008c320800658208),
(1207035242843079936,0x1253a7bdc0009efb9c0003c3aaa40000208404082228891211500055d217800ca1a14a000a700010280a20a20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000051b30f0c5200000000621f5a5882550000d828106438f2039a4f484ad70000338e7a50500000020040430244001527745dbde03de9300058b2010b8000ad3de140c0045ef369f8818e56480000004820004001100000300c56f240056dc0210ad3bb95ec0044020048000680003f09500290300a5bc055948401008100882686003d0),
(181358398003480578,0xf00300000000040000000000000000000000000300040004200939f000c0000400000000000000000010000020001000483108800000815f02008000000000000000000000080000000143001000400e0000000d000000000000001000500400103ab3080000401800008031000e8000101400000000000000000000000000000000000000000000006c00020014000100fff45102000000000000000000360005500a000680db196400000000000000000000007e8040e5f0c490f448010180004800100108000004000000000000000000000000000000000000000000),
(329910680184422796,0x8e9000a1267456b0f8693bf8404aa8360011f8020084106810409b3c46000001018203036805440104000000266472663f80018b060002100000000701000220000242190b40bf66e7649270002002000100e22108024044401000000000000000000000000000000000000000000000000000031f691868b0220028080000f88222121004021000001b6003e5f95067a2022c8008281c5035000021000008e009eea39428a002f7241c0a202940001070e00000000000000000000000000000000000000000000000f40c435f00c20f00024ce03102900a080000f76028),
(342344087695265800,0x612e370454236411c19c01118002380194201110840695e40009b35850bc400d0480a145a0005802000041151000000000000000000000000000000000000000000000000a30b0000837c0b8fe99440002a28103c08002908129200db956f78804c4ddb08e0c4d0000120a500008315022028000000000000000000000000000000000000000000000f041c69a1e445a16ea5008142220000624400100402903359f9b323328d54081e0c08120490900401000a1fcf166106298406230184082caa60544e044300883eaebb50208580909f0882b604040448200a0000e64),
(342344120880726280,0xa35b77045a766410c1eb5151880a088980201000440534bc0002e66c00e4514d14825405008058218c00410d1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000061480a1b403a42ea0f90cfa008422008430003ad90a1e800eaa6500300b504880cc026010483c8000098886400052ab0e9a52536386b55202000820004a80204a80e807ee0297ac186d7680688004020000001400081305c2c3e6b60820444203e004502c05040102000200b01220fe518610e11111280d2014408800a37cdfe03001),
(181345240236689410,0xca0c00800350b7f5c6384c0c00c000000001120108842037a306fb9c002880100a004005000232002a80335c03844963840c04cc2300a1297400121504002144000003a0400000000000000000000000000000000000000000000002007236081ca8b908c00d463d02008031080e840130162007d03801c0e2b861013490000212e0800310064022608000180000550593f0c39a1800a0180004141809038f861a073a40350a67fd15400096002000886910801fa243a50762040b900910d444104808000212681000000000000000000000000000000000000000000000),
(434658971052198048,0x1e31197024002500084380032200100000000c000014a14402c96c4a240000247100000008033000010000a0340901040500087804500100a00000000000300066047803800000000000000000000000000000000000000000000004232c40d2a6b0086a0c26049e0000050c841c0020037102032185569511b020850a8006030c00160b000001f88a000000000000000000000000000000000000000000182544808cd72b80300044001a01002110088086203c80002f0c0ca82c0cdc00000040000282800408000308030aa482633eb009110010002017000268803500),
(1198239390489904132,0x42caef2a00086d21336be380004a000484020305930003cf00000c8a0c1080c823070021400a003908049049f8c03f3dd0080421000f002c7833014400268040000009426b50e972000000f461315e3b08100800300a94031838416100087cf200000009b54f217004c200031b00000c0cc058000000000000000000000000000000000000000000016a204ebcebf4940000732066820300082041025a831440d5dd83e1a804001e01060c1c4090d61010410300000000000000000000000000000000000000000016bca000b9300afd287498200096481008404003109),
(184946789879136258,0x87000420840262017d620011000001000001000c60040b43010ea208c0000000000000d0000000c001015002c004e1d6064401858012103001c010110084000000c0008115e814e000b0842201802002000000000180009104001000014454221842c402180102500040210080000021800440a108a04f1f00000c00d382000108042022050102804000000000000000000000000000000000000000000091956c83abc08f001ef05acc0000a00820158800605d3242e7eff00243f000115fc304400840001840080000000000000000000000000000000000000000000),
(182686206306566146,0xedfc2b00161a6c47013c510002008004000000820443682c0006ac0fa03c700600000000400250001500140047b460c344480009e724e1a05810020400a02141200005a280bf3c605c04508498c4c21d900000400240000a03918040060600cc005622004210c91c0008ec28000481000812042c30e0453009000c0c84c2100198021400020100d002000000000000000000000000000000000000000000300502793080e10e1f281030001a68600230800490185e42db106204224404000f10808153c80000201110000000000000000000000000000000000000000000),
(180501369391153170,0x0),
(180505750224764946,0x0),
(182484297842769922,0x0),
(182678539852841090,0x0),
(184736097561493506,0x0),
(185774193366269970,0x0),
(190277780209401874,0x0),
(324488975598223372,0x0),
(324490079370739724,0x0),
(325952593958354952,0x0),
(326655043908550664,0x0),
(331034372545184140,0x0),
(333340040384102408,0x0),
(342344103676084488,0x0),
(342414609855021192,0x0),
(441391246796210208,0x0),
(1193757383659095428,0x0),
(1207035225687983360,0x0),
(1441767883360247872,0x0),
(4657006790362480644,0x0),
(9516141611473977348,0x0),
(13835380246549370892,0x0)]
end Mark21

end

section
-- Shared23
open Rows Finset Boundless.Problems.Curated.ArmstrongCodeFourThree Packed Grid Transfer Slice
namespace Mark21
variable {z s t m n i x : ℕ}

def Family (s m : ℕ) := ∀ C f, IsArmstrong C → C.card = 12 → Model C f →
  Hit C f a → Hit C f b → (∀ w ∈ Route.reps, Rep C w → weight s ≤ weight w) →
  ∀ i, m.testBit i = true → ¬ hits f (Bank.column i)

def packB (s : ℕ) : List (ℕ × Pass) → ℕ
  | [] => 0
  | (i,u)::l => if check weight s (Bank.column i) (.side false u)
    then 2^i ||| packB s l else 0

theorem carry (l : List (ℕ × Pass)) (e : packB s l = m) : Family s m := by
  subst m
  intro C f arm card md u v low i
  induction l with
  | nil => simp [packB]
  | cons x l ih =>
    obtain ⟨j,r⟩ := x
    rw [packB]
    split
    next q =>
      rw [Nat.testBit_or,Bool.or_eq_true,Nat.testBit_two_pow,decide_eq_true_eq]
      rintro (rfl|h)
      · intro g
        simp only [check,Bool.and_eq_true,List.contains_iff_mem,decide_eq_true_eq] at q
        have w := pushHit arm card md v g q.1.1.1
        exact Nat.not_lt_of_ge (low _ q.1.2 (shifted md u v w q.1.1.2)) q.2
      · exact ih h
    next => simp

theorem accumulate (h : Family s m) (g : Family t n) (e : weight s ≤ weight t) :
    Family t (m ||| n) := by
  intro C f a' b' d u v low i hi
  rw [Nat.testBit_or,Bool.or_eq_true] at hi
  exact hi.elim (h C f a' b' d u v (fun w j k => le_trans e (low w j k)) i)
    (g C f a' b' d u v low i)

def back (p : Index → Index) (m : ℕ) : List (ℕ × ℕ × E) → ℕ
  | [] => 0
  | (i,j,e)::l => if m.testBit j && code id e == Bank.column j && code p e == Bank.column i
    then 2^i ||| back p m l else 0

theorem shuttle (h : Family s m) (le : weight s ≤ weight z) (p q : ℕ)
    (hp : ((List.finRange 12).all (fun i => readAt q (readAt p i) == i) &&
      code (readAt p) Route.L == a && code (readAt p) Route.R == z) = true)
    (l : List (ℕ × ℕ × E)) (e : back (readAt p) m l = n) : Absent z weight n := by
  subst n
  intro C f c i
  simp only [Bool.and_eq_true,beq_iff_eq,List.all_eq_true] at hp
  have inv : Function.LeftInverse (readAt q) (readAt p) := fun j => hp.1.1 j (List.mem_finRange j)
  let r := Equiv.ofBijective (readAt p) (Finite.injective_iff_bijective.mp inv.injective)
  have md : Model C (rename r f) := by
    refine ⟨renGood r (fun _ => Equiv.refl _) _ c.s.table,?_⟩
    intro i j
    rw [rename,rename,renMeet,c.s.agree]
  have u : Hit C (rename r f) a := by
    have u := move r Route.L (show Hit C f (code (readAt p) Route.L) from hp.1.2.symm ▸ c.u)
    rwa [show code id Route.L = a by decide] at u
  have v : Hit C (rename r f) b := by
    have v := move r Route.R (show Hit C f (code (readAt p) Route.R) from hp.2.symm ▸ c.w)
    rwa [show code id Route.R = b by decide] at v
  have ban := h C _ c.arm c.card md u v (fun w j k => le_trans le (c.low w j k))
  induction l with
  | nil => simp [back]
  | cons d l ih =>
    obtain ⟨x,j,t⟩ := d
    rw [back]
    split
    next ok =>
      rw [Nat.testBit_or,Bool.or_eq_true,Nat.testBit_two_pow,decide_eq_true_eq]
      rintro (rfl|g)
      · simp only [Bool.and_eq_true,beq_iff_eq] at ok
        intro hit
        apply ban j ok.1.1
        rw [← ok.1.2]
        apply Transfer.take r
        exact ok.2.symm ▸ hit
      · exact ih g
    next => simp

def twice18 (x : ℕ) := let d := Plane.layers 66 0 x; d.two ^^^ (d.two &&& d.three)
theorem count18 (hi : i < 1776) (hx : x < 2^66) (h : (twice18 x).testBit i = true) :
    tally 4 (x &&& Bank.column i) = 2 := by
  have d := Plane.full i hi hx
  simp only [twice18,Nat.testBit_xor,Nat.testBit_and] at h
  obtain ⟨_,u,v,_⟩ := d
  generalize (Plane.layers 66 0 x).two.testBit i = l at *
  generalize (Plane.layers 66 0 x).three.testBit i = r at *
  cases l <;> cases r <;> simp_all; omega

theorem adj18 (hi : i < 1776) (hx : x < 2^66) (hh : tally 4 x = 4)
    (h : (twice18 x).testBit i = true) : adj x (Bank.column i) = true := by
  have t := count18 hi hx h
  have ne : x ≠ Bank.column i := by
    intro e
    rw [← e,Nat.and_self,hh] at t
    contradiction
  simp only [adj,Bool.and_eq_true,bne_iff_ne,beq_iff_eq]
  exact ⟨ne,by rw [Plane.clip 3,t];decide⟩

theorem bound18 {w : ℕ} (k : m < 2^w) (hi : m.testBit i = true) : i < w := by
  by_contra! u
  have t := Nat.testBit_lt_two_pow (lt_of_lt_of_le k (Nat.pow_le_pow_right (by decide) u))
  simp [hi] at t

theorem block18 (k : m < 2^1776) (h : z < 2^66 ∧ tally 4 z = 4 ∧ adj a z = true ∧ b ≠ z)
    (e : m &&& twice18 b &&& twice18 z = m)
    (d : m &&& (Plane.layers 66 0 a).two = 0) : Absent z weight m := by
  intro C f c i hi hy
  have l := bound18 k hi
  have g := congrArg (fun x : ℕ => x.testBit i) e
  simp only [Nat.testBit_and,hi,Bool.true_and,Bool.and_eq_true] at g
  have ya : Bank.column i ≠ a := by
    intro u
    have y := (Plane.full i l (show a < 2^66 by decide)).2.1.mpr
      (by rw [u,Nat.and_self];decide)
    have j := congrArg (fun x : ℕ => x.testBit i) d
    simp [hi,y] at j
  exact square c.s c.u c.v c.w hy h.2.2.1 h.2.2.2 ya
    (adj18 l (by decide) (by decide) g.1) (adj18 l h.1 h.2.1 g.2)

theorem useFamily {k : ℕ} (a : Family s m) (b : Absent z weight n)
    (h : weight s ≤ weight z) (e : k &&& (m ||| n) = k) : Absent z weight k := by
  intro C f c i hi
  have u : Absent z weight m := fun C f c =>
    a C f c.arm c.card c.s c.u c.v (fun w j t => le_trans h (c.low w j t))
  apply join u b C f c i
  have l := congrArg (fun x : ℕ => x.testBit i) e
  simpa [Nat.testBit_and,hi] using l
end Mark21

end
