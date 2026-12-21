import Boundless.Problems.Curated.CopyComplementOneCounter
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.DeriveFintype

/-
Literature note for CS-H-NLP-0017, Halava, Harju, Nowotka and Sahla, Problem 1.
Jihyeok Park, Korea University COSE215, Lecture 15, Example 7, slides 18-20
(5 May 2025), gives the binary PDA with one counting symbol and a bottom test.
https://plrg.korea.ac.kr/courses/cose215/2025_1/slides/lec15-handout.pdf
This independent Lean development handles all finite alphabets directly,
using a silent second marker for odd lengths. No priority claim.
-/
open Boundless.Problems.Curated.CopyComplementOneCounter
namespace SplitWitness

inductive Q (α : Type) where
  | first
  | down (a : α)
  | up (a : α)
  | last
  | done
  deriving Fintype

variable {α : Type} [Fintype α]
open Q

inductive Edge (z : Bool) : Q α → Option α → Q α → Fin 3 → Prop
  | push (x) : Edge z first (some x) first 2
  | mark (a) : Edge z first (some a) (down a) 1
  | pop (a x) : Edge z (down a) (some x) (down a) 0
  | middle (a) : z = true → Edge z (down a) none (up a) 1
  | grow (a x) : Edge z (up a) (some x) (up a) 2
  | differ (a b) : a ≠ b → Edge z (up a) (some b) last 1
  | odd (a) : Edge z (up a) none last 1
  | shrink (x) : Edge z last (some x) last 0
  | finish : z = true → Edge z last none done 1

def machine (α : Type) [Fintype α] : OCA α where
  σ := Q α
  fin := inferInstance
  start := first
  accept := {done}
  step q x z := {v | Edge z q x v.1 v.2}

def second (a : α) (n : ℕ) (w : List α) : Prop :=
  ∃ x y : List α, y.length = n + x.length ∧
    (w = x ++ y ∨ ∃ b, a ≠ b ∧ w = x ++ b :: y)

def middlePart (a : α) (n : ℕ) (w : List α) : Prop :=
  ∃ y r : List α, y.length = n ∧ w = y ++ r ∧ second a 0 r

def initial (n : ℕ) (w : List α) : Prop :=
  ∃ x a r, w = x ++ a :: r ∧ middlePart a (n + x.length) r

def good : Q α → ℕ → List α → Prop
  | first => initial
  | down a => middlePart a
  | up a => second a
  | last => fun n w => w.length = n
  | done => fun _ w => w = []

theorem back {q q' : Q α} {n m : ℕ} {w v : List α}
    (h : Move (machine α) (q,n,w) (q',m,v)) (ok : good q' m v) : good q n w := by
  obtain ⟨s,d,e,u,t⟩ := h
  change Edge (n == 0) q s q' d at e
  cases e <;> simp [good] at u t ok ⊢
  · obtain ⟨x,a,r,eq,hx⟩ := ok
    exact ⟨_ :: x,a,r,by rw [u,eq]; rfl,by simpa [t,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hx⟩
  · exact ⟨[],_,v,by simpa using u,by simpa [t] using ok⟩
  · obtain ⟨y,r,hy,hv,hs⟩ := ok
    exact ⟨_ :: y,r,by simp; omega,by rw [u,hv]; rfl,hs⟩
  · rename_i a z
    simp at z
    exact ⟨[],w,by simp [z],by simp,by simpa [t,z,u] using ok⟩
  · rename_i a z
    obtain ⟨x,y,hy,hv⟩ := ok
    refine ⟨z :: x,y,by simp; omega,?_⟩
    rcases hv with eq | ⟨b,ne,eq⟩
    · exact Or.inl (by rw [u,eq]; rfl)
    · exact Or.inr ⟨b,ne,by rw [u,eq]; rfl⟩
  · rename_i a b ne
    exact ⟨[],v,by simpa [t] using ok,Or.inr ⟨b,ne,by simpa using u⟩⟩
  · exact ⟨[],v,by simpa [t] using ok,Or.inl (by simpa using u.symm)⟩
  · rw [u,List.length_cons]; omega
  · rename_i z
    simp at z
    simp [← u,ok,z]

theorem sound {w : List α} (h : Accepts (machine α) w) : initial 0 w := by
  obtain ⟨q,hq,n,r⟩ := h
  change q = (done : Q α) at hq
  subst q
  have go {p : Q α × ℕ × List α}
      (hr : Relation.ReflTransGen (Move (machine α)) p (done,n,[])) :
      good p.1 p.2.1 p.2.2 := by
    induction hr using Relation.ReflTransGen.head_induction_on with
    | refl => rfl
    | @head a c mv _ ih =>
      rcases a with ⟨a,l,s⟩
      rcases c with ⟨c,m,v⟩
      exact back mv ih
  exact go r

def run (q : Q α) (n : ℕ) (w : List α) :=
  Relation.ReflTransGen (Move (machine α)) (q,n,w) (done,0,[])

theorem tailRun (y : List α) : run last y.length y := by
  induction y with
  | nil =>
    exact Relation.ReflTransGen.head (b := (done,0,[])) ⟨none,1,Edge.finish rfl,rfl,Or.inr (Or.inl ⟨rfl,rfl⟩)⟩ .refl
  | cons a y ih =>
    exact Relation.ReflTransGen.head (b := (last,y.length,y)) ⟨some a,0,Edge.shrink a,rfl,
      Or.inl ⟨rfl,Nat.succ_pos _,rfl⟩⟩ ih

theorem secondRun (a : α) (n : ℕ) (w : List α) (h : second a n w) : run (up a) n w := by
  obtain ⟨x,y,hy,hw⟩ := h
  induction x generalizing n w with
  | nil =>
    simp at hy hw
    subst n
    rcases hw with rfl | ⟨b,ne,rfl⟩
    · exact Relation.ReflTransGen.head (b := (last,w.length,w)) ⟨none,1,Edge.odd a,rfl,Or.inr (Or.inl ⟨rfl,rfl⟩)⟩ (tailRun w)
    · exact Relation.ReflTransGen.head (b := (last,y.length,y)) ⟨some b,1,Edge.differ a b ne,rfl,Or.inr (Or.inl ⟨rfl,rfl⟩)⟩ (tailRun y)
  | cons z x ih =>
    have v : ∃ r, w = z :: r ∧ (r = x ++ y ∨ ∃ b, a ≠ b ∧ r = x ++ b :: y) := by
      rcases hw with rfl | ⟨b,ne,rfl⟩
      · exact ⟨_,rfl,Or.inl rfl⟩
      · exact ⟨_,rfl,Or.inr ⟨b,ne,rfl⟩⟩
    obtain ⟨r,rfl,hr⟩ := v
    exact Relation.ReflTransGen.head (b := (up a,n+1,r)) ⟨some z,2,Edge.grow a z,rfl,Or.inr (Or.inr ⟨rfl,rfl⟩)⟩
      (ih (n+1) r (by simp at hy; omega) hr)

theorem middleRun (a : α) (n : ℕ) (w : List α) (h : middlePart a n w) :
    run (down a) n w := by
  obtain ⟨y,r,rfl,rfl,hs⟩ := h
  induction y with
  | nil =>
    exact Relation.ReflTransGen.head (b := (up a,0,r)) ⟨none,1,Edge.middle a rfl,rfl,Or.inr (Or.inl ⟨rfl,rfl⟩)⟩
      (secondRun a 0 r hs)
  | cons z y ih =>
    exact Relation.ReflTransGen.head (b := (down a,y.length,y ++ r)) ⟨some z,0,Edge.pop a z,rfl,Or.inl ⟨rfl,Nat.succ_pos _,rfl⟩⟩ ih

theorem initialRun (n : ℕ) (w : List α) (h : initial n w) : run first n w := by
  obtain ⟨x,a,r,rfl,hx⟩ := h
  induction x generalizing n with
  | nil =>
    exact Relation.ReflTransGen.head (b := (down a,n,r)) ⟨some a,1,Edge.mark a,rfl,Or.inr (Or.inl ⟨rfl,rfl⟩)⟩
      (middleRun a n r hx)
  | cons z x ih =>
    exact Relation.ReflTransGen.head (b := (first,n+1,x ++ a :: r)) ⟨some z,2,Edge.push z,rfl,Or.inr (Or.inr ⟨rfl,rfl⟩)⟩
      (ih (n+1) (by rw [show n+1+x.length=n+(z::x).length by simp; omega]; exact hx))

omit [Fintype α] in
theorem noncopy {w : List α} (h : initial 0 w) : ¬ ∃ u, w = u ++ u := by
  obtain ⟨x,a,r,rfl,y,v,hy,rfl,z,t,ht,hz⟩ := h
  rintro ⟨u,eq⟩
  rcases hz with rfl | ⟨b,ne,rfl⟩
  · have := congrArg List.length eq
    simp at this
    omega
  · have lens := congrArg List.length eq
    simp at lens
    have split : x ++ a :: (y ++ z ++ b :: t) = u ++ u := by simpa using eq
    have l : u.length = x.length + z.length + 1 := by omega
    have left : u = x ++ a :: u.drop (x.length+1) := by
      have uv : x ++ [a] ++ (y ++ z ++ b :: t) =
          (u.take (x.length+1)) ++ (u.drop (x.length+1) ++ u) := by
        rw [← List.append_assoc (u.take _),List.take_append_drop]
        simpa using split
      have p := List.append_inj_left uv (by simp; omega)
      calc
        u = u.take (x.length+1) ++ u.drop (x.length+1) := (List.take_append_drop _ _).symm
        _ = _ := by rw [← p]; simp
    have right : u = u.take x.length ++ b :: t := by
      have uv : (x ++ a :: (y ++ z.take z.length)) ++ b :: t =
          (u ++ u.take x.length) ++ u.drop x.length := by
        rw [List.append_assoc u,List.take_append_drop]
        simpa using split
      have p := List.append_inj_right uv (by simp; omega)
      rw [p,List.take_append_drop]
    have k : x ++ a :: u.drop (x.length+1) = u.take x.length ++ b :: t := left.symm.trans right
    have q := List.append_inj_right k (by simp; omega)
    exact ne (List.cons.inj q).1

omit [Fintype α] in
theorem witness (w : List α) (h : ¬ ∃ u, w = u ++ u) : initial 0 w := by
  let k := w.length / 2
  by_cases par : w.length = k+k
  · let u := w.take k
    let v := w.drop k
    have hu : u.length = k := by simp [u]; omega
    have hv : v.length = k := by simp [v]; omega
    have eq : w = u ++ v := (List.take_append_drop _ _).symm
    have diff : ∃ i, ∃ hi : i < u.length, ∃ hj : i < v.length, u[i] ≠ v[i] := by
      by_contra! e
      exact h ⟨u,eq.trans (by rw [List.ext_getElem (hu.trans hv.symm) e])⟩
    obtain ⟨i,hi,hj,ne⟩ := diff
    let m := u.drop (i+1) ++ v.take i
    have shape : w = u.take i ++ u[i] :: (m ++ v[i] :: v.drop (i+1)) := by
      calc
        w = (u.take i ++ u.drop i) ++ (v.take i ++ v.drop i) := by rw [List.take_append_drop,List.take_append_drop]; exact eq
        _ = _ := by rw [List.drop_eq_getElem_cons hi,List.drop_eq_getElem_cons hj]; simp only [m,List.append_assoc,List.cons_append]
    refine ⟨_,_,_,shape,m.take i,m.drop i ++ v[i] :: v.drop (i+1),?_,?_,
      m.drop i,v.drop (i+1),?_,Or.inr ⟨v[i],ne,rfl⟩⟩
    · simp [m]; omega
    · rw [← List.append_assoc,List.take_append_drop]
    · simp [m]; omega
  · cases w with
    | nil => exact False.elim (h ⟨[],rfl⟩)
    | cons a r =>
      refine ⟨[],a,r,rfl,[],r,rfl,rfl,r.take k,r.drop k,?_,Or.inl (List.take_append_drop k r).symm⟩
      simp [k] at par ⊢
      omega
end SplitWitness

theorem BR.solution : Boundless.Problems.Curated.CopyComplementOneCounter.Goal := by
  intro k _
  refine ⟨SplitWitness.machine (Fin k),fun w => ⟨fun h =>
    SplitWitness.noncopy (SplitWitness.sound h),fun h => ?_⟩⟩
  exact ⟨SplitWitness.Q.done,rfl,0,SplitWitness.initialRun 0 w (SplitWitness.witness w h)⟩
