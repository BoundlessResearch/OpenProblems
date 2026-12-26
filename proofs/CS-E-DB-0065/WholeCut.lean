import Boundless.Problems.Curated.ArmstrongCodeFourThree
import ComparatorSolution.Pruned
import ComparatorSolution.BookFast
open Bank Packed Plane Rows SIMD Missing Transfer Finset
namespace Quota
open Grid Boundless.Problems.Curated.ArmstrongCodeFourThree

def excluded (m : ℕ) := ∀ i, m.testBit i = true → ¬ present (column i)

def batch (s : Transfer.E) : List (ℕ × ℕ × ℕ) → ℕ
  | [] => 0
  | (i,p,r)::t =>
    if verify Route.L Route.R (fun _ => true) (column i) ⟨p,r,s⟩ then
      2^i ||| batch s t
    else 0

theorem extendMask {m n : ℕ} (s : Transfer.E) (t : List (ℕ × ℕ × ℕ))
    (e : excluded m) {w : ℕ} (u : ¬ present w) (r : code id s = w)
    (v : m ||| batch s t = n) : excluded n := by
  subst n
  intro i h
  rw [Nat.testBit_or,Bool.or_eq_true] at h
  rcases h with a|a
  · exact e i a
  induction t with
  | nil => simp [batch] at a
  | cons l tail ih =>
    obtain ⟨j,p,q⟩ := l
    rw [batch] at a
    split at a
    next b =>
      rw [Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq] at a
      rcases a with eq|a
      · subst j
        intro g
        have b' : verify Route.L Route.R (fun x => x == w) (column i) ⟨p,q,s⟩ = true := by
          simpa only [verify,r,beq_self_eq_true] using b
        obtain ⟨x,k,y⟩ := transport b' g
        exact u ((eq_of_beq k : x = w) ▸ y)
      exact ih a
    next => simp at a

theorem zeroMask : excluded 0 := by simp [excluded]

def root (m z q : ℕ) := walk book z 8 (used [b,z]) (both [b,z]) (clear (Six.seed z) m) q
theorem done {m z q : ℕ} (ex : excluded m) (k : z ∈ Route.reps) (e : root m z q = 1) : ¬ present z := by
  intro u
  obtain ⟨P,ph,g,w,y,c,l⟩ := initialData k u
  have v : within (univ.image P) [b,z] := fun x hx => w x (List.mem_cons_of_mem _ hx)
  have ab : a ≠ b := by decide
  obtain ⟨_,za,zb⟩ := vetted z k
  have nd : [a,b,z].Nodup := by simp [ab,za.symm,zb.symm]
  have ls : state (univ.image P) z [b,z] (clear (Six.seed z) m) := by
    intro i t p
    apply SIMD.delete (l i t p)
    apply Bool.eq_false_iff.mpr
    intro j
    obtain ⟨F,ok,eq⟩ := (reprIff _).mp ph
    have hit (x : ℕ) (q : x ∈ (univ.image P).image num) : hits F x := by
      obtain ⟨X,hX,rfl⟩ := mem_image.mp q
      obtain ⟨k,_,rfl⟩ := mem_image.mp hX
      exact ⟨k,congrArg num (eq k)⟩
    exact ex i j ⟨F,ok,hit a (w a (by simp)),hit b (w b (by simp)),hit _ t.2.1⟩
  have f : root m z q = 0 := fails book k ph g w y c (n:=8) (K:=[b,z])
    (by simp) (by simp) v ls nd rfl q
  exact Nat.zero_ne_one (f.symm.trans e)
end Quota

open Bank Packed Plane Rows SIMD Missing Transfer Finset Room Quota
namespace Deferred
variable {F : Family} {i j z k x y : ℕ} {K : List ℕ} {s t : Load}

theorem absentTwice (g : good F) (w : within F K) (d : K.Nodup)
    (h : x ∈ F.image num) (n : x ∉ K) : both K &&& x = 0 := by
  induction K with
  | nil => simp [both]
  | cons y K ih =>
    have k := w y (by simp)
    have u : within F K := fun a m => w a (List.mem_cons_of_mem _ m)
    obtain ⟨e,r⟩ := List.nodup_cons.mp d
    simp only [List.mem_cons,not_or] at n
    rw [both,Nat.and_or_distrib_right,ih u r n.2,noneShared g u k e h n.2 (Ne.symm n.1),Nat.zero_or]

def forbid (V : ℕ) : ℕ → ℕ → ℕ
  | 0,_ => 0
  | k+1,q =>
    let r := q%128
    if r<66 ∧ V.testBit r then row r ||| forbid V k (q/128) else 0

theorem skip (d : x &&& column i = 0) (h : i<1776) (k q : ℕ) :
    (forbid x k q).testBit i = false := by
  induction k generalizing q with
  | zero => simp [forbid]
  | succ k ih =>
    rw [forbid]
    split
    next r =>
      have a := congrArg (fun t : ℕ => t.testBit (q%128)) d
      simp only [Nat.testBit_and,r.2,Bool.true_and,Nat.zero_testBit] at a
      rw [Nat.testBit_or,correct r.1 h,a,Bool.false_or,ih]
    next => simp

theorem screened (g : good F) (w : within F (a::K)) (d : (a::K).Nodup)
    (l : state F z K s) (k q : ℕ) : state F z K (clear s (forbid (both (a::K)) k q)) := by
  intro i h n
  have r : column i ∉ a::K := by simp [n,(SIMD.different h).1]
  exact SIMD.delete (l i h n) (skip (absentTwice g w d h.2.1 r) h.1 k q)

def nextState (_U : ℕ) (s : Load) (i : ℕ) :=
  SIMD.sum s (cap s i (Swift.cached i))
theorem retain (g : good F) (_w : within F [a,b,z]) (h : actual F z i)
    (p : column i ∉ K) (v : within F K) (l : state F z K s) :
    state F z (column i::K) (nextState (used K) s i) := by
  intro j y r
  have n : column i ≠ column j := fun e => r (by simp [e])
  have q : column j ∉ K := fun e => r (List.mem_cons_of_mem _ e)
  have e := capacity g v h.2.1 y.2.1 p q n (column i) (by simp)
  have f := capacity g v h.2.1 y.2.1 p q n (column j) (by simp)
  have sym : fee (column j) (column i) = fee (column i) (column j) := by
    simp [fee,n,n.symm,Nat.and_comm]
  rw [sym] at f
  have nz : column i &&& column j ≠ 0 := by
    intro eq
    simp [fee,n,eq] at e
  have feeEq : fee (column i) (column j) = tally 4 (column i &&& column j) - 1 := by
    simp [fee,n,nz]
  have min1 : 1 ≤ tally 4 (column i &&& column j) := by rw [tally,ite_eq_right nz];omega
  have d := Sparse.slotOf y.1 (narrow i) min1 (by omega)
  rw [← feeEq] at d
  have addcost : cost (column i::K) (column j) = cost K (column j) + fee (column i) (column j) := by
    rw [cost,List.dedup_cons_of_notMem p,List.map_cons,List.sum_cons,sym,Nat.add_comm]
    rfl
  rw [nextState,Swift.full i h.1,addcost]
  exact (plus (l j y q) (capOK (l i h p) d (by omega)) (by omega))
def move (z U : ℕ) (s : Load) (i : ℕ) :=
  limit z i (limit b i (nextState U s i))
theorem advance (k : z ∈ Route.reps) (g : good F) (w : within F [a,b,z]) (h : actual F z i)
    (p : column i ∉ K) (v : within F K) (l : state F z K s) :
    state F z (column i::K) (move z (used K) s i) := by
  intro j t r
  have n : column i ≠ column j := fun e => r (by simp [e])
  exact closing (closing (retain g w h p v l j t r)
    (separate k g w h t n (.inl rfl))) (separate k g w h t n (.inr rfl))

end Deferred

open Bank Packed Plane Rows SIMD Missing Transfer Finset
open Quota
namespace Deferred

variable {P : Col → Pattern} {K : List ℕ} {n r z : ℕ} {s : Load}

variable (table : ℕ → Cut)
def walk (z : ℕ) : ℕ → ℕ → ℕ → Load → ℕ → ℕ
  | 0,_,_,_,_ => 0
  | n+1,U,V,s,q =>
    let r := q%128
    let c := (q/128)%8
    let d := (q/1024)%16
    let p := q/16384
    let extra := p >>> (9*c)
    let rest := extra >>> (7*d)
    let u := U ||| a
    let v := V ||| (U &&& a)
    if q = 0 then 0 else
    if r = 66 then (if spare (n+1) u v (table (p%512)) = 0 then rest else 0) else
    if r < 66 ∧ v.testBit r = false then
      let m := prune table (n+1) u v c (avail (clear s (forbid v d extra)) r) p
      if u.testBit r = false ∧ m &&& (m-1) = 0 then rest else
      Swift.hint (fun i => walk z n (U ||| column i) (V ||| (U &&& column i))
        (Deferred.move z U s i)) 200 m rest
    else 0

theorem blank (n U V : ℕ) (s : Load) : walk table z n U V s 0 = 0 := by
  cases n with
  | zero => rfl
  | succ n => simp only [walk,↓reduceIte]

theorem fails (kz : z ∈ Route.reps) (ph : feasible P)
    (g : good (univ.image P)) (w : within (univ.image P) [a,b,z])
    (h : twice (univ.image P)) (c : complete z (univ.image P))
    (b0 : b ∈ K) (z0 : z ∈ K) (v : within (univ.image P) K)
    (l : state (univ.image P) z K s) (d : (a::K).Nodup) (t : (a::K).length + n = 11) (q : ℕ) :
    walk table z n (used K) (both K) s q = 0 := by
  induction n generalizing K q s with
  | zero => rfl
  | succ n ih =>
    have va := extend (w a (by simp)) v
    by_contra bad
    rw [walk] at bad
    dsimp only at bad
    split at bad
    · exact bad rfl
    split at bad
    · split at bad
      next e =>
        rw [show used K ||| a = used (a::K) from rfl,eqUsed _ _ _ ph va d] at e
        exact roomPos _ ph va d t e
      next => exact bad rfl
    split at bad
    next e =>
      have screen := screened g va d l ((q/1024)%16) ((q/16384) >>> (9*((q/128)%8)))
      obtain ⟨i,y,u,j⟩ := oneMore e.1 c screen b0 z0 h e.2
      have o : column i ∉ a::K := by simp [u,(SIMD.different y).1]
      have hh := safe table ((q/128)%8) (q/16384) ph va d t y.1 y.2.1 o j
      split at bad
      next x => exact needTwo table e.1 c screen b0 z0 h x.1 ph va d t _ _ x.2
      next =>
        obtain ⟨p,nt⟩ := Swift.selected (fun _ => blank table _ _ _ _) bad hh
        have nd : (a::column i::K).Nodup := by
          obtain ⟨a0,a1⟩ := List.nodup_cons.mp d
          simp [u,(SIMD.different y).1.symm,a0,a1]
        exact nt (ih (List.mem_cons_of_mem _ b0) (List.mem_cons_of_mem _ z0)
          (extend y.2.1 v) (Deferred.advance kz g w y u v l) nd (by simp only [List.length_cons] at *;omega) p)
    next => exact bad rfl
open Grid Boundless.Problems.Curated.ArmstrongCodeFourThree
def root (m z q : ℕ) := walk book z 8 (used [b,z]) (both [b,z]) (clear (Six.seed z) m) q
theorem done {m z q : ℕ} (ex : excluded m) (k : z ∈ Route.reps) (e : root m z q = 1) : ¬ present z := by
  intro u
  obtain ⟨P,ph,g,w,y,c,l⟩ := initialData k u
  have v : within (univ.image P) [b,z] := fun x hx => w x (List.mem_cons_of_mem _ hx)
  have ab : a ≠ b := by decide
  obtain ⟨_,za,zb⟩ := vetted z k
  have nd : [a,b,z].Nodup := by simp [ab,za.symm,zb.symm]
  have ls : state (univ.image P) z [b,z] (clear (Six.seed z) m) := by
    intro i t p
    apply SIMD.delete (l i t p)
    apply Bool.eq_false_iff.mpr
    intro j
    obtain ⟨F,ok,eq⟩ := (reprIff _).mp ph
    have hit (x : ℕ) (q : x ∈ (univ.image P).image num) : hits F x := by
      obtain ⟨X,hX,rfl⟩ := mem_image.mp q
      obtain ⟨k,_,rfl⟩ := mem_image.mp hX
      exact ⟨k,congrArg num (eq k)⟩
    exact ex i j ⟨F,ok,hit a (w a (by simp)),hit b (w b (by simp)),hit _ t.2.1⟩
  have f : root m z q = 0 := fails book k ph g w y c (n:=8) (K:=[b,z])
    (by simp) (by simp) v ls nd rfl q
  exact Nat.zero_ne_one (f.symm.trans e)
end Deferred
