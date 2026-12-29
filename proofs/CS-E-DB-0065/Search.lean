import Boundless.Problems.Curated.ArmstrongCodeFourThree
import ComparatorSolution.Price

section
-- RebaseCut
open Bank Packed Grid Rows Finset Boundless.Problems.Curated.ArmstrongCodeFourThree Transfer SIMD Missing
namespace Quota
theorem start {F : Family} {z : ℕ} (k : z ∈ Route.reps) (g : good F) (w : within F [a,b,z])
    (t : z ∈ Six.shallow → Six.tightRows z F) : state F z [b,z] (Six.seed z) := by
  unfold Six.seed
  split
  next u => exact Six.narrower k g w (t u)
  next => exact Missing.ready k g w
theorem initialData {z : ℕ} (kz : z ∈ Route.reps) (q0 : present z) :
    ∃ P : Col → Pattern, feasible P ∧ good (univ.image P) ∧ within (univ.image P) [a,b,z] ∧
      twice (univ.image P) ∧ complete z (univ.image P) ∧ state (univ.image P) z [b,z] (Six.seed z) := by
  obtain ⟨f,q,⟨i,r⟩,⟨j,s⟩,k,w⟩ := q0
  obtain ⟨test,za,zb⟩ := vetted z kz
  let P := fun l => eqPairs (f l)
  have h : feasible P := (reprIff P).mpr ⟨f,q,fun _ => rfl⟩
  have ij : i ≠ j := by rintro rfl;exact (show a ≠ b by decide) (r.symm.trans s)
  have ik : i ≠ k := by rintro rfl;exact za (w.symm.trans r)
  have jk : j ≠ k := by rintro rfl;exact zb (w.symm.trans s)
  have u : domainD (P k) := by
    apply (exactD (h.1 k)).mp
    rw [anchors.1,anchors.2,show num (P k) = z from w]
    exact test
  have ea : fixedA = P i := inj (labels first) (labels _) (anchors.1.trans r.symm)
  have eb : fixedB = P j := inj (labels second) (labels _) (anchors.2.trans s.symm)
  have x : (P i ∩ P j).card = 2 := by rw [← ea,← eb];decide
  have y : (P i ∩ P k).card = 2 := by rw [← ea];exact u.2.1
  let F := univ.image P
  have all : ∀ X ∈ F, small X := by
    intro X m
    obtain ⟨l,_,rfl⟩ := mem_image.mp m
    exact labels _
  have incl (l : Col) : num (P l) ∈ F.image num :=
    mem_image_of_mem _ (mem_image_of_mem _ (mem_univ _))
  have anc := extend (incl i) (extend (incl j) (extend (incl k) (show within F [] by simp [within])))
  change num (P i) = a at r
  change num (P j) = b at s
  change num (P k) = z at w
  rw [r,s,w] at anc
  refine ⟨P,h,⟨all,passAll h _ Subset.rfl⟩,anc,owners h,?_,?_⟩
  case refine_2 =>
    apply start (F:=F) kz ⟨all,passAll h _ Subset.rfl⟩ anc
    intro inS m hm
    obtain ⟨X,hX,eq⟩ := mem_image.mp hm.2.1
    obtain ⟨l,_,rfl⟩ := mem_image.mp hX
    have d := SIMD.different hm
    have li : l ≠ i := by rintro rfl;exact d.1 (eq.symm.trans r)
    have lj : l ≠ j := by rintro rfl;exact d.2.1 (eq.symm.trans s)
    have lk : l ≠ k := by rintro rfl;exact d.2.2 (eq.symm.trans w)
    rw [← eq]
    exact Six.restriction h ea.symm eb.symm (show num (P k) ∈ Six.shallow by rw [w];exact inS)
      ij ik jk li lj lk
  intro t ht outside
  obtain ⟨X,hX,rfl⟩ := mem_image.mp ht
  obtain ⟨l,_,rfl⟩ := mem_image.mp hX
  have li : l ≠ i := by rintro rfl;exact outside (by simp [r])
  have lj : l ≠ j := by rintro rfl;exact outside (by simp [s])
  have lk : l ≠ k := by rintro rfl;exact outside (by simp [w])
  obtain ⟨R,qR⟩ := inSlot h i j k l ij ik jk li lj lk x y
  rw [← ea,← eb] at qR
  exact register u w (mem_image_of_mem _ (mem_univ l)) qR


end Quota

end

section
-- CutWalk
open Bank Packed Plane Rows SIMD Missing Transfer Finset
namespace Quota

variable {P : Col → Pattern} {K : List ℕ} {n r z : ℕ} {s : Load}

theorem roomPos (c : Cut) (h : feasible P) (v : within (univ.image P) K)
    (d : K.Nodup) (t : K.length+n = 11) :
    room n (used K) (both K) c ≠ 0 := by
  obtain ⟨S,e,w,_⟩ := c.spec
  obtain ⟨U,V,u,y,k,l,g⟩ := Adaptive.exposure (.inr e) h v d
  have bound := Adaptive.partialBound (.inr e) h v
  rw [room,k,l,w]
  rw [← Adaptive.counts (.inr e) u,← Adaptive.counts (.inr e) y] at g
  unfold Adaptive.measured at g
  rw [e] at g bound
  omega

variable (table : ℕ → Cut)
def walk (z : ℕ) : ℕ → ℕ → ℕ → Load → ℕ → ℕ
  | 0,_,_,_,_ => 0
  | n+1,U,V,s,q =>
    let r := q%128
    let c := (q/128)%8
    let p := q/1024
    let rest := p >>> (9*c)
    let u := U ||| a
    let v := V ||| (U &&& a)
    if q = 0 then 0 else
    if r = 66 then (if spare (n+1) u v (table (p%512)) = 0 then rest else 0) else
    if r < 66 ∧ v.testBit r = false then
      let m := prune table (n+1) u v c (avail s r) p
      if u.testBit r = false ∧ m &&& (m-1) = 0 then rest else
      Swift.hint (fun i => walk z n (U ||| column i) (V ||| (U &&& column i))
        (Swift.move z U s i)) 200 m rest
    else 0

theorem blank (n U V : ℕ) (s : Load) : walk table z n U V s 0 = 0 := by
  cases n with
  | zero => rfl
  | succ n => simp only [walk,↓reduceIte]

theorem needTwo (m : r < 66) (c : complete z (univ.image P)) (l : state (univ.image P) z K s)
    (b0 : b ∈ K) (z0 : z ∈ K) (h : twice (univ.image P)) (u : (used (a::K)).testBit r = false)
    (ph : feasible P) (v : within (univ.image P) (a::K)) (d : (a::K).Nodup)
    (t : (a::K).length + n = 11) (k q : ℕ) :
    let M := prune table n (used (a::K)) (both (a::K)) k (avail s r) q
    M &&& (M-1) ≠ 0 := by
  obtain ⟨x,hx,y,hy,dxy,p,w⟩ := h r m
  have no (x : ℕ) (t : x.testBit r = true) : x ∉ a::K :=
    fun e => Bool.false_ne_true (u.symm.trans (usage.mpr ⟨_,e,t⟩))
  obtain ⟨i,hi,rfl,a1⟩ := showBit m c l b0 z0 hx p (no x p)
  obtain ⟨j,hj,rfl,a2⟩ := showBit m c l b0 z0 hy w (no y w)
  have b1 := safe table k q ph v d t hi.1 hx (no _ p) a1
  have b2 := safe table k q ph v d t hj.1 hy (no _ w) a2
  intro M e
  have ne : M ≠ 0 := by
    intro eq
    change M.testBit i = true at b1
    rw [eq,Nat.zero_testBit] at b1
    exact Bool.false_ne_true b1
  obtain ⟨r,hr⟩ := (Nat.and_sub_one_eq_zero_iff_isPowerOfTwo ne).mp e
  change M.testBit i = true at b1
  change M.testBit j = true at b2
  rw [hr,Nat.testBit_two_pow,decide_eq_true_eq] at b1 b2
  exact dxy (congrArg column (b1.symm.trans b2))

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
      obtain ⟨i,y,u,j⟩ := oneMore e.1 c l b0 z0 h e.2
      have o : column i ∉ a::K := by simp [u,(SIMD.different y).1]
      have hh := safe table ((q/128)%8) (q/1024) ph va d t y.1 y.2.1 o j
      split at bad
      next x => exact needTwo table e.1 c l b0 z0 h x.1 ph va d t _ _ x.2
      next =>
        obtain ⟨p,nt⟩ := Swift.selected (fun _ => blank table _ _ _ _) bad hh
        have nd : (a::column i::K).Nodup := by
          obtain ⟨a0,a1⟩ := List.nodup_cons.mp d
          simp [u,(SIMD.different y).1.symm,a0,a1]
        exact nt (ih (List.mem_cons_of_mem _ b0) (List.mem_cons_of_mem _ z0)
          (extend y.2.1 v) (Swift.advance kz g w y u v l) nd (by simp only [List.length_cons] at *;omega) p)
    next => exact bad rfl
end Quota

end

section
-- Pruned
open Bank Packed Plane Rows SIMD Missing Transfer Finset
namespace Quota
variable (table : ℕ → Cut)
def branch (z i q : ℕ) := walk table z 7 (used [column i,b,z]) (both [column i,b,z])
    (Swift.move z (used [b,z]) (Six.seed z) i) q
def covered (z m : ℕ) := ∀ i, m.testBit i = true → ∃ q, branch table z i q ≠ 0
variable {table} {z i r m q t : ℕ}
theorem allBranches (k : z ∈ Route.reps) (d : r < 66 ∧ (both [a,b,z]).testBit r = false)
    (h : covered table z (avail (Six.seed z) r)) : ¬ present z := by
  intro u
  obtain ⟨P,ph,g,w,y,c,l⟩ := initialData k u
  have v : within (univ.image P) [b,z] := fun x hx => w x (List.mem_cons_of_mem _ hx)
  obtain ⟨i,t,j,e⟩ := oneMore d.1 c l (by simp) (by simp) y d.2
  obtain ⟨q,n⟩ := h i e
  have ab : a ≠ b := by decide
  obtain ⟨_,za,zb⟩ := vetted z k
  have nd : [a,column i,b,z].Nodup := by
    have dif := SIMD.different t
    simp [dif.1.symm,dif.2.1,dif.2.2,ab,za.symm,zb.symm]
  exact n (fails table k ph g w y c (K:=[column i,b,z]) (n:=7) (by simp) (by simp)
    (extend t.2.1 v) (Swift.advance k g w t j v l) nd rfl q)

theorem leaf (d : branch table z i q = 1) : covered table z (2^i) := by
  intro k h
  rw [Nat.testBit_two_pow,decide_eq_true_eq] at h
  subst k
  exact ⟨q,by rw [d];decide⟩

theorem join (p : covered table z m) (h : covered table z t) : covered table z (m ||| t) := by
  intro k e
  rw [Nat.testBit_or,Bool.or_eq_true] at e
  exact e.elim (p k) (h k)

theorem finishMask (e : avail (Six.seed z) r = m) (h : covered table z m) :
    covered table z (avail (Six.seed z) r) := e.symm ▸ h
end Quota

end

section
-- WholeCut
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

end

section
-- Live38
open Bank Packed Plane Rows SIMD Missing Transfer Finset Quota
namespace Live38
variable {P : Col → Pattern} {K : List ℕ} {n r z : ℕ} {s : Load}

def dropBits (m bits : ℕ) := m ^^^ (m &&& bits)

theorem survives {m i bits : ℕ} (h : m.testBit i = true) (d : bits.testBit i = false) :
    (dropBits m bits).testBit i = true := by
  rw [dropBits,Nat.testBit_xor,Nat.testBit_and,h,d]
  rfl

theorem select (table : ℕ → Cut) (m : r < 66) (c : complete z (univ.image P))
    (l : state (univ.image P) z K s) (b0 : b ∈ K) (z0 : z ∈ K)
    (h : twice (univ.image P)) (u : (used (a::K)).testBit r = false)
    (ph : feasible P) (v : within (univ.image P) (a::K)) (d : (a::K).Nodup)
    (t : (a::K).length + n = 11) (k q bits : ℕ)
    (ok : ∀ i j, actual (univ.image P) z i → actual (univ.image P) z j →
      column i ∉ a::K → column j ∉ a::K → column i ≠ column j →
      bits.testBit i = false ∨ bits.testBit j = false) :
    let M := prune table n (used (a::K)) (both (a::K)) k (avail s r) q
    ∃ i, actual (univ.image P) z i ∧ column i ∉ K ∧ (dropBits M bits).testBit i = true := by
  obtain ⟨x,hx,y,hy,dxy,p,w⟩ := h r m
  have no (x : ℕ) (e : x.testBit r = true) : x ∉ a::K :=
    fun he => Bool.false_ne_true (u.symm.trans (usage.mpr ⟨_,he,e⟩))
  obtain ⟨i,hi,rfl,a1⟩ := showBit m c l b0 z0 hx p (no x p)
  obtain ⟨j,hj,rfl,a2⟩ := showBit m c l b0 z0 hy w (no y w)
  rcases ok i j hi hj (no _ p) (no _ w) dxy with left|right
  · exact ⟨i,hi,fun e => no _ p (List.mem_cons_of_mem _ e),
      survives (safe table k q ph v d t hi.1 hx (no _ p) a1) left⟩
  · exact ⟨j,hj,fun e => no _ w (List.mem_cons_of_mem _ e),
      survives (safe table k q ph v d t hj.1 hy (no _ w) a2) right⟩

theorem edge (g : good (univ.image P)) (v : within (univ.image P) K)
    {f : ℕ} (hf : f < 66) (active : (used K).testBit f = true)
    (i j : ℕ) (hi : actual (univ.image P) z i) (hj : actual (univ.image P) z j)
    (pi : column i ∉ K) (pj : column j ∉ K) (ne : column i ≠ column j) :
    (row f).testBit i = false ∨ (row f).testBit j = false := by
  have h := congrArg (fun x : ℕ => x.testBit f) (noneShared g v hi.2.1 pi hj.2.1 pj ne)
  simp only [Nat.testBit_and,active,Nat.zero_testBit,Bool.true_and] at h
  rw [Plane.correct hf hi.1,Plane.correct hf hj.1]
  exact Bool.and_eq_false_iff.mp h

def halfMask (n U V : ℕ) (c : Cut) :=
  let r := spare n U V c
  if r ≤ 2 then c.three else if r ≤ 4 then c.four else 0

theorem cut (ph : feasible P) (v : within (univ.image P) K) (d : K.Nodup)
    (t : K.length + n = 11) (c : Cut)
    (i j : ℕ) (hi : actual (univ.image P) z i) (hj : actual (univ.image P) z j)
    (pi : column i ∉ K) (pj : column j ∉ K) (ne : column i ≠ column j) :
    (halfMask n (used K) (both K) c).testBit i = false ∨
    (halfMask n (used K) (both K) c).testBit j = false := by
  obtain ⟨S,e,a1,a2,a3,a4⟩ := c.spec
  have bd := Adaptive.filterStep (.inr e) ph (extend hi.2.1 v) hj.2.1
    (by simp [ne.symm,pj])
  rw [Adaptive.spend,List.toFinset_cons,sum_insert (by simpa),← Adaptive.spend] at bd
  have obs : Adaptive.measured S (used K) + Adaptive.measured S (both K) ≤
      Adaptive.spend S K + K.length * (S.card-4) := by
    obtain ⟨U,V,a',b',h1,h2,h3⟩ := Adaptive.exposure (.inr e) ph v d
    rw [h1,h2,Adaptive.counts (.inr e) a',Adaptive.counts (.inr e) b']
    exact h3
  unfold Adaptive.measured at obs
  unfold Adaptive.unitCost at bd
  rw [e,← a1] at bd obs
  have fi := Plane.full i hi.1 a2
  have fj := Plane.full j hj.1 a2
  rw [Nat.and_comm c.key] at fi fj
  have mi := Quota.mono (column i &&& c.key) 4 66 (by decide)
  have mj := Quota.mono (column j &&& c.key) 4 66 (by decide)
  unfold halfMask
  rw [eqUsed _ _ _ ph v d]
  by_cases tiny : Quota.room n (used K) (both K) c ≤ 2
  · simp only [ite_eq_left tiny,a3]
    unfold Quota.room at tiny
    by_contra! bad
    have := fi.2.2.1.mp (by simpa using bad.1)
    have := fj.2.2.1.mp (by simpa using bad.2)
    omega
  simp only [ite_eq_right tiny]
  by_cases small : Quota.room n (used K) (both K) c ≤ 4
  · simp only [ite_eq_left small,a4]
    unfold Quota.room at small
    by_contra! bad
    have := fi.2.2.2.mp (by simpa using bad.1)
    have := fj.2.2.2.mp (by simpa using bad.2)
    omega
  simp [small]
end Live38

end

section
-- Walk38

open Bank Packed Plane Rows SIMD Missing Transfer Finset Quota Deferred Live38
namespace Walk38
variable {P : Col → Pattern} {K : List ℕ} {n r z : ℕ} {s : Load}
variable (table : ℕ → Cut)

def flags (n U V tag : ℕ) :=
  if tag < 462 then halfMask n U V (table tag)
  else if tag-462 < 66 ∧ U.testBit (tag-462) then row (tag-462) else 0

def screenMask (n U V r m rest : ℕ) :=
  if U.testBit r then m else dropBits m (flags table n U V (rest%1024))

theorem witness (m : r < 66) (c : complete z (univ.image P))
    (l : state (univ.image P) z K s) (b0 : b ∈ K) (z0 : z ∈ K)
    (h : twice (univ.image P))
    (ph : feasible P) (v : within (univ.image P) (a::K)) (d : (a::K).Nodup)
    (t : (a::K).length + n = 11) (g : good (univ.image P))
    (k q rest i : ℕ) (hi : actual (univ.image P) z i) (o : column i ∉ K)
    (hr : (prune table n (used (a::K)) (both (a::K)) k (avail s r) q).testBit i = true) :
    let M := prune table n (used (a::K)) (both (a::K)) k (avail s r) q
    ∃ j, actual (univ.image P) z j ∧ column j ∉ K ∧
      (screenMask table n (used (a::K)) (both (a::K)) r M rest).testBit j = true := by
  cases e : (used (a::K)).testBit r with
  | true => exact ⟨i,hi,o,by simpa [screenMask,e] using hr⟩
  | false =>
    simp only [screenMask,e,Bool.false_eq_true,ite_false]
    apply Live38.select table m c l b0 z0 h e ph v d t k q
    intro x y px py nx ny nxy
    unfold flags
    split
    · exact Live38.cut ph v d t _ _ _ px py nx ny nxy
    split
    next w => exact Live38.edge g v w.1 w.2 x y px py nx ny nxy
    simp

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
        (Deferred.move z U s i)) 200 (screenMask table (n+1) u v r m rest) (if u.testBit r then rest else rest/1024)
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
        obtain ⟨i,y,u,f⟩ := witness table e.1 c screen b0 z0 h ph va d t g
          ((q/128)%8) (q/16384) (((q/16384) >>> (9*((q/128)%8))) >>> (7*((q/1024)%16))) i y u hh
        obtain ⟨p,nt⟩ := Swift.selected (fun _ => blank table _ _ _ _) bad f
        have nd : (a::column i::K).Nodup := by
          obtain ⟨a0,a1⟩ := List.nodup_cons.mp d
          simp [u,(SIMD.different y).1.symm,a0,a1]
        exact nt (ih (List.mem_cons_of_mem _ b0) (List.mem_cons_of_mem _ z0)
          (extend y.2.1 v) (Deferred.advance kz g w y u v l) nd (by simp only [List.length_cons] at *;omega) p)
    next => exact bad rfl
open Grid Boundless.Problems.Curated.ArmstrongCodeFourThree
def root (m z q : ℕ) := walk book z 8 (used [b,z]) (both [b,z]) (clear (Six.seed z) m) q
end Walk38

end

section
open Finset
namespace Demand42
variable {α : Type} {F : Finset α} (f : α → ℕ)
theorem costs (a b c d : ℕ) (ha : a ≤ 3) (hb : b ≤ 3) (hc : c ≤ 3)
    (hd : d ≤ 3) (hs : a + b + c + d = 6) :
    let p := a*(a-1)/2 + b*(b-1)/2 + c*(c-1)/2 + d*(d-1)/2
    p = 2 ∨ p = 3 ∨ p = 4 ∨ p = 6 := by
  have aux : ∀ x y z w : Fin 4, x.val + y.val + z.val + w.val = 6 →
      let p := x.val*(x.val-1)/2 + y.val*(y.val-1)/2 + z.val*(z.val-1)/2 + w.val*(w.val-1)/2
      p = 2 ∨ p = 3 ∨ p = 4 ∨ p = 6 := by decide +kernel
  exact aux ⟨a,Nat.lt_succ_of_le ha⟩ ⟨b,Nat.lt_succ_of_le hb⟩ ⟨c,Nat.lt_succ_of_le hc⟩ ⟨d,Nat.lt_succ_of_le hd⟩ hs
theorem high (h : F.Nonempty) :
    ∃ x ∈ F, ∑ y ∈ F, f y ≤ f x * F.card := by
  by_contra! no
  have bad := sum_lt_sum_of_nonempty h no
  rw [← sum_mul, sum_const, smul_eq_mul, mul_comm] at bad
  exact lt_irrefl _ bad
theorem low (h : F.Nonempty) :
    ∃ x ∈ F, f x * F.card ≤ ∑ y ∈ F, f y := by
  by_contra! no
  have bad := sum_lt_sum_of_nonempty h no
  rw [← sum_mul, sum_const, smul_eq_mul, mul_comm] at bad
  exact lt_irrefl _ bad
theorem odd (h : ∀ x ∈ F, f x = 0 ∨ f x = 1 ∨ f x = 2 ∨ f x = 4)
    (p : (∑ y ∈ F, f y) % 2 = 1) : ∃ x ∈ F, f x = 1 := by
  by_contra! no
  have even : 2 ∣ ∑ y ∈ F, f y := by
    apply dvd_sum
    intro i hi
    specialize no i hi
    specialize h i hi
    omega
  have := Nat.mod_eq_zero_of_dvd even
  omega
end Demand42
end

section
open Bank Packed Plane Rows SIMD Missing Transfer Finset Quota Deferred Live38
open Grid Adaptive Six Boundless.Problems.Curated.ArmstrongCodeFourThree
namespace Exact42
variable {P : Col → Pattern} {S : Finset Index} {K : List ℕ}
theorem cases6 (s : S.card = 6) {X : Pattern} (m : X ∈ tiles 4 univ) :
    charge S X = 2 ∨ charge S X = 3 ∨ charge S X = 4 ∨ charge S X = 6 := by
  obtain ⟨f,hf,rfl⟩ := (tilesIff _).mp m
  let g := fun i => (S.filter fun x => f x = i).card
  have smallg (i) : g i ≤ 3 := by
    rw [← hf i]
    exact card_le_card (filter_subset_filter _ (subset_univ _))
  have h := sum_card_fiberwise_eq_card_filter S univ f
  simp only [mem_univ,filter_true,s] at h
  change ∑ i, g i = 6 at h
  have v : charge S (eqPairs f) = ∑ i, g i * (g i - 1) / 2 := by
    rw [charge,splitEdges]
    apply sum_congr rfl
    intro i _
    rw [← powersetCard_inter,card_powersetCard]
    have z : (univ.filter fun x => f x = i) ∩ S = S.filter fun x => f x = i := by
      ext x
      simp [and_comm]
    rw [z,Nat.choose_two_right]
  have four (u : Rows.Sym → ℕ) : ∑ i, u i = u 0 + u 1 + u 2 + u 3 := by
    change (∑ i : Fin 4, u i) = _
    rw [show (univ : Finset (Fin 4)) = {0,1,2,3} by decide]
    simp [Nat.add_assoc]
  rw [four] at h v
  rw [v]
  exact Demand42.costs _ _ _ _ (smallg _) (smallg _) (smallg _) (smallg _) h

def family (P : Col → Pattern) := (univ.image P).image num

set_option maxRecDepth 8192 in
theorem totals (s : S.card = 6) (ph : feasible P) :
    (family P).card = 11 ∧ ∑ x ∈ family P, unitCost S x = 8 := by
  let f := num ∘ P
  have inj : Function.Injective f := fun i j e =>
    Rows.different ph (Packed.inj (tile (ph.1 i)) (tile (ph.1 j)) e)
  have a : family P = univ.image f := image_image
  rw [a, card_image_of_injective _ inj, sum_image inj.injOn]
  refine ⟨by decide,?_⟩
  have step (i : Col) : unitCost S (f i) + 2 = charge S (P i) := by
    change measured S (num (P i)) - (S.card-4) + 2 = _
    rw [counts (.inr s) (tile (ph.1 i)),s]
    exact Nat.sub_add_cancel (Six.least s (ph.1 i))
  have h := sum_congr (s₁:=univ) rfl (fun i _ => step i)
  rw [sum_add_distrib,Six.total s ph,sum_const,show (univ : Finset Col).card = 11 by decide,
    smul_eq_mul] at h
  omega
theorem exposure6 (s : S.card = 6) (h : feasible P) (gd : good (univ.image P))
    (v : within (univ.image P) K) (d : K.Nodup) :
    ∃ U V, small U ∧ small V ∧ used K = num U ∧ both K = num V ∧
      charge S U + charge S V = spend S K + K.length * (S.card-4) := by
  induction K with
  | nil =>
    refine ⟨∅,∅,empty_subset _,empty_subset _,Grid.empty.symm,Grid.empty.symm,?_⟩
    simp [charge,spend]
  | cons x L ih =>
    obtain ⟨n,nd⟩ := List.nodup_cons.mp d
    obtain ⟨X,m,rfl⟩ := mem_image.mp (v x (by simp))
    obtain ⟨i,_,rfl⟩ := mem_image.mp m
    have a := tile (h.1 i)
    obtain ⟨U,V,u,w,e,f,g⟩ := ih (fun y t => v y (List.mem_cons_of_mem _ t)) nd
    refine ⟨U ∪ P i,V ∪ (U ∩ P i),union_subset u a,union_subset w (sub u),?_,?_,?_⟩
    · rw [used,e,unionNum]
    · rw [both,f,e,mask,unionNum]
    have eq : charge S (U ∪ P i) + charge S (U ∩ P i) = charge S U + charge S (P i) := by
      unfold charge
      rw [union_inter_distrib_right,show U ∩ P i ∩ S.powersetCard 2 =
          U ∩ S.powersetCard 2 ∩ (P i ∩ S.powersetCard 2) by ext; simp]
      exact card_union_add_card_inter _ _
    have apart : V ∩ P i = ∅ := by
      have l := Deferred.absentTwice gd (show within (univ.image P) L from
        fun y hy => v y (List.mem_cons_of_mem _ hy)) nd (v (num (P i)) (by simp)) n
      rw [f,mask] at l
      exact Packed.inj (sub w) (empty_subset _) (l.trans Grid.empty.symm)
    have ab : charge S (V ∪ (U ∩ P i)) = charge S V + charge S (U ∩ P i) := by
      unfold charge
      rw [union_inter_distrib_right]
      apply card_union_of_disjoint
      apply disjoint_left.mpr
      intro x hx hy
      have r := mem_inter.mpr ⟨(mem_inter.mp hx).1,(mem_inter.mp (mem_inter.mp hy).1).2⟩
      exact notMem_empty x (apart ▸ r)
    have t : spend S (num (P i)::L) = unitCost S (num (P i)) + spend S L := by
      rw [spend,List.toFinset_cons,sum_insert (by simpa),spend]
    have b : unitCost S (num (P i)) = charge S (P i) - (S.card-4) := by
      rw [← counts (.inr s) a];rfl
    have lo := Six.least s (h.1 i)
    rw [t,b,List.length_cons,Nat.add_mul,Nat.one_mul]
    omega

def rest (P : Col → Pattern) (K : List ℕ) := family P \ K.toFinset
theorem account (c : Cut) (s : S.card = 6) (key : c.key = num (S.powersetCard 2))
    (ph : feasible P) (gd : good (univ.image P))
    (v : within (univ.image P) K) (d : K.Nodup) {n : ℕ} (t : K.length + n = 11) :
    (rest P K).card = n ∧ spare n (used K) (both K) c =
      (∑ x ∈ rest P K, unitCost S x) + 1 := by
  have subK : K.toFinset ⊆ family P := fun x hx => v x (List.mem_toFinset.mp hx)
  obtain ⟨sz,tot⟩ := totals s ph
  have h : (∑ x ∈ rest P K, unitCost S x) + spend S K = 8 :=
    (sum_sdiff subK).trans tot
  constructor
  · rw [rest,card_sdiff_of_subset subK,sz,List.toFinset_card_of_nodup d]
    omega
  obtain ⟨U,V,u,w,e,f,q⟩ := exposure6 s ph gd v d
  rw [s] at q
  have eu := counts (.inr s) u
  have ev := counts (.inr s) w
  rw [measured] at eu ev
  rw [eqUsed _ _ _ ph v d,Quota.room,e,f,key,eu,ev]
  omega
end Exact42
end

section
open Bank Packed Plane Rows SIMD Missing Transfer Finset Quota Deferred Live38
open Grid Adaptive Six Boundless.Problems.Curated.ArmstrongCodeFourThree
namespace Exact42
variable {P : Col → Pattern} {S : Finset Index} {K : List ℕ}
theorem clip4 (x k : ℕ) (p : 4 ≤ k) : tally 4 x = min 4 (tally k x) := by
  induction p with
  | refl => exact (min_eq_right (le_trans (clip 4 x).le (min_le_left _ _))).symm
  | @step m h ih =>
    rw [ih,clip _ x,← min_assoc,show min 4 m = 4 from min_eq_left h]
def ok (k n t : ℕ) : Prop :=
  (k=67 ∧ t%2=1) ∨ (k=68 ∧ t>0) ∨ (k=69 ∧ t>n) ∨ (k=70 ∧ t<n) ∨ (k=71 ∧ t<2*n)
def want (k r : ℕ) : Prop :=
  (k=67 ∧ r=1) ∨ (k=68 ∧ 1≤r) ∨ (k=69 ∧ 2≤r) ∨ (k=70 ∧ r=0) ∨ (k=71 ∧ r≤1)
def screen (k m : ℕ) (c : Cut) : ℕ :=
  if k=67 then m &&& (c.three ^^^ c.four) else
  if k=68 then m &&& c.three else
  if k=69 then m &&& c.four else
  if k=70 then dropBits m c.three else dropBits m c.four
theorem member (c : Cut) (s : S.card=6) (a1 : c.key = num (S.powersetCard 2))
    (a2 : c.key < 2^66) (a3 : c.three = (layers 66 0 c.key).three)
    (a4 : c.four = (layers 66 0 c.key).four)
    {i k m : ℕ} (hi : i < 1776) (hm : m.testBit i = true)
    (w : want k (unitCost S (column i))) : (screen k m c).testBit i = true := by
  have f := Plane.full i hi a2
  rw [Nat.and_comm c.key,clip4 _ 66 (by decide)] at f
  have p := f.2.2.1
  have q := f.2.2.2
  rw [← a3] at p
  rw [← a4] at q
  rw [unitCost,s,← a1] at w
  have v : c.three.testBit i = decide (3 ≤ tally 66 (column i &&& c.key)) := by
    apply Bool.eq_iff_iff.mpr
    rw [p,decide_eq_true_eq]
    omega
  have u : c.four.testBit i = decide (4 ≤ tally 66 (column i &&& c.key)) := by
    apply Bool.eq_iff_iff.mpr
    rw [q,decide_eq_true_eq]
    omega
  rcases w with ⟨rfl,w⟩|⟨rfl,w⟩|⟨rfl,w⟩|⟨rfl,w⟩|⟨rfl,w⟩ <;>
    simp [screen,dropBits,Nat.testBit_and,Nat.testBit_xor,hm,v,u] <;> omega

theorem choose {F : Finset ℕ} (f : ℕ → ℕ) {n k : ℕ} (sz : F.card = n) (pos : 0<n)
    (h : ∀ x ∈ F, f x = 0 ∨ f x = 1 ∨ f x = 2 ∨ f x = 4)
    (a : ok k n (∑ x ∈ F, f x)) : ∃ x ∈ F, want k (f x) := by
  have p := card_pos.mp (sz.symm ▸ pos : 0 < F.card)
  obtain ⟨i,hi,u⟩ := Demand42.high f p
  obtain ⟨j,hj,v⟩ := Demand42.low f p
  rw [sz] at u v
  rcases a with ⟨rfl,q⟩|⟨rfl,q⟩|⟨rfl,q⟩|⟨rfl,q⟩|⟨rfl,q⟩
  · obtain ⟨x,hx,t⟩ := Demand42.odd f h q
    exact ⟨x,hx,.inl ⟨rfl,t⟩⟩
  · refine ⟨i,hi,.inr (.inl ⟨rfl,?_⟩)⟩
    by_contra! e
    rw [show f i = 0 by omega,zero_mul] at u
    omega
  · refine ⟨i,hi,.inr (.inr (.inl ⟨rfl,?_⟩))⟩
    by_contra! e
    have := Nat.mul_le_mul_right n (show f i ≤ 1 by omega)
    omega
  · refine ⟨j,hj,.inr (.inr (.inr (.inl ⟨rfl,?_⟩)))⟩
    by_contra e
    have := Nat.mul_le_mul_right n (show 1 ≤ f j by omega)
    omega
  · refine ⟨j,hj,.inr (.inr (.inr (.inr ⟨rfl,?_⟩)))⟩
    by_contra! e
    have := Nat.mul_le_mul_right n (show 2 ≤ f j by omega)
    omega
theorem witness {n k z : ℕ} {s : Load} (p : 0<n) (c : Cut)
    (ph : feasible P) (gd : good (univ.image P)) (v : within (univ.image P) (a::K))
    (d : (a::K).Nodup) (t : (a::K).length+n=11) (cp : complete z (univ.image P))
    (l : state (univ.image P) z K s) (b0 : b ∈ K) (z0 : z ∈ K)
    (w : ok k n (spare n (used (a::K)) (both (a::K)) c - 1)) :
    ∃ i, actual (univ.image P) z i ∧ column i ∉ K ∧ (screen k (cover s) c).testBit i = true := by
  obtain ⟨S,sz,key,u,y,z1⟩ := c.spec
  obtain ⟨numF,cost⟩ := account c sz key ph gd v d t
  rw [cost,Nat.add_sub_cancel] at w
  have hc (x : ℕ) (hx : x ∈ rest P (a::K)) :
      unitCost S x = 0 ∨ unitCost S x = 1 ∨ unitCost S x = 2 ∨ unitCost S x = 4 := by
    obtain ⟨X,hX,rfl⟩ := mem_image.mp (show x ∈ (univ.image P).image num from (mem_sdiff.mp hx).1)
    obtain ⟨i,_,rfl⟩ := mem_image.mp hX
    have g := cases6 sz (ph.1 i)
    have e : unitCost S (num (P i)) = charge S (P i) - 2 := by
      rw [← counts (.inr sz) (tile (ph.1 i)),unitCost,sz]
      rfl
    omega
  obtain ⟨x,hx,h⟩ := Exact42.choose (unitCost S) numF p hc w
  obtain ⟨inF,out⟩ := mem_sdiff.mp hx
  simp only [List.mem_toFinset,List.mem_cons,not_or] at out
  have absent : x ∉ [a,b,z] := by
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or]
    exact ⟨out.1,fun e => out.2 (e.symm ▸ b0),fun e => out.2 (e.symm ▸ z0)⟩
  obtain ⟨i,hi,rfl⟩ := cp x inF absent
  exact ⟨i,hi,out.2,member c sz key u y z1 hi.1 (SIMD.value (l i hi out.2)) h⟩
end Exact42
end

section
open Bank Packed Plane Rows SIMD Missing Transfer Finset Quota Deferred Live38
namespace Travel42
local instance instOK (r n t : ℕ) : Decidable (Exact42.ok r n t) := by
  unfold Exact42.ok
  infer_instance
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
        (Deferred.move z U s i)) 200 (Walk38.screenMask table (n+1) u v r m rest) (if u.testBit r then rest else rest/1024)
    else if Exact42.ok r (n+1) (spare (n+1) u v (table (p%512)) - 1) then
      let m := Exact42.screen r (cover (clear s (forbid v d extra))) (table (p%512))
      Swift.hint (fun i => walk z n (U ||| column i) (V ||| (U &&& column i))
        (Deferred.move z U s i)) 200 (prune table (n+1) u v (c-1) m (p/512)) rest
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
        obtain ⟨i,y,u,f⟩ := Walk38.witness table e.1 c screen b0 z0 h ph va d t g
          ((q/128)%8) (q/16384) (((q/16384) >>> (9*((q/128)%8))) >>> (7*((q/1024)%16))) i y u hh
        obtain ⟨p,nt⟩ := Swift.selected (fun _ => blank table _ _ _ _) bad f
        have nd : (a::column i::K).Nodup := by
          obtain ⟨a0,a1⟩ := List.nodup_cons.mp d
          simp [u,(SIMD.different y).1.symm,a0,a1]
        exact nt (ih (List.mem_cons_of_mem _ b0) (List.mem_cons_of_mem _ z0)
          (extend y.2.1 v) (Deferred.advance kz g w y u v l) nd (by simp only [List.length_cons] at *;omega) p)
    next =>
      split at bad
      next he =>
        have keep := screened g va d l ((q/1024)%16) ((q/16384) >>> (9*((q/128)%8)))
        obtain ⟨i,y,u,j⟩ := Exact42.witness (Nat.succ_pos n) (table ((q/16384)%512))
          ph g va d t c keep b0 z0 (k:=q%128) he
        have o : column i ∉ a::K := by simp [u,(SIMD.different y).1]
        have hh := safe table ((q/128)%8-1) (q/16384/512) ph va d t y.1 y.2.1 o j
        obtain ⟨p,nt⟩ := Swift.selected (fun _ => blank table _ _ _ _) bad hh
        have nd : (a::column i::K).Nodup := by
          obtain ⟨a0,a1⟩ := List.nodup_cons.mp d
          simp [u,(SIMD.different y).1.symm,a0,a1]
        exact nt (ih (List.mem_cons_of_mem _ b0) (List.mem_cons_of_mem _ z0)
          (extend y.2.1 v) (Deferred.advance kz g w y u v l) nd (by simp only [List.length_cons] at *;omega) p)
      next => exact bad rfl
open Grid Boundless.Problems.Curated.ArmstrongCodeFourThree
def root (m z q : ℕ) := walk book z 8 (used [b,z]) (both [b,z]) (clear (Six.seed z) m) q
end Travel42
end

section
open Bank Packed Plane Rows SIMD Missing Transfer Finset Quota Deferred Live38
namespace Filter44
local instance instOK (r n t : ℕ) : Decidable (Exact42.ok r n t) := by
  unfold Exact42.ok
  infer_instance
variable {P : Col → Pattern} {K : List ℕ} {n r z : ℕ} {s : Load}
variable (table : ℕ → Cut)

def clean (s : Load) (D : ℕ) := let C := cover s; C ^^^ (C &&& D)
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
    bif Nat.beq q 0 then 0 else
    bif Nat.beq r 66 then (if spare (n+1) u v (table (p%512)) = 0 then rest else 0) else
    bif Nat.ble r 65 && !v.testBit r then
      let m := prune table (n+1) u v c (row r &&& clean s (forbid v d extra)) p
      bif !u.testBit r && Nat.beq (m &&& (m-1)) 0 then rest else
      Swift.hint (fun i => walk z n (U ||| column i) (V ||| (U &&& column i))
        (Deferred.move z U s i)) 200 (Walk38.screenMask table (n+1) u v r m rest) (bif u.testBit r then rest else rest/1024)
    else if Exact42.ok r (n+1) (spare (n+1) u v (table (p%512)) - 1) then
      let m := Exact42.screen r (clean s (forbid v d extra)) (table (p%512))
      Swift.hint (fun i => walk z n (U ||| column i) (V ||| (U &&& column i))
        (Deferred.move z U s i)) 200 (prune table (n+1) u v (c-1) m (p/512)) rest
    else 0

theorem merge (s : Load) (D : ℕ) : clean s D = cover (clear s D) := by
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [clean,cover,clear,allow,Nat.testBit_or,Nat.testBit_and,Nat.testBit_xor]
  cases s.lo.testBit j <;> cases s.mid.testBit j <;> cases s.hi.testBit j <;>
    cases D.testBit j <;> rfl
theorem eqWalk (z n : ℕ) : walk table z n = Travel42.walk table z n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    funext U V s q
    rw [walk,Travel42.walk]
    simp only [ih,merge,avail, Bool.cond_eq_ite, Bool.and_eq_true, Bool.not_eq_true',
      Nat.beq_eq, Nat.ble_eq]
    have h : q%128 ≤ 65 ↔ q%128 < 66 := by omega
    simp only [h]
    rfl
end Filter44

end

section
open Bank Packed Plane Rows SIMD Missing Transfer Finset Quota Deferred Live38
namespace Native44
local instance instOK (r n t : ℕ) : Decidable (Exact42.ok r n t) := by
  unfold Exact42.ok
  infer_instance
variable (table : ℕ → Cut)
def clean (s : Load) (D : ℕ) := let C := cover s; Nat.xor C (Nat.land C D)
def walk (z : ℕ) : ℕ → ℕ → ℕ → Load → ℕ → ℕ
  | 0,_,_,_,_ => 0
  | n+1,U,V,s,q =>
    let r := Nat.mod q 128
    let c := Nat.mod (Nat.div q 128) 8
    let d := Nat.mod (Nat.div q 1024) 16
    let p := Nat.div q 16384
    let extra := Nat.shiftRight p (Nat.mul 9 c)
    let rest := Nat.shiftRight extra (Nat.mul 7 d)
    let u := Nat.lor U a
    let v := Nat.lor V (Nat.land U a)
    bif Nat.beq q 0 then 0 else
    bif Nat.beq r 66 then (if spare (Nat.add n 1) u v (table (Nat.mod p 512)) = 0 then rest else 0) else
    bif Nat.ble r 65 && !v.testBit r then
      let m := prune table (Nat.add n 1) u v c (Nat.land (row r) (clean s (forbid v d extra))) p
      bif !u.testBit r && Nat.beq (Nat.land m (Nat.sub m 1)) 0 then rest else
      Swift.hint (fun i => walk z n (Nat.lor U (column i)) (Nat.lor V (Nat.land U (column i)))
        (Deferred.move z U s i)) 200 (Walk38.screenMask table (Nat.add n 1) u v r m rest)
          (bif u.testBit r then rest else Nat.div rest 1024)
    else if Exact42.ok r (Nat.add n 1) (Nat.sub (spare (Nat.add n 1) u v (table (Nat.mod p 512))) 1) then
      let m := Exact42.screen r (clean s (forbid v d extra)) (table (Nat.mod p 512))
      Swift.hint (fun i => walk z n (Nat.lor U (column i)) (Nat.lor V (Nat.land U (column i)))
        (Deferred.move z U s i)) 200 (prune table (Nat.add n 1) u v (Nat.sub c 1) m (Nat.div p 512)) rest
    else 0

theorem eqWalk (z n : ℕ) : walk table z n = Travel42.walk table z n := by
  rw [← Filter44.eqWalk]
  induction n with
  | zero => rfl
  | succ n ih =>
    funext U V s q
    rw [walk,Filter44.walk]
    simp only [ih]
    rfl
open Grid Boundless.Problems.Curated.ArmstrongCodeFourThree
def root (m z q : ℕ) := walk book z 8 (used [b,z]) (both [b,z]) (clear (Six.seed z) m) q
theorem replay (m z q : ℕ) : root m z q = Travel42.root m z q := by
  unfold root Travel42.root
  rw [eqWalk]
end Native44

end
