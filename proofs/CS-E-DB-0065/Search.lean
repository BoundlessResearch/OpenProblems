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
