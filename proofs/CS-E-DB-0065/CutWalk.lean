import Boundless.Problems.Curated.ArmstrongCodeFourThree
import ComparatorSolution.RebaseCut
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
