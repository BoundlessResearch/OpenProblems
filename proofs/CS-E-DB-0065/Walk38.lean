import Boundless.Problems.Curated.ArmstrongCodeFourThree
import ComparatorSolution.Live38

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
