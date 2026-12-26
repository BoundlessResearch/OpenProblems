import Boundless.Problems.Curated.ArmstrongCodeFourThree
import ComparatorSolution.MemoTable
import ComparatorSolution.AnchorRoom
open Bank Packed Plane Rows SIMD Missing Transfer Room
namespace Swift
def low (x : ℕ) := (0x8510646c03b848b589a10d1c954a7d72b6474dbd12fda92742cb0e4d050055edd6196650f2a38f1f1114360046c609a976406032ea07824e04000 >>> (7 * ((x ^^^ (x &&& (x-1))) % 67))) &&& 127
def block : ℕ → ℕ → ℕ
  | 0,_ => 0
  | k+1,x => if x = 0 then 0 else
    let i := low x
    if x.testBit i then row i ||| block k (x ^^^ (2^i)) else 0

variable {F : Family} {i j z k x y : ℕ} {K : List ℕ} {s t : Load}
theorem clean (m : i < 1776) (e : x < 2^66) (n : x &&& column i = 0) :
    (block k x).testBit i = false := by
  induction k generalizing x with
  | zero => simp [block]
  | succ k ih =>
    rw [block]
    dsimp only
    split
    · simp
    split
    next h =>
      have v : low x < 66 := by
        by_contra! he
        have w := Nat.testBit_lt_two_pow (lt_of_lt_of_le e (Nat.pow_le_pow_right (by decide) he))
        simp [w] at h
      have u := congrArg (fun t : ℕ => t.testBit (low x)) n
      simp only [Nat.testBit_and,h,Bool.true_and,Nat.zero_testBit] at u
      rw [Nat.testBit_or,correct v m,u,Bool.false_or]
      apply ih (Nat.xor_lt_two_pow e (Nat.pow_lt_pow_right (by decide) v))
      rw [Nat.and_xor_distrib_right,n,absent u,Nat.xor_zero]
    · simp

def nextState (U : ℕ) (s : Load) (i : ℕ) :=
  clear (SIMD.sum s (cap s i (cached i))) (block 12 ((U ||| a) &&& column i))
theorem retain (g : good F) (w : within F [a,b,z]) (h : actual F z i)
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
  have u1 : column i ∉ a::K := by simp [SIMD.different h,p]
  have u2 : column j ∉ a::K := by simp [SIMD.different y,q]
  have t0 := noneShared g (extend (w a (by simp)) v) h.2.1 u1 y.2.1 u2 n
  rw [nextState,full i h.1,addcost]
  exact delete (plus (l j y q) (capOK (l i h p) d (by omega)) (by omega))
    (clean y.1 (Nat.and_lt_two_pow _ (narrow i)) t0)
def move (z U : ℕ) (s : Load) (i : ℕ) :=
  limit z i (limit b i (nextState U s i))
theorem advance (k : z ∈ Route.reps) (g : good F) (w : within F [a,b,z]) (h : actual F z i)
    (p : column i ∉ K) (v : within F K) (l : state F z K s) :
    state F z (column i::K) (move z (used K) s i) := by
  intro j t r
  have n : column i ≠ column j := fun e => r (by simp [e])
  exact closing (closing (retain g w h p v l j t r)
    (separate k g w h t n (.inl rfl))) (separate k g w h t n (.inr rfl))

def hint (f : ℕ → ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0,_,_ => 0
  | k+1,m,q =>
    if m = 0 then q else
    let i := q%2048
    hint f k (m ^^^ (2^i)) (f i (q/2048))
variable {f : ℕ → ℕ → ℕ} {m i r q k z U : ℕ}
theorem nullPlan (f : ℕ → ℕ → ℕ) (h : ∀ i, f i 0 = 0) (n t : ℕ) : hint f n t 0 = 0 := by
  induction n generalizing t with
  | zero => rfl
  | succ n ih =>
    rw [hint]
    dsimp only
    split
    · rfl
    rw [h];exact ih _

theorem selected (u : ∀ i, f i 0 = 0) (a : hint f k m q ≠ 0) (h : m.testBit i = true) :
    ∃ p, f i p ≠ 0 := by
  induction k generalizing m q with
  | zero => exact False.elim (a rfl)
  | succ k ih =>
    rw [hint] at a
    dsimp only at a
    split at a
    next t => simp [t] at h
    next =>
      by_cases e : q%2048 = i
      · subst i
        refine ⟨q/2048,fun he => a ?_⟩
        rw [he,nullPlan f u]
      exact ih a (by rw [Nat.testBit_xor,Nat.testBit_two_pow,h,decide_eq_false e];rfl)
def scan (z : ℕ) : ℕ → ℕ → ℕ → Load → ℕ → ℕ
  | 0,_,_,_,_ => 0
  | n+1,U,V,s,q =>
    let r := q%128
    if q ≠ 0 ∧ r < 66 ∧ (V ||| (U &&& a)).testBit r = false then
      let m := avail s r
      if (U ||| a).testBit r = false ∧ m &&& (m-1) = 0 then q/128 else
      hint (fun i => scan z n (U ||| column i) (V ||| (U &&& column i))
        (Swift.move z U s i)) 200 m (q/128)
    else 0
variable {z n q : ℕ} {K : List ℕ} {F : Family} {s : Load}

theorem emptyScan (n U V : ℕ) (s : Load) : scan z n U V s 0 = 0 := by
  cases n with
  | zero => rfl
  | succ n => simp only [scan,ne_eq,not_true_eq_false,false_and,ite_false]

theorem fails (kz : z ∈ Route.reps) (g : good F) (w : within F [a,b,z]) (h : twice F) (c : complete z F)
    (b0 : b ∈ K) (z0 : z ∈ K) (v : within F K) (l : state F z K s) :
    scan z n (used K) (both K) s q = 0 := by
  induction n generalizing K q s with
  | zero => rfl
  | succ n ih =>
    by_contra t
    rw [scan] at t
    dsimp only at t
    split at t
    next e =>
      obtain ⟨i,y,u,j⟩ := oneMore e.2.1 c l b0 z0 h e.2.2
      split at t
      next p =>
        have ne : avail s (q%128) ≠ 0 := by
          intro eq
          rw [eq,Nat.zero_testBit] at j
          contradiction
        obtain ⟨r,hr⟩ := (Nat.and_sub_one_eq_zero_iff_isPowerOfTwo ne).mp p.2
        apply twoMore e.2.1 c l b0 z0 h p.1
        rw [hr,Nat.log2_two_pow]
      next =>
        obtain ⟨a1,nt⟩ := selected (fun _ => emptyScan _ _ _ _) t j
        exact nt (ih (List.mem_cons_of_mem _ b0) (List.mem_cons_of_mem _ z0)
          (extend y.2.1 v) (Swift.advance kz g w y u v l))
    next => exact t rfl

def branch (z i q : ℕ) := scan z 7 (used [column i,b,z]) (both [column i,b,z])
    (Swift.move z (used [b,z]) (Six.seed z) i) q
def covered (z m : ℕ) := ∀ i, m.testBit i = true → ∃ q, branch z i q ≠ 0

variable {z i r m q t : ℕ}
theorem allBranches (k : z ∈ Route.reps) (d : r < 66 ∧ (both [a,b,z]).testBit r = false)
    (h : covered z (avail (Six.seed z) r)) : ¬ present z := by
  intro u
  obtain ⟨F,g,w,y,c,l⟩ := Six.beginAt k u
  have v : within F [b,z] := fun x hx => w x (List.mem_cons_of_mem _ hx)
  obtain ⟨i,t,j,e⟩ := oneMore d.1 c l (by simp) (by simp) y d.2
  obtain ⟨q,n⟩ := h i e
  exact n (fails k g w y c (K:=[column i,b,z]) (by simp) (by simp)
    (extend t.2.1 v) (Swift.advance k g w t j v l))

theorem leaf (d : branch z i q = 1) : covered z (2^i) := by
  intro k h
  rw [Nat.testBit_two_pow,decide_eq_true_eq] at h
  subst k
  exact ⟨q,by rw [d];decide⟩

theorem join (p : covered z m) (h : covered z t) : covered z (m ||| t) := by
  intro k e
  rw [Nat.testBit_or,Bool.or_eq_true] at e
  exact e.elim (p k) (h k)

theorem finishMask (e : avail (Six.seed z) r = m) (h : covered z m) :
    covered z (avail (Six.seed z) r) := e.symm ▸ h


end Swift
