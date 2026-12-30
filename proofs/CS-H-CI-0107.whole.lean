import Boundless.Problems.Curated.CS_H_CI_0107
-- Bin Huang (@benny108), assisted by OpenAI Codex. CS-H-CI-0107, Boundless Research LLM-3.


namespace Boundless.Curated.CS_H_CI_0107
variable {n : Nat}

def masked (s : Shape) (a : Fin (n+1)) : Channel n := fun _ x =>
  if x.reversed then (if edge s a x.link then 1 else 0) else 1/2

theorem maskedValid (s : Shape) (a : Fin (n+1)) (γ : Rat) (small : γ ≤ 1/4) :
    valid s a γ (masked s a) := by
  constructor
  · intro h x
    unfold masked
    split <;> try split
    all_goals grind
  · intro h i
    cases e : edge s a i <;> simp [masked,e] <;> grind

def blind : Channel n := fun _ _ => 1/2

theorem blindEq (s : Shape) (a : Fin (n+1)) (p : Plan n) (r t : Nat)
    (hp : legal false p r t) (h : History n) :
    success (masked s a) a p h = success blind a p h := by
  induction p generalizing r t h with
  | report => rfl
  | batch calls next ih =>
    cases r with
    | zero => cases hp
    | succ r =>
      rw [legal] at hp
      have cont (u : History n) := ih u r (t-calls.length) (hp.2.2 u) u
      have allowed := hp.2.1
      rw [success,success]
      clear hp ih
      induction calls generalizing h with
      | nil => exact cont h
      | cons x xs step =>
        have e := allowed x (by simp) rfl
        have b (z : History n) := step z (fun y hy => allowed y (List.mem_cons_of_mem x hy))
        simp only [runBatch,masked,blind,e,Bool.false_eq_true,ite_false] at b ⊢
        simp only [b]

theorem twoRoots (a b : Fin (n+1)) (ne : a ≠ b) (p : Plan n) (h : History n) :
    success blind a p h + success blind b p h ≤ 1 := by
  induction p generalizing h with
  | report i => simp only [success]; split <;> split <;> grind
  | batch calls next ih =>
    rw [success,success]
    induction calls generalizing h with
    | nil => exact ih h h
    | cons x xs step =>
      have u := step ((x,true)::h)
      have v := step ((x,false)::h)
      simp only [runBatch,blind] at u v ⊢
      grind

theorem oneOrder (s : Shape) (γ : Rat) (small : γ ≤ 1/4) (hn : 4 ≤ n) (r t : Nat) :
    ¬ wins n s γ false r t := by
  rintro ⟨A,h,w⟩
  let a : Fin (n+1) := ⟨0,by omega⟩
  let b : Fin (n+1) := ⟨1,by omega⟩
  have bound (is : List (Fin A.seeds)) :
      (is.map fun i => A.weight i * success (masked s a) a (A.plan i) []).sum +
      (is.map fun i => A.weight i * success (masked s b) b (A.plan i) []).sum ≤
        (is.map A.weight).sum := by
    induction is with
    | nil => simp; grind
    | cons i is ih =>
      simp only [List.map_cons,List.sum_cons,blindEq s a _ r t (h i),blindEq s b _ r t (h i)]
      have le := twoRoots a b (by intro e; have := congrArg Fin.val e; simp [a,b] at this) (A.plan i) []
      have pos := A.nonneg i
      have prod := Rat.mul_le_mul_of_nonneg_left le pos
      grind
  have v := bound (List.finRange A.seeds)
  rw [A.normalized] at v
  have u := w a _ (maskedValid s a γ small)
  have z := w b _ (maskedValid s b γ small)
  grind

theorem starCost (hn : 4 ≤ n) : interventionCost n .star 1 := by
  constructor
  · refine ⟨[0],rfl,?_⟩
    intro a b ne
    by_cases ha : a.val = 0
    · refine ⟨0,by simp,⟨b.val-1,by omega⟩,.inr rfl,?_⟩
      simp [edge]; omega
    · refine ⟨0,by simp,⟨a.val-1,by omega⟩,.inr rfl,?_⟩
      simp [edge]; omega
  · intro vs sep
    have e := sep ⟨0,by omega⟩ ⟨1,by omega⟩ (by simp)
    cases vs <;> simp_all

theorem pathCost (n : Nat) : interventionCost n .path ((n+1)/2) := by
  let d := (n+1)/2
  let vertex (i : Fin d) : Fin (n+1) := ⟨2*i.val+1,by omega⟩
  constructor
  · refine ⟨(List.finRange d).map vertex,by simp [d],?_⟩
    intro a b ne
    let j := min a.val b.val
    have hj : j < n := by unfold j; omega
    let i : Fin d := ⟨j/2,by omega⟩
    refine ⟨vertex i,List.mem_map.mpr ⟨i,by simp,rfl⟩,⟨j,hj⟩,?_,?_⟩
    · simp [touches,vertex,i]; omega
    · simp [edge,j]; omega
  · intro vs sep
    have count (l u : List Nat) (h : l.Nodup) (sub : l ⊆ u) : l.length ≤ u.length := by
      induction l generalizing u with
      | nil => simp
      | cons a l ih =>
        obtain ⟨x,y,rfl⟩ := List.append_of_mem (sub (by simp : a ∈ a::l))
        rw [List.nodup_cons] at h
        have e : l ⊆ x++y := by
          intro b hb
          have hu := sub (List.mem_cons_of_mem a hb)
          have ne : b ≠ a := by intro eq; subst b; exact h.1 hb
          simpa [ne] using hu
        have v := ih _ h.2 e
        simp at v ⊢
        omega
    have all : List.range d ⊆ vs.map (fun v => v.val/2) := by
      intro j hj
      have h := List.mem_range.mp hj
      obtain ⟨v,hv,i,e,neq⟩ := sep ⟨2*j,by omega⟩ ⟨2*j+1,by omega⟩ (by simp)
      simp [edge] at neq
      simp [touches] at e
      exact List.mem_map.mpr ⟨v,hv,by omega⟩
    simpa [d] using count _ _ List.nodup_range all
end Boundless.Curated.CS_H_CI_0107

namespace Boundless.Curated.CS_H_CI_0107
namespace Lower
variable {n : Nat}
abbrev Root (n : Nat) := Fin (n+1)
def coin (s : Shape) (a : Root n) (γ : Rat) : Channel n :=
  fun _ x => if edge s a x.link then 1/2+γ else 1/2-γ

def law (p : Channel n) := ∀ h x, 0 ≤ p h x ∧ p h x ≤ 1
def margin (γ : Rat) := 0 < γ ∧ γ ≤ 1/4

theorem admissible (s : Shape) (a : Root n) {γ : Rat} (hg : margin γ) :
    valid s a γ (coin s a γ) := by
  unfold margin at hg
  constructor
  · intro h x; unfold coin; split <;> grind
  · intro h i; simp only [coin]; split <;> grind

theorem sq (x : Rat) : 0 ≤ x^2 := by
  rw [Rat.pow_succ,Rat.pow_one]
  by_cases h : 0 ≤ x
  · exact Rat.mul_nonneg h h
  have := Rat.mul_nonneg (show 0 ≤ -x by grind) (show 0 ≤ -x by grind)
  grind

theorem mix (p x y : Rat) (hp : 0 ≤ p ∧ p ≤ 1) (hx : 0 ≤ x ∧ x ≤ 1) (hy : 0 ≤ y ∧ y ≤ 1) :
    0 ≤ p*x+(1-p)*y ∧ p*x+(1-p)*y ≤ 1 := by
  have hn : 0 ≤ 1-p := by grind
  have := Rat.mul_nonneg hp.1 hx.1
  have := Rat.mul_nonneg hn hy.1
  have := Rat.mul_le_mul_of_nonneg_left hx.2 hp.1
  have := Rat.mul_le_mul_of_nonneg_left hy.2 hn
  grind

theorem runUnit (p : Channel n) (hp : law p) (f : History n → Rat)
    (hf : ∀ h, 0 ≤ f h ∧ f h ≤ 1) (xs : List (Query n)) (h : History n) :
    0 ≤ runBatch p f xs h ∧ runBatch p f xs h ≤ 1 := by
  induction xs generalizing h with
  | nil => exact hf h
  | cons x xs ih => exact mix _ _ _ (hp h x) (ih _) (ih _)

theorem good (p : Channel n) (hp : law p) (a : Root n) (T : Plan n) (h : History n) :
    0 ≤ success p a T h ∧ success p a T h ≤ 1 := by
  induction T generalizing h with
  | report j => rw [success]; split <;> grind
  | batch xs next ih => exact runUnit p hp _ (fun b => ih b b) xs h

-- One step of a change of law, charging cost only in the reference world.
theorem squareStep (p q u v γ : Rat) (hp : 1/4 ≤ p ∧ p ≤ 3/4)
    (hq : 0 ≤ q ∧ q ≤ 1) (diff : -2*γ ≤ q-p ∧ q-p ≤ 2*γ)
    (hu : 0 ≤ u ∧ u ≤ 1) (hv : 0 ≤ v ∧ v ≤ 1) :
    (q*u+(1-q)*v)^2 ≤ p*u^2+(1-p)*v^2+32*γ^2 := by
  let x := q*u+(1-q)*v
  let y := p*u+(1-p)*v
  have a := mix q u v hq hu hv
  have b := mix p u v (by grind) hu hv
  have k : 0 ≤ x+y ∧ x+y ≤ 2 := by unfold x y; grind
  have e : x^2-y^2 = (q-p)*(u-v)*(x+y) := by unfold x y; grind
  have r : ((q-p)*(x+y))^2 ≤ 16*γ^2 := by
    have d := Rat.mul_nonneg (show 0 ≤ 2*γ-(q-p) by grind) (show 0 ≤ 2*γ+(q-p) by grind)
    have f := Rat.mul_nonneg (show 0 ≤ 2-(x+y) by grind) (show 0 ≤ 2+(x+y) by grind)
    have t := Rat.mul_le_mul_of_nonneg_right (show (q-p)^2 ≤ 4*γ^2 by grind) (sq (x+y))
    have z := Rat.mul_le_mul_of_nonneg_left (show (x+y)^2 ≤ 4 by grind) (sq γ)
    grind
  have c : x^2-y^2 ≤ (u-v)^2/8 + 32*γ^2 := by
    rw [e]
    have := sq ((u-v)-4*(q-p)*(x+y))
    grind
  have d : y^2+(u-v)^2/8 ≤ p*u^2+(1-p)*v^2 := by
    have z := Rat.mul_nonneg (show 0 ≤ p-1/4 by grind) (show 0 ≤ 3/4-p by grind)
    have := Rat.mul_le_mul_of_nonneg_right (show 1/8 ≤ p*(1-p) by grind) (sq (u-v))
    unfold y
    grind
  change x^2 ≤ _
  grind

def uses (i : Fin n) : List (Query n) → Rat
  | [] => 0
  | x::xs => (if i = x.link then 1 else 0) + uses i xs

def count (p : Channel n) (i : Fin n) : Plan n → History n → Rat
  | .report _,_ => 0
  | .batch xs next,h => uses i xs + runBatch p (fun b => count p i (next b) b) xs h

theorem runCharge (p q : Channel n) (i : Fin n) (γ : Rat)
    (hp : ∀ h x, 1/4 ≤ p h x ∧ p h x ≤ 3/4) (hq : law q)
    (hd : ∀ h x, -2*γ ≤ q h x-p h x ∧ q h x-p h x ≤ 2*γ)
    (same : ∀ h x, i ≠ x.link → p h x = q h x)
    (f g c : History n → Rat) (hg : ∀ h, 0 ≤ g h ∧ g h ≤ 1)
    (base : ∀ h, f h + (g h)^2 ≤ 1 + 32*γ^2*c h)
    (xs : List (Query n)) (h : History n) :
    runBatch p f xs h + (runBatch q g xs h)^2 ≤
      1 + 32*γ^2*(uses i xs + runBatch p c xs h) := by
  induction xs generalizing h with
  | nil => simpa [uses,runBatch,Rat.zero_add] using base h
  | cons x xs ih =>
    let a := (x,true)::h
    let b := (x,false)::h
    have t := hp h x
    have l := Rat.mul_le_mul_of_nonneg_left (ih a) (show 0 ≤ p h x by grind)
    have r := Rat.mul_le_mul_of_nonneg_left (ih b) (show 0 ≤ 1-p h x by grind)
    have u := runUnit q hq g hg xs a
    have v := runUnit q hq g hg xs b
    have step : (runBatch q g (x::xs) h)^2 ≤
        p h x*(runBatch q g xs a)^2 + (1-p h x)*(runBatch q g xs b)^2 +
          32*γ^2*(if i = x.link then 1 else 0) := by
      by_cases eq : i = x.link
      · rw [show (if i = x.link then (1:Rat) else 0) = 1 by grind,Rat.mul_one]
        exact squareStep _ _ _ _ _ t (hq h x) (hd h x) u v
      · have w := squareStep _ _ _ _ 0 t (hq h x) (by rw [same h x eq]; grind) u v
        rw [show (if i = x.link then (1:Rat) else 0) = 0 by grind,Rat.mul_zero]
        change (q h x*runBatch q g xs a+(1-q h x)*runBatch q g xs b)^2 ≤ _
        grind
    simp only [runBatch,uses] at step ⊢
    simp only [a,b] at l r step
    grind

theorem pairCharge (s : Shape) (a b : Root n) (i : Fin n) (γ : Rat) (hg : margin γ)
    (ne : a ≠ b) (same : ∀ j, i ≠ j → edge s a j = edge s b j)
    (T : Plan n) (h : History n) :
    success (coin s a γ) a T h + (success (coin s b γ) b T h)^2 ≤
      1 + 32*γ^2*count (coin s a γ) i T h := by
  induction T generalizing h with
  | report j => simp only [success,count]; split <;> split <;> grind
  | batch xs next ih =>
    rw [success,success,count]
    apply runCharge
    · intro t x; unfold coin; unfold margin at hg; split <;> grind
    · exact (admissible s b hg).1
    · intro t x; unfold coin; unfold margin at hg; split <;> split <;> grind
    · intro t x e; unfold coin; rw [same x.link e]
    · exact fun t => good _ (admissible s b hg).1 b (next t) t
    · exact fun t => ih t t

def total {m : Nat} (f : Fin m → Rat) := ((List.finRange m).map f).sum
variable {m k : Nat}
theorem split (f : Fin (m+1) → Rat) :
    total f = f 0 + total (fun i : Fin m => f i.succ) := by
  simp [total,List.finRange_succ,Function.comp_def]

theorem add (f g : Fin m → Rat) :
    total (fun i => f i + g i) = total f + total g := by
  induction m with
  | zero => simp [total]; grind
  | succ m ih =>
    rw [split,split f,split g,ih (fun i => f i.succ) (fun i => g i.succ)]
    grind

theorem scale (c : Rat) (f : Fin m → Rat) :
    total (fun i => c*f i) = c*total f := by
  induction m with
  | zero => simp [total]
  | succ m ih => rw [split,split f,ih (fun i => f i.succ)]; grind

theorem const (m : Nat) (c : Rat) : total (fun _ : Fin m => c) = m*c := by
  induction m with
  | zero => simp [total]
  | succ m ih => rw [split,ih,Rat.natCast_add]; grind

theorem mono (f g : Fin m → Rat) (h : ∀ i, f i ≤ g i) : total f ≤ total g := by
  induction m with
  | zero => simp [total]
  | succ m ih =>
    rw [split,split g]
    have := ih (fun i => f i.succ) (fun i => g i.succ) (fun i => h i.succ)
    have := h 0
    grind

theorem swap (f : Fin m → Fin k → Rat) :
    total (fun i => total (f i)) = total (fun j => total (fun i => f i j)) := by
  induction m with
  | zero =>
    have e (g : Fin 0 → Rat) : total g = 0 := by simp [total]
    simp only [e,const,Rat.mul_zero]
  | succ m ih =>
    simp only [split (m:=m)]
    rw [add,ih (fun i => f i.succ)]

theorem pick (j : Fin m) (f : Fin m → Rat) :
    total (fun i => if i = j then f i else 0) = f j := by
  induction m with
  | zero => exact Fin.elim0 j
  | succ m ih =>
    rw [split]
    cases j using Fin.cases with
    | zero => simp [Fin.succ_ne_zero,const,Rat.add_zero]
    | succ j =>
      simpa [show (0:Fin (m+1)) ≠ j.succ from (Fin.succ_ne_zero j).symm,Rat.zero_add]
        using ih j (fun i => f i.succ)

def avg (A : Strategy n) (f : Plan n → Rat) :=
  total fun i => A.weight i * f (A.plan i)
theorem avgAdd (A : Strategy n) (f g : Plan n → Rat) :
    avg A (fun T => f T + g T) = avg A f + avg A g := by simp only [avg,Rat.mul_add,add]
theorem avgScale (A : Strategy n) (c : Rat) (f : Plan n → Rat) :
    avg A (fun T => c*f T) = c*avg A f := by
  unfold avg
  rw [← scale c]
  congr 1; funext i; grind
theorem avgConst (A : Strategy n) (c : Rat) : avg A (fun _ => c) = c := by
  have h : total A.weight = 1 := A.normalized
  simp only [avg,Rat.mul_comm _ c,scale,h,Rat.mul_one]
theorem avgMono (A : Strategy n) (f g : Plan n → Rat)
    (h : ∀ i, f (A.plan i) ≤ g (A.plan i)) : avg A f ≤ avg A g :=
  mono _ _ (fun i => Rat.mul_le_mul_of_nonneg_left (h i) (A.nonneg i))
theorem avgSum (A : Strategy n) (f : Fin m → Plan n → Rat) :
    total (fun j => avg A (f j)) = avg A (fun T => total (fun j => f j T)) := by
  unfold avg
  rw [swap (fun j i => A.weight i * f j (A.plan i))]
  simp only [scale]

theorem sumUses (xs : List (Query n)) : total (fun i => uses i xs) = xs.length := by
  induction xs with
  | nil => simp [uses,const]
  | cons x xs ih =>
    simp only [uses,add,List.length_cons,Rat.natCast_add]
    rw [pick x.link (fun _ => 1),ih]
    grind

theorem runSum (p : Channel n) (f : Fin m → History n → Rat)
    (xs : List (Query n)) (h : History n) :
    total (fun i => runBatch p (f i) xs h) =
    runBatch p (fun u => total (fun i => f i u)) xs h := by
  induction xs generalizing h with
  | nil => rfl
  | cons x xs ih => simp only [runBatch,add,scale,ih]

theorem runCap (p : Channel n) (hp : law p) (f : History n → Rat) (c : Rat)
    (hf : ∀ h, f h ≤ c) (xs : List (Query n)) (h : History n) :
    runBatch p f xs h ≤ c := by
  induction xs generalizing h with
  | nil => exact hf h
  | cons x xs ih =>
    have a := hp h x
    have := Rat.mul_le_mul_of_nonneg_left (ih ((x,true)::h)) a.1
    have := Rat.mul_le_mul_of_nonneg_left (ih ((x,false)::h)) (show 0 ≤ 1-p h x by grind)
    rw [runBatch]; grind

theorem sumCount (p : Channel n) (hp : law p) (T : Plan n) (r t : Nat) (l : legal true T r t)
    (h : History n) : total (fun i => count p i T h) ≤ (t:Rat) := by
  induction T generalizing h r t with
  | report j => simp only [count,const]; grind
  | batch xs next ih =>
    cases r with
    | zero => cases l
    | succ r =>
      rw [legal] at l
      simp only [count,add,sumUses]
      rw [runSum p (fun i u => count p i (next u) u)]
      have v := runCap p hp _ ((t-xs.length:Nat):Rat)
        (fun u => ih u r _ (l.2.2 u) u) xs h
      have e := congrArg (fun a : Nat => (a:Rat)) (Nat.add_sub_of_le l.1)
      rw [Rat.natCast_add] at e
      grind

def accurate (A : Strategy n) (s : Shape) (γ : Rat) :=
  ∀ a : Root n, ∀ p : Channel n, valid s a γ p → 3/4 ≤ avg A (fun T => success p a T [])

theorem edgeBudget (A : Strategy n) (s : Shape) (γ : Rat) (hg : margin γ)
    (win : accurate A s γ) (i : Fin n) (a b : Root n)
    (ne : a ≠ b) (same : ∀ j, i ≠ j → edge s a j = edge s b j) :
    1/4 ≤ 32*γ^2*avg A (fun T => count (coin s a γ) i T []) := by
  have pt (T : Plan n) :
      success (coin s a γ) a T [] + success (coin s b γ) b T [] ≤
      5/4 + 32*γ^2*count (coin s a γ) i T [] := by
    have := pairCharge s a b i γ hg ne same T []
    have := sq (success (coin s b γ) b T [] - 1/2)
    grind
  have l := avgMono A (fun T => success (coin s a γ) a T [] + success (coin s b γ) b T [])
    (fun T => 5/4 + 32*γ^2*count (coin s a γ) i T []) (fun j => pt (A.plan j))
  rw [avgAdd,avgAdd,avgScale,avgConst] at l
  have := win a _ (admissible s a hg)
  have := win b _ (admissible s b hg)
  grind

theorem aggregate (A : Strategy n) (r t : Nat) (l : ∀ j, legal true (A.plan j) r t)
    (γ : Rat) (p : Channel n) (hp : law p)
    (low : ∀ i, 1/4 ≤ 32*γ^2*avg A (fun T => count p i T [])) :
    (n:Rat)/128 ≤ γ^2*t := by
  have h := mono _ _ low
  rw [const,scale,avgSum A (fun i T => count p i T [])] at h
  have v := avgMono A (fun T => total (fun i => count p i T [])) (fun _ => (t:Rat)) (fun j => sumCount p hp (A.plan j) r t (l j) [])
  rw [avgConst] at v
  have := Rat.mul_le_mul_of_nonneg_left v (show 0 ≤ 32*γ^2 by have := sq γ; grind)
  grind

theorem starLower (γ : Rat) (hg : margin γ) (r t : Nat) (win : wins n .star γ true r t) :
    (n:Rat)/128 ≤ γ^2*t := by
  obtain ⟨A,l,w⟩ := win
  apply aggregate A r t l γ (coin .star 0 γ) (admissible .star 0 hg).1
  intro i
  apply edgeBudget A .star γ hg w i 0 i.succ (Fin.succ_ne_zero i).symm
  intro j ne
  simp [edge]
  omega

theorem noContinuation (p : Channel n) (i : Fin n) (T : Plan n) (t : Nat)
    (l : legal true T 0 t) (h : History n) : count p i T h = 0 := by
  cases T with
  | report => rfl
  | batch => cases l

theorem oneBatch (p q : Channel n) (i : Fin n) (T : Plan n) (t : Nat)
    (l : legal true T 1 t) : count p i T [] = count q i T [] := by
  cases T with
  | report => rfl
  | batch xs next =>
    rw [legal] at l
    have h (c : Channel n) : runBatch c (fun u => count c i (next u) u) xs [] = 0 := by
      have z : (fun u => count c i (next u) u) = fun _ => 0 :=
        funext fun u => noContinuation c i _ _ (l.2.2 u) u
      rw [z]
      suffices ∀ ys h, runBatch c (fun _ => 0) ys h = 0 from this xs []
      intro ys
      induction ys with
      | nil => intro; rfl
      | cons y ys ih => intro b; rw [runBatch,ih,ih]; grind
    rw [count,count,h,h]

theorem pathLower (γ : Rat) (hg : margin γ) (t : Nat) (win : wins n .path γ true 1 t) :
    (n:Rat)/128 ≤ γ^2*t := by
  obtain ⟨A,l,w⟩ := win
  apply aggregate A 1 t l γ blind (by intro h x; unfold blind; grind)
  intro i
  have u := edgeBudget A .path γ hg w i i.castSucc i.succ
    (by intro e; have := congrArg Fin.val e; simp at this) (by
      intro j ne
      simp [edge]
      omega)
  have e : avg A (fun T => count (coin .path i.castSucc γ) i T []) =
      avg A (fun T => count blind i T []) := by
    unfold avg
    congr 1
    funext j
    dsimp only
    rw [oneBatch _ blind _ _ _ (l j)]
  rw [e] at u
  exact u
end Lower
end Boundless.Curated.CS_H_CI_0107

namespace Boundless.Curated.CS_H_CI_0107.Lower
variable {n m : Nat}

def B (γ : Rat) : Rat := 1+128*γ^2
theorem bOne (γ : Rat) : 1 ≤ B γ := by have := sq γ; unfold B; grind
theorem bPos (γ : Rat) (t : Nat) : 0 < (B γ)^t := Rat.pow_pos (by have := bOne γ; grind)

theorem mulAux (x d a₀ γ M : Rat) (var : x^2+d^2/8 ≤ M) (a : a₀^2 ≤ 4*γ^2) :
    (x+a₀*d)^2 ≤ B γ*M := by
  have s := sq x
  have t := sq d
  have z := sq (d-16*a₀*x)
  have l := Rat.mul_le_mul_of_nonneg_right a s
  have h := Rat.mul_le_mul_of_nonneg_right a t
  have w := Rat.mul_le_mul_of_nonneg_left (show 8*x^2+d^2 ≤ 8*M by grind) (sq γ)
  have := Rat.mul_nonneg (sq γ) t
  have := Rat.mul_nonneg (sq γ) s
  change _ ≤ (1+128*γ^2)*M
  grind

theorem mulStep (p q u v γ : Rat) (hp : 1/4 ≤ p ∧ p ≤ 3/4)
    (diff : -2*γ ≤ q-p ∧ q-p ≤ 2*γ) :
    (q*u+(1-q)*v)^2 ≤ B γ*(p*u^2+(1-p)*v^2) := by
  let x := p*u+(1-p)*v
  let d := u-v
  let M := p*u^2+(1-p)*v^2
  have var : x^2+d^2/8 ≤ M := by
    have z := Rat.mul_nonneg (show 0 ≤ p-1/4 by grind) (show 0 ≤ 3/4-p by grind)
    have := Rat.mul_le_mul_of_nonneg_right (show 1/8 ≤ p*(1-p) by grind) (sq (u-v))
    unfold x d M; grind
  have a : (q-p)^2 ≤ 4*γ^2 := by
    have := Rat.mul_nonneg (show 0 ≤ 2*γ-(q-p) by grind) (show 0 ≤ 2*γ+(q-p) by grind)
    grind
  have e : q*u+(1-q)*v = x+(q-p)*d := by unfold x d; grind
  rw [e]
  exact mulAux x d (q-p) γ M var a

theorem powAdd (x : Rat) (a b : Nat) : x^(a+b) = x^a*x^b := by
  induction b with
  | zero => simp [Rat.pow_zero,Rat.mul_one]
  | succ b ih => rw [Nat.add_succ,Rat.pow_succ,ih,Rat.pow_succ x b]; grind

theorem powMono (x : Rat) (h : 1 ≤ x) (a b : Nat) (l : a ≤ b) : x^a ≤ x^b := by
  induction b with
  | zero => rw [show a = 0 by omega]; exact Rat.le_refl
  | succ b ih =>
    by_cases e : a = b+1
    · subst a; exact Rat.le_refl
    have u := ih (by omega)
    have p : 0 < x^b := Rat.pow_pos (by grind)
    have := Rat.mul_le_mul_of_nonneg_left h (show 0 ≤ x^b by grind)
    rw [Rat.pow_succ]; grind

def hits (pick : Query n → Bool) : List (Query n) → Nat
  | [] => 0
  | x::xs => hits pick xs + if pick x then 1 else 0

theorem runSquare (p q : Channel n) (pick : Query n → Bool) (γ : Rat)
    (hp : ∀ h x, 1/4 ≤ p h x ∧ p h x ≤ 3/4)
    (hd : ∀ h x, -2*γ ≤ q h x-p h x ∧ q h x-p h x ≤ 2*γ)
    (same : ∀ h x, pick x = false → p h x = q h x)
    (f g : History n → Rat) (t : Nat) (base : ∀ h, (g h)^2 ≤ (B γ)^t*f h)
    (xs : List (Query n)) (h : History n) :
    (runBatch q g xs h)^2 ≤ (B γ)^(t+hits pick xs)*runBatch p f xs h := by
  induction xs generalizing h with
  | nil => exact base h
  | cons x xs ih =>
    let a := (x,true)::h
    let b := (x,false)::h
    have u := hp h x
    have l := Rat.mul_le_mul_of_nonneg_left (ih a) (show 0 ≤ p h x by grind)
    have r := Rat.mul_le_mul_of_nonneg_left (ih b) (show 0 ≤ 1-p h x by grind)
    have z : p h x*(runBatch q g xs a)^2 + (1-p h x)*(runBatch q g xs b)^2 ≤
        (B γ)^(t+hits pick xs)*runBatch p f (x::xs) h := by
      rw [runBatch]; simp only [a,b] at l r ⊢; grind
    rw [hits,← Nat.add_assoc]
    cases e : pick x with
    | false =>
      have s := mulStep (p h x) (q h x) (runBatch q g xs a) (runBatch q g xs b) 0 u (by rw [same h x e]; grind)
      rw [show B 0 = 1 by unfold B; grind,Rat.one_mul] at s
      exact Rat.le_trans s z
    | true =>
      have s := mulStep (p h x) (q h x) (runBatch q g xs a) (runBatch q g xs b) γ u (hd h x)
      have w := Rat.mul_le_mul_of_nonneg_left z (show 0 ≤ B γ by have := bOne γ; grind)
      change (runBatch q g (x::xs) h)^2 ≤ (B γ)^(t+hits pick xs+1)*runBatch p f (x::xs) h
      rw [Rat.pow_succ (B γ),Rat.mul_comm _ (B γ),Rat.mul_assoc]
      exact Rat.le_trans s w

def sel (i : Fin n) (x : Query n) := decide (i = x.link)
def first (i : Fin n) : Plan n → Nat
  | .report _ => 0
  | .batch xs _ => hits (sel i) xs

theorem firstSum (T : Plan n) (t : Nat) (l : legal true T 1 t) :
    total (fun i => (first i T:Rat)) ≤ (t:Rat) := by
  cases T with
  | report => simp only [first,const]; grind
  | batch xs next =>
    have eq (i : Fin n) (ys : List (Query n)) : (hits (sel i) ys:Rat) = uses i ys := by
      induction ys with
      | nil => simp [hits,uses]
      | cons x ys ih => simp only [hits,uses,Rat.natCast_add,ih,sel,decide_eq_true_eq]; split <;> grind
    simp only [first,eq,sumUses]
    rw [legal] at l
    exact Rat.natCast_le_natCast.mpr l.1

theorem leafSqAt (γ : Rat) (hg : margin γ) (i : Fin n) (T : Plan n) (t : Nat)
    (l : legal true T 1 t) (u : History n) :
    (success (coin .star i.succ γ) i.succ T u)^2 ≤
    (B γ)^(first i T)*success (coin .star 0 γ) i.succ T u := by
  cases T with
  | report => simp only [success,first,Rat.pow_zero]; split <;> grind
  | batch xs next =>
    rw [legal] at l
    rw [success,success,first,← Nat.zero_add (hits _ _)]
    apply runSquare
    · intro h x; unfold coin; unfold margin at hg; split <;> grind
    · intro h x; unfold coin; unfold margin at hg; split <;> split <;> grind
    · intro h x e; simp [sel] at e
      have a : i.val ≠ x.link.val := by omega
      simp [coin,edge,a]
    · intro h
      have t0 := l.2.2 h
      cases e : next h with
      | report => simp only [success,Rat.pow_zero]; split <;> grind
      | batch => rw [e] at t0; cases t0

theorem leafSq (γ : Rat) (hg : margin γ) (i : Fin n) (T : Plan n) (t : Nat)
    (l : legal true T 1 t) :
    (success (coin .star i.succ γ) i.succ T [])^2 ≤
    (B γ)^(first i T)*success (coin .star 0 γ) i.succ T [] := leafSqAt γ hg i T t l []

theorem sumSuccess (p : Channel n) (hp : law p) (T : Plan n) (h : History n) :
    total (fun j => success p j T h) ≤ 1 := by
  induction T generalizing h with
  | report j =>
    simp only [success,eq_comm (a:=j)]
    rw [pick j (fun _ => 1)]; exact Rat.le_refl
  | batch xs next ih =>
    simp only [success]
    rw [runSum p (fun i u => success p i (next u) u)]
    exact runCap p hp _ _ (fun u => ih u u) xs h

theorem cutoff (γ x y : Rat) (k d : Nat) (hx : 0 ≤ x) (hy : y ≤ 1)
    (h : y^2 ≤ (B γ)^d*x) :
    ((k:Rat)+1)*y ≤ ((k:Rat)+1)*(1/4 + (B γ)^k*x) + d := by
  have u : 0 ≤ (k:Rat)+1 := by grind
  by_cases e : d ≤ k
  · have := Rat.mul_le_mul_of_nonneg_right (powMono _ (bOne γ) d k e) hx
    have := sq (y-1/2)
    have := Rat.mul_le_mul_of_nonneg_left (show y ≤ 1/4+(B γ)^k*x by grind) u
    grind
  · have := Rat.natCast_lt_natCast.mpr (show k < d by omega)
    have v := Rat.natCast_le_natCast.mpr (show k+1 ≤ d by omega)
    rw [Rat.natCast_add] at v
    have := Rat.mul_le_mul_of_nonneg_left hy u
    have := Rat.mul_nonneg u (show 0 ≤ 1/4+(B γ)^k*x by
      have := Rat.mul_nonneg (show 0 ≤ (B γ)^k by have := bPos γ k; grind) hx
      grind)
    grind

theorem leafAvg (γ : Rat) (hg : margin γ) (A : Strategy n) (w : accurate A .star γ)
    (t k : Nat) (l : ∀ j, legal true (A.plan j) 1 t) (i : Fin n) :
    ((k:Rat)+1)/2 ≤ (((k:Rat)+1)*(B γ)^k)*avg A (fun T => success (coin .star 0 γ) i.succ T []) +
      avg A (fun T => (first i T:Rat)) := by
  have h := avgMono A (fun T => ((k:Rat)+1)*success (coin .star i.succ γ) i.succ T [])
    (fun T => ((k:Rat)+1)*(1/4+(B γ)^k*success (coin .star 0 γ) i.succ T []) + (first i T:Rat))
    (fun j => cutoff γ _ _ k _ (good _ (admissible .star 0 hg).1 i.succ (A.plan j) []).1
      (good _ (admissible .star i.succ hg).1 i.succ (A.plan j) []).2 (leafSq γ hg i _ t (l j)))
  rw [avgScale,avgAdd,avgScale,avgAdd,avgConst,avgScale] at h
  have := Rat.mul_le_mul_of_nonneg_left (w i.succ _ (admissible .star i.succ hg)) (show 0 ≤ (k:Rat)+1 by grind)
  grind

theorem starExp (γ : Rat) (hg : margin γ) (hn : 0 < n) (t : Nat) (win : wins n .star γ true 1 t) :
    (n:Rat)/4 ≤ (B γ)^(4*t/n) := by
  let k := 4*t/n
  obtain ⟨A,l,w⟩ := win
  let p : Channel n := coin .star 0 γ
  have hp : law p := (admissible .star 0 hg).1
  have h := mono _ _ (leafAvg γ hg A w t k l)
  rw [const,add,scale,avgSum A (fun i T => success p i.succ T []),avgSum A (fun i T => (first i T:Rat))] at h
  have u := avgMono A (fun T => total (fun i => (first i T:Rat))) (fun _ => (t:Rat))
    (fun j => firstSum _ t (l j))
  have v := avgMono A (fun T => total (fun i : Fin n => success p i.succ T [])) (fun _ => 1)
    (fun j => by
      have a := sumSuccess p hp (A.plan j) []
      rw [split] at a
      have := (good p hp 0 (A.plan j) []).1
      grind)
  rw [avgConst] at u v
  have b := bPos γ k
  have e := Rat.mul_le_mul_of_nonneg_left v (show 0 ≤ ((k:Rat)+1)*(B γ)^k by
    exact Rat.mul_nonneg (by grind) (by grind))
  have c := Rat.natCast_lt_natCast.mpr (Nat.lt_mul_div_succ (4*t) hn)
  change ((4*t:Nat):Rat) < ((n*(k+1):Nat):Rat) at c
  rw [Rat.natCast_mul,Rat.natCast_mul,Rat.natCast_add] at c
  change (n:Rat)/4 ≤ (B γ)^k
  apply Classical.byContradiction
  intro ne
  have := Rat.mul_le_mul_of_nonneg_left (show (B γ)^k ≤ (n:Rat)/4 by grind) (show 0 ≤ (k:Rat)+1 by grind)
  grind
theorem powLinear (i : Nat) (x : Rat) (hx : 0 ≤ x) (h : 2*i*x ≤ 1) :
    (1+x)^i ≤ 1+2*i*x := by
  induction i with
  | zero => simp [Rat.pow_zero]; grind
  | succ i ih =>
    rw [Rat.natCast_add] at h
    have a := ih (by grind)
    have v := Rat.mul_le_mul_of_nonneg_right a (show 0 ≤ 1+x by grind)
    have u := Rat.mul_le_mul_of_nonneg_right (show 2*i*x ≤ 1 by grind) hx
    rw [Rat.pow_succ,Rat.natCast_add]
    grind

theorem monoPow (x y : Rat) (a : 0 ≤ x) (b : x ≤ y) (n : Nat) : x^n ≤ y^n := by
  induction n with
  | zero => rw [Rat.pow_zero,Rat.pow_zero]; exact Rat.le_refl
  | succ n ih =>
    rw [Rat.pow_succ,Rat.pow_succ]
    have u : 0 ≤ y^n := by
      by_cases h : 0 < y
      · have : 0 < y^n := Rat.pow_pos h
        grind
      have e : y = 0 := by grind
      subst y
      cases n <;> simp [Rat.pow_succ,Rat.pow_zero] <;> grind
    exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right ih a) (Rat.mul_le_mul_of_nonneg_left b u)

theorem expProd (x : Rat) (n m : Nat) : x^(n*m) = (x^n)^m := by
  have add (i j : Nat) : x^(i+j) = x^i*x^j := by
    induction j with
    | zero => simp [Rat.pow_zero,Rat.mul_one]
    | succ j ih => rw [Nat.add_succ,Rat.pow_succ,ih,Rat.pow_succ x j]; grind
  induction m with
  | zero => simp [Rat.pow_zero]
  | succ m ih => rw [Nat.mul_succ,add,ih,Rat.pow_succ]

theorem bits (γ : Rat) (hg : margin γ) (k l : Nat) (h : (2:Rat)^l ≤ (B γ)^k) :
    (l:Rat) ≤ 2048*k*γ^2 := by
  have g := sq γ
  have z := Rat.mul_nonneg (show 0 ≤ (k:Rat) by grind) g
  have b := bOne γ
  by_cases big : 1 ≤ 512*γ^2
  · have y : B γ ≤ (2:Rat)^4 := by
      unfold margin at hg
      have := Rat.mul_nonneg (show 0 ≤ 1/4-γ by grind) (show 0 ≤ 1/4+γ by grind)
      unfold B
      rw [show (2:Rat)^4 = 16 by decide]
      grind
    have a := monoPow _ _ (show 0 ≤ B γ by grind) y k
    rw [← expProd] at a
    have lim : l ≤ 4*k := by
      apply Classical.byContradiction
      intro ne
      have u := powMono 2 (by decide) (4*k+1) l (by omega)
      rw [Rat.pow_succ] at u
      have v : 0 < (2:Rat)^(4*k) := Rat.pow_pos (by decide)
      grind
    have w := Rat.natCast_le_natCast.mpr lim
    rw [Rat.natCast_mul] at w
    have := Rat.mul_le_mul_of_nonneg_left big (show 0 ≤ (k:Rat) by grind)
    grind
  apply Classical.byContradiction
  intro ne
  have hl : 0 < l := by
    by_cases e : l = 0
    · subst l; grind
    omega
  let d := k/l+1
  have e := Rat.natCast_le_natCast.mpr (Nat.div_mul_le_self k l)
  rw [Rat.natCast_mul] at e
  have f := Rat.mul_le_mul_of_nonneg_right e g
  have small : 2*d*(128*γ^2) < 1 := by
    apply Classical.byContradiction
    intro no
    have a : 1 ≤ 2*d*(128*γ^2) := by grind
    unfold d at a
    rw [Rat.natCast_add] at a
    have := Rat.mul_le_mul_of_nonneg_right (show 1 ≤ 512*(k/l:Nat)*γ^2 by grind)
      (show 0 ≤ (l:Rat) by grind)
    grind
  have w := powLinear d (128*γ^2) (by grind) (by grind)
  have s : (B γ)^d < 2 := by unfold B; grind
  have v := powMono _ b k (d*l) (by rw [Nat.mul_comm]; exact Nat.le_of_lt (Nat.lt_mul_div_succ k hl))
  rw [expProd] at v
  have strict (i : Nat) : ((B γ)^d)^(i+1) < (2:Rat)^(i+1) := by
    have q := bPos γ d
    have u := monoPow _ _ (show 0 ≤ (B γ)^d by grind) (show (B γ)^d ≤ 2 by grind) i
    have := Rat.mul_le_mul_of_nonneg_right u (show 0 ≤ (B γ)^d by grind)
    have := Rat.mul_lt_mul_of_pos_left s (show 0 < (2:Rat)^i from Rat.pow_pos (by decide))
    rw [Rat.pow_succ,Rat.pow_succ (2:Rat) i]
    grind
  have a := strict (l-1)
  rw [Nat.sub_add_cancel hl] at a
  grind

theorem logExp (γ : Rat) (hg : margin γ) (k n : Nat) (hn : 0 < n) (h : (n:Rat)/4 ≤ (B γ)^k) :
    (n.log2:Rat) ≤ 2 + 2048*k*γ^2 := by
  have a := Rat.natCast_le_natCast.mpr (Nat.log2_self_le (show n ≠ 0 by omega))
  rw [Rat.natCast_pow] at a
  by_cases e : 2 ≤ n.log2
  · let l := n.log2-2
    have r : n.log2 = l+2 := by unfold l; omega
    rw [r,Rat.natCast_add]
    rw [r,powAdd] at a
    have y : (2:Rat)^l*4 ≤ n := by
      change (2:Rat)^l*(2:Rat)^2 ≤ n at a
      rw [show (2:Rat)^2 = 4 by decide] at a
      exact a
    have := bits γ hg k l (by grind)
    grind
  have := Rat.natCast_lt_natCast.mpr (show n.log2 < 2 by omega)
  have := Rat.mul_nonneg (show 0 ≤ (k:Rat) by grind) (sq γ)
  grind

theorem starOneLower (γ : Rat) (hg : margin γ) (hn : 0 < n) (t : Nat) (win : wins n .star γ true 1 t) :
    ((n*n.log2:Nat):Rat)/16384 ≤ γ^2*t := by
  have v := starLower γ hg 1 t win
  have u := logExp γ hg _ n hn (starExp γ hg hn t win)
  have := Rat.mul_le_mul_of_nonneg_left u (show 0 ≤ (n:Rat) by grind)
  have e := Rat.natCast_le_natCast.mpr (Nat.div_mul_le_self (4*t) n)
  rw [Rat.natCast_mul,Rat.natCast_mul 4] at e
  have := Rat.mul_le_mul_of_nonneg_right e (sq γ)
  rw [Rat.natCast_mul]
  grind

theorem anySq (γ : Rat) (hg : margin γ) (s : Shape) (a : Root n) (T : Plan n) (r t : Nat)
    (l : legal true T r t) (h : History n) :
    (success (coin s a γ) a T h)^2 ≤ (B γ)^t * success blind a T h := by
  induction T generalizing h r t with
  | report j =>
    have e := powMono _ (bOne γ) 0 t (by omega)
    rw [Rat.pow_zero] at e
    simp only [success]; split <;> grind
  | batch xs next ih =>
    cases r with
    | zero => cases l
    | succ r =>
      rw [legal] at l
      have len (ys : List (Query n)) : hits (fun _ => true) ys = ys.length := by
        induction ys <;> simp [hits, *]
      have e := runSquare (blind (n:=n)) (coin s a γ) (fun _ => true) γ
        (by intros; unfold blind; grind)
        (by intros; unfold blind coin; unfold margin at hg; split <;> grind)
        (by simp) (fun u => success blind a (next u) u)
        (fun u => success (coin s a γ) a (next u) u) (t-xs.length)
        (fun u => ih u r _ (l.2.2 u) u) xs h
      rw [len,Nat.sub_add_cancel l.1] at e
      exact e

theorem anyExp (γ : Rat) (hg : margin γ) (s : Shape) (r t : Nat) (win : wins n s γ true r t) :
    (n:Rat)/4 ≤ (B γ)^t := by
  obtain ⟨A,l,w⟩ := win
  have a : accurate A s γ := w
  have one (i : Root n) : 1/2 ≤ (B γ)^t*avg A (fun T => success blind i T []) := by
    have u := avgMono A (fun T => success (coin s i γ) i T [])
      (fun T => 1/4+(B γ)^t*success blind i T [])
      (fun j => by
        have := anySq γ hg s i (A.plan j) r t (l j) []
        have := sq (success (coin s i γ) i (A.plan j) []-1/2)
        grind)
    rw [avgAdd,avgConst,avgScale] at u
    have := a i _ (admissible s i hg)
    grind
  have b := mono _ _ one
  rw [const,scale,avgSum A (fun i T => success blind i T []),Rat.natCast_add] at b
  have v := avgMono A (fun T => total (fun i => success blind i T [])) (fun _ => 1)
    (fun j => sumSuccess blind (by intro h x; unfold blind; grind) (A.plan j) [])
  rw [avgConst] at v
  have := Rat.mul_le_mul_of_nonneg_left v (show 0 ≤ (B γ)^t by have := bPos γ t; grind)
  grind

theorem countCap (p : Channel n) (hp : law p) (i : Fin n) (T : Plan n) (r t : Nat)
    (l : legal true T r t) (h : History n) : count p i T h ≤ (t:Rat) := by
  induction T generalizing h r t with
  | report => rw [count]; grind
  | batch xs next ih =>
    cases r with
    | zero => cases l
    | succ r =>
      rw [legal] at l
      have a (ys : List (Query n)) : uses i ys ≤ (ys.length:Rat) := by
        induction ys with
        | nil => simp only [uses,List.length_nil]; grind
        | cons x ys hy => rw [uses,List.length_cons,Rat.natCast_add]; split <;> grind
      have u := a xs
      have v := runCap p hp (fun b => count p i (next b) b) ((t-xs.length:Nat):Rat)
        (fun b => ih b r _ (l.2.2 b) b) xs h
      have e := congrArg (fun a : Nat => (a:Rat)) (Nat.add_sub_of_le l.1)
      rw [Rat.natCast_add] at e
      rw [count]
      grind

theorem pathAnyLower (γ : Rat) (hg : margin γ) (hn : 0 < n) (r t : Nat)
    (win : wins n .path γ true r t) :
    (n.log2:Rat)/4096 ≤ γ^2*t := by
  have z := logExp γ hg t n hn (anyExp γ hg .path r t win)
  obtain ⟨A,l,w⟩ := win
  let i : Fin n := ⟨0,hn⟩
  have u := edgeBudget A .path γ hg w i i.castSucc i.succ
    (by intro e; have := congrArg Fin.val e; simp at this) (by
      intro j ne
      simp [edge]
      omega)
  have v := avgMono A (fun T => count (coin .path i.castSucc γ) i T []) (fun _ => (t:Rat))
    (fun j => countCap _ (admissible .path i.castSucc hg).1 i (A.plan j) r t (l j) [])
  rw [avgConst] at v
  have := Rat.mul_le_mul_of_nonneg_left v (sq γ)
  grind
end Boundless.Curated.CS_H_CI_0107.Lower

namespace Boundless.Curated.CS_H_CI_0107.Lower
variable {n d : Nat}

/-- Charge for changing just the first batch to a common reference root. -/
def bill (P : Query n → Bool) : List (Query n) → Rat
  | [] => 0
  | x::xs => (if P x then 1 else 0) + bill P xs

theorem transfer (p q : Channel n) (P : Query n → Bool) (γ : Rat)
    (hp : ∀ h x, 1/4 ≤ p h x ∧ p h x ≤ 3/4) (hq : law q)
    (hd : ∀ h x, -2*γ ≤ q h x-p h x ∧ q h x-p h x ≤ 2*γ)
    (same : ∀ h x, P x = false → p h x = q h x)
    (g : History n → Rat) (hg : ∀ h, 0 ≤ g h ∧ g h ≤ 1)
    (xs : List (Query n)) (h : History n) :
    (runBatch q g xs h)^2 ≤ runBatch p (fun u => (g u)^2) xs h + 32*γ^2*bill P xs := by
  induction xs generalizing h with
  | nil => simp only [bill,runBatch]; grind
  | cons x xs ih =>
    let a := (x,true)::h
    let b := (x,false)::h
    have t := hp h x
    have l := Rat.mul_le_mul_of_nonneg_left (ih a) (show 0 ≤ p h x by grind)
    have r := Rat.mul_le_mul_of_nonneg_left (ih b) (show 0 ≤ 1-p h x by grind)
    have u := runUnit q hq g hg xs a
    have v := runUnit q hq g hg xs b
    have step : (runBatch q g (x::xs) h)^2 ≤
        p h x*(runBatch q g xs a)^2 + (1-p h x)*(runBatch q g xs b)^2 +
          32*γ^2*(if P x then 1 else 0) := by
      cases eq : P x with
      | true =>
        simp only [ite_true,Rat.mul_one]
        exact squareStep _ _ _ _ _ t (hq h x) (hd h x) u v
      | false =>
        have w := squareStep _ _ _ _ 0 t (hq h x) (by rw [same h x eq]; grind) u v
        change (q h x*runBatch q g xs a+(1-q h x)*runBatch q g xs b)^2 ≤ _
        simp only [Bool.false_eq_true,ite_false]; grind
    simp only [runBatch,bill] at step ⊢
    simp only [a,b] at l r step
    grind

theorem billSum (P : Fin d → Query n → Bool)
    (un : ∀ x i j, P i x = true → P j x = true → i = j) (xs : List (Query n)) :
    total (fun i => bill (P i) xs) ≤ (xs.length:Rat) := by
  induction xs with
  | nil => simp [bill,const]
  | cons x xs ih =>
    simp only [bill,add,List.length_cons,Rat.natCast_add]
    have one : total (fun i => if P i x then 1 else 0) ≤ 1 := by
      by_cases e : ∃ j, P j x = true
      · obtain ⟨j,a⟩ := e
        have w := mono (fun i => if P i x then 1 else 0)
          (fun i => if i = j then 1 else 0) (fun i => by
            by_cases h : P i x = true
            · rw [ite_eq_left h,ite_eq_left (un x i j h a)]; exact Rat.le_refl
            · rw [ite_eq_right h]; split <;> grind)
        rw [pick j (fun _ => 1)] at w
        exact w
      have w : ∀ i, P i x ≠ true := fun i h => e ⟨i,h⟩
      simp only [ite_eq_right (w _),const]; grind
    grind

theorem runPair (p : Channel n) (hp : law p) (f g c : History n → Rat) (a : Rat)
    (h : ∀ u, f u + g u ≤ 1 + a*c u) (xs : List (Query n)) (u : History n) :
    runBatch p f xs u + runBatch p g xs u ≤ 1+a*runBatch p c xs u := by
  induction xs generalizing u with
  | nil => exact h u
  | cons x xs ih =>
    have t := hp u x
    have := Rat.mul_le_mul_of_nonneg_left (ih ((x,true)::u)) t.1
    have := Rat.mul_le_mul_of_nonneg_left (ih ((x,false)::u)) (show 0 ≤ 1-p u x by grind)
    simp only [runBatch]; grind

def initial (P : Query n → Bool) : Plan n → Rat
  | .report _ => 0
  | .batch xs _ => bill P xs

theorem shortCount (p : Channel n) (i : Fin n) (T : Plan n) (t : Nat)
    (l : legal true T 1 t) (h : History n) : count p i T h = initial (sel i) T := by
  cases T with
  | report => rfl
  | batch xs next =>
    rw [legal] at l
    have z : (fun u => count p i (next u) u) = fun _ => 0 :=
      funext fun u => noContinuation p i _ _ (l.2.2 u) u
    have a (ys : List (Query n)) (u : History n) : runBatch p (fun _ => 0) ys u = 0 := by
      induction ys generalizing u with
      | nil => rfl
      | cons y ys ih => rw [runBatch,ih,ih]; grind
    have b (ys : List (Query n)) : uses i ys = bill (sel i) ys := by
      induction ys <;> simp [uses,bill,sel, *]
    rw [count,z,a,b,initial,Rat.add_zero]

def later (p : Channel n) (i : Fin n) : Plan n → Rat
  | .report _ => 0
  | .batch xs next => runBatch p (fun u => initial (sel i) (next u)) xs []

theorem initialSum (P : Fin d → Query n → Bool)
    (un : ∀ x i j, P i x = true → P j x = true → i = j)
    (T : Plan n) (r t : Nat) (l : legal true T r t) :
    total (fun i => initial (P i) T) ≤ (t:Rat) := by
  cases T with
  | report => simp only [initial,const]; grind
  | batch xs next =>
    cases r with
    | zero => cases l
    | succ r =>
      rw [legal] at l
      exact Rat.le_trans (billSum P un xs) (Rat.natCast_le_natCast.mpr l.1)

theorem laterSum (p : Channel n) (hp : law p) (a : Fin d → Fin n)
    (inj : ∀ i j, a i = a j → i = j) (T : Plan n) (t : Nat) (l : legal true T 2 t) :
    total (fun i => later p (a i) T) ≤ (t:Rat) := by
  cases T with
  | report => simp only [later,const]; grind
  | batch xs next =>
    rw [legal] at l
    simp only [later]
    rw [runSum p (fun i u => initial (sel (a i)) (next u))]
    apply runCap p hp
    intro u
    apply Rat.le_trans (initialSum (fun i => sel (a i)) _ _ _ _ (l.2.2 u))
    · exact Rat.natCast_le_natCast.mpr (Nat.sub_le _ _)
    · intro x i j e f; simp [sel] at e f; exact inj i j (e.trans f.symm)

def rate (γ : Rat) (a : Root n) (T : Plan n) := success (coin .path a γ) a T []

theorem pathSwitch (γ : Rat) (hg : margin γ) (a c : Root n) (P : Query n → Bool)
    (same : ∀ x, P x = false → edge .path c x.link = edge .path a x.link)
    (xs : List (Query n)) (next : History n → Plan n) :
    (rate γ a (.batch xs next))^2 ≤
    runBatch (coin .path c γ) (fun u => (success (coin .path a γ) a (next u) u)^2) xs [] +
      32*γ^2*bill P xs := by
  unfold rate; rw [success]
  apply transfer
  · intro h x; unfold coin; unfold margin at hg; split <;> grind
  · exact (admissible .path a hg).1
  · intro h x; unfold coin; unfold margin at hg; split <;> split <;> grind
  · intro h x e; unfold coin; rw [same x e]
  · intro u; exact good _ (admissible .path a hg).1 a (next u) u

theorem blockPair (γ : Rat) (hg : margin γ) (i : Fin n) (c : Root n) (P : Query n → Bool)
    (left : ∀ x, P x = false → edge .path c x.link = edge .path i.castSucc x.link)
    (right : ∀ x, P x = false → edge .path c x.link = edge .path i.succ x.link)
    (T : Plan n) (t : Nat) (l : legal true T 2 t) :
    (rate γ i.castSucc T)^2 + (rate γ i.succ T)^2 ≤
      1 + 64*γ^2*initial P T + 32*γ^2*later (coin .path c γ) i T := by
  have ne : i.castSucc ≠ i.succ := by intro e; have := congrArg Fin.val e; simp at this
  cases T with
  | report j => simp only [rate,initial,later,success]; split <;> split <;> grind
  | batch xs next =>
    rw [legal] at l
    have a := pathSwitch γ hg _ c P left xs next
    have b := pathSwitch γ hg _ c P right xs next
    have u := runPair _ (admissible .path c hg).1
      (fun h => (success (coin .path i.castSucc γ) i.castSucc (next h) h)^2)
      (fun h => (success (coin .path i.succ γ) i.succ (next h) h)^2)
      (fun h => initial (sel i) (next h)) (32*γ^2) (fun h => by
        have z := pairCharge .path i.castSucc i.succ i γ hg ne
          (by intro j e; simp [edge]; omega) (next h) h
        rw [shortCount _ _ _ _ (l.2.2 h)] at z
        have y := good _ (admissible .path i.castSucc hg).1 i.castSucc (next h) h
        have := Rat.mul_nonneg y.1 (show 0 ≤ 1-success (coin .path i.castSucc γ) i.castSucc (next h) h by grind)
        grind) xs []
    rw [initial,later]
    grind

theorem blockBudget (γ : Rat) (hg : margin γ) (i : Fin n) (c : Root n) (P : Query n → Bool)
    (left : ∀ x, P x = false → edge .path c x.link = edge .path i.castSucc x.link)
    (right : ∀ x, P x = false → edge .path c x.link = edge .path i.succ x.link)
    (A : Strategy n) (t : Nat) (l : ∀ j, legal true (A.plan j) 2 t) (win : accurate A .path γ) :
    1/8 ≤ 64*γ^2*avg A (initial P) + 32*γ^2*avg A (later (coin .path c γ) i) := by
  have v := avgMono A (fun T => (3/2)*(rate γ i.castSucc T + rate γ i.succ T))
    (fun T => 17/8 + 64*γ^2*initial P T + 32*γ^2*later (coin .path c γ) i T)
    (fun j => by
      have := blockPair γ hg i c P left right _ t (l j)
      have := sq (rate γ i.castSucc (A.plan j) - 3/4)
      have := sq (rate γ i.succ (A.plan j) - 3/4)
      grind)
  rw [avgScale,avgAdd,avgAdd,avgAdd,avgConst,avgScale,avgScale] at v
  have u : 3/4 ≤ avg A (rate γ i.castSucc) := win _ _ (admissible .path i.castSucc hg)
  have w : 3/4 ≤ avg A (rate γ i.succ) := win _ _ (admissible .path i.succ hg)
  grind

def zone (j : Fin d) (x : Query n) := decide (j.val*d ≤ x.link.val ∧ x.link.val < j.val*d+d)

theorem pathBlock (γ : Rat) (hg : margin γ) (h : d^2 ≤ n) (j : Fin d)
    (A : Strategy n) (t : Nat) (l : ∀ i, legal true (A.plan i) 2 t) (win : accurate A .path γ) :
    (d:Rat)/8 ≤ (d* (64*γ^2))*avg A (initial (zone j)) + 32*γ^2*t := by
  have lim : j.val*d+d ≤ n := by
    rw [← Nat.succ_mul]
    rw [Nat.pow_two] at h
    exact Nat.le_trans (Nat.mul_le_mul_right d j.isLt) h
  let c : Root n := ⟨j.val*d,by omega⟩
  let a : Fin d → Fin n := fun i => ⟨j.val*d+i.val,by omega⟩
  have f (i : Fin d) : 1/8 ≤ 64*γ^2*avg A (initial (zone j)) +
      32*γ^2*avg A (later (coin .path c γ) (a i)) := by
    apply blockBudget γ hg (a i) c (zone j) _ _ A t l win
    all_goals intro x e; simp [zone] at e; simp [edge,a,c]; omega
  have s := mono _ _ f
  rw [const,add,const,scale,avgSum A (fun i => later (coin .path c γ) (a i))] at s
  have inj : ∀ i j, a i = a j → i = j := by intro i j e; simp [a] at e; omega
  have v := avgMono A (fun T => total (fun i => later (coin .path c γ) (a i) T)) (fun _ => (t:Rat))
    (fun m => laterSum _ (admissible .path c hg).1 a inj _ _ (l m))
  rw [avgConst] at v
  have := Rat.mul_le_mul_of_nonneg_left v (show 0 ≤ 32*γ^2 by have := sq γ; grind)
  grind

theorem pathTwoLower (γ : Rat) (hg : margin γ) (h : d^2 ≤ n) (t : Nat)
    (win : wins n .path γ true 2 t) : (d:Rat)/768 ≤ γ^2*t := by
  obtain ⟨A,l,w⟩ := win
  have z := mono _ _ (fun j : Fin d => pathBlock γ hg h j A t l w)
  rw [const,add,scale,avgSum A (fun j => initial (zone j)),const] at z
  have un (x : Query n) (i j : Fin d) (u : zone i x = true) (v : zone j x = true) : i = j := by
    simp [zone] at u v
    have le (a b : Fin d) (e : a.val < b.val) : a.val*d+d ≤ b.val*d := by
      rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right d e
    by_cases e : i.val < j.val
    · have := le i j e; omega
    by_cases f : j.val < i.val
    · have := le j i f; omega
    omega
  have v := avgMono A (fun T => total (fun j : Fin d => initial (zone j) T)) (fun _ => (t:Rat))
    (fun m => initialSum zone un _ _ _ (l m))
  rw [avgConst] at v
  have u := Rat.mul_nonneg (show 0 ≤ (d:Rat) by grind) (sq γ)
  have := Rat.mul_le_mul_of_nonneg_left v u
  have y := Rat.mul_nonneg (sq γ) (show 0 ≤ (t:Rat) by grind)
  by_cases e : d = 0
  · subst d; grind
  have a := Rat.natCast_lt_natCast.mpr (show 0 < d by omega)
  apply Classical.byContradiction
  intro ne
  have := Rat.mul_lt_mul_of_pos_left (show γ^2*t < (d:Rat)/768 by grind) (show 0 < (d:Rat) by grind)
  grind

/-- A first-stage cutoff and a separate, larger confirmation cutoff. -/
theorem initialEq (i : Fin n) (T : Plan n) : initial (sel i) T = (first i T:Rat) := by
  cases T with
  | report => simp [initial,first]
  | batch xs next =>
    rw [initial,first]
    induction xs with
    | nil => simp [hits,bill]
    | cons x xs ih => rw [hits,bill,Rat.natCast_add,ih]; split <;> grind

theorem runLin (p : Channel n) (f g : History n → Rat) (a b : Rat)
    (xs : List (Query n)) (h : History n) :
    runBatch p (fun u => a*f u+b*g u) xs h = a*runBatch p f xs h+b*runBatch p g xs h := by
  induction xs generalizing h with
  | nil => rfl
  | cons x xs ih => simp only [runBatch,ih]; grind

theorem confirm (γ : Rat) (hg : margin γ) (i : Fin n) (T : Plan n) (t : Nat)
    (l : legal true T 1 t) (u : History n) (m : Nat) (z : Rat) (hz : 0 < z) (e : z*m = 1) :
    (success (coin .star i.succ γ) i.succ T u)^2 ≤
    (B γ)^m * success (coin .star 0 γ) i.succ T u + z * initial (sel i) T := by
  rw [initialEq]
  have a := good _ (admissible .star 0 hg).1 i.succ T u
  have v := Rat.mul_nonneg (show 0 ≤ z by grind) (show 0 ≤ (first i T:Rat) by grind)
  by_cases h : first i T ≤ m
  · have := leafSqAt γ hg i T t l u
    have := Rat.mul_le_mul_of_nonneg_right (powMono _ (bOne γ) _ _ h) a.1
    grind
  have b := good _ (admissible .star i.succ hg).1 i.succ T u
  have := Rat.mul_le_mul_of_nonneg_left b.2 b.1
  have := Rat.mul_nonneg (show 0 ≤ (B γ)^m by have := bPos γ m; grind) a.1
  have := Rat.mul_le_mul_of_nonneg_left (Rat.natCast_le_natCast.mpr (show m ≤ first i T by omega))
    (show 0 ≤ z by grind)
  grind

def center (γ : Rat) (i : Fin n) (T : Plan n) := success (coin .star 0 γ) i.succ T []
def leaf (γ : Rat) (i : Fin n) (T : Plan n) := success (coin .star i.succ γ) i.succ T []

theorem twiceSq (γ : Rat) (hg : margin γ) (i : Fin n) (T : Plan n) (t : Nat)
    (l : legal true T 2 t) (m : Nat) (z : Rat) (hz : 0 < z) (e : z*m = 1) :
    (leaf γ i T)^2 ≤ (B γ)^(first i T) *
      ((B γ)^m*center γ i T + z*later (coin .star 0 γ) i T) := by
  cases T with
  | report j =>
    have a := powMono _ (bOne γ) 0 m (by omega)
    rw [Rat.pow_zero] at a
    simp only [leaf,center,first,later,success,Rat.pow_zero]; split <;> grind
  | batch xs next =>
    rw [legal] at l
    have w := runSquare (coin .star 0 γ) (coin .star i.succ γ) (sel i) γ
      (by intro h x; unfold coin; unfold margin at hg; split <;> grind)
      (by intro h x; unfold coin; unfold margin at hg; split <;> split <;> grind)
      (by intro h x u; simp [sel] at u
          have a : i.val ≠ x.link.val := by omega
          simp [coin,edge,a])
      (fun u => (B γ)^m*success (coin .star 0 γ) i.succ (next u) u + z*initial (sel i) (next u))
      (fun u => success (coin .star i.succ γ) i.succ (next u) u)
      0 (fun u => by rw [Rat.pow_zero,Rat.one_mul]; exact confirm γ hg i _ _ (l.2.2 u) u m z hz e)
      xs []
    rw [Nat.zero_add,runLin] at w
    exact w

theorem twiceAvg (γ : Rat) (hg : margin γ) (i : Fin n) (A : Strategy n) (t : Nat)
    (l : ∀ j, legal true (A.plan j) 2 t) (w : accurate A .star γ)
    (k m : Nat) (z : Rat) (hz : 0 < z) (e : z*m = 1) :
    ((k:Rat)+1)/2 ≤ (((k:Rat)+1)*(B γ)^k) *
      ((B γ)^m*avg A (center γ i) + z*avg A (later (coin .star 0 γ) i)) + avg A (initial (sel i)) := by
  have u := avgMono A (fun T => ((k:Rat)+1)*leaf γ i T)
    (fun T => ((k:Rat)+1)*(1/4+(B γ)^k*((B γ)^m*center γ i T + z*later (coin .star 0 γ) i T)) +
      initial (sel i) T)
    (fun j => by
      rw [initialEq]
      have h := twiceSq γ hg i (A.plan j) t (l j) m z hz e
      apply cutoff γ _ _ k _ _ (good _ (admissible .star i.succ hg).1 i.succ (A.plan j) []).2 h
      have a := bPos γ (first i (A.plan j))
      have := sq (leaf γ i (A.plan j))
      apply Classical.byContradiction
      intro ne
      have b := Rat.mul_lt_mul_of_pos_left
        (show (B γ)^m*center γ i (A.plan j) + z*later (coin .star 0 γ) i (A.plan j) < 0 by grind) a
      grind)
  rw [avgScale,avgAdd,avgScale,avgAdd,avgConst,avgScale,avgAdd,avgScale,avgScale] at u
  have a : 3/4 ≤ avg A (leaf γ i) := w _ _ (admissible .star i.succ hg)
  have := Rat.mul_le_mul_of_nonneg_left a (show 0 ≤ (k:Rat)+1 by grind)
  grind

theorem twiceExp (γ : Rat) (hg : margin γ) (hn : 0 < n) (t : Nat)
    (win : wins n .star γ true 2 t) (m : Nat)
    (large : ((8*t/n:Nat)+1:Rat)*(B γ)^(8*t/n) ≤ m) :
    (n:Rat)/4 ≤ (B γ)^(8*t/n+m) := by
  let k := 8*t/n
  let K : Rat := (k:Rat)+1
  have kp : 0 < K := by unfold K; grind
  have pos := Rat.mul_pos kp (bPos γ k)
  change K*(B γ)^k ≤ m at large
  have mp : 0 < (m:Rat) := by grind
  let z := (m:Rat)⁻¹
  have hz : 0 < z := Rat.inv_pos.mpr mp
  have e : z*m = 1 := by rw [Rat.mul_comm]; exact Rat.mul_inv_cancel _ (by grind)
  obtain ⟨A,l,w⟩ := win
  let p : Channel n := coin .star 0 γ
  have hp : law p := (admissible .star 0 hg).1
  have h := mono _ _ (fun i => twiceAvg γ hg i A t l w k m z hz e)
  rw [const,add,scale,add,scale,scale,avgSum A (center γ),avgSum A (later p),
    avgSum A (fun i => initial (sel i))] at h
  have u := avgMono A (fun T => total (fun i => initial (sel i) T)) (fun _ => (t:Rat))
    (fun j => initialSum sel (by intro x i r a b; simp [sel] at a b; exact a.trans b.symm) _ _ _ (l j))
  have v := avgMono A (fun T => total (fun i => later p i T)) (fun _ => (t:Rat))
    (fun j => laterSum p hp (fun i => i) (fun _ _ e => e) _ _ (l j))
  have a := avgMono A (fun T => total (fun i => center γ i T)) (fun _ => 1)
    (fun j => by
      have y := sumSuccess p hp (A.plan j) []
      rw [split] at y
      have := (good p hp 0 (A.plan j) []).1
      unfold center p at *
      grind)
  rw [avgConst] at u v a
  have x := Rat.mul_le_mul_of_nonneg_left a (show 0 ≤ K*(B γ)^k*(B γ)^m
    by have := Rat.mul_pos pos (bPos γ m); grind)
  have y := Rat.mul_le_mul_of_nonneg_left v (show 0 ≤ K*(B γ)^k*z
    by have := Rat.mul_pos pos hz; grind)
  have b := Rat.mul_le_mul_of_nonneg_right large (show 0 ≤ z by grind)
  have r := Rat.mul_le_mul_of_nonneg_right (show K*(B γ)^k*z ≤ 1 by grind) (show 0 ≤ (t:Rat) by grind)
  have c := Rat.natCast_lt_natCast.mpr (Nat.lt_mul_div_succ (8*t) hn)
  change ((8*t:Nat):Rat) < ((n*(k+1):Nat):Rat) at c
  rw [Rat.natCast_mul,Rat.natCast_mul,Rat.natCast_add] at c
  change (n:Rat)/4 ≤ (B γ)^(k+m)
  rw [powAdd]
  apply Classical.byContradiction
  intro ne
  have := Rat.mul_le_mul_of_nonneg_left (show (B γ)^k*(B γ)^m ≤ (n:Rat)/4 by grind) (show 0 ≤ K by grind)
  unfold K at *
  grind

theorem dyadicCover (γ : Rat) (hg : margin γ) (k : Nat) :
    ∃ j : Nat, (B γ)^k ≤ (2:Rat)^j ∧ (j:Rat) ≤ 1 + 2048*k*γ^2 := by
  have a : B γ ≤ (2:Rat)^4 := by
    unfold margin at hg
    have := Rat.mul_nonneg (show 0 ≤ 1/4-γ by grind) (show 0 ≤ 1/4+γ by grind)
    unfold B
    rw [show (2:Rat)^4 = 16 by decide]
    grind
  have b := monoPow _ _ (show 0 ≤ B γ by have := bOne γ; grind) a k
  rw [← expProd] at b
  suffices ∀ m : Nat, (B γ)^k ≤ (2:Rat)^m →
      ∃ j : Nat, (B γ)^k ≤ (2:Rat)^j ∧ (j:Rat) ≤ 1 + 2048*k*γ^2 from this _ b
  intro m
  induction m with
  | zero =>
    intro h
    have := Rat.mul_nonneg (show 0 ≤ (k:Rat) by grind) (sq γ)
    exact ⟨0,h,by grind⟩
  | succ m ih =>
    intro h
    by_cases e : (B γ)^k ≤ (2:Rat)^m
    · exact ih e
    have := bits γ hg k m (by grind)
    exact ⟨m+1,h,by rw [Rat.natCast_add]; grind⟩

theorem bern (γ : Rat) (k : Nat) :
    1 + 128*k*γ^2 ≤ (B γ)^k := by
  induction k with
  | zero => rw [Rat.pow_zero]; grind
  | succ k ih =>
    have u := sq γ
    have v := Rat.mul_nonneg (show 0 ≤ (k:Rat) by grind) u
    have := Rat.mul_nonneg v u
    have b := bOne γ
    have r := Rat.mul_le_mul_of_nonneg_right ih (show 0 ≤ B γ by grind)
    rw [Rat.pow_succ (B γ) k,Rat.natCast_add]
    unfold B at *
    grind

theorem doubleBits (γ : Rat) (hg : margin γ) (k j : Nat)
    (a : (B γ)^k ≤ (2:Rat)^j)
    (h : (n.log2:Rat) ≤ 2 + 2048*((k+(k+1)*2^j:Nat):Rat)*γ^2) :
    n.log2.log2 ≤ 13 + (j+j) := by
  have u := bern γ k
  have b := sq γ
  have c := Rat.mul_nonneg (show 0 ≤ (k:Rat) by grind) b
  have g : γ^2 ≤ 1 := by
    unfold margin at hg
    have := Rat.mul_nonneg (show 0 ≤ 1-γ by grind) (show 0 ≤ 1+γ by grind)
    grind
  have w : 1 ≤ (2:Rat)^j := by grind
  have f := Rat.mul_le_mul_of_nonneg_right (show ((k:Rat)+1)*γ^2 ≤ 2*(2:Rat)^j by grind)
    (show 0 ≤ (2:Rat)^j by grind)
  have r := Rat.mul_le_mul_of_nonneg_left w (show 0 ≤ (2:Rat)^j by grind)
  rw [Rat.natCast_add,Rat.natCast_mul,Rat.natCast_add,Rat.natCast_pow,Rat.natCast_ofNat] at h
  have e : n.log2 ≤ 2^(13+(j+j)) := by
    apply Rat.natCast_le_natCast.mp
    rw [Rat.natCast_pow,Rat.natCast_ofNat,powAdd,powAdd (2:Rat) j j,show (2:Rat)^13 = 8192 by decide]
    grind
  by_cases z : n.log2 = 0
  · rw [z,show (0:Nat).log2 = 0 by decide]; omega
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (Nat.le_trans (Nat.log2_self_le z) e)

theorem starTwoLower (γ : Rat) (hg : margin γ) (hn : 0 < n) (t : Nat)
    (win : wins n .star γ true 2 t) : ((n*(1+n.log2.log2):Nat):Rat)/65536 ≤ γ^2*t := by
  let k := 8*t/n
  obtain ⟨j,a,b⟩ := dyadicCover γ hg k
  have y : ((k:Rat)+1)*(B γ)^k ≤ (((k+1)*2^j:Nat):Rat) := by
    rw [Rat.natCast_mul,Rat.natCast_add,Rat.natCast_pow,Rat.natCast_ofNat]
    have := Rat.mul_le_mul_of_nonneg_left a (show 0 ≤ (k:Rat)+1 by grind)
    grind
  have h := logExp γ hg _ n hn (twiceExp γ hg hn t win _ y)
  have e := Rat.natCast_le_natCast.mpr (doubleBits γ hg k j a h)
  rw [Rat.natCast_add,Rat.natCast_add] at e
  have z := Rat.mul_le_mul_of_nonneg_left (show (n.log2.log2:Rat) ≤ 15+4096*k*γ^2 by grind)
    (show 0 ≤ (n:Rat) by grind)
  have q := Rat.natCast_le_natCast.mpr (Nat.div_mul_le_self (8*t) n)
  rw [Rat.natCast_mul,Rat.natCast_mul 8] at q
  have := Rat.mul_le_mul_of_nonneg_right q (sq γ)
  have := starLower γ hg 2 t win
  rw [Rat.natCast_mul,Rat.natCast_add]
  unfold k at z
  grind

/-- Only the constructive strategies are needed for the remaining direction. -/
def attainable (n : Nat) (s : Shape) (γ C : Rat) (rounds : Nat → Nat) (size : Nat) :=
  ∃ t, wins n s γ true (rounds t) t ∧ γ^2*t ≤ C*size

def upperFamily (C : Rat) : Prop :=
  ∀ (n : Nat) (γ : Rat), 4 ≤ n → 0 < γ → γ ≤ 1/4 →
    attainable n .path γ C (fun _ => 1) n ∧
    (∀ d : Nat, d^2 ≤ n → n < (d+1)^2 → attainable n .path γ C (fun _ => 2) d) ∧
    attainable n .path γ C id n.log2 ∧
    attainable n .star γ C (fun _ => 1) (n*n.log2) ∧
    attainable n .star γ C (fun _ => 2) (n*(1+n.log2.log2)) ∧
    attainable n .star γ C id n

theorem least (P : Nat → Prop) (a : Nat) (h : P a) :
    ∃ t, P t ∧ ∀ b, P b → t ≤ b := by
  induction a using Nat.strongRecOn with
  | ind a ih =>
    by_cases e : ∃ b, b < a ∧ P b
    · obtain ⟨b,hb,pb⟩ := e
      exact ih b hb pb
    exact ⟨a,h,fun b hb => by
      by_cases r : b < a
      · exact False.elim (e ⟨b,r,hb⟩)
      omega⟩

theorem matchRate {s : Shape} {γ C : Rat} {r : Nat → Nat} {size : Nat}
    (att : attainable n s γ C r size)
    (lb : ∀ t, wins n s γ true (r t) t → (1/65536)*size ≤ γ^2*t) :
    ∃ t, wins n s γ true (r t) t ∧ (∀ b, wins n s γ true (r b) b → t ≤ b) ∧
    (1/65536)*size ≤ γ^2*t ∧ γ^2*t ≤ C*size := by
  obtain ⟨a,wa,ua⟩ := att
  obtain ⟨t,wt,mt⟩ := least (fun b => wins n s γ true (r b) b) a wa
  exact ⟨t,wt,mt,lb t wt,Rat.le_trans
    (Rat.mul_le_mul_of_nonneg_left (Rat.natCast_le_natCast.mpr (mt a wa)) (sq γ)) ua⟩

theorem sufficient (C : Rat) (big : 1/65536 ≤ C) (up : upperFamily C) : OpenProblem := by
  refine ⟨1/65536,C,by grind,big,?_⟩
  intro n γ hn hp hs
  have hg : margin γ := ⟨hp,hs⟩
  have n0 : 0 < n := by omega
  obtain ⟨a,b,c,d,e,f⟩ := up n γ hn hp hs
  refine ⟨fun s => oneOrder s γ hs hn,matchRate a ?_,?_,matchRate c ?_,matchRate d ?_,
    matchRate e ?_,matchRate f ?_,pathCost n,starCost hn⟩
  · intro t w; have := pathLower γ hg t w; grind
  · intro m h k; apply matchRate (b m h k)
    intro t w; have := pathTwoLower γ hg h t w; grind
  · intro t w; have := pathAnyLower γ hg n0 t t w; grind
  · intro t w
    have weaken (m : Nat) (v : (m:Rat)/16384 ≤ γ^2*t) : (1/65536)*(m:Rat) ≤ γ^2*t := by grind
    exact weaken _ (starOneLower γ hg n0 t w)
  · intro t w; have := starTwoLower γ hg n0 t w; grind
  · intro t w; have := starLower γ hg t t w; grind
end Boundless.Curated.CS_H_CI_0107.Lower

namespace Boundless.Curated.CS_H_CI_0107.Upper
open Lower
variable {n m : Nat}

abbrev Tape := List Bool
def tapes : Nat → List Tape
  | 0 => [[]]
  | k+1 => (tapes k).map (false :: ·) ++ (tapes k).map (true :: ·)

def sample : Nat → (Tape → Rat) → Rat
  | 0,f => f []
  | k+1,f => (sample k (fun bs => f (false::bs)) + sample k (fun bs => f (true::bs)))/2

theorem sampleValue (c : Rat) (k : Nat) : sample k (fun _ => c) = c := by
  induction k with
  | zero => rfl
  | succ k ih => rw [sample,ih]; grind

theorem sampleMix (k : Nat) (f g : Tape → Rat) (c : Rat) :
    sample k (fun u => c*f u+(1-c)*g u) = c*sample k f+(1-c)*sample k g := by
  induction k generalizing f g with
  | zero => rfl
  | succ k ih =>
    simp only [sample]
    rw [ih (fun u => f (false::u)) (fun u => g (false::u)),
      ih (fun u => f (true::u)) (fun u => g (true::u))]
    grind

theorem indexMap {α : Type} (xs : List α) (f : α → Rat) :
    total (fun i => f (xs.get i)) = (xs.map f).sum := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih => rw [split]; simp; exact congrArg (f x + ·) ih

theorem sampleExpand (k : Nat) (c : Rat) (f : Tape → Rat) :
    ((tapes k).map (fun u => c*(1/2:Rat)^k*f u)).sum = c*sample k f := by
  induction k generalizing c f with
  | zero => simp [tapes,sample,Rat.pow_zero,Rat.add_zero]
  | succ k ih =>
    simp only [tapes,List.map_append,List.sum_append,List.map_map,Function.comp_def,sample]
    have eq : c*(1/2:Rat)^(k+1) = (c/2)*(1/2:Rat)^k := by rw [Rat.pow_succ]; grind
    rw [eq,ih _ (fun u => f (false::u)),ih _ (fun u => f (true::u))]
    grind

theorem sampleTotal (k : Nat) (f : Tape → Rat) :
    total (fun i => (1/2:Rat)^k*f ((tapes k).get i)) = sample k f := by
  rw [indexMap (tapes k) (fun u => (1/2:Rat)^k*f u)]
  simpa only [Rat.one_mul] using sampleExpand k 1 f

theorem compile (s : Shape) (γ : Rat) (r t : Nat) (mk : Tape → Plan n)
    (l : ∀ b, legal true (mk b) r t)
    (w : ∀ a p, valid s a γ p → 3/4 ≤ sample t (fun b => success p a (mk b) [])) :
    wins n s γ true r t := by
  have z := sampleTotal t (fun _ => 1)
  rw [sampleValue] at z
  simp only [Rat.mul_one] at z
  refine ⟨⟨(tapes t).length, fun _ => (1/2:Rat)^t, fun _ => Rat.pow_nonneg (by grind),
    z, fun i => mk ((tapes t).get i)⟩,fun _ => l _,?_⟩
  intro a p h
  have y := w a p h
  rw [← sampleTotal] at y
  exact y

def wire (xs : List (Fin n)) (bs : Tape) : List (Query n) :=
  match xs with
  | [] => []
  | i::is => ⟨i, bs.headD false⟩ :: wire is bs.tail

theorem lengthWire (xs : List (Fin n)) (bs : Tape) : (wire xs bs).length = xs.length := by
  induction xs generalizing bs <;> simp [wire, *]

def mixAt (p : Channel n) (f : History n → Rat) (i : Fin n) (h : History n) (b : Bool) :=
  p h ⟨i,b⟩ * f ((⟨i,b⟩,true)::h) + (1-p h ⟨i,b⟩)*f ((⟨i,b⟩,false)::h)

def roll (p : Channel n) (f : History n → Rat) : List (Fin n) → History n → Rat
  | [],h => f h
  | i::xs,h => (mixAt p (roll p f xs) i h false + mixAt p (roll p f xs) i h true)/2

theorem execute (p : Channel n) (f : History n → Tape → Rat)
    (xs : List (Fin n)) (t : Nat) (l : xs.length ≤ t) (h : History n) :
    sample t (fun b => runBatch p (fun u => f u (b.drop xs.length)) (wire xs b) h) =
    roll p (fun u => sample (t-xs.length) (f u)) xs h := by
  induction xs generalizing t h with
  | nil => simp [wire,runBatch,roll]
  | cons i xs ih =>
    cases t with
    | zero => simp at l
    | succ t =>
      have z := Nat.le_of_succ_le_succ l
      have a (b : Bool) : sample t (fun bs => runBatch p
          (fun u => f u ((b::bs).drop (i::xs).length)) (wire (i::xs) (b::bs)) h) =
          mixAt p (roll p (fun u => sample (t-xs.length) (f u)) xs) i h b := by
        simp only [wire,List.headD_cons,List.tail_cons,List.length_cons,List.drop_succ_cons,runBatch,mixAt]
        rw [sampleMix,ih t z,ih t z]
      rw [sample,a,a,roll,List.length_cons,Nat.succ_sub_succ_eq_sub]

theorem rollMono (p : Channel n) (hp : law p) (f g : History n → Rat)
    (v : ∀ h, f h ≤ g h) (xs : List (Fin n)) (h : History n) :
    roll p f xs h ≤ roll p g xs h := by
  induction xs generalizing h with
  | nil => exact v h
  | cons x xs ih =>
    have a (b : Bool) : mixAt p (roll p f xs) x h b ≤ mixAt p (roll p g xs) x h b := by
      have q := hp h ⟨x,b⟩
      have := Rat.mul_le_mul_of_nonneg_left (ih ((⟨x,b⟩,true)::h)) q.1
      have := Rat.mul_le_mul_of_nonneg_left (ih ((⟨x,b⟩,false)::h)) (show 0 ≤ 1-p h ⟨x,b⟩ by grind)
      unfold mixAt; grind
    have := a true; have := a false
    rw [roll,roll]; grind

theorem rollSum (p : Channel n) (f : Fin m → History n → Rat)
    (xs : List (Fin n)) (h : History n) :
    roll p (fun u => total (fun i => f i u)) xs h = total (fun i => roll p (f i) xs h) := by
  induction xs generalizing h with
  | nil => rfl
  | cons i xs ih =>
    simp only [roll,mixAt,ih,Rat.div_def,Rat.mul_comm _ ((2:Rat)⁻¹),scale,add]

theorem rollAdd (p : Channel n) (f g : History n → Rat) (xs : List (Fin n)) (h : History n) :
    roll p (fun u => f u+g u) xs h = roll p f xs h+roll p g xs h := by
  induction xs generalizing h with
  | nil => rfl
  | cons i xs ih => simp only [roll,mixAt,ih]; grind

theorem rollValue (p : Channel n) (c : Rat) (xs : List (Fin n)) (h : History n) :
    roll p (fun _ => c) xs h = c := by
  induction xs generalizing h with
  | nil => rfl
  | cons i xs ih => simp only [roll,mixAt,ih]; grind

def score (s : Shape) (γ : Rat) (a : Root n) : History n → Rat
  | [] => 1
  | (q,y)::h => (if edge s a q.link = y then 1+γ else 1) * score s γ a h

def factor (γ : Rat) (v w y : Bool) : Rat :=
  if v = w then 1 else if v = y then 1-γ+γ^2 else 1+γ

def odds (s : Shape) (γ : Rat) (a b : Root n) : History n → Rat
  | [] => 1
  | (q,y)::h => factor γ (edge s a q.link) (edge s b q.link) y * odds s γ a b h

theorem factorPos {γ : Rat} (hg : margin γ) (v w y : Bool) : 0 < factor γ v w y := by
  unfold margin at hg
  have := sq γ
  unfold factor; split <;> try split
  all_goals grind

theorem oddsPos (s : Shape) {γ : Rat} (hg : margin γ) (a b : Root n) (h : History n) :
    0 < odds s γ a b h := by
  induction h with
  | nil => rw [odds]; grind
  | cons q h ih => rw [odds]; exact Rat.mul_pos (factorPos hg _ _ _) ih

theorem scorePos (s : Shape) {γ : Rat} (hg : margin γ) (a : Root n) (h : History n) :
    0 < score s γ a h := by
  induction h with
  | nil => rw [score]; grind
  | cons q h ih =>
    rw [score]
    exact Rat.mul_pos (by unfold margin at hg; split <;> grind) ih

theorem oddsSelf (s : Shape) (γ : Rat) (a : Root n) (h : History n) :
    odds s γ a a h = 1 := by
  induction h <;> simp [odds,factor, *]

theorem scoreBound (s : Shape) {γ : Rat} (hg : margin γ) (a b : Root n) (h : History n) :
    score s γ b h ≤ odds s γ a b h * score s γ a h := by
  induction h with
  | nil => simp only [score,odds]; grind
  | cons q h ih =>
    obtain ⟨x,y⟩ := q
    have f (v w : Bool) : (if w = y then 1+γ else 1) ≤
        factor γ v w y*(if v = y then 1+γ else 1) := by
      have := Rat.mul_nonneg (Rat.le_of_lt hg.1) (sq γ)
      cases v <;> cases w <;> cases y <;> simp only [factor,ite_true,Bool.true_eq_false,
        Bool.false_eq_true,ite_false] <;> grind
    have u := Rat.mul_le_mul_of_nonneg_left ih
      (show 0 ≤ (if edge s b x.link = y then 1+γ else 1) by unfold margin at hg; split <;> grind)
    have v := Rat.mul_le_mul_of_nonneg_right (f (edge s a x.link) (edge s b x.link))
      (Rat.le_of_lt (Rat.mul_pos (oddsPos s hg a b h) (scorePos s hg a h)))
    rw [score,odds,score]; grind

def top (f : Root n → Rat) : List (Root n) → Root n
  | [] => 0
  | i::is => let j := top f is; if f j < f i then i else j

theorem topMax (f : Root n → Rat) (xs : List (Root n)) (a : Root n) (ha : a ∈ xs) :
    f a ≤ f (top f xs) := by
  induction xs with
  | nil => simp at ha
  | cons i xs ih =>
    rw [List.mem_cons] at ha
    simp only [top]
    split <;> grind

def guess (s : Shape) (γ : Rat) (h : History n) :=
  top (fun b : Root n => score s γ b h) (List.finRange (n+1))

def hit (a b : Root n) : Rat := if a = b then 1 else 0

theorem cert (s : Shape) {γ : Rat} (hg : margin γ) (a : Root n) (h : History n) :
    2 ≤ hit (guess s γ h) a + total (fun b => odds s γ a b h) := by
  let c := guess s γ h
  have u : score s γ a h ≤ score s γ c h :=
    topMax (fun b => score s γ b h) _ a (List.mem_finRange a)
  have w : 1 ≤ odds s γ a c h := by
    have := scoreBound s hg a c h
    apply Classical.byContradiction
    intro ne
    have := Rat.mul_lt_mul_of_pos_right (show odds s γ a c h < 1 by grind) (scorePos s hg a h)
    grind
  have z := oddsSelf s γ a h
  have v := mono (fun i : Root n => (if i = a then 1 else 0) +
      (if i = c then 1-hit c a else 0)) (fun i => odds s γ a i h) (fun i => by
    have := oddsPos s hg a i h
    unfold hit
    split <;> split <;> grind)
  rw [add,pick a (fun _ => 1),pick c (fun _ => 1-hit c a)] at v
  change 2 ≤ hit c a + _
  grind

def disc (γ : Rat) := 1-γ^2

theorem discRange {γ : Rat} (hg : margin γ) : 0 < disc γ ∧ disc γ ≤ 1 := by
  unfold margin at hg
  have := Rat.mul_nonneg (show 0 ≤ 1/4-γ by grind) (show 0 ≤ 1/4+γ by grind)
  have := sq γ
  unfold disc; grind

theorem shrink {γ : Rat} (hg : margin γ) (v w : Bool) (x y : Rat)
    (e : if v then 1+2*γ ≤ x+y else x+y ≤ 1-2*γ) :
    (x*factor γ v w true+(1-x)*factor γ v w false +
     (y*factor γ v w true+(1-y)*factor γ v w false))/2 ≤
    (if v = w then 1 else disc γ) := by
  unfold margin at hg
  have a := sq γ
  have b := Rat.mul_nonneg (show 0 ≤ 1/4-γ by grind) (show 0 ≤ γ by grind)
  have c := Rat.mul_nonneg (show 0 ≤ 1/4-γ by grind) a
  have r : 0 ≤ 2*γ-γ^2 := by grind
  cases v <;> cases w <;> simp [factor,disc] at e ⊢
  all_goals first | (have := Rat.mul_le_mul_of_nonneg_left e r; grind) | grind

def diff (s : Shape) (a b : Root n) : List (Fin n) → Nat
  | [] => 0
  | i::xs => diff s a b xs + if edge s a i = edge s b i then 0 else 1

theorem contraction (s : Shape) {γ : Rat} (hg : margin γ) (a b : Root n) (p : Channel n)
    (hp : valid s a γ p) (xs : List (Fin n)) (h : History n) :
    roll p (odds s γ a b) xs h ≤ (disc γ)^(diff s a b xs)*odds s γ a b h := by
  induction xs generalizing h with
  | nil => simp only [roll,diff,Rat.pow_zero,Rat.one_mul]; exact Rat.le_refl
  | cons i xs ih =>
    let d := (disc γ)^(diff s a b xs)*odds s γ a b h
    let v := edge s a i
    let w := edge s b i
    have dp : 0 < d := Rat.mul_pos (Rat.pow_pos (discRange hg).1) (oddsPos s hg a b h)
    have u (k : Bool) : mixAt p (roll p (odds s γ a b) xs) i h k ≤
        (p h ⟨i,k⟩*factor γ v w true+(1-p h ⟨i,k⟩)*factor γ v w false)*d := by
      have z := hp.1 h ⟨i,k⟩
      have t := Rat.mul_le_mul_of_nonneg_left (ih ((⟨i,k⟩,true)::h)) z.1
      have f := Rat.mul_le_mul_of_nonneg_left (ih ((⟨i,k⟩,false)::h)) (show 0 ≤ 1-p h ⟨i,k⟩ by grind)
      rw [odds] at t f
      unfold mixAt v w d; grind
    have e := Rat.mul_le_mul_of_nonneg_right (shrink hg v w _ _ (hp.2 h i)) (Rat.le_of_lt dp)
    have l := u false
    have r := u true
    have z : roll p (odds s γ a b) (i::xs) h ≤ (if v = w then 1 else disc γ)*d := by
      rw [roll]; grind
    apply Rat.le_trans z
    unfold d v w
    rw [diff]
    split
    · grind
    · rw [Rat.pow_succ]; grind

theorem oneWin (s : Shape) {γ : Rat} (hg : margin γ) (xs : List (Fin n))
    (budget : ∀ a : Root n, total (fun b => (disc γ)^(diff s a b xs)) ≤ 5/4) :
    wins n s γ true 1 xs.length := by
  apply compile s γ 1 xs.length
    (fun bs => .batch (wire xs bs) (fun h => .report (guess s γ h)))
  · intro bs; simp [legal,lengthWire]
  intro a p hp
  have u := rollMono p hp.1 (fun _ => 2) (fun h => hit (guess s γ h) a +
    total (fun b => odds s γ a b h)) (cert s hg a) xs []
  rw [rollValue,rollAdd,rollSum p (odds s γ a)] at u
  have v := mono _ _ (fun b => contraction s hg a b p hp xs [])
  simp only [odds,Rat.mul_one] at v
  have := budget a
  have z : 3/4 ≤ roll p (fun h => hit (guess s γ h) a) xs [] := by grind
  have e := execute p (fun h _ => hit (guess s γ h) a) xs xs.length (by omega) []
  simp only [sampleValue] at e
  exact Rat.le_trans z (by rw [← e]; exact Rat.le_refl)

def rows (k : Nat) (is : List (Fin n)) := is.flatMap (fun i => List.replicate k i)

theorem lengthRows (k : Nat) (is : List (Fin n)) : (rows k is).length = is.length*k := by
  induction is with
  | nil => simp [rows]
  | cons i xs ih => simp [rows] at *; rw [ih,Nat.succ_mul,Nat.add_comm]

theorem diffJoin (s : Shape) (a b : Root n) (xs ys : List (Fin n)) :
    diff s a b (xs++ys) = diff s a b xs + diff s a b ys := by
  induction xs with
  | nil => simp [diff]
  | cons i xs ih => simp only [List.cons_append,diff,ih]; omega

theorem diffCopies (s : Shape) (a b : Root n) (i : Fin n) (k : Nat) :
    diff s a b (List.replicate k i) = if edge s a i = edge s b i then 0 else k := by
  induction k with
  | zero => simp [diff]
  | succ k ih => rw [List.replicate_succ,diff,ih]; split <;> omega

theorem starDiff (a b : Root n) (ne : a ≠ b) (k : Nat) :
    k ≤ diff .star a b (rows k (List.finRange n)) := by
  have sep : ∃ i : Fin n, edge .star a i ≠ edge .star b i := by
    have ab : a.val ≠ b.val := fun e => ne (Fin.ext e)
    by_cases ha : a.val = 0
    · exact ⟨⟨b.val-1,by omega⟩,by simp [edge]; omega⟩
    · exact ⟨⟨a.val-1,by omega⟩,by simp [edge]; omega⟩
  obtain ⟨i,h⟩ := sep
  suffices ∀ is : List (Fin n), i ∈ is → k ≤ diff .star a b (rows k is) from
    this _ (List.mem_finRange i)
  intro is
  induction is with
  | nil => simp
  | cons j js ih =>
    intro v
    rw [List.mem_cons] at v
    change k ≤ diff .star a b (List.replicate k j ++ rows k js)
    rw [diffJoin,diffCopies]
    cases v with
    | inl e => subst j; rw [ite_eq_right h]; omega
    | inr e => have := ih e; omega

theorem decPow (x : Rat) (hx : 0 < x ∧ x ≤ 1) (i j : Nat) (le : i ≤ j) :
    x^j ≤ x^i := by
  induction j with
  | zero => rw [show i = 0 by omega]; exact Rat.le_refl
  | succ j ih =>
    by_cases e : j+1 = i
    · rw [e]; exact Rat.le_refl
    have := ih (by omega)
    have := Rat.mul_le_mul_of_nonneg_left hx.2 (Rat.le_of_lt (show 0 < x^j from Rat.pow_pos hx.1))
    rw [Rat.pow_succ]; grind

theorem starWin {γ : Rat} (hg : margin γ) (k : Nat)
    (h : (n:Rat)*(disc γ)^k ≤ 1/4) :
    wins n .star γ true 1 (n*k) := by
  let xs := rows k (List.finRange n)
  have z : xs.length = n*k := by simp [xs,lengthRows]
  rw [← z]
  apply oneWin .star hg
  intro a
  let y := (disc γ)^k
  have s := mono (fun b => (disc γ)^(diff .star a b xs))
    (fun b => y + (if b = a then 1-y else 0)) (fun b => by
      by_cases e : b = a
      · have u := decPow _ (discRange hg) 0 (diff .star a b xs) (by omega)
        rw [Rat.pow_zero] at u
        rw [ite_eq_left e]; grind
      rw [ite_eq_right e,Rat.add_zero]
      exact decPow _ (discRange hg) k _ (starDiff _ _ (Ne.symm e) k))
  rw [add,const,pick a (fun _ => 1-y),Rat.natCast_add] at s
  unfold y at s; grind

theorem blockSize {γ : Rat} (hg : margin γ) :
    ∃ q : Nat, γ^2*q ≤ 2 ∧ (disc γ)^q ≤ 1/2 := by
  let u := (γ^2)⁻¹
  have pos : 0 < γ^2 := Rat.pow_pos hg.1
  have pu : 0 < u := Rat.inv_pos.mpr pos
  have a : u ≤ (u.ceil:Rat) := Rat.le_ceil
  have c : (u.ceil:Rat) < u+1 := Rat.ceil_lt
  have b : 0 ≤ u.ceil := Rat.intCast_nonneg.mp (by grind)
  let q := u.ceil.toNat
  have e : (q:Rat) = (u.ceil:Rat) := by rw [← Rat.intCast_natCast,Int.toNat_of_nonneg b]
  have d := Rat.mul_inv_cancel (γ^2) (by grind)
  have v := Rat.mul_le_mul_of_nonneg_left a (Rat.le_of_lt pos)
  have w := Rat.mul_lt_mul_of_pos_left c pos
  have g := discRange hg
  have l : 1 ≤ γ^2*q ∧ γ^2*q ≤ 2 := by rw [e]; unfold u at v w; unfold disc at g; grind
  refine ⟨q,l.2,?_⟩
  have s (k : Nat) : (disc γ)^k*(1+γ^2*k) ≤ 1 := by
    induction k with
    | zero => rw [Rat.pow_zero]; grind
    | succ k ih =>
      have t := Rat.mul_nonneg (sq (γ^2)) (show 0 ≤ (k:Rat) by grind)
      have r : disc γ*(1+γ^2*((k:Rat)+1)) ≤ 1+γ^2*k := by
        have := sq (γ^2)
        unfold disc; grind
      have := Rat.mul_le_mul_of_nonneg_left r (Rat.pow_nonneg (n:=k) (Rat.le_of_lt g.1))
      rw [Rat.pow_succ (disc γ) k,Rat.natCast_add]; grind
  have := Rat.mul_le_mul_of_nonneg_left l.1 (Rat.pow_nonneg (n:=q) (Rat.le_of_lt g.1))
  have := s q
  grind

theorem halves (x : Rat) (hx : 0 < x ∧ x ≤ 1/2) (k : Nat) :
    (2:Rat)^k*x^k ≤ 1 := by
  induction k with
  | zero => rw [Rat.pow_zero,Rat.pow_zero]; grind
  | succ k ih =>
    have := Rat.mul_le_mul_of_nonneg_left hx.2
      (Rat.le_of_lt (Rat.mul_pos (show 0 < (2:Rat)^k from Rat.pow_pos (by decide))
        (show 0 < x^k from Rat.pow_pos hx.1)))
    rw [Rat.pow_succ (2:Rat) k,Rat.pow_succ x k]; grind

theorem starOneUpper {γ : Rat} (hg : margin γ) (hn : 4 ≤ n) :
    attainable n .star γ 8 (fun _ => 1) (n*n.log2) := by
  obtain ⟨q,sz,half⟩ := blockSize hg
  let k := n.log2+3
  have bound : (n:Rat)*(disc γ)^(q*k) ≤ 1/4 := by
    rw [expProd]
    have pos : 0 < (disc γ)^q := Rat.pow_pos (discRange hg).1
    have a := halves _ ⟨pos,half⟩ k
    have e := Rat.natCast_lt_natCast.mpr
      ((Nat.log2_lt (show n ≠ 0 by omega) (k:=n.log2+1)).mp (by omega))
    rw [Rat.natCast_pow,Rat.natCast_ofNat] at e
    have b : (2:Rat)^k = (2:Rat)^(n.log2+1)*4 := by
      rw [show k = n.log2+1+2 by omega,powAdd,show (2:Rat)^2 = 4 by decide]
    have := Rat.mul_lt_mul_of_pos_right e (show 0 < ((disc γ)^q)^k from Rat.pow_pos pos)
    rw [b] at a; grind
  refine ⟨_,starWin hg _ bound,?_⟩
  have le : k ≤ 4*n.log2 := by
    have : 1 ≤ n.log2 := (Nat.le_log2 (by omega)).mpr (by omega)
    unfold k; omega
  have z := Rat.natCast_le_natCast.mpr le
  rw [Rat.natCast_mul] at z
  have := Rat.mul_le_mul_of_nonneg_left z (show 0 ≤ (n:Rat) by grind)
  have := Rat.mul_le_mul_of_nonneg_right sz
    (Rat.mul_nonneg (show 0 ≤ (n:Rat) by grind) (show 0 ≤ (k:Rat) by grind))
  simp only [Rat.natCast_mul]
  grind

def gap (a b : Nat) := a-b+(b-a)
def steps (a b k : Nat) : List Nat → Nat
  | [] => 0
  | i::is => (if decide (i < a) = decide (i < b) then 0 else k) + steps a b k is

theorem stepMap (a b : Root n) (k : Nat) (is : List (Fin n)) :
    diff .path a b (rows k is) = steps a.val b.val k (is.map Fin.val) := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    change diff .path a b (List.replicate k i ++ rows k is) = _
    rw [diffJoin,diffCopies,ih,List.map_cons,steps]
    rfl

theorem stepShift (a b k : Nat) (is : List Nat) :
    steps a b k (is.map Nat.succ) = steps (a-1) (b-1) k is := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    rw [List.map_cons,steps,steps,ih]
    have e (v : Nat) : decide (i.succ < v) = decide (i < v-1) := by simp; omega
    rw [e,e]

theorem pathSteps (a b k n : Nat) (ha : a ≤ n) (hb : b ≤ n) :
    steps a b k ((List.finRange n).map Fin.val) = k*gap a b := by
  induction n generalizing a b with
  | zero =>
    rw [show a = 0 by omega,show b = 0 by omega]
    simp [steps,gap]
  | succ n ih =>
    have e : ((List.finRange (n+1)).map Fin.val) =
        0 :: (((List.finRange n).map Fin.val).map Nat.succ) := by
      simp [List.finRange_succ,Function.comp_def]
    rw [e,steps,stepShift,ih _ _ (by omega) (by omega)]
    by_cases h : decide (0 < a) = decide (0 < b)
    · have q : gap a b = gap (a-1) (b-1) := by simp at h; unfold gap; omega
      rw [ite_eq_left h,q,Nat.zero_add]
    · have q : gap a b = gap (a-1) (b-1)+1 := by simp at h; unfold gap; omega
      rw [ite_eq_right h,q,Nat.mul_succ,Nat.add_comm]

theorem geoHead (x : Rat) (hx : 0 < x) (m : Nat) :
    (1-x)*total (fun i : Fin m => x^i.val) ≤ 1 := by
  induction m with
  | zero => simp [total]; grind
  | succ m ih =>
    rw [split]
    simp only [Fin.val_zero,Rat.pow_zero,Fin.val_succ,Rat.pow_succ,Rat.mul_comm _ x,scale]
    have := Rat.mul_le_mul_of_nonneg_left ih (Rat.le_of_lt hx)
    grind

theorem geoBoth (x : Rat) (hx : 0 < x) (small : x ≤ 1) (a m : Nat) :
    (1-x)*total (fun i : Fin m => x^(gap a i.val)) + x^(a+1) ≤ 1+x := by
  induction m generalizing a with
  | zero =>
    simp only [total,List.finRange_zero,List.map_nil,List.sum_nil]
    have := decPow x ⟨hx,small⟩ 0 (a+1) (by omega)
    rw [Rat.pow_zero] at this
    grind
  | succ m ih =>
    cases a with
    | zero =>
      simp only [gap,Nat.zero_sub,Nat.sub_zero,Nat.zero_add,Rat.pow_one]
      have := geoHead x hx (m+1); grind
    | succ a =>
      rw [split]
      have e (i : Fin m) : gap (a+1) i.succ.val = gap a i.val := by simp [gap]
      simp only [e,Fin.val_zero,show gap (a+1) 0 = a+1 by simp [gap]]
      rw [Rat.pow_succ x (a+1)]
      have := ih a; grind

theorem geoCap (x : Rat) (hx : 0 < x) (small : x ≤ 1/16) (a m : Nat) :
    total (fun i : Fin m => x^(gap a i.val)) ≤ 5/4 := by
  have w := geoBoth x hx (by grind) a m
  have y : 0 < x^(a+1) := Rat.pow_pos hx
  apply Classical.byContradiction
  intro ne
  have := Rat.mul_lt_mul_of_pos_left
    (show 5/4 < total (fun i : Fin m => x^(gap a i.val)) by grind) (show 0 < 1-x by grind)
  grind

theorem pathWin {γ : Rat} (hg : margin γ) (k : Nat)
    (h : (disc γ)^k ≤ 1/16) : wins n .path γ true 1 (n*k) := by
  let xs := rows k (List.finRange n)
  have z : xs.length = n*k := by simp [xs,lengthRows]
  rw [← z]
  apply oneWin .path hg
  intro a
  have e (b : Root n) : (disc γ)^(diff .path a b xs) = ((disc γ)^k)^(gap a.val b.val) := by
    unfold xs
    rw [stepMap,pathSteps _ _ _ _ (by omega) (by omega),expProd]
  simp only [e]
  exact geoCap _ (Rat.pow_pos (discRange hg).1) h a.val (n+1)

theorem pathOneUpper (n : Nat) {γ : Rat} (hg : margin γ) :
    attainable n .path γ 8 (fun _ => 1) n := by
  obtain ⟨q,sz,half⟩ := blockSize hg
  have u : (disc γ)^(q*4) ≤ 1/16 := by
    rw [expProd]
    have v := halves _ ⟨Rat.pow_pos (discRange hg).1,half⟩ 4
    rw [show (2:Rat)^4 = 16 by decide] at v
    grind
  refine ⟨_,pathWin hg (q*4) u,?_⟩
  have := Rat.mul_le_mul_of_nonneg_left sz (show 0 ≤ (n:Rat) by grind)
  rw [Rat.natCast_mul,Rat.natCast_mul]; grind

theorem oneBatchSharp {γ : Rat} (hg : margin γ) (hn : 4 ≤ n) :
    sharp n .path γ (1/65536) 8 1 n ∧ sharp n .star γ (1/65536) 8 1 (n*n.log2) := by
  constructor
  · apply matchRate (pathOneUpper n hg)
    intro t w; have := pathLower γ hg t w; grind
  · apply matchRate (starOneUpper hg hn)
    intro t w
    have weaken (m : Nat) (v : (m:Rat)/16384 ≤ γ^2*t) : (1/65536)*(m:Rat) ≤ γ^2*t := by grind
    exact weaken _ (starOneLower γ hg (by omega) t w)
end Boundless.Curated.CS_H_CI_0107.Upper

namespace Boundless.Curated.CS_H_CI_0107.Upper
open Lower
variable {n m d : Nat}

/-- Run a smaller search on selected physical edges, retaining the entire past
for the channel but only the current answers for the decoder. -/
def liftQ (f : Fin m → Fin n) (q : Query m) : Query n := ⟨f q.link,q.reversed⟩

def past (f : Fin m → Fin n) (h : History n) (u : History m) : History n :=
  u.map (fun z => (liftQ f z.1,z.2)) ++ h

def sublaw (p : Channel n) (f : Fin m → Fin n) (h : History n) : Channel m :=
  fun u q => p (past f h u) (liftQ f q)

def locate (f : Fin m → Fin n) (i : Fin n) :=
  (List.finRange m).find? (fun j => f j == i)

def decode (f : Fin m → Fin n) (k : Nat) (h : History n) : History m :=
  (h.take k).filterMap fun z =>
    (locate f z.1.link).map (fun i => (⟨i,z.1.reversed⟩,z.2))

theorem locateImage (f : Fin m → Fin n) (inj : ∀ i j, f i = f j → i = j) (i : Fin m) :
    locate f (f i) = some i := by
  unfold locate
  cases e : (List.finRange m).find? (fun j => f j == f i) with
  | none =>
    have := List.find?_eq_none.mp e i (List.mem_finRange i)
    simp at this
  | some j =>
    have w := List.find?_some e
    simp at w
    rw [inj j i w]

theorem decodePast (f : Fin m → Fin n) (inj : ∀ i j, f i = f j → i = j)
    (h : History n) (u : History m) : decode f u.length (past f h u) = u := by
  have z : (past f h u).take u.length = u.map (fun z => (liftQ f z.1,z.2)) := by
    unfold past
    simpa only [List.length_map] using
      (List.take_left (l₁:=u.map (fun z => (liftQ f z.1,z.2))) (l₂:=h))
  unfold decode
  rw [z]
  clear z
  induction u with
  | nil => rfl
  | cons a u ih =>
    obtain ⟨⟨i,b⟩,y⟩ := a
    simp only [List.map_cons,List.filterMap_cons,liftQ,locateImage f inj,Option.map_some]
    exact congrArg _ ih

theorem subValid {s v : Shape} {a : Root n} {b : Root m} {γ : Rat} {p : Channel n}
    (hp : valid s a γ p) (f : Fin m → Fin n) (h : History n)
    (truth : ∀ i, edge s a (f i) = edge v b i) : valid v b γ (sublaw p f h) := by
  refine ⟨fun u q => hp.1 _ _,?_⟩
  intro u i
  have e := hp.2 (past f h u) (f i)
  rw [truth i] at e
  exact e

theorem project (p : Channel n) (f : Fin m → Fin n) (h : History n)
    (F : History n → Rat) (G : History m → Rat) (xs : List (Fin m)) (u : History m)
    (eq : ∀ z : History m, z.length = u.length + xs.length → F (past f h z) = G z) :
    roll p F (xs.map f) (past f h u) = roll (sublaw p f h) G xs u := by
  induction xs generalizing u with
  | nil => exact eq u rfl
  | cons i xs ih =>
    have z (b y : Bool) : roll p F (xs.map f) ((⟨f i,b⟩,y)::past f h u) =
        roll (sublaw p f h) G xs ((⟨i,b⟩,y)::u) :=
      ih ((⟨i,b⟩,y)::u) (fun w e => eq w (by simp only [List.length_cons] at *; omega))
    simp only [List.map_cons,roll,mixAt,z]
    rfl

theorem projectRoll (p : Channel n) (f : Fin m → Fin n) (inj : ∀ i j, f i = f j → i = j)
    (h : History n) (G : History m → Rat) (xs : List (Fin m)) :
    roll p (fun u => G (decode f xs.length u)) (xs.map f) h =
    roll (sublaw p f h) G xs [] := by
  exact project p f h _ G xs [] (fun z e => by
    simp only [List.length_nil,Nat.zero_add] at e
    rw [← e,decodePast f inj])

theorem estimate (s : Shape) {γ : Rat} (hg : margin γ) (xs : List (Fin n))
    (a : Root n) (p : Channel n) (hp : valid s a γ p) (ε : Rat)
    (budget : total (fun b => (disc γ)^(diff s a b xs)) ≤ 1+ε) :
    1-ε ≤ roll p (fun h => hit (guess s γ h) a) xs [] := by
  have u := rollMono p hp.1 (fun _ => 2) (fun h => hit (guess s γ h) a +
    total (fun b => odds s γ a b h)) (cert s hg a) xs []
  rw [rollValue,rollAdd,rollSum p (odds s γ a)] at u
  have v := mono _ _ (fun b => contraction s hg a b p hp xs [])
  simp only [odds,Rat.mul_one] at v
  grind

def scan (f : Fin m → Fin n) (k : Nat) := (rows k (List.finRange m)).map f
def readPath (f : Fin m → Fin n) (k : Nat) (γ : Rat) (h : History n) :=
  guess .path γ (decode f (rows k (List.finRange m)).length h)

theorem scanSize (f : Fin m → Fin n) (k : Nat) : (scan f k).length = m*k := by
  simp [scan,lengthRows]

theorem scanAccurate {γ : Rat} (hg : margin γ) {a : Root n} {p : Channel n}
    (hp : valid .path a γ p) (f : Fin m → Fin n) (inj : ∀ i j, f i = f j → i = j)
    (b : Root m) (truth : ∀ i, edge .path a (f i) = edge .path b i)
    (k : Nat) (small : (disc γ)^k ≤ 1/32) (h : History n) :
    1-1/8 ≤ roll p (fun u => hit (readPath f k γ u) b) (scan f k) h := by
  let xs := rows k (List.finRange m)
  rw [show roll p (fun u => hit (readPath f k γ u) b) (scan f k) h =
      roll (sublaw p f h) (fun u => hit (guess .path γ u) b) xs [] from
        projectRoll p f inj h (fun u => hit (guess .path γ u) b) xs]
  apply estimate .path hg xs b _ (subValid hp f h truth)
  have e (c : Root m) : (disc γ)^(diff .path b c xs) = ((disc γ)^k)^(gap b.val c.val) := by
    unfold xs
    rw [stepMap,pathSteps _ _ _ _ (by omega) (by omega),expProd]
  simp only [e]
  let x := (disc γ)^k
  have hx : 0 < x := Rat.pow_pos (discRange hg).1
  change x ≤ 1/32 at small
  have w := geoBoth x hx (by grind) b.val (m+1)
  have y : 0 < x^(b.val+1) := Rat.pow_pos hx
  change total (fun i : Fin (m+1) => x^(gap b.val i.val)) ≤ 1+1/8
  apply Classical.byContradiction
  intro ne
  have := Rat.mul_lt_mul_of_pos_left
    (show 1+1/8 < total (fun i : Fin (m+1) => x^(gap b.val i.val)) by grind)
    (show 0 < 1-x by grind)
  grind

def twoPlan (xs : List (Fin n)) (ys : History n → List (Fin n))
    (out : History n → History n → Root n) (b : Tape) : Plan n :=
  .batch (wire xs b) fun u =>
    .batch (wire (ys u) (b.drop xs.length)) fun v => .report (out u v)

theorem twoWin (s : Shape) (γ : Rat) (xs : List (Fin n)) (ys : History n → List (Fin n))
    (out : History n → History n → Root n) (t : Nat)
    (budget : ∀ h, xs.length+(ys h).length ≤ t)
    (ok : ∀ a p, valid s a γ p →
      3/4 ≤ roll p (fun u => roll p (fun v => hit (out u v) a) (ys u) u) xs []) :
    wins n s γ true 2 t := by
  have e : xs.length ≤ t := by have := budget []; omega
  apply compile s γ 2 t (twoPlan xs ys out)
  · intro b
    simp only [twoPlan,legal,lengthWire]
    exact ⟨e,by simp,fun h => ⟨by have := budget h; omega,by simp,by simp⟩⟩
  intro a p hp
  have w := execute p
    (fun u b => runBatch p (fun v => hit (out u v) a) (wire (ys u) b) u) xs t e []
  have z (u : History n) : sample (t-xs.length)
      (fun b => runBatch p (fun v => hit (out u v) a) (wire (ys u) b) u) =
      roll p (fun v => hit (out u v) a) (ys u) u := by
    have y := execute p (fun v _ => hit (out u v) a) (ys u) (t-xs.length)
      (by have := budget u; omega) u
    simp only [sampleValue] at y
    exact y
  simp only [z] at w
  apply Rat.le_trans (ok a p hp)
  rw [← w]
  exact Rat.le_refl

theorem combine (p : Channel n) (hp : law p) (xs : List (Fin n)) (ys : History n → List (Fin n))
    (out : History n → History n → Root n) (a : Root n)
    (choose : History n → Root m) (b : Root m)
    (firstOK : 1-1/8 ≤ roll p (fun u => hit (choose u) b) xs [])
    (secondOK : ∀ u, choose u = b → 1-1/8 ≤ roll p (fun v => hit (out u v) a) (ys u) u) :
    3/4 ≤ roll p (fun u => roll p (fun v => hit (out u v) a) (ys u) u) xs [] := by
  have z := rollMono p hp (fun u => hit (choose u) b)
    (fun u => roll p (fun v => hit (out u v) a) (ys u) u + 1/8)
    (fun u => by
      by_cases e : choose u = b
      · rw [hit,ite_eq_left e]; have := secondOK u e; grind
      rw [hit,ite_eq_right e]
      have y := rollMono p hp (fun _ => 0) (fun v => hit (out u v) a)
        (by intro v; unfold hit; split <;> grind) (ys u) u
      rw [rollValue] at y
      grind) xs []
  rw [rollAdd,rollValue] at z
  grind

/-- The block width is d+1. Each boundary comparison tests a quotient bit
in the sense of an ordered threshold on the block index. -/
def coarse (n d : Nat) (i : Fin (n/(d+1))) : Fin n :=
  ⟨(i.val+1)*(d+1)-1,by
    have := (Nat.le_div_iff_mul_le (by omega : 0 < d+1)).mp
      (show i.val+1 ≤ n/(d+1) from i.isLt)
    have := Nat.mul_pos (by omega : 0 < i.val+1) (by omega : 0 < d+1)
    omega⟩

theorem coarseInj (n d : Nat) (i j : Fin (n/(d+1))) (e : coarse n d i = coarse n d j) :
    i = j := by
  have h := congrArg Fin.val e
  simp only [coarse] at h
  have := Nat.mul_pos (by omega : 0 < i.val+1) (by omega : 0 < d+1)
  have := Nat.mul_pos (by omega : 0 < j.val+1) (by omega : 0 < d+1)
  have := Nat.mul_right_cancel (by omega : 0 < d+1)
    (show (i.val+1)*(d+1) = (j.val+1)*(d+1) by omega)
  omega

def region (a : Root n) (d : Nat) : Root (n/(d+1)) :=
  ⟨a.val/(d+1),Nat.lt_succ_of_le (Nat.div_le_div_right (show a.val ≤ n by omega))⟩

theorem coarseTruth (a : Root n) (d : Nat) (i : Fin (n/(d+1))) :
    edge .path a (coarse n d i) = edge .path (region a d) i := by
  have e := Nat.le_div_iff_mul_le (k:=d+1) (x:=i.val+1) (y:=a.val) (by omega)
  have := Nat.mul_pos (by omega : 0 < i.val+1) (by omega : 0 < d+1)
  simp [edge,region,coarse]
  apply decide_eq_decide.mpr
  omega

def start (d : Nat) (b : Root (n/(d+1))) := b.val*(d+1)
theorem startLe (d : Nat) (b : Root (n/(d+1))) : start (n:=n) d b ≤ n :=
  (Nat.le_div_iff_mul_le (by omega : 0 < d+1)).mp (by omega)

def width (d : Nat) (b : Root (n/(d+1))) := min d (n-start (n:=n) d b)
def fine (n d : Nat) (b : Root (n/(d+1))) (i : Fin (width (n:=n) d b)) : Fin n :=
  ⟨start (n:=n) d b+i.val,by have := i.isLt; unfold width at this; omega⟩

def embed (n d : Nat) (b : Root (n/(d+1))) (r : Root (width (n:=n) d b)) : Root n :=
  ⟨start (n:=n) d b+r.val,by
    have := startLe (n:=n) d b
    have e := r.isLt; unfold width at e; omega⟩

theorem fineInj (n d : Nat) (b : Root (n/(d+1))) (i j : Fin (width (n:=n) d b))
    (e : fine n d b i = fine n d b j) : i = j := by
  have := congrArg Fin.val e
  simp [fine] at this; omega

theorem within (a : Root n) (d : Nat) (b : Root (n/(d+1))) (e : b = region a d) :
    ∃ r : Root (width (n:=n) d b), embed n d b r = a ∧
      ∀ i, edge .path a (fine n d b i) = edge .path r i := by
  subst b
  have x : start (n:=n) d (region a d) + a.val%(d+1) = a.val := by
    unfold start region
    simp only
    rw [Nat.mul_comm]
    exact Nat.div_add_mod _ _
  have y := Nat.mod_lt a.val (by omega : 0 < d+1)
  refine ⟨⟨a.val%(d+1),by unfold width; omega⟩, Fin.ext x, ?_⟩
  intro i
  simp [edge,fine]; apply decide_eq_decide.mpr; omega

def regionGuess (n d k : Nat) (γ : Rat) := readPath (coarse n d) k γ

def refineCalls (n d k : Nat) (γ : Rat) (u : History n) :=
  scan (fine n d (regionGuess n d k γ u)) k

def refineOut (n d k : Nat) (γ : Rat) (u v : History n) :=
  let b := regionGuess n d k γ u
  embed n d b (readPath (fine n d b) k γ v)

theorem gridWin {γ : Rat} (hg : margin γ) (h : n < (d+1)^2)
    (k : Nat) (small : (disc γ)^k ≤ 1/32) : wins n .path γ true 2 (d*k+d*k) := by
  apply twoWin .path γ (scan (coarse n d) k) (refineCalls n d k γ) (refineOut n d k γ)
  · intro u
    have w : n/(d+1) < d+1 := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by rwa [← Nat.pow_two])
    unfold refineCalls
    rw [scanSize,scanSize]
    exact Nat.add_le_add (Nat.mul_le_mul_right _ (by omega)) (Nat.mul_le_mul_right _ (Nat.min_le_left _ _))
  intro a p hp
  apply combine p hp.1 _ _ _ a (regionGuess n d k γ) (region a d)
  · exact scanAccurate hg hp _ (coarseInj n d) _ (coarseTruth a d) k small []
  intro u e
  let b := regionGuess n d k γ u
  obtain ⟨r,ar,truth⟩ := within a d b e
  have w := scanAccurate hg hp _ (fineInj n d b) r truth k small u
  apply Rat.le_trans w
  apply rollMono p hp.1
  intro v
  change hit (readPath (fine n d b) k γ v) r ≤ hit (embed n d b (readPath (fine n d b) k γ v)) a
  unfold hit
  split <;> grind

theorem pathTwoUpper {γ : Rat} (hg : margin γ) (h : n < (d+1)^2) :
    attainable n .path γ 20 (fun _ => 2) d := by
  obtain ⟨q,sz,half⟩ := blockSize hg
  have u : (disc γ)^(q*5) ≤ 1/32 := by
    rw [expProd]
    have v := halves _ ⟨Rat.pow_pos (discRange hg).1,half⟩ 5
    rw [show (2:Rat)^5 = 32 by decide] at v
    grind
  refine ⟨_,gridWin hg h (q*5) u,?_⟩
  have := Rat.mul_le_mul_of_nonneg_left sz (show 0 ≤ (d:Rat) by grind)
  simp only [Rat.natCast_add,Rat.natCast_mul]; grind

theorem pathTwoSharp {γ : Rat} (hg : margin γ) (lo : d^2 ≤ n) (hi : n < (d+1)^2) :
    sharp n .path γ (1/768) 20 2 d := by
  obtain ⟨a,wa,ua⟩ := pathTwoUpper hg hi
  obtain ⟨t,wt,mt⟩ := least (fun b => wins n .path γ true 2 b) a wa
  have v := pathTwoLower γ hg lo t wt
  exact ⟨t,wt,mt,by grind,Rat.le_trans
    (Rat.mul_le_mul_of_nonneg_left (Rat.natCast_le_natCast.mpr (mt a wa)) (sq γ)) ua⟩
end Boundless.Curated.CS_H_CI_0107.Upper

namespace Boundless.Curated.CS_H_CI_0107.Upper
open Lower
variable {n m : Nat}

theorem rollScale (p : Channel n) (c : Rat) (f : History n → Rat) (xs : List (Fin n))
    (h : History n) : roll p (fun u => c*f u) xs h = c*roll p f xs h := by
  induction xs generalizing h with
  | nil => rfl
  | cons i xs ih => simp only [roll,mixAt,ih]; grind

theorem selfLe (f : Fin m → Rat) (pos : ∀ i, 0 ≤ f i) (a : Fin m) : f a ≤ total f := by
  have e := mono (fun i => if i = a then f i else 0) f
    (fun i => by split; exact Rat.le_refl; exact pos i)
  rwa [pick a f] at e

theorem allPos (f : Fin m → Rat) (pos : ∀ i, 0 ≤ f i) : 0 ≤ total f := by
  have e := mono (fun _ => 0) f pos
  rwa [const,Rat.mul_zero] at e

theorem countTest (P : Fin m → Bool) :
    (((List.finRange m).filter P).length:Rat) = total (fun i => if P i then 1 else 0) := by
  unfold total
  suffices ∀ is : List (Fin m), ((is.filter P).length:Rat) =
      (is.map fun i => if P i then (1:Rat) else 0).sum from this _
  intro is
  induction is with
  | nil => simp
  | cons i is ih =>
    rw [List.filter_cons,List.map_cons,List.sum_cons]
    split <;> simp only [List.length_cons,Rat.natCast_add,ih] <;> grind

/-- Retain every hypothesis with at least a 1/c share of the score.
This enforces a deterministic cap even after a misleading transcript. -/
def retain (c : Nat) (γ : Rat) (u : History n) (i : Root n) : Bool :=
  decide (total (fun j => score .star γ j u) ≤ (c:Rat)*score .star γ i u)

def pool (c : Nat) (γ : Rat) (u : History n) :=
  (List.finRange (n+1)).filter (retain c γ u)

theorem poolSize {γ : Rat} (hg : margin γ) (c : Nat) (u : History n) : (pool c γ u).length ≤ c := by
  let f := fun i : Root n => score .star γ i u
  have pos (i : Root n) : 0 < f i := scorePos _ hg i u
  have a := selfLe f (fun i => Rat.le_of_lt (pos i)) 0
  have b := pos 0
  have w := mono (fun i => total f * (if retain c γ u i then 1 else 0)) (fun i => (c:Rat)*f i)
    (fun i => by
      have := Rat.mul_nonneg (show 0 ≤ (c:Rat) by grind) (Rat.le_of_lt (pos i))
      change total f * (if decide (total f ≤ (c:Rat)*f i) then 1 else 0) ≤ _
      simp only [decide_eq_true_eq]; split <;> grind)
  rw [scale,scale,← countTest] at w
  unfold pool
  apply Rat.natCast_le_natCast.mp
  apply Classical.byContradiction
  intro ne
  have := Rat.mul_lt_mul_of_pos_left
    (show (c:Rat) < (((List.finRange (n+1)).filter (retain c γ u)).length:Rat) by grind)
    (show 0 < total f by grind)
  grind

def mass (γ : Rat) (a : Root n) (u : History n) := total (fun b => odds .star γ a b u)
theorem lost {γ : Rat} (hg : margin γ) (c : Nat) (a : Root n) (u : History n)
    (e : a ∉ pool c γ u) : (c:Rat) ≤ mass γ a u := by
  simp [pool,retain] at e
  have v := mono (fun b => score .star γ b u)
    (fun b => score .star γ a u * odds .star γ a b u)
    (fun b => by rw [Rat.mul_comm]; exact scoreBound .star hg a b u)
  rw [scale] at v
  unfold mass
  apply Classical.byContradiction
  intro ne
  have := Rat.mul_lt_mul_of_pos_left
    (show total (fun b => odds .star γ a b u) < (c:Rat) by grind) (scorePos .star hg a u)
  grind

theorem topMem (f : Root n → Rat) (is : List (Root n)) : top f is = 0 ∨ top f is ∈ is := by
  induction is with
  | nil => exact Or.inl rfl
  | cons i is ih =>
    simp only [top,List.mem_cons]
    split <;> grind

def lastGuess (γ : Rat) (is : List (Root n)) (v : History n) :=
  top (fun i => score .star γ i v) is

def penalty (γ : Rat) (a : Root n) (is : List (Root n)) (b : Root n) (v : History n) :=
  if a ∈ is ∧ a ≠ b ∧ (b = 0 ∨ b ∈ is) then odds .star γ a b v else 0

theorem penaltyPos {γ : Rat} (hg : margin γ) (a : Root n) (is : List (Root n)) (b : Root n)
    (v : History n) : 0 ≤ penalty γ a is b v := by
  unfold penalty
  split
  · exact Rat.le_of_lt (oddsPos .star hg a b v)
  · exact Rat.le_refl

theorem consequence {γ : Rat} (hg : margin γ) (c : Nat) (a : Root n) (u v : History n) :
    (c:Rat) ≤ (c:Rat)*hit (lastGuess γ (pool c γ u) v) a + mass γ a u +
      c*total (fun b => penalty γ a (pool c γ u) b v) := by
  let is := pool c γ u
  let b := lastGuess γ is v
  have h := Rat.mul_nonneg (show 0 ≤ (c:Rat) by grind)
    (allPos _ (fun i => penaltyPos hg a is i v))
  have z : 0 ≤ mass γ a u := allPos _ (fun j => Rat.le_of_lt (oddsPos .star hg a j u))
  change (c:Rat) ≤ (c:Rat)*hit b a + mass γ a u + c*total (fun i => penalty γ a is i v)
  by_cases e : b = a
  · rw [hit,ite_eq_left e]; grind
  rw [hit,ite_eq_right e]
  by_cases mem : a ∈ is
  · have w : score .star γ a v ≤ score .star γ b v := topMax (fun i => score .star γ i v) is a mem
    have t : 1 ≤ odds .star γ a b v := by
      have := scoreBound .star hg a b v
      apply Classical.byContradiction
      intro ne
      have := Rat.mul_lt_mul_of_pos_right (show odds .star γ a b v < 1 by grind) (scorePos .star hg a v)
      grind
    have q := selfLe _ (fun i => penaltyPos hg a is i v) b
    have mb : b = 0 ∨ b ∈ is := topMem _ _
    rw [penalty,ite_eq_left (And.intro mem (And.intro (Ne.symm e) mb))] at q
    have := Rat.mul_le_mul_of_nonneg_left (Rat.le_trans t q) (show 0 ≤ (c:Rat) by grind)
    grind
  have := lost hg c a u mem
  grind

def spoke (hn : 0 < n) (b : Root n) : Fin n := ⟨b.val-1,by omega⟩

def follow (hn : 0 < n) (k : Nat) (is : List (Root n)) :=
  rows k (is.map (spoke hn))

theorem spokeDiff (hn : 0 < n) (k : Nat) (is : List (Root n)) (a b : Root n)
    (ok : a ∈ is ∧ a ≠ b ∧ (b = 0 ∨ b ∈ is)) :
    k ≤ diff .star a b (follow hn k is) := by
  have ne : a.val ≠ b.val := fun e => ok.2.1 (Fin.ext e)
  have sep : ∃ i ∈ is, edge .star a (spoke hn i) ≠ edge .star b (spoke hn i) := by
    by_cases e : a.val = 0
    · have nz : b ≠ 0 := by intro v; apply ne; rw [v,e]; rfl
      exact ⟨b,ok.2.2.resolve_left nz,by simp [edge,spoke]; intro z; have := decide_eq_decide.mp z; omega⟩
    exact ⟨a,ok.1,by simp [edge,spoke]; intro z; have := decide_eq_decide.mp z; omega⟩
  obtain ⟨i,mem,h⟩ := sep
  suffices ∀ js : List (Fin n), spoke hn i ∈ js → k ≤ diff .star a b (rows k js) from
    this _ (List.mem_map.mpr ⟨i,mem,rfl⟩)
  intro js
  induction js with
  | nil => simp
  | cons j js ih =>
    intro v
    rw [List.mem_cons] at v
    change k ≤ diff .star a b (List.replicate k j ++ rows k js)
    rw [diffJoin,diffCopies]
    cases v with
    | inl e => subst j; rw [ite_eq_right h]; omega
    | inr e => have := ih e; omega

theorem confirmCap {γ : Rat} (hg : margin γ) (hn : 0 < n) (a : Root n)
    (p : Channel n) (hp : valid .star a γ p) (k c : Nat) (h : (c:Rat)*(disc γ)^k ≤ 1)
    (is : List (Root n)) (u : History n) :
    (c:Rat)*roll p (fun v => total (fun b => penalty γ a is b v)) (follow hn k is) u ≤
      mass γ a u := by
  rw [rollSum p (penalty γ a is),← scale]
  apply mono
  intro b
  have y := oddsPos .star hg a b u
  by_cases e : a ∈ is ∧ a ≠ b ∧ (b = 0 ∨ b ∈ is)
  · have z := contraction .star hg a b p hp (follow hn k is) u
    have q := Rat.mul_le_mul_of_nonneg_right
      (decPow _ (discRange hg) k _ (spokeDiff hn k is a b e)) (Rat.le_of_lt y)
    have l := Rat.mul_le_mul_of_nonneg_left (Rat.le_trans z q) (show 0 ≤ (c:Rat) by grind)
    have := Rat.mul_le_mul_of_nonneg_right h (Rat.le_of_lt y)
    have eq : penalty γ a is b = odds .star γ a b := by funext v; simp [penalty,e]
    rw [eq]; grind
  have eq : penalty γ a is b = fun _ => 0 := by funext v; rw [penalty,ite_eq_right e]
  rw [eq,rollValue]; grind

theorem screenMass {γ : Rat} (hg : margin γ) (a : Root n) (p : Channel n)
    (hp : valid .star a γ p) (k : Nat) :
    roll p (mass γ a) (rows k (List.finRange n)) [] ≤ 1+(n:Rat)*(disc γ)^k := by
  let xs := rows k (List.finRange n)
  unfold mass
  rw [rollSum p (odds .star γ a)]
  have u := mono _ _ (fun b => contraction .star hg a b p hp xs [])
  simp only [odds,Rat.mul_one] at u
  apply Rat.le_trans u
  let y := (disc γ)^k
  have s := mono (fun b => (disc γ)^(diff .star a b xs))
    (fun b => y + (if b = a then 1-y else 0)) (fun b => by
      by_cases e : b = a
      · have v := decPow _ (discRange hg) 0 (diff .star a b xs) (by omega)
        rw [Rat.pow_zero] at v
        rw [ite_eq_left e]; grind
      rw [ite_eq_right e,Rat.add_zero]
      exact decPow _ (discRange hg) k _ (starDiff _ _ (Ne.symm e) k))
  rw [add,const,pick a (fun _ => 1-y),Rat.natCast_add] at s
  unfold y at s; grind

theorem screenWin {γ : Rat} (hg : margin γ) (hn : 0 < n) (k l c : Nat) (hc : 0 < c)
    (firstOK : 8*(1+(n:Rat)*(disc γ)^k) ≤ c) (lastOK : (c:Rat)*(disc γ)^l ≤ 1) :
    wins n .star γ true 2 (n*k+c*l) := by
  let xs := rows k (List.finRange n)
  let ys := fun u : History n => follow hn l (pool c γ u)
  let out := fun u : History n => lastGuess γ (pool c γ u)
  apply twoWin .star γ xs ys out
  · intro u
    simp only [xs,ys,follow,lengthRows,List.length_map,List.length_finRange]
    exact Nat.add_le_add (Nat.le_refl _) (Nat.mul_le_mul_right _ (poolSize hg c u))
  intro a p hp
  let win := fun u => roll p (fun v => hit (out u v) a) (ys u) u
  have h (u : History n) : (c:Rat) ≤ c*win u + 2*mass γ a u := by
    have z := rollMono p hp.1 (fun _ => (c:Rat))
      (fun v => (c:Rat)*hit (out u v) a + mass γ a u +
        c*total (fun b => penalty γ a (pool c γ u) b v))
      (consequence hg c a u) (ys u) u
    rw [rollValue,rollAdd,rollAdd,rollScale,rollValue,rollScale] at z
    have := confirmCap hg hn a p hp l c lastOK (pool c γ u) u
    unfold win ys at *
    grind
  have z := rollMono p hp.1 (fun _ => (c:Rat)) (fun u => c*win u+2*mass γ a u) h xs []
  rw [rollValue,rollAdd,rollScale,rollScale] at z
  have r := screenMass hg a p hp k
  change roll p (mass γ a) xs [] ≤ _ at r
  change 3/4 ≤ roll p win xs []
  apply Classical.byContradiction
  intro ne
  have := Rat.mul_lt_mul_of_pos_left (show roll p win xs [] < 3/4 by grind) (Rat.natCast_pos.mpr hc)
  grind

theorem repeatBound {γ : Rat} (hg : margin γ) (q : Nat) (half : (disc γ)^q ≤ 1/2)
    (k j : Nat) (le : k ≤ 2^j) : (k:Rat)*(disc γ)^(q*j) ≤ 1 := by
  have e := Rat.natCast_le_natCast.mpr le
  rw [Rat.natCast_pow,Rat.natCast_ofNat] at e
  have y : 0 < (disc γ)^q := Rat.pow_pos (discRange hg).1
  rw [expProd]
  exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right e (Rat.pow_nonneg (Rat.le_of_lt y)))
    (halves _ ⟨y,half⟩ j)

theorem starTwoUpper {γ : Rat} (hg : margin γ) (hn : 4 ≤ n) :
    attainable n .star γ 512 (fun _ => 2) (n*(1+n.log2.log2)) := by
  obtain ⟨q,sz,half⟩ := blockSize hg
  let L := n.log2
  let K := L.log2+1
  let r := n/L+1
  let c := 16*r
  have h : 0 < L := (Nat.le_log2 (by omega) (k:=1)).mpr (by omega)
  have hr : 1 ≤ r := Nat.succ_pos _
  have hc : 0 < c := by unfold c; omega
  have limit : n ≤ L*r := Nat.le_of_lt (Nat.lt_mul_div_succ n h)
  have firstOK : 8*(1+(n:Rat)*(disc γ)^(q*K)) ≤ c := by
    have a := repeatBound hg q half L K
      (Nat.le_of_lt ((Nat.log2_lt (show L ≠ 0 by omega)).mp (by unfold K; omega)))
    have v := Rat.natCast_le_natCast.mpr limit
    rw [Rat.natCast_mul] at v
    have w := Rat.mul_le_mul_of_nonneg_right v
      (Rat.pow_nonneg (n:=q*K) (Rat.le_of_lt (discRange hg).1))
    have z := Rat.mul_le_mul_of_nonneg_right a (show 0 ≤ (r:Rat) by grind)
    have := Rat.natCast_le_natCast.mpr hr
    unfold c; rw [Rat.natCast_mul]; grind
  have lastOK : (c:Rat)*(disc γ)^(q*(L+6)) ≤ 1 := by
    apply repeatBound hg q half
    have v : n < 2^(L+1) := (Nat.log2_lt (show n ≠ 0 by omega)).mp (by unfold L; omega)
    have z := Nat.div_le_self n L
    rw [show L+6 = L+1+5 by omega,Nat.pow_add]
    unfold c r
    omega
  refine ⟨_,screenWin hg (by omega) _ _ c hc firstOK lastOK,?_⟩
  have bill : c*(L+6) ≤ 224*n := by
    have z : r*L ≤ n+n := by
      unfold r
      rw [Nat.succ_mul]
      exact Nat.add_le_add (Nat.div_mul_le_self n L) (Nat.log2_le_self n)
    have a := Nat.mul_le_mul_left r (show L+6 ≤ 7*L by omega)
    rw [Nat.mul_left_comm] at a
    unfold c
    rw [Nat.mul_assoc]
    omega
  have cost : n*(q*K)+c*(q*(L+6)) ≤ q*(225*(n*(1+n.log2.log2))) := by
    have le : n ≤ n*K := by
      have a := Nat.mul_le_mul_left n (show 1 ≤ K by unfold K; omega)
      simpa using a
    rw [Nat.mul_left_comm n q,Nat.mul_left_comm c q,← Nat.mul_add]
    apply Nat.mul_le_mul_left
    rw [show 1+n.log2.log2 = K by unfold K L; omega]
    omega
  have bound (t m : Nat) (ht : t ≤ q*(225*m)) : γ^2*t ≤ 512*m := by
    have a := Rat.natCast_le_natCast.mpr ht
    rw [Rat.natCast_mul q,Rat.natCast_mul 225] at a
    have y := Rat.mul_le_mul_of_nonneg_left a (sq γ)
    have := Rat.mul_le_mul_of_nonneg_right sz (show 0 ≤ (m:Rat) by grind)
    grind
  exact bound _ _ cost

theorem starTwoSharp {γ : Rat} (hg : margin γ) (hn : 4 ≤ n) :
    sharp n .star γ (1/65536) 512 2 (n*(1+n.log2.log2)) := by
  apply matchRate (starTwoUpper hg hn)
  intro t w
  have := starTwoLower γ hg (by omega) t w
  grind
end Boundless.Curated.CS_H_CI_0107.Upper

namespace Boundless.Curated.CS_H_CI_0107.Upper
open Lower
variable {n : Nat}

def risk (γ : Rat) (a : Root n) (is : List (Root n)) (h : History n) :=
  total fun b => penalty γ a is b h

theorem riskPos {γ : Rat} (hg : margin γ) (a : Root n) (is : List (Root n)) (h : History n) :
    0 ≤ risk γ a is h := allPos _ (fun i => penaltyPos hg a is i h)

theorem riskDecay {γ : Rat} (hg : margin γ) (hn : 0 < n) (a : Root n)
    (p : Channel n) (hp : valid .star a γ p) (k : Nat) (h : (disc γ)^k ≤ 1/16)
    (is : List (Root n)) (u : History n) :
    16*roll p (risk γ a is) (follow hn k is) u ≤ risk γ a is u := by
  unfold risk
  rw [rollSum p (penalty γ a is),← scale]
  apply mono
  intro b
  by_cases e : a ∈ is ∧ a ≠ b ∧ (b = 0 ∨ b ∈ is)
  · have z := contraction .star hg a b p hp (follow hn k is) u
    have y := oddsPos .star hg a b u
    have q := Rat.mul_le_mul_of_nonneg_right
      (decPow _ (discRange hg) k _ (spokeDiff hn k is a b e)) (Rat.le_of_lt y)
    have := Rat.mul_le_mul_of_nonneg_right h (Rat.le_of_lt y)
    have eq : penalty γ a is b = odds .star γ a b := by funext v; simp [penalty,e]
    rw [eq]; grind
  have eq : penalty γ a is b = fun _ => 0 := by funext v; rw [penalty,ite_eq_right e]
  rw [eq,rollValue]; grind

def active (γ : Rat) (is : List (Root n)) (u : History n) (i : Root n) :=
  if i ∈ is then score .star γ i u else 0

def cut (γ : Rat) (is : List (Root n)) (u : History n) (c : Nat) :=
  (List.finRange (n+1)).filter fun i =>
    decide (i ∈ is ∧ total (active γ is u) ≤ (c:Rat)*score .star γ i u)

theorem cutMem (γ : Rat) (is : List (Root n)) (u : History n) (c : Nat) (i : Root n) :
    i ∈ cut γ is u c ↔ i ∈ is ∧ total (active γ is u) ≤ (c:Rat)*score .star γ i u := by
  simp [cut]

theorem cutSize {γ : Rat} (hg : margin γ) (is : List (Root n)) (u : History n) (c : Nat) :
    (cut γ is u c).length ≤ c := by
  let f := active γ is u
  let P := fun i => decide (i ∈ is ∧ total f ≤ (c:Rat)*score .star γ i u)
  have nz (i : Root n) : 0 ≤ f i := by
    have := scorePos .star hg i u
    unfold f active; split <;> grind
  by_cases mem : ∃ i, i ∈ is
  · obtain ⟨i,hi⟩ := mem
    have p : 0 < f i := by unfold f active; rw [ite_eq_left hi]; exact scorePos .star hg i u
    have q := selfLe f nz i
    have z := mono (fun j => total f*(if P j then 1 else 0)) (fun j => (c:Rat)*f j)
      (fun j => by
        have := Rat.mul_nonneg (show 0 ≤ (c:Rat) by grind) (nz j)
        split
        next h =>
          simp only [P,decide_eq_true_eq] at h
          have w : f j = score .star γ j u := by unfold f active; rw [ite_eq_left h.1]
          grind
        next => grind)
    rw [scale,scale,← countTest] at z
    change ((List.finRange (n+1)).filter P).length ≤ c
    apply Rat.natCast_le_natCast.mp
    apply Classical.byContradiction
    intro ne
    have := Rat.mul_lt_mul_of_pos_left
      (show (c:Rat) < (((List.finRange (n+1)).filter P).length:Rat) by grind)
      (show 0 < total f by grind)
    grind
  have z : cut γ is u c = [] := by
    cases r : cut γ is u c with
    | nil => rfl
    | cons i js => exact False.elim (mem ⟨i,((cutMem γ is u c i).mp (by rw [r]; simp)).1⟩)
  simp [z]

theorem riskCut {γ : Rat} (hg : margin γ) (a : Root n) (is : List (Root n)) (u : History n)
    (c : Nat) : risk γ a (cut γ is u c) u ≤ risk γ a is u := by
  apply mono
  intro i
  have z := penaltyPos hg a is i u
  unfold penalty
  split
  next e =>
    have m := (cutMem γ is u c a).mp e.1
    have w : i = 0 ∨ i ∈ is := e.2.2.imp_right (fun h => ((cutMem γ is u c i).mp h).1)
    rw [ite_eq_left ⟨m.1,e.2.1,w⟩]; exact Rat.le_refl
  next => exact z

theorem dropCost {γ : Rat} (hg : margin γ) (a : Root n) (is : List (Root n)) (u : History n)
    (c : Nat) (ha : a ∈ is) (e : a ∉ cut γ is u c) :
    (c:Rat) ≤ 1+risk γ a is u := by
  have v : ¬ total (active γ is u) ≤ (c:Rat)*score .star γ a u :=
    fun h => e ((cutMem γ is u c a).mpr ⟨ha,h⟩)
  have z := mono (active γ is u)
    (fun i => score .star γ a u*((if i = a then 1 else 0)+penalty γ a is i u))
    (fun i => by
      have r := Rat.mul_nonneg (Rat.le_of_lt (scorePos .star hg a u)) (penaltyPos hg a is i u)
      by_cases m : i = a
      · subst i; rw [active,ite_eq_left ha,ite_eq_left rfl]; grind
      rw [ite_eq_right m,Rat.zero_add,active]
      split
      next j =>
        rw [penalty,ite_eq_left ⟨ha,Ne.symm m,Or.inr j⟩,Rat.mul_comm]
        exact scoreBound .star hg a i u
      next => exact r)
  rw [scale,add,pick a (fun _ => 1)] at z
  apply Classical.byContradiction
  intro ne
  have := Rat.mul_le_mul_of_nonneg_left
    (show 1+risk γ a is u ≤ (c:Rat) by grind) (Rat.le_of_lt (scorePos .star hg a u))
  unfold risk at this; grind

theorem finalRisk {γ : Rat} (hg : margin γ) (a : Root n) (is : List (Root n))
    (ha : a ∈ is) (u : History n) :
    1 ≤ hit (lastGuess γ is u) a + risk γ a is u := by
  let b := lastGuess γ is u
  have z := riskPos hg a is u
  change 1 ≤ hit b a + _
  by_cases e : b = a
  · rw [hit,ite_eq_left e]; grind
  have v : score .star γ a u ≤ score .star γ b u := topMax (fun i => score .star γ i u) is a ha
  have w : 1 ≤ odds .star γ a b u := by
    have := scoreBound .star hg a b u
    apply Classical.byContradiction
    intro ne
    have := Rat.mul_lt_mul_of_pos_right (show odds .star γ a b u < 1 by grind) (scorePos .star hg a u)
    grind
  have q := selfLe _ (fun i => penaltyPos hg a is i u) b
  have mb : b = 0 ∨ b ∈ is := topMem _ _
  rw [penalty,ite_eq_left ⟨ha,Ne.symm e,mb⟩] at q
  rw [hit,ite_eq_right e]; unfold risk; grind

theorem samplePos (f : Tape → Rat) (k : Nat) (h : ∀ b, 0 ≤ f b) :
    0 ≤ sample k f := by
  induction k generalizing f with
  | zero => exact h []
  | succ k ih =>
    have := ih (fun b => f (true::b)) (fun b => h _)
    have := ih (fun b => f (false::b)) (fun b => h _)
    rw [sample]; grind

def cap (j : Nat) := 2^(j+1)
theorem doubleCap (j : Nat) : cap (j+1) = 2*cap j := by
  unfold cap; rw [Nat.pow_succ 2 (j+1),Nat.mul_comm]
theorem capMin (j : Nat) : 2 ≤ cap j := by
  induction j with
  | zero => decide
  | succ j ih => rw [doubleCap]; omega

def screen (hn : 0 < n) (γ : Rat) (k : Nat) : Nat → List (Root n) → Tape → Plan n
  | 0,is,b => .batch (wire (follow hn k is) b) (fun u => .report (lastGuess γ is u))
  | j+1,is,b =>
    let xs := follow hn k is
    .batch (wire xs b) fun u => screen hn γ k j (cut γ is u (cap j)) (b.drop xs.length)

theorem screenLen (hn : 0 < n) (k : Nat) (is : List (Root n)) (m : Nat) (h : is.length ≤ m) :
    (follow hn k is).length ≤ m*k := by
  rw [follow,lengthRows,List.length_map]; exact Nat.mul_le_mul_right _ h

theorem screenLegal (hn : 0 < n) {γ : Rat} (hg : margin γ) (k : Nat)
    (j : Nat) (is : List (Root n)) (len : is.length ≤ cap j) (b : Tape)
    (r t : Nat) (hr : j < r) (ht : 2*(cap j*k) ≤ t) : legal true (screen hn γ k j is b) r t := by
  induction j generalizing is b r t with
  | zero =>
    cases r with
    | zero => omega
    | succ r =>
      have := screenLen hn k is _ len
      simp only [screen,legal,lengthWire]
      exact ⟨by omega,by simp,by simp⟩
  | succ j ih =>
    cases r with
    | zero => omega
    | succ r =>
      have v := screenLen hn k is _ len
      simp only [screen,legal,lengthWire]
      refine ⟨by omega,by simp,fun u => ih _ (cutSize hg _ _ _) _ _ _ (by omega) ?_⟩
      rw [doubleCap,Nat.mul_assoc] at v ht
      omega

theorem expectationStep (p : Channel n) (hp : law p) (xs : List (Fin n)) (u : History n)
    (m : Nat) (R F : History n → Rat)
    (decay : 16*roll p R xs u ≤ R u) (bound : ∀ v, 4*(m:Rat) ≤ 4*m*F v + 16*R v) :
    4*(m:Rat) ≤ 4*m*roll p F xs u + R u := by
  have z := rollMono p hp (fun _ => 4*(m:Rat)) (fun v => 4*m*F v + 16*R v) bound xs u
  rw [rollValue,rollAdd,rollScale,rollScale] at z
  grind

theorem screenRate (hn : 0 < n) {γ : Rat} (hg : margin γ) (k : Nat) (small : (disc γ)^k ≤ 1/16)
    (a : Root n) (p : Channel n) (hp : valid .star a γ p) (j : Nat) (is : List (Root n))
    (ha : a ∈ is) (len : is.length ≤ cap j) (t : Nat) (ht : 2*(cap j*k) ≤ t) (u : History n) :
    4*(cap j:Rat) ≤ 4*cap j*sample t (fun b => success p a (screen hn γ k j is b) u) +
      risk γ a is u := by
  induction j generalizing is t u with
  | zero =>
    have sz := screenLen hn k is _ len
    have z := execute p (fun v _ => hit (lastGuess γ is v) a) (follow hn k is) t (by omega) u
    simp only [sampleValue] at z
    simp only [screen,success]
    unfold hit at z
    rw [z]
    apply expectationStep p hp.1 _ _ _ _ _ (riskDecay hg hn a p hp k small is u)
    intro v
    have := finalRisk hg a is ha v
    have := riskPos hg a is v
    unfold hit at *
    rw [show cap 0 = 2 by decide]; grind
  | succ j ih =>
    let xs := follow hn k is
    have sz : xs.length ≤ cap (j+1)*k := screenLen hn k is _ len
    let F := fun v b => success p a (screen hn γ k j (cut γ is v (cap j)) b) v
    have z := execute p F xs t (by omega) u
    change 4*(cap (j+1):Rat) ≤ 4*cap (j+1) *
      sample t (fun b => runBatch p (fun v => F v (b.drop xs.length)) (wire xs b) u) + _
    rw [z]
    apply expectationStep p hp.1 _ _ _ _ _ (riskDecay hg hn a p hp k small is u)
    intro v
    have pos := riskPos hg a is v
    have room : 2*(cap j*k) ≤ t-xs.length := by
      rw [doubleCap,Nat.mul_assoc] at sz ht
      omega
    by_cases e : a ∈ cut γ is v (cap j)
    · have y := ih _ e (cutSize hg _ _ _) _ room v
      have := riskCut hg a is v (cap j)
      rw [doubleCap,Rat.natCast_mul]
      unfold F; grind
    have y := dropCost hg a is v (cap j) ha e
    have h := Rat.natCast_le_natCast.mpr (capMin j)
    have b := samplePos (F v) (t-xs.length) (fun bs => (good p hp.1 a _ _).1)
    have := Rat.mul_nonneg (show 0 ≤ (cap (j+1):Rat) by grind) b
    rw [doubleCap,Rat.natCast_mul] at this ⊢
    grind

theorem initialRisk (γ : Rat) (a : Root n) (is : List (Root n)) :
    risk γ a is [] ≤ ((n+1:Nat):Rat) := by
  have z := mono (fun b => penalty γ a is b []) (fun _ => 1) (fun i => by
    unfold penalty; rw [odds]; split <;> grind)
  rw [const,Rat.mul_one] at z
  exact z

theorem starSeqUpper {γ : Rat} (hg : margin γ) (hn : 4 ≤ n) :
    attainable n .star γ 32 id n := by
  obtain ⟨q,sz,half⟩ := blockSize hg
  let k := q*4
  let j := n.log2
  let t := 2*(cap j*k)
  have small : (disc γ)^k ≤ 1/16 := by
    unfold k
    rw [expProd]
    have z := halves _ ⟨Rat.pow_pos (discRange hg).1,half⟩ 4
    rw [show (2:Rat)^4 = 16 by decide] at z
    grind
  have hk : 1 ≤ k := by
    by_cases h : k = 0
    · rw [h,Rat.pow_zero] at small; grind
    omega
  have room : n+1 ≤ cap j := (Nat.log2_lt (show n ≠ 0 by omega) (k:=n.log2+1)).mp (by omega)
  have cost : cap j ≤ 2*n := by
    unfold cap j; rw [Nat.pow_succ,Nat.mul_comm]
    exact Nat.mul_le_mul_left 2 (Nat.log2_self_le (by omega))
  have nt : 0 < n := by omega
  have big : j < t := by
    have z := Nat.mul_le_mul_left (cap j) hk
    have : j ≤ n := Nat.log2_le_self _
    unfold t; omega
  let is := List.finRange (n+1)
  have len : is.length ≤ cap j := by simpa [is] using room
  refine ⟨t,?_,?_⟩
  · apply compile .star γ t t (screen nt γ k j is)
    · intro b; exact screenLegal nt hg k j is len b _ _ big (Nat.le_refl _)
    intro a p hp
    have z := screenRate nt hg k small a p hp j is (List.mem_finRange a) len t (Nat.le_refl _) []
    have v := Rat.le_trans (initialRisk γ a is) (Rat.natCast_le_natCast.mpr room)
    have cp := Rat.natCast_pos.mpr (show 0 < cap j by omega)
    apply Classical.byContradiction
    intro ne
    have := Rat.mul_lt_mul_of_pos_left
      (show sample t (fun b => success p a (screen nt γ k j is b) []) < 3/4 by grind) cp
    grind
  · have u := Rat.natCast_le_natCast.mpr cost
    rw [Rat.natCast_mul] at u
    have := Rat.mul_le_mul_of_nonneg_right sz (show 0 ≤ (cap j:Rat) by grind)
    unfold t k
    simp only [Rat.natCast_mul]
    grind
end Boundless.Curated.CS_H_CI_0107.Upper

namespace Boundless.Curated.CS_H_CI_0107.Upper
open Lower
variable {n : Nat}

def below (f : Root n → Rat) (k : Nat) := total fun i => if i.val < k then f i else 0
def above (f : Root n → Rat) (k : Nat) := total fun i => if k < i.val then f i else 0

def balanced (f : Root n → Rat) (m : Root n) :=
  decide (2*below f m.val ≤ total f ∧ 2*above f m.val ≤ total f)

def median (f : Root n → Rat) := ((List.finRange (n+1)).find? (balanced f)).getD 0

theorem sides (f : Root n → Rat) (k : Nat) : below f (k+1) + above f k = total f := by
  unfold below above
  rw [← add]
  congr 1
  funext i
  split <;> split <;> grind

theorem balance (f : Root n → Rat) (pos : ∀ i, 0 < f i) :
    2*below f (median f).val ≤ total f ∧ 2*above f (median f).val ≤ total f := by
  have t := allPos f (fun i => Rat.le_of_lt (pos i))
  have last : below f (n+1) = total f := by
    unfold below
    congr 1
    funext i
    rw [ite_eq_left i.isLt]
  obtain ⟨k,w,leastK⟩ := least (fun k => total f ≤ 2*below f (k+1)) n (by rw [last]; grind)
  have le : k ≤ n := leastK n (by rw [last]; grind)
  have u : 2*below f k ≤ total f := by
    cases k with
    | zero => simp [below,const]; grind
    | succ k =>
      apply Classical.byContradiction
      intro ne
      have := leastK k (by grind)
      omega
  have b : balanced f ⟨k,by omega⟩ = true := by
    have := sides f k
    simp only [balanced,decide_eq_true_eq]
    grind
  unfold median
  cases e : (List.finRange (n+1)).find? (balanced f) with
  | none => exact False.elim ((List.find?_eq_none.mp e _ (List.mem_finRange _)) b)
  | some j =>
    have y := List.find?_some e
    simp only [balanced,decide_eq_true_eq] at y
    exact y

def bracket (hn : 0 < n) (m : Root n) : List (Fin n) :=
  [⟨m.val-1,by omega⟩,⟨min m.val (n-1),by omega⟩]

theorem uncut (hn : 0 < n) (m a b : Root n)
    (e : diff .path a b (bracket hn m) = 0) :
    (a.val < m.val ↔ b.val < m.val) ∧ (m.val < a.val ↔ m.val < b.val) := by
  simp only [bracket,diff,edge] at e
  have eq1 : decide (m.val-1 < a.val) = decide (m.val-1 < b.val) := by
    grind
  have eq2 : decide (min m.val (n-1) < a.val) = decide (min m.val (n-1) < b.val) := by
    grind
  have := decide_eq_decide.mp eq1
  have := decide_eq_decide.mp eq2
  omega

def ratio (γ : Rat) (a b : Root n) (u : History n) :=
  (score .path γ a u)⁻¹ * score .path γ b u

theorem ratioPos {γ : Rat} (hg : margin γ) (a b : Root n) (u : History n) :
    0 < ratio γ a b u := Rat.mul_pos (Rat.inv_pos.mpr (scorePos .path hg a u)) (scorePos .path hg b u)

theorem ratioEq {γ : Rat} (hg : margin γ) (a b : Root n) (u : History n) :
    score .path γ a u * ratio γ a b u = score .path γ b u := by
  have := scorePos .path hg a u
  unfold ratio
  rw [← Rat.mul_assoc,Rat.mul_inv_cancel _ (by grind),Rat.one_mul]

theorem scorePast (γ : Rat) (b : Root n) (h u : History n) :
    score .path γ b (past id h u) = score .path γ b u * score .path γ b h := by
  induction u with
  | nil => simp [past,score,Rat.one_mul]
  | cons z u ih =>
    obtain ⟨⟨i,r⟩,y⟩ := z
    change score .path γ b ((⟨i,r⟩,y)::past id h u) = _
    rw [score,score,ih,Rat.mul_assoc]

theorem ratioPast {γ : Rat} (hg : margin γ) (a b : Root n) (h u : History n) :
    ratio γ a b (past id h u) ≤ ratio γ a b h * odds .path γ a b u := by
  apply Rat.le_of_mul_le_mul_left _ (scorePos .path hg a (past id h u))
  rw [ratioEq hg,scorePast,scorePast]
  have q := ratioEq hg a b h
  have w := Rat.mul_le_mul_of_nonneg_right (scoreBound .path hg a b u)
    (Rat.le_of_lt (scorePos .path hg b h))
  rw [← q] at w ⊢
  grind

theorem ratioDecay {γ : Rat} (hg : margin γ) (a b : Root n) (p : Channel n)
    (hp : valid .path a γ p) (xs : List (Fin n)) (h : History n) :
    roll p (ratio γ a b) xs h ≤ (disc γ)^(diff .path a b xs)*ratio γ a b h := by
  let q := sublaw p id h
  have hq : valid .path a γ q := subValid hp id h (fun _ => rfl)
  have e := project p id h (ratio γ a b) (fun u => ratio γ a b (past id h u)) xs [] (by intros; rfl)
  rw [List.map_id] at e
  change roll p (ratio γ a b) xs (past id h []) ≤ _
  rw [e]
  apply Rat.le_trans (rollMono q hq.1 _ _ (ratioPast hg a b h) xs [])
  rw [rollScale]
  have v := contraction .path hg a b q hq xs []
  rw [odds,Rat.mul_one] at v
  rw [Rat.mul_comm _ (ratio γ a b h)]
  exact Rat.mul_le_mul_of_nonneg_left v (Rat.le_of_lt (ratioPos hg a b h))

def err (γ : Rat) (a b : Root n) (h : History n) := if b = a then 0 else ratio γ a b h
def potential (γ : Rat) (a : Root n) (h : History n) := total fun b => err γ a b h
def stay (γ : Rat) (a : Root n) (h : History n) (xs : List (Fin n)) (b : Root n) :=
  if diff .path a b xs = 0 then err γ a b h else 0

theorem errPos {γ : Rat} (hg : margin γ) (a b : Root n) (h : History n) : 0 ≤ err γ a b h := by
  unfold err; split
  · exact Rat.le_refl
  · exact Rat.le_of_lt (ratioPos hg a b h)

theorem scaledErr {γ : Rat} (hg : margin γ) (a : Root n) (h : History n) :
    score .path γ a h * potential γ a h + score .path γ a h =
      total (fun i => score .path γ i h) := by
  unfold potential
  have eq (b : Root n) : score .path γ a h * err γ a b h +
      (if b = a then score .path γ b h else 0) = score .path γ b h := by
    unfold err
    split
    · grind
    · rw [ratioEq hg,Rat.add_zero]
  rw [← scale]
  have e := congrArg total (funext eq)
  rw [add,pick a (fun i => score .path γ i h)] at e
  exact e

theorem sideCap {γ : Rat} (hg : margin γ) (a : Root n) (h : History n)
    (xs : List (Fin n)) (P : Root n → Prop) [DecidablePred P]
    (sep : ∀ b, diff .path a b xs = 0 → P b)
    (limit : 2*total (fun i => if P i then score .path γ i h else 0) ≤
       total (fun i => score .path γ i h)) :
    2*total (stay γ a h xs) ≤ potential γ a h := by
  have same : diff .path a a xs = 0 := by
    clear sep
    induction xs <;> simp [diff, *]
  have z := mono (fun i => score .path γ a h * stay γ a h xs i +
    (if i = a then score .path γ i h else 0))
    (fun i => if P i then score .path γ i h else 0)
    (fun i => by
      have y := scorePos .path hg i h
      by_cases e : i = a
      · subst i; rw [ite_eq_left (sep a same),stay,ite_eq_left same,err,ite_eq_left rfl,ite_eq_left rfl]
        grind
      rw [ite_eq_right e, Rat.add_zero,stay]
      split
      next w => rw [err,ite_eq_right e,ratioEq hg,ite_eq_left (sep i w)]; exact Rat.le_refl
      next => split <;> grind)
  rw [add,scale,pick a (fun i => score .path γ i h)] at z
  have v := scaledErr hg a h
  have y := scorePos .path hg a h
  apply Rat.le_of_mul_le_mul_left _ y
  grind

def probes (hn : 0 < n) (γ : Rat) (h : History n) :=
  bracket hn (median (fun i => score .path γ i h))

theorem stayCap {γ : Rat} (hg : margin γ) (hn : 0 < n) (a : Root n) (h : History n) :
    2*total (stay γ a h (probes hn γ h)) ≤ potential γ a h := by
  let f := fun i => score .path γ i h
  let m := median f
  have z := balance f (fun i => scorePos .path hg i h)
  by_cases lo : a.val < m.val
  · exact sideCap hg a h _ (fun b => b.val < m.val)
      (fun b e => (uncut hn m a b e).1.mp lo) z.1
  by_cases hi : m.val < a.val
  · exact sideCap hg a h _ (fun b => m.val < b.val)
      (fun b e => (uncut hn m a b e).2.mp hi) z.2
  have eq : stay γ a h (probes hn γ h) = fun _ => 0 := by
    funext b
    unfold stay; split
    next e =>
      have y := uncut hn m a b e
      have w : b = a := by apply Fin.ext; omega
      rw [err,ite_eq_left w]
    next => rfl
  rw [eq,const,Rat.mul_zero,Rat.mul_zero]
  exact allPos _ (fun b => errPos hg a b h)

theorem errDecay {γ : Rat} (hg : margin γ) (a b : Root n) (p : Channel n)
    (hp : valid .path a γ p) (xs : List (Fin n)) (h : History n) :
    roll p (err γ a b) xs h ≤ disc γ * err γ a b h + γ^2*stay γ a h xs b := by
  by_cases e : b = a
  · have z : err γ a b = fun _ => 0 := by funext; rw [err,ite_eq_left e]
    rw [stay,z,rollValue]; split <;> grind
  have z : err γ a b = ratio γ a b := by funext; rw [err,ite_eq_right e]
  rw [stay,z]
  apply Rat.le_trans (ratioDecay hg a b p hp xs h)
  split
  next v => rw [v,Rat.pow_zero]; unfold disc; grind
  next v =>
    have w := decPow _ (discRange hg) 1 (diff .path a b xs) (by omega)
    rw [Rat.pow_one] at w
    rw [Rat.mul_zero,Rat.add_zero]
    exact Rat.mul_le_mul_of_nonneg_right w (Rat.le_of_lt (ratioPos hg a b h))

theorem pathDecay {γ : Rat} (hg : margin γ) (hn : 0 < n) (a : Root n) (p : Channel n)
    (hp : valid .path a γ p) (h : History n) :
    roll p (potential γ a) (probes hn γ h) h ≤ disc (γ/2)*potential γ a h := by
  have z := mono _ _ (fun b => errDecay hg a b p hp (probes hn γ h) h)
  rw [← rollSum p (err γ a),add,scale,scale] at z
  have v := Rat.mul_le_mul_of_nonneg_left (stayCap hg hn a h) (sq γ)
  have w : 0 ≤ potential γ a h := allPos _ (fun b => errPos hg a b h)
  have := Rat.mul_nonneg (sq γ) w
  unfold potential disc at *
  grind

theorem potentialCert {γ : Rat} (hg : margin γ) (a : Root n) (h : History n) :
    1 ≤ hit (guess .path γ h) a + potential γ a h := by
  let b := guess .path γ h
  have z : 0 ≤ potential γ a h := allPos _ (fun i => errPos hg a i h)
  change 1 ≤ hit b a + _
  by_cases e : b = a
  · rw [hit,ite_eq_left e]; grind
  have w := selfLe _ (fun i => errPos hg a i h) b
  rw [err,ite_eq_right e] at w
  have y : score .path γ a h ≤ score .path γ b h :=
    topMax (fun i => score .path γ i h) _ a (List.mem_finRange a)
  have u : 1 ≤ ratio γ a b h := by
    apply Rat.le_of_mul_le_mul_left _ (scorePos .path hg a h)
    rw [ratioEq hg,Rat.mul_one]; exact y
  rw [hit,ite_eq_right e]; unfold potential; grind

def bisect (hn : 0 < n) (γ : Rat) : Nat → History n → Tape → Plan n
  | 0,h,_ => .report (guess .path γ h)
  | j+1,h,b => .batch (wire (probes hn γ h) b) fun u => bisect hn γ j u (b.drop 2)

theorem bisectLegal (hn : 0 < n) (γ : Rat) (j : Nat) (h : History n) (b : Tape)
    (r : Nat) (hr : j ≤ r) : legal true (bisect hn γ j h b) r (2*j) := by
  induction j generalizing h b r with
  | zero => trivial
  | succ j ih =>
    cases r with
    | zero => omega
    | succ r =>
      have len : (probes hn γ h).length = 2 := rfl
      rw [bisect,legal,lengthWire,len,show 2*(j+1)-2 = 2*j by omega]
      exact ⟨by omega,by simp,fun u => ih u _ r (by omega)⟩

theorem bisectRate (hn : 0 < n) {γ : Rat} (hg : margin γ) (a : Root n) (p : Channel n)
    (hp : valid .path a γ p) (j : Nat) (h : History n) :
    1 ≤ sample (2*j) (fun b => success p a (bisect hn γ j h b) h) +
      (disc (γ/2))^j*potential γ a h := by
  induction j generalizing h with
  | zero =>
    rw [Rat.pow_zero,Rat.one_mul]
    exact potentialCert hg a h
  | succ j ih =>
    let xs := probes hn γ h
    let F := fun u b => success p a (bisect hn γ j u b) u
    have len : xs.length = 2 := rfl
    have e := execute p F xs (2*(j+1)) (by omega) h
    rw [show 2*(j+1)-xs.length = 2*j by omega] at e
    have v := rollMono p hp.1 (fun _ => 1)
      (fun u => sample (2*j) (F u) + (disc (γ/2))^j*potential γ a u) ih xs h
    rw [rollValue,rollAdd,rollScale] at v
    have half : margin (γ/2) := by unfold margin at *; grind
    have z := Rat.mul_le_mul_of_nonneg_left (pathDecay hg hn a p hp h)
      (Rat.pow_nonneg (n:=j) (Rat.le_of_lt (discRange half).1))
    change 1 ≤ sample (2*(j+1)) (fun b => runBatch p (fun u => F u (b.drop xs.length))
      (wire xs b) h) + _
    rw [e,Rat.pow_succ]
    unfold xs at *
    grind

theorem pathSeqUpper {γ : Rat} (hg : margin γ) (hn : 4 ≤ n) :
    attainable n .path γ 64 id n.log2 := by
  have half : margin (γ/2) := by unfold margin at *; grind
  obtain ⟨q,sz,small⟩ := blockSize half
  let L := n.log2+3
  let j := q*L
  have cost : L ≤ 4*n.log2 := by
    have : 1 ≤ n.log2 := (Nat.le_log2 (by omega)).mpr (by omega)
    unfold L; omega
  have ne : 0 < n := by omega
  refine ⟨2*j,?_,?_⟩
  · apply compile .path γ (2*j) (2*j) (bisect ne γ j [])
    · intro b; exact bisectLegal ne γ j [] b _ (by omega)
    intro a p hp
    have w := bisectRate ne hg a p hp j []
    have eq : potential γ a [] = (n:Rat) := by
      have v := scaledErr hg a []
      simp only [score,const,Rat.natCast_add] at v
      grind
    rw [eq] at w
    have room : 4*n ≤ 2^L := by
      have z := (Nat.log2_lt (show n ≠ 0 by omega) (k:=n.log2+1)).mp (by omega)
      rw [show L = n.log2+1+2 by unfold L; omega,Nat.pow_add]
      omega
    have y := repeatBound half q small _ _ room
    rw [Rat.natCast_mul] at y
    unfold j at w
    grind
  · have a := Rat.natCast_le_natCast.mpr cost
    rw [Rat.natCast_mul] at a
    have := Rat.mul_le_mul_of_nonneg_right sz (show 0 ≤ (L:Rat) by grind)
    unfold j
    rw [Rat.natCast_mul,Rat.natCast_mul]
    grind

theorem relax {s : Shape} {γ C : Rat} {r : Nat → Nat} {m : Nat}
    (a : attainable n s γ C r m) (h : C ≤ 512) : attainable n s γ 512 r m := by
  obtain ⟨t,w,b⟩ := a
  exact ⟨t,w,Rat.le_trans b (Rat.mul_le_mul_of_nonneg_right h (show 0 ≤ (m:Rat) by grind))⟩

theorem solved : OpenProblem := by
  apply sufficient 512 (by grind)
  intro n γ hn hp hs
  have hg : margin γ := ⟨hp,hs⟩
  exact ⟨relax (pathOneUpper n hg) (by grind),
    fun _ _ hi => relax (pathTwoUpper hg hi) (by grind),
    relax (pathSeqUpper hg hn) (by grind),
    relax (starOneUpper hg hn) (by grind),
    starTwoUpper hg hn,relax (starSeqUpper hg hn) (by grind)⟩
end Boundless.Curated.CS_H_CI_0107.Upper

theorem BR.solution : Boundless.Curated.CS_H_CI_0107.OpenProblem := by
  exact Boundless.Curated.CS_H_CI_0107.Upper.solved

#print axioms BR.solution
