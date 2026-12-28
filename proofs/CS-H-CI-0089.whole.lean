import Boundless.Problems.Curated.CS_H_CI_0089
-- Bin Huang (@benny108), assisted by OpenAI Codex. CS-H-CI-0089.
-- CS-H-CI-0089. Bin Huang (@benny108) with OpenAI Codex.
namespace Sampling

-- Expected squared loss when selecting m positions without replacement.
-- Reachable calls have integral 0 <= m <= length. Zero-weight branches
-- are defined everywhere and contribute nothing.
def loss : List Rat → Rat → Rat → Rat
  | [], _, z => z^2
  | x::xs, m, z =>
    let n := (xs.length:Rat)+1
    (m*loss xs (m-1) (z+x) + (n-m)*loss xs m z)/n

def sq (xs : List Rat) := (xs.map fun x => x^2).sum

def form (n m z s t : Rat) :=
  n*(n-1)*z^2 + m*(n-1)*(2*z*s+t) + m*(m-1)*(s^2-t)

theorem step (n m z s t x a b : Rat) (p : 1<n)
    (ha : n*(n-1)*a = form n (m-1) (z+x) s t)
    (hb : n*(n-1)*b = form n m z s t) :
    (n+1)*n*((m*a+(n+1-m)*b)/(n+1)) =
      form (n+1) m z (x+s) (x^2+t) := by
  have e := Rat.div_mul_cancel (a := m*a+(n+1-m)*b) (show n+1≠0 by grind)
  have k : (n-1)*(n*(m*a+(n+1-m)*b)) =
      m*form n (m-1) (z+x) s t + (n+1-m)*form n m z s t := by
    rw [← ha, ← hb]
    grind
  have j : m*form n (m-1) (z+x) s t + (n+1-m)*form n m z s t =
      (n-1)*form (n+1) m z (x+s) (x^2+t) := by
    unfold form
    grind
  rw [j] at k
  have c : n*(m*a+(n+1-m)*b) = form (n+1) m z (x+s) (x^2+t) := by grind
  rw [← c]
  grind

theorem exact (xs : List Rat) (m z : Rat) (len : 2 ≤ xs.length) :
    (xs.length:Rat)*(xs.length-1:Rat)*loss xs m z =
    form xs.length m z xs.sum (sq xs) := by
  induction xs generalizing m z with
  | nil => simp at len
  | cons x xs ih =>
    by_cases h : 2 ≤ xs.length
    · have p : 1 < (xs.length:Rat) := by
        have v : 0 < ((xs.length-1:Nat):Rat) := Rat.natCast_pos.mpr (by omega)
        have w : (xs.length:Rat) = ((xs.length-1:Nat):Rat)+1 := by
          conv => lhs; rw [show xs.length = xs.length-1+1 by omega]
          simp
        grind
      have r := step _ m z xs.sum (sq xs) x _ _ p (ih (m-1) (z+x) h) (ih m z h)
      rw [loss,List.length_cons,List.sum_cons]
      have f : sq (x::xs) = x^2+sq xs := by simp [sq]
      rw [f]
      simp at r ⊢
      rw [show (xs.length:Rat)+1-1=xs.length by grind]
      exact r
    · cases xs with
      | nil => simp at len
      | cons y ys =>
        have t : ys=[] := by cases ys <;> simp_all
        subst ys
        simp [sq,form,loss]
        grind

theorem center (n m d s t : Rat) (h : 0<n) :
    n * form n m (m*d-m*s/n) s t =
      n^2*(n-1)*m^2*d^2 + m*(n-m)*(n*t-s^2) := by
  have e := Rat.div_mul_cancel (a:=m*s) (show n≠0 by grind)
  generalize m*s/n = u at *
  have v : n*(m*d-u)=n*m*d-m*s := by grind
  have j : n*form n m (m*d-u) s t =
      (n-1)*(n*(m*d-u))^2 + m*(n-1)*(2*(n*(m*d-u))*s+n*t) +
      n*m*(m-1)*(s^2-t) := by
    unfold form
    grind
  rw [j,v]
  grind

def mse (xs : List Rat) (m d : Rat) :=
  loss xs m (m*d-m*xs.sum/xs.length) / m^2

theorem correction (xs : List Rat) (m d : Rat) (len : 2 ≤ xs.length) (pos : 0<m) :
    let n := (xs.length:Rat)
    n^2*(n-1)*m*(mse xs m d-d^2) =
      (n-m)*(n*sq xs-xs.sum^2) := by
  let n := (xs.length:Rat)
  have hn : 0<n := Rat.natCast_pos.mpr (by omega)
  have r := exact xs m (m*d-m*xs.sum/n) len
  have a := center n m d xs.sum (sq xs) hn
  rw [← r] at a
  have b : mse xs m d*m^2=loss xs m (m*d-m*xs.sum/n) :=
    Rat.div_mul_cancel (show m^2≠0 by simp only [ne_eq,Rat.pow_succ,Rat.pow_zero,Rat.mul_eq_zero]; grind)
  rw [← b] at a
  change n^2*(n-1)*m*(mse xs m d-d^2)=(n-m)*(n*sq xs-xs.sum^2)
  unfold n at *
  grind
end Sampling

namespace Sampling

theorem nonnegSq (x : Rat) : 0 ≤ x^2 := by
  rcases (Rat.le_total : 0 ≤ x ∨ x ≤ 0) with h|h
  · have := Rat.mul_nonneg h h
    grind
  · have := Rat.mul_nonneg (show 0 ≤ -x by grind) (show 0 ≤ -x by grind)
    grind

theorem upper (xs : List Rat) (m d b : Rat) (len : 2 ≤ xs.length)
    (pos : 0<m) (cap : m≤xs.length) (mass : sq xs ≤ 4*b) :
    let n := (xs.length:Rat)
    n^2*(n-1)*m*(mse xs m d-d^2) ≤ (n-m)*n*(4*b) := by
  have hn : 0<(xs.length:Rat) := Rat.natCast_pos.mpr (by omega)
  have t := nonnegSq xs.sum
  have x := Rat.mul_nonneg (show 0 ≤ (xs.length:Rat) by grind) (show 0 ≤ 4*b-sq xs by grind)
  have u : 0 ≤ (xs.length:Rat)*(4*b)-((xs.length:Rat)*sq xs-xs.sum^2) := by grind
  have v := Rat.mul_nonneg (show 0 ≤ (xs.length:Rat)-m by grind) u
  have r := correction xs m d len pos
  grind

theorem threshold (t q : Rat) (c : 1 ≤ t+q) :
    (1+t ≤ 5*q) ∨ (2*(1+t) ≤ 5*t) := by grind

theorem census (xs : List Rat) (d : Rat) (len : 2 ≤ xs.length) :
    mse xs xs.length d = d^2 := by
  have hn : 0<(xs.length:Rat) := Rat.natCast_pos.mpr (by omega)
  have h : (xs.length:Rat) ≠ 1 := by
    have y : 0 < ((xs.length-1:Nat):Rat) := Rat.natCast_pos.mpr (by omega)
    have w : (xs.length:Rat) = ((xs.length-1:Nat):Rat)+1 := by
      conv => lhs; rw [show xs.length = xs.length-1+1 by omega]
      simp
    grind
  have r := correction xs xs.length d len hn
  have e : (xs.length:Rat)^2 * (xs.length-1:Rat) * xs.length *
      (mse xs xs.length d-d^2) = 0 := by grind
  simp only [Rat.mul_eq_zero,Rat.pow_succ,Rat.pow_zero] at e
  grind
end Sampling

namespace Sampling
theorem baseline (d x y r : Rat) (bias : d^2 ≤ 4*y) (residual : x^2 ≤ 20*r) :
    (d+x)^2 ≤ 24*(y+r) := by
  have := nonnegSq (5*d-x)
  grind

theorem corrected (z d y r : Rat) (bias : d^2 ≤ 4*y) (variance : z-d^2 ≤ 20*r)
    (pos : 0 ≤ r) : z ≤ 24*(y+r) := by
  have := nonnegSq d
  grind
end Sampling

namespace Boundless.Curated.CS_H_CI_0089
variable {n G H A : Nat}
abbrev Arms (n : Nat) := Fin n → Bool → Rat

def delta (a b : Arms n) (i : Fin n) :=
  (a i true-a i false)-(b i true-b i false)

def diffs (a b : Arms n) := (List.finRange n).map (delta a b)

def controlled (a b : Arms n) (r : Rat) :=
  ∀ t, total (fun i => dist (a i t) (b i t)) ≤ r

theorem pairSum (u v w : Fin n → Rat) (h : ∀ i, u i ≤ v i+w i) :
    total u ≤ total v + total w := by
  unfold total
  induction List.finRange n with
  | nil => simp; grind
  | cons i xs ih =>
    have := h i
    simp only [List.map_cons,List.sum_cons]
    grind

theorem bridge (a b c : Arms n) (r s : Rat)
    (p : controlled a b r) (q : controlled b c s) : controlled a c (r+s) := by
  intro t
  have e := pairSum (fun i => dist (a i t) (c i t))
    (fun i => dist (a i t) (b i t)) (fun i => dist (b i t) (c i t))
    (by intro i; unfold dist; grind)
  have := p t
  have := q t
  grind

theorem representations (w : World n) (h : admissible w G H A) :
    controlled (gold w) (rendered w) ((G:Rat)+H) := by
  obtain ⟨_,lip,_,ranges,g,hb,_⟩ := h
  intro t
  have e := pairSum (fun i => dist (gold w i t) (rendered w i t))
    (fun i => dist (w.feature (w.text i t)) (w.g (w.text i t)))
    (fun i => dist (w.background (w.text i false)) (w.h (w.text i false)))
    (fun i => lip i _ _ _ _ (ranges i t).1 (ranges i false).2.2.1
      (ranges i t).2.1 (ranges i false).2.2.2.1)
  have := g t
  grind

def bounded (a : Arms n) := ∀ i t, unitRange (a i t)

theorem mass (a b : Arms n) (r : Rat) (ha : bounded a) (hb : bounded b)
    (e : controlled a b r) :
    total (fun i => dist (delta a b i) 0) ≤ 2*r ∧ Sampling.sq (diffs a b) ≤ 4*r := by
  have p := pairSum (fun i => dist (delta a b i) 0)
    (fun i => dist (a i true) (b i true)) (fun i => dist (a i false) (b i false))
    (by intro i; unfold delta dist; grind)
  have f := e false
  have t := e true
  have m : total (fun i => dist (delta a b i) 0) ≤ 2*r := by grind
  refine ⟨m,?_⟩
  have aux (i : Fin n) : delta a b i ^ 2 ≤ dist (delta a b i) 0 + dist (delta a b i) 0 := by
    have u := ha i true
    have v := ha i false
    have x := hb i true
    have y := hb i false
    unfold unitRange at u v x y
    have l : -2 ≤ delta a b i := by unfold delta; grind
    have k : delta a b i ≤ 2 := by unfold delta; grind
    unfold dist
    split
    · have := Rat.mul_nonneg (show 0 ≤ -delta a b i by grind) (show 0 ≤ 2+delta a b i by grind)
      grind
    · have := Rat.mul_nonneg (show 0 ≤ delta a b i by grind) (show 0 ≤ 2-delta a b i by grind)
      grind
  have q := pairSum (fun i => delta a b i ^ 2) (fun i => dist (delta a b i) 0)
    (fun i => dist (delta a b i) 0) aux
  have z : total (fun i => delta a b i ^ 2) ≤ 4*r := by grind
  simpa [total,Sampling.sq,diffs,List.map_map,Function.comp_def] using z

def checkedArms (w : World n) : Design → Arms n
  | .annotation => rendered w
  | .joint => gold w

def allowance (G H A : Nat) : Design → Rat
  | .annotation => A
  | .joint => (G:Rat)+H+A

theorem access (w : World n) (h : admissible w G H A) (d : Design) :
    bounded (checkedArms w d) ∧ bounded w.label ∧
    controlled (checkedArms w d) w.label (allowance G H A d) := by
  have rep := representations w h
  obtain ⟨out,_,_,v,_,_,lab⟩ := h
  refine ⟨?_,fun i t => (v i t).2.2.2.2,?_⟩
  · intro i t
    cases d
    · exact out i _ _ (v i t).2.1 (v i false).2.2.2.1
    · exact out i _ _ (v i t).1 (v i false).2.2.1
  · cases d
    · exact lab
    · exact bridge _ _ _ _ _ rep lab

def avg (a : Arms n) := total (fun i => a i true-a i false)/(n:Rat)

theorem sumDelta (a b : Arms n) :
    (diffs a b).sum = total (fun i => a i true-a i false) -
      total (fun i => b i true-b i false) := by
  unfold diffs total
  induction List.finRange n with
  | nil => simp; grind
  | cons i xs ih =>
    simp only [List.map_cons,List.sum_cons]
    unfold delta at *
    grind

theorem signed (a b : Arms n) (r : Rat) (ha : bounded a) (hb : bounded b)
    (c : controlled a b r) :
    -2*r ≤ (diffs a b).sum ∧ (diffs a b).sum ≤ 2*r := by
  have l := (mass a b r ha hb c).1
  have aux (xs : List (Fin n)) :
      let u := (xs.map (fun i => dist (delta a b i) 0)).sum;
      -u ≤ (xs.map (delta a b)).sum ∧ (xs.map (delta a b)).sum ≤ u := by
    induction xs with
    | nil => simp
    | cons i xs ih =>
      simp only [List.map_cons,List.sum_cons]
      have v : -dist (delta a b i) 0 ≤ delta a b i ∧ delta a b i ≤ dist (delta a b i) 0 := by
        unfold dist
        grind
      grind
  have z := aux (List.finRange n)
  unfold total at l
  unfold diffs
  grind

theorem auditEnvelope (w : World n) (h : admissible w G H A) (d : Design)
    (hn : 2 ≤ n) (m : Rat) (pos : 0<m) (cap : m≤n) :
    let a := checkedArms w d
    let b := allowance G H A d
    let xs := diffs a w.label
    let bias := avg a-effect w
    (-2*b ≤ xs.sum ∧ xs.sum ≤ 2*b) ∧
    (n:Rat)^2*(n-1:Rat)*m*(Sampling.mse xs m bias-bias^2) ≤
      ((n:Rat)-m)*n*(4*b) := by
  obtain ⟨ha,hb,c⟩ := access w h d
  refine ⟨signed _ _ _ ha hb c,?_⟩
  have len : (diffs (checkedArms w d) w.label).length = n := by simp [diffs]
  have q := Sampling.upper _ m (avg (checkedArms w d)-effect w) _ (by rw [len]; exact hn)
    pos (by rw [len]; exact cap) (mass _ _ _ ha hb c).2
  rw [len] at q
  exact q
end Boundless.Curated.CS_H_CI_0089

namespace Boundless.Curated.CS_H_CI_0089
variable {n : Nat}

def readPair (d : Design) (r : Reply) : Bool → Rat :=
  match d,r.validation with
  | .joint, some (_,_,y) => y
  | _, _ => r.checked

def visit (d : Design) : (is : List (Fin n)) → Rat → Plan n is.length
  | [], z => .stop (z/n)
  | i::is, z => .ask i fun r =>
      visit d is (z+(readPair d r true - readPair d r false))

theorem visits (w : World n) (d : Design) (is : List (Fin n)) (z : Rat) :
    run w d (visit d is z) =
    (z+(is.map (fun i => checkedArms w d i true-checkedArms w d i false)).sum)/n := by
  induction is generalizing z with
  | nil => simp [visit,run]; grind
  | cons i is ih =>
    have e : readPair d (answer w d i) = checkedArms w d i := by cases d <;> rfl
    rw [visit,run,ih,e,List.map_cons,List.sum_cons]
    grind

def censusPlan (n : Nat) (d : Design) : Estimator n n :=
  ⟨1,by decide,fun _ _ => cast (congrArg (Plan n) (List.length_finRange (n:=n))) (visit d (List.finRange n) 0)⟩

theorem transport {a b : Nat} (h : a=b) (w : World n) (d : Design) (p : Plan n a) :
    run w d (cast (congrArg (Plan n) h) p) = run w d p := by cases h; rfl

theorem censusRisk (w : World n) (d : Design) :
    risk d (censusPlan n d) w = (avg (checkedArms w d)-effect w)^2 := by
  have z (j : Fin (censusPlan n d).seeds) :
      run w d ((censusPlan n d).choose w.toPanel j) = avg (checkedArms w d) := by
    have e := transport ((List.length_finRange (n:=n))) w d (visit d (List.finRange n) 0)
    rw [visits] at e
    simp only [avg,total]
    unfold censusPlan
    simp only
    rw [e]
    grind
  unfold risk
  simp only [z,total]
  change ((List.finRange 1).map (fun _ => (avg (checkedArms w d)-effect w)^2)).sum / (1:Rat) = _
  rw [show List.finRange 1 = [0] by decide]
  simp
  grind

theorem jointExact (w : World n) : risk .joint (censusPlan n .joint) w = 0 := by
  rw [censusRisk]
  unfold avg checkedArms effect
  grind
end Boundless.Curated.CS_H_CI_0089

namespace Boundless.Curated.CS_H_CI_0089.Seed
variable {α : Type}

def copies (xs : List α) : Nat → List α
  | 0 => []
  | r+1 => xs ++ copies xs r

theorem size (xs : List α) (r : Nat) : (copies xs r).length = r*xs.length := by
  induction r with
  | zero => simp [copies]
  | succ r ih => simp [copies,ih,Nat.succ_mul,Nat.add_comm]

theorem copiesSum (xs : List α) (r : Nat) (f : α → Rat) :
    ((copies xs r).map f).sum = (r:Rat)*(xs.map f).sum := by
  induction r with
  | zero => simp [copies]
  | succ r ih => simp [copies,ih]; grind

def draws : List α → Nat → List (List α)
  | [],_ => [[]]
  | i::xs,m => copies ((draws xs (m-1)).map (i :: ·)) m ++
      copies (draws xs m) (xs.length+1-m)

def count : Nat → Nat
  | 0 => 1
  | n+1 => (n+1)*count n

theorem countPos (n : Nat) : 0<count n := by
  induction n with
  | zero => decide
  | succ n ih => exact Nat.mul_pos (by omega) ih

theorem card (xs : List α) (m : Nat) (h : m≤xs.length) :
    (draws xs m).length = count xs.length := by
  induction xs generalizing m with
  | nil => rfl
  | cons i xs ih =>
    rw [draws,List.length_append,size,size,List.length_map,List.length_cons,count]
    simp only [List.length_cons] at h
    rw [ih (m-1) (by omega)]
    by_cases e : m≤xs.length
    · rw [ih m e,← Nat.add_mul]; congr 1; omega
    · rw [show xs.length+1-m=0 by omega,Nat.zero_mul,Nat.add_zero,
          show m=xs.length+1 by omega]

theorem short (xs : List α) (m : Nat) (ys : List α) (e : ys ∈ draws xs m) :
    ys.length ≤ m := by
  have sub {ys : List α} (l : List (List α)) (r : Nat) (h : ys ∈ copies l r) : ys ∈ l := by
    induction r with
    | zero => simp [copies] at h
    | succ r ih => simp [copies] at h; exact h.elim id ih
  induction xs generalizing m ys with
  | nil => simp [draws] at e; simp [e]
  | cons i xs ih =>
    rw [draws,List.mem_append] at e
    rcases e with a|b
    · have p : m≠0 := by intro z; simp [z,copies] at a
      obtain ⟨l,t,rfl⟩ := List.mem_map.mp (sub _ _ a)
      have := ih (m-1) l t
      simp; omega
    · exact ih m ys (sub _ _ b)

def err (f : α → Rat) (z : Rat) (l : List α) := (z+(l.map f).sum)^2

theorem combine (n c a b m : Rat) (pos : 0<n) :
    m*(c*a)+(n-m)*(c*b) = n*c*((m*a+(n-m)*b)/n) := by
  have := Rat.div_mul_cancel (a:=m*a+(n-m)*b) (show n≠0 by grind)
  grind

theorem moment (xs : List α) (f : α → Rat) (z : Rat) (m : Nat) (h : m≤xs.length) :
    ((draws xs m).map (err f z)).sum =
    (count xs.length:Rat)*Sampling.loss (xs.map f) m z := by
  induction xs generalizing m z with
  | nil => simp [draws,err,count,Sampling.loss]; grind
  | cons i xs ih =>
    simp only [List.length_cons] at h
    have take :
        (m:Rat)*((((draws xs (m-1)).map (i :: ·)).map (err f z)).sum) =
        (m:Rat)*((count xs.length:Rat)*Sampling.loss (xs.map f) ((m:Rat)-1) (z+f i)) := by
      cases m with
      | zero => simp
      | succ m =>
        have eq : err f z ∘ (i :: ·) = err f (z+f i) := by
          funext l
          simp [err]
          grind
        rw [List.map_map,eq,Nat.succ_sub_one,ih _ _ (by omega)]
        simp
        rw [show (m:Rat)+1-1=m by grind]
    have skip :
        ((xs.length+1-m:Nat):Rat)*((draws xs m).map (err f z)).sum =
        ((xs.length:Rat)+1-m)*((count xs.length:Rat)*Sampling.loss (xs.map f) m z) := by
      by_cases u : m≤xs.length
      · rw [ih _ m u]
        have e : ((xs.length+1-m:Nat):Rat)+(m:Rat)=(xs.length:Rat)+1 := by
          rw [← Rat.natCast_add,Nat.sub_add_cancel h]
          simp
        grind
      · rw [show m=xs.length+1 by omega]
        simp
        grind
    rw [draws,List.map_append,List.sum_append,copiesSum,copiesSum,take,skip,
        List.length_cons,count,List.map_cons,Sampling.loss,List.length_map,Rat.natCast_mul]
    simp
    apply combine
    grind

variable {n m : Nat}

def collect (p : Panel n) (d : Design) (den : Rat) :
    (k : Nat) → List (Fin n) → Rat → Plan n k
  | 0,_,z => .stop (z/den)
  | _+1,[],z => .stop (z/den)
  | k+1,i::is,z => .ask i fun r =>
      collect p d den k is (z+((readPair d r true-readPair d r false)-
        (p.label i true-p.label i false)))

theorem result (w : World n) (d : Design) (den : Rat) (k : Nat)
    (is : List (Fin n)) (z : Rat) (h : is.length ≤ k) :
    run w d (collect w.toPanel d den k is z) =
      (z+(is.map (delta (checkedArms w d) w.label)).sum)/den := by
  induction k generalizing is z with
  | zero =>
    have e : is=[] := by simpa using h
    subst is
    simp [collect,run]
    grind
  | succ k ih =>
    cases is with
    | nil => simp [collect,run]; grind
    | cons i is =>
      have e : readPair d (answer w d i) = checkedArms w d i := by cases d <;> rfl
      rw [collect,run,ih _ _ (by simpa using h),e,List.map_cons,List.sum_cons]
      unfold delta
      grind

def policy (n m : Nat) (h : m≤n) (d : Design) : Estimator n m :=
  let deck := draws (List.finRange n) m
  ⟨deck.length,by
    unfold deck
    rw [card _ _ (by simpa using h)]
    exact countPos _,fun p j => collect p d m m (deck.get j) ((m:Rat)*avg p.label)⟩

theorem getMap (l : List α) (f : α → Rat) :
    total (fun i => f (l.get i)) = (l.map f).sum := by
  unfold total
  congr 1
  apply List.ext_getElem
  · simp
  · intro i h₁ h₂
    rw [List.getElem_map,List.getElem_map,List.getElem_finRange]
    rfl

theorem translate (w : World n) (d : Design) (u : Rat) :
    u * (avg (checkedArms w d)-effect w) -
    u * (diffs (checkedArms w d) w.label).sum / (diffs (checkedArms w d) w.label).length =
    u*avg w.label-u*effect w := by
  rw [sumDelta]
  simp only [avg,diffs,List.length_map,List.length_finRange,Rat.div_def]
  grind

theorem scale (x t u y : Rat) (nz : u ≠ 0) :
    ((u*x+t)/u-y)^2 = (u*x-u*y+t)^2/u^2 := by
  have e := Rat.div_mul_cancel (a:=u*x+t) nz
  have v : ((u*x+t)/u-y)*u=u*x-u*y+t := by grind
  rw [← v]
  grind

theorem divSum (xs : List α) (f : α → Rat) (r : Rat) :
    (xs.map (fun l => f l/r)).sum = (xs.map f).sum/r := by
  induction xs with
  | nil => simp [Rat.div_def]
  | cons i xs ih =>
    rw [List.map_cons,List.sum_cons,List.map_cons,List.sum_cons,ih]
    simp only [Rat.div_def]
    grind

theorem actualRisk (w : World n) (d : Design) (h : m≤n) (pos : 0<m) :
    risk d (policy n m h d) w =
      Sampling.mse (diffs (checkedArms w d) w.label) m (avg (checkedArms w d)-effect w) := by
  let is := List.finRange n
  let deck := draws is m
  let f := delta (checkedArms w d) w.label
  let z := (m:Rat)*avg w.label-(m:Rat)*effect w
  have len : m≤is.length := by simpa [is] using h
  have nz : (m:Rat)≠0 := by have := Rat.natCast_pos.mpr pos; grind
  have c : (count is.length:Rat)≠0 := by have := Rat.natCast_pos.mpr (countPos is.length); grind
  have point (j : Fin deck.length) :
      (run w d ((policy n m h d).choose w.toPanel j)-effect w)^2 =
      err f z (deck.get j)/(m:Rat)^2 := by
    change (run w d (collect w.toPanel d m m (deck.get j) ((m:Rat)*avg w.label))-effect w)^2 = _
    rw [result _ _ _ _ _ _ (short is m _ (deck.get_mem j)),scale _ _ _ _ nz]
    rfl
  unfold risk
  change total (fun j : Fin deck.length => (run w d ((policy n m h d).choose w.toPanel j)-effect w)^2) /
    (deck.length:Rat) = _
  simp only [point]
  rw [getMap deck (fun l => err f z l/(m:Rat)^2),divSum deck (err f z)]
  unfold deck
  rw [moment is f z m len,card is m len]
  unfold Sampling.mse
  rw [translate]
  change ((count is.length:Rat)*Sampling.loss (is.map f) m z / (m:Rat)^2) /
    (count is.length:Rat) = Sampling.loss (is.map f) m z / (m:Rat)^2
  grind
end Boundless.Curated.CS_H_CI_0089.Seed

namespace Boundless.Curated.CS_H_CI_0089.UpperBound

theorem cancel {x y z : Rat} (p : 0<z) (h : z*x≤z*y) : x≤y := by
  by_cases q : y < x
  · have := Rat.mul_lt_mul_of_pos_left q p
    grind
  · grind

theorem scale {x y z : Rat} (p : 0≤z) (h : x≤y) : z*x≤z*y := by
  have := Rat.mul_nonneg p (show 0≤y-x by grind)
  grind

theorem scaledRate (n m b : Rat) (hn : 0<n) (hm : 0≤m) (hb : 0≤b) :
    n^2*(n+m*b)*((b/n)^2*(1-m/n)/(1+m*b/n))=b^2*(n-m) := by
  have nz : n≠0 := by grind
  have a := Rat.div_mul_cancel (a:=m*b) nz
  have c := Rat.div_mul_cancel (a:=m) nz
  have d := Rat.div_mul_cancel (a:=b) nz
  have e : (1+m*b/n)*n=n+m*b := by grind
  have f := Rat.mul_nonneg hm hb
  have t := Rat.div_mul_cancel (a:=(b/n)^2*(1-m/n)) (show 1+m*b/n≠0 by grind)
  calc
    _ = (n*(b/n))^2*(n*(1-m/n)) := by
      rw [← e]
      generalize b/n = u, m/n = v, m*b/n = w at *
      grind
    _ = _ := by rw [Rat.mul_comm n (b/n),d,show n*(1-m/n)=n-m by grind]

theorem small (n m b x r : Rat) (hn : 0<n) (hm : 0≤m) (hb : 0≤b)
    (id : n^2*(n+m*b)*r=b^2*(n-m)) (a : n^2*x^2 ≤ 4*b^2)
    (c : b=0 ∨ n+m*b ≤ 5*(n-m)) : x^2 ≤ 20*r := by
  have u := Rat.mul_nonneg hm hb
  have v : 0<n+m*b := by grind
  have z : 0<n^2 := by have := Rat.mul_pos hn hn; grind
  apply cancel (Rat.mul_pos z v)
  have t := scale (show 0≤n+m*b by grind) a
  rcases c with e|e
  · subst b; grind
  · have := scale (Sampling.nonnegSq b) e
    grind

theorem large (n m b x r : Rat) (hn : 2≤n) (hm : 0<m) (hb : 1≤b) (cap : m≤n)
    (id : n^2*(n+m*b)*r=b^2*(n-m)) (a : n^2*(n-1)*m*x ≤ (n-m)*n*(4*b))
    (c : 5*(n-m)<n+m*b) : x ≤ 20*r := by
  have t := scale (show 0≤m by grind) hb
  have f : 2*(n+m*b) ≤ 5*(m*b) := by grind
  have u := scale (show 0≤n by grind) f
  have v := scale (show 0≤m*b by grind) (show n≤2*(n-1) by grind)
  have e : n*(n+m*b) ≤ 5*(n-1)*m*b := by grind
  have l := scale (Rat.mul_nonneg (show 0≤n-m by grind) (show 0≤b by grind)) e
  have z : 0<n^2 := by have := Rat.mul_pos (show 0<n by grind) (show 0<n by grind); grind
  have p : 0<n+m*b := by grind
  have q := scale (show 0≤n+m*b by grind) a
  apply cancel (Rat.mul_pos (Rat.mul_pos (Rat.mul_pos z (show 0<n-1 by grind)) hm) p)
  have := congrArg (fun y => 20*(n-1)*m*y) id
  grind

variable {n m G H A : Nat}
theorem scaledMean (a b : Arms n) (r : Rat) (ha : bounded a) (hb : bounded b)
    (c : controlled a b r) (pos : 0<(n:Rat)) :
    (n:Rat)^2*(avg b-avg a)^2 ≤ 4*r^2 := by
  obtain ⟨l,u⟩ := signed a b r ha hb c
  have k := Rat.mul_nonneg (show 0 ≤ 2*r+(diffs a b).sum by grind)
    (show 0 ≤ 2*r-(diffs a b).sum by grind)
  have eq : (avg b-avg a)*n = -(diffs a b).sum := by
    rw [sumDelta]
    unfold avg
    have div (x : Rat) := Rat.div_mul_cancel (a:=x) (show (n:Rat) ≠ 0 by grind)
    have := div (total (fun i => a i true-a i false))
    have := div (total (fun i => b i true-b i false))
    grind
  calc
    _ = ((avg b-avg a)*n)^2 := by grind
    _ ≤ _ := by rw [eq]; grind

def plain (n m : Nat) : Estimator n m := ⟨1,by decide,fun p _ => .stop (avg p.label)⟩

theorem plainRisk (w : World n) :
    risk .annotation (plain n m) w = (avg w.label-effect w)^2 ∧
    risk .joint (plain n m) w = (avg w.label-effect w)^2 := by
  simp only [risk,plain,total,run,show List.finRange 1 = [0] by decide,List.map_cons,
    List.map_nil,List.sum_cons,List.sum_nil]
  simp
  grind

theorem bias (w : World n) (h : admissible w G H A) (pos : 0<(n:Rat)) :
    (avg (rendered w)-effect w)^2 ≤ 4*(((G:Rat)+H)/n)^2 := by
  have a := scaledMean _ _ _ (access w h .joint).1 (access w h .annotation).1
    (representations w h) pos
  have p : 0<(n:Rat)^2 := by have := Rat.mul_pos pos pos; grind
  apply cancel p
  have e := Rat.div_mul_cancel (a:=(G:Rat)+H) (show (n:Rat)≠0 by grind)
  change (n:Rat)^2*(avg (rendered w)-avg (gold w))^2 ≤ _
  have eq : (n:Rat)^2*(4*(((G:Rat)+H)/n)^2) = 4*(((G:Rat)+H)/n*n)^2 := by grind
  rw [eq,e]
  exact a

theorem upper (d : Design) (b : Nat) (y : Rat) (hn : 2≤n) (hm : m≤n)
    (budget : allowance G H A d = b)
    (biasBound : ∀ w : World n, admissible w G H A →
      (avg (checkedArms w d)-effect w)^2 ≤ 4*y) :
    ∃ e : Estimator n m, ∀ w : World n, admissible w G H A →
      risk d e w ≤ 24*(y+auditRate n m b) := by
  have two : 2≤(n:Rat) := by simpa using (Rat.natCast_le_natCast.mpr hn)
  have pos : 0<(n:Rat) := by grind
  have pm : 0≤(m:Rat) := by grind
  have pb : 0≤(b:Rat) := by grind
  have cap := Rat.natCast_le_natCast.mpr hm
  have id : (n:Rat)^2*(n+(m:Rat)*b)*auditRate n m b=(b:Rat)^2*(n-(m:Rat)) :=
    scaledRate _ _ _ pos pm pb
  by_cases c : (b:Rat)=0 ∨ (n:Rat)+m*b ≤ 5*(n-(m:Rat))
  · refine ⟨plain n m,?_⟩
    intro w hw
    obtain ⟨ha,hb,h⟩ := access w hw d
    rw [budget] at h
    have a := scaledMean _ _ _ ha hb h pos
    have s := small _ _ _ _ _ pos pm pb id a c
    have k := Sampling.baseline _ _ _ _ (biasBound w hw) s
    have r : risk d (plain n m) w = (avg w.label-effect w)^2 := by
      cases d
      · exact (plainRisk w).1
      · exact (plainRisk w).2
    rw [r]
    rw [show avg (checkedArms w d)-effect w+(avg w.label-avg (checkedArms w d)) =
      avg w.label-effect w by grind] at k
    exact k
  · have mb : 0<m := by
      by_cases h : m=0
      · subst m; simp at c; grind
      · omega
    have bb : 1≤b := by
      by_cases h : b=0
      · subst b; simp at c
      · omega
    have lb : 1≤(b:Rat) := by simpa using Rat.natCast_le_natCast.mpr bb
    have mp := Rat.natCast_pos.mpr mb
    refine ⟨Seed.policy n m hm d,?_⟩
    intro w hw
    rw [Seed.actualRisk w d hm mb]
    have u := (auditEnvelope w hw d hn m mp cap).2
    rw [budget] at u
    have err := large _ _ _ _ _ two mp lb cap id u (by grind)
    have nn : 0≤auditRate n m b := by
      have t := Rat.mul_nonneg pm pb
      have z := Rat.mul_pos (Rat.mul_pos pos pos) (show 0<(n:Rat)+m*b by grind)
      have l := Rat.mul_nonneg (Sampling.nonnegSq (b:Rat)) (show 0≤(n:Rat)-m by grind)
      apply cancel z
      grind
    exact Sampling.corrected _ _ _ _ (biasBound w hw) err nn

theorem both (n m G H A : Nat) (hn : 2≤n) (hm : m≤n) :
    (∃ e : Estimator n m, ∀ w : World n, admissible w G H A →
      risk .joint e w ≤ 24*auditRate n m (G+H+A)) ∧
    (∃ e : Estimator n m, ∀ w : World n, admissible w G H A →
      risk .annotation e w ≤ 24*((((G:Rat)+H)/n)^2 + auditRate n m A)) := by
  constructor
  · have q := upper (G:=G) (H:=H) (A:=A) .joint (G+H+A) 0 hn hm
      (by simp [allowance]) (by
        intro w _
        change (avg (gold w)-avg (gold w))^2 ≤ 4*0
        grind)
    rw [show (0:Rat)+auditRate n m (G+H+A)=auditRate n m (G+H+A) by grind] at q
    exact q
  · exact upper .annotation A _ hn hm rfl
      (fun w h => bias w h (Rat.natCast_pos.mpr (by omega)))
end Boundless.Curated.CS_H_CI_0089.UpperBound

namespace Boundless.Curated.CS_H_CI_0089
variable {n m : Nat}

theorem constant (n : Nat) (x : Rat) :
    total (fun _ : Fin n => x) = (n : Rat)*x := by
  have aux (l : List (Fin n)) : (l.map (fun _ => x)).sum = (l.length : Rat)*x := by
    induction l with
    | nil => simp
    | cons a l ih =>
      rw [List.map_cons,List.sum_cons,List.length_cons,ih]
      simp
      grind
  unfold total
  rw [aux,List.length_finRange]

def surface (x y : Rat) := if x+y ≤ 1 then 0 else x+y-1

def witness (n : Nat) (g h : Rat) (active : Bool) : World n where
  text _ t := if t then "edit" else "base"
  g s := if s="edit" then 1-g else 0
  h _ := g
  label _ _ := 0
  feature s := if s="edit" then (if active then 1 else 1-g) else 0
  background _ := if active then g+h else g
  response _ := surface

theorem obsZero (g h : Rat) (b : Bool) (i : Fin n) (t : Bool)
    (u : g ≤ 1) : rendered (witness n g h b) i t = 0 := by
  cases t <;> simp [rendered,witness,surface,show "base" ≠ "edit" by decide] <;> grind

theorem feasible (g h : Rat) (b : Bool) (G H A : Nat)
    (l : 0 ≤ g) (r : 0 ≤ h) (u : g+h ≤ 1)
    (xg : (n:Rat)*g = G) (xh : (n:Rat)*h = H) :
    admissible (witness n g h b) G H A := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · simp only [witness,unitRange,surface]
    grind
  · simp only [witness,unitRange,dist,surface]
    grind
  · intro i
    simp [witness,show "base" ≠ "edit" by decide]
  · intro i t
    cases t <;> cases b <;> simp [witness,unitRange,show "base" ≠ "edit" by decide] <;> grind
  · intro t
    cases t <;> cases b <;>
      simp only [witness,constant] <;>
      simp [dist,show "base" ≠ "edit" by decide] <;> grind
  · cases b <;> simp only [witness,constant] <;> unfold dist <;> grind
  · intro t
    have z : ∀ i : Fin n, rendered (witness n g h b) i t = 0 := fun i => obsZero g h b i t (by grind)
    simp only [z]
    simp [witness,constant,dist]
    grind

theorem same (g h : Rat) (p : Plan n m) :
    run (witness n g h true) .annotation p = run (witness n g h false) .annotation p := by
  induction p with
  | stop => rfl
  | ask i next ih =>
    rw [run,run]
    exact ih _

theorem truth (g h : Rat) (b : Bool) (l : 0 ≤ g) (r : 0 ≤ h)
    (u : g+h ≤ 1) (p : (n:Rat) ≠ 0) :
    effect (witness n g h b) = if b then g+h else 0 := by
  have y (i : Fin n) : gold (witness n g h b) i true - gold (witness n g h b) i false =
      if b then g+h else 0 := by
    cases b <;> simp [gold,witness,surface,show "base" ≠ "edit" by decide] <;> grind
  unfold effect
  simp only [y,constant]
  grind

theorem pairLoss (l : List (Fin n)) (f : Fin n → Rat) (d : Rat) :
    (l.length:Rat)*d^2 ≤ 2*((l.map (fun i => (f i-d)^2)).sum +
      (l.map (fun i => (f i-0)^2)).sum) := by
  induction l with
  | nil => simp; grind
  | cons a l ih =>
    simp only [List.length_cons,List.map_cons,List.sum_cons]
    have z : 0 ≤ (2*f a-d)*(2*f a-d) := by
      rcases (Rat.le_total : 0 ≤ 2*f a-d ∨ 2*f a-d ≤ 0) with h|h
      · exact Rat.mul_nonneg h h
      · have s := Rat.mul_nonneg (show 0 ≤ -(2*f a-d) by grind) (show 0 ≤ -(2*f a-d) by grind)
        grind
    simp
    grind

theorem compare (x y z : Rat) (pos : 0 < z) (h : z*x ≤ z*y) : x ≤ y := by
  by_cases q : y < x
  · have := Rat.mul_lt_mul_of_pos_left q pos
    grind
  · grind

theorem averages (a b d s : Rat) (pos : 0<s) (h : s*d^2 ≤ 2*(a+b)) :
    d^2/4 ≤ a/s ∨ d^2/4 ≤ b/s := by
  have ha := Rat.div_mul_cancel (a := a) (show s ≠ 0 by grind)
  have hb := Rat.div_mul_cancel (a := b) (show s ≠ 0 by grind)
  have hs : d^2 ≤ 2*(a/s+b/s) := by
    apply compare _ _ _ pos
    grind
  have h4 := Rat.div_mul_cancel (a := d^2) (show (4:Rat) ≠ 0 by decide)
  grind

theorem floorBound (e : Estimator n m) (G H A : Nat)
    (hn : 2 ≤ n) (cap : G+H+A ≤ n) :
    ∃ w : World n, admissible w G H A ∧
      (((G:Rat)+H)/n)^2 / 4 ≤ risk .annotation e w := by
  let g := (G:Rat)/n
  let h := (H:Rat)/n
  have pos : 0<(n:Rat) := Rat.natCast_pos.mpr (by omega)
  have nz : (n:Rat) ≠ 0 := by grind
  have xg : (n:Rat)*g=G := by unfold g; rw [Rat.mul_comm,Rat.div_mul_cancel nz]
  have xh : (n:Rat)*h=H := by unfold h; rw [Rat.mul_comm,Rat.div_mul_cancel nz]
  have l : 0 ≤ g := by apply compare _ _ _ pos; grind
  have r : 0 ≤ h := by apply compare _ _ _ pos; grind
  have u : g+h ≤ 1 := by
    apply compare _ _ _ pos
    have v : (G:Rat)+H ≤ (n:Rat) := by exact_mod_cast (show G+H ≤ n by omega)
    grind
  have add : ((G:Rat)+H)/n = g+h := by unfold g h; grind
  rw [add]
  let f := fun j => run (witness n g h false) .annotation
    (e.choose (witness n g h false).toPanel j)
  have key (b : Bool) : risk .annotation e (witness n g h b) =
      total (fun j => (f j - (if b then g+h else 0))^2) / (e.seeds:Rat) := by
    unfold risk
    rw [truth g h b l r u nz]
    cases b
    · rfl
    · simp only [same]
      rfl
  have t := pairLoss (List.finRange e.seeds) f (g+h)
  rw [List.length_finRange] at t
  rcases averages _ _ _ _ (Rat.natCast_pos.mpr e.positive) t with lhs|rhs
  · exact ⟨_,feasible g h true G H A l r u xg xh,by rw [key]; exact lhs⟩
  · exact ⟨_,feasible g h false G H A l r u xg xh,by rw [key]; exact rhs⟩
end Boundless.Curated.CS_H_CI_0089

-- Bin Huang (@benny108) with OpenAI Codex. Reduction to hidden bit means.
namespace Boundless.Curated.CS_H_CI_0089.Hidden

variable {n m G H A : Nat}
inductive Source where
  | feat | back | ann

def budget (s : Source) (G H A : Nat) :=
  match s with
  | .feat => G
  | .back => H
  | .ann => A

def bit (b : Bool) : Rat := if b then 1 else 0
def code (i : Fin n) (t : Bool) :=
  String.ofList (List.replicate (2*i.val+t.toNat) 'a')
def index (v : Fin n → Bool) (x : String) : Bool :=
  if h : x.length/2 < n then v ⟨x.length/2,h⟩ else false
def arm (x : String) : Bool := x.length % 2 == 1

theorem decode (v : Fin n → Bool) (i : Fin n) (t : Bool) :
    index v (code i t) = v i := by
  have e : (code i t).length / 2 = i.val := by
    cases t <;> simp [code] <;> omega
  simp [index,e,i.isLt]

theorem parity (i : Fin n) (t : Bool) : arm (code i t)=t := by
  cases t <;> simp [arm,code] <;> omega

def pub (n : Nat) (s : Source) : Panel n where
  text := code
  g x := match s with
    | .feat => 0
    | _ => bit (arm x)
  h _ := 0
  label _ _ := 0

def fx (s : Source) (b t : Bool) : Rat :=
  match s with
  | .feat => bit (b && t)
  | _ => bit t

def bg (s : Source) (b : Bool) : Rat :=
  match s with
  | .back => bit b
  | _ => 0

def surf (s : Source) (b : Bool) (x y : Rat) : Rat :=
  match s with
  | .feat => x
  | .back => if x+y ≤ 1 then 0 else x+y-1
  | .ann => if b then x else 0

def model (s : Source) (v : Fin n → Bool) : World n where
  toPanel := pub n s
  feature x := fx s (index v x) (arm x)
  background x := bg s (index v x)
  response i := surf s (v i)

theorem truth (s : Source) (v : Fin n → Bool) (i : Fin n) (t : Bool) :
    gold (model s v) i t = bit (v i && t) := by
  simp only [gold,model,pub,decode,parity]
  cases s <;> cases v i <;> cases t <;> decide +kernel

theorem checkVal (s : Source) (v : Fin n → Bool) (i : Fin n) (t : Bool) :
    rendered (model s v) i t = match s with
      | .ann => bit (v i && t)
      | _ => 0 := by
  simp only [rendered,model,pub,parity]
  cases s <;> cases v i <;> cases t <;> decide +kernel

theorem target (s : Source) (v : Fin n → Bool) :
    effect (model s v) = total (fun i => bit (v i)) / n := by
  unfold effect
  simp only [truth,Bool.and_true,Bool.and_false]
  have e (b : Bool) : bit b - bit false = bit b := by cases b <;> decide +kernel
  simp only [e]

theorem zero (n : Nat) : total (fun _ : Fin n => (0:Rat)) = 0 := by
  unfold total
  induction List.finRange n <;> simp_all <;> grind

def featcost (s : Source) (b t : Bool) : Rat :=
  match s with
  | .feat => if t then bit b else 0
  | _ => 0

def anncost (s : Source) (b t : Bool) : Rat :=
  match s with
  | .ann => if t then bit b else 0
  | _ => 0

theorem feasible (s : Source) (v : Fin n → Bool)
    (cap : total (fun i => bit (v i)) ≤ (budget s G H A : Rat)) :
    admissible (model s v) G H A := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · intro i x y u r
    simp only [model,surf,unitRange] at *
    cases s <;> grind
  · intro i x y u z hx hy hu hz
    simp only [model,surf,unitRange,dist] at *
    cases s <;> grind
  · intro i
    have e : code i false ≠ code i true := by
      intro h
      have := congrArg arm h
      simp [parity] at this
    simp [model,pub,decode,e]
  · intro i t
    simp only [model,pub,decode,parity]
    unfold unitRange
    cases s <;> cases t <;> cases v i <;> decide +kernel
  · intro t
    have e (i : Fin n) : dist ((model s v).feature ((model s v).text i t))
        ((model s v).g ((model s v).text i t)) =
        featcost s (v i) t := by
      simp only [model,pub,decode,parity]
      cases s <;> cases t <;> cases v i <;> decide +kernel
    simp only [e]
    cases s <;> cases t <;> simp [budget,featcost,zero] at * <;> grind
  · have e (i : Fin n) : dist ((model s v).background ((model s v).text i false))
        ((model s v).h ((model s v).text i false)) = bg s (v i) := by
      simp only [model,pub,decode]
      cases s <;> cases v i <;> decide +kernel
    simp only [e]
    cases s <;> simp [budget,bg,zero] at * <;> grind
  · intro t
    have e (i : Fin n) : dist (rendered (model s v) i t) ((model s v).label i t) =
        anncost s (v i) t := by
      rw [checkVal]
      simp only [model,pub]
      cases s <;> cases t <;> cases v i <;> decide +kernel
    simp only [e]
    cases s <;> cases t <;> simp [budget,anncost,zero] at * <;> grind

def localReply (s : Source) (d : Design) (b : Bool) : Reply :=
  ⟨fun t => match s with
      | .ann => bit (b && t)
      | _ => 0,
    match d with
    | .annotation => none
    | .joint => some (fx s b, bg s b, fun t => bit (b && t))⟩

theorem localInfo (s : Source) (d : Design) (v : Fin n → Bool) (i : Fin n) :
    answer (model s v) d i = localReply s d (v i) := by
  have a : rendered (model s v) i = (localReply s d (v i)).checked := by
    funext t
    rw [checkVal]
    rfl
  have e : gold (model s v) i = fun t => bit (v i && t) := funext (truth s v i)
  unfold answer
  rw [a,e]
  cases d <;> simp only [model,pub,decode,parity,localReply]

inductive Reader (n : Nat) : Nat → Type where
  | stop {m : Nat} : Rat → Reader n m
  | ask {m : Nat} : Fin n → (Bool → Reader n m) → Reader n (m+1)

def read (v : Fin n → Bool) : {m : Nat} → Reader n m → Rat
  | _, .stop z => z
  | _, .ask i f => read v (f (v i))

def reduce (s : Source) (d : Design) : {m : Nat} → Plan n m → Reader n m
  | _, .stop z => .stop z
  | _, .ask i f => .ask i (fun b => reduce s d (f (localReply s d b)))

theorem simulate (s : Source) (d : Design) (v : Fin n → Bool) (p : Plan n m) :
    run (model s v) d p = read v (reduce s d p) := by
  induction p with
  | stop => rfl
  | ask i f ih => rw [run,localInfo,reduce,read,ih]

def meanLoss {k : Nat} (f : Fin k → Reader n m) (v : Fin n → Bool) :=
  total (fun j => (read v (f j) - total (fun i => bit (v i))/n)^2) / (k:Rat)

def Hard (n m b : Nat) (r : Rat) :=
  ∀ k : Nat, 0<k → ∀ f : Fin k → Reader n m,
    ∃ v : Fin n → Bool, total (fun i => bit (v i)) ≤ (b:Rat) ∧ r ≤ meanLoss f v

theorem liftRisk (s : Source) (d : Design) (e : Estimator n m) (v : Fin n → Bool) :
    risk d e (model s v) =
      meanLoss (fun j => reduce s d (e.choose (pub n s) j)) v := by
  unfold risk meanLoss
  simp only [simulate,target]
  rfl

theorem transfer (s : Source) (d : Design) (r : Rat)
    (hard : Hard n m (budget s G H A) r) (e : Estimator n m) :
    ∃ w : World n, admissible w G H A ∧ r ≤ risk d e w := by
  obtain ⟨v,hv,lo⟩ := hard e.seeds e.positive
    (fun j => reduce s d (e.choose (pub n s) j))
  exact ⟨model s v, feasible s v hv, by rw [liftRisk]; exact lo⟩
end Boundless.Curated.CS_H_CI_0089.Hidden

namespace Boundless.Curated.CS_H_CI_0089.Hidden
open UpperBound

theorem ratio (n m b B r R : Rat) (pos : 0<n) (pm : 0≤m) (cap : m≤n)
    (pb : 0≤b) (le : b≤B) (hi : B≤3*b)
    (e : n^2*(n+m*b)*r=b^2*(n-m)) (f : n^2*(n+m*B)*R=B^2*(n-m)) :
    R ≤ 9*r := by
  have u := scale pm le
  have v := Rat.mul_nonneg pm pb
  have z : 0<n^2 := by have := Rat.mul_pos pos pos; grind
  have p := Rat.mul_pos z (show 0<n+m*b by grind)
  have nr : 0≤r := by
    apply cancel p
    have := Rat.mul_nonneg (Sampling.nonnegSq b) (show 0≤n-m by grind)
    grind
  have k := scale (Rat.mul_nonneg (show 0≤n^2 by grind) nr) u
  have t := Rat.mul_nonneg (show 0≤3*b-B by grind) (show 0≤3*b+B by grind)
  have l := scale (show 0≤n-m by grind) (show B^2≤9*b^2 by grind)
  apply cancel (Rat.mul_pos z (show 0<n+m*B by grind))
  grind

def BitClaim : Prop :=
  ∀ n m b : Nat, 2≤n → m≤n → b≤n → Hard n m b (auditRate n m b / 12)

theorem main (bits : BitClaim) : OpenProblem := by
  refine ⟨1/108,24,by decide +kernel,by decide +kernel,?_⟩
  intro n m G H A hn hm cap
  obtain ⟨j,a⟩ := both n m G H A hn hm
  refine ⟨⟨j,?_⟩,⟨a,?_⟩⟩
  · intro e
    have pick : ∃ s : Source, budget s G H A ≤ G+H+A ∧ G+H+A ≤ 3*budget s G H A := by
      by_cases x : G+H+A ≤ 3*G
      · exact ⟨.feat,by simp [budget] <;> omega,x⟩
      by_cases y : G+H+A ≤ 3*H
      · exact ⟨.back,by simp [budget] <;> omega,y⟩
      exact ⟨.ann,by simp [budget] <;> omega,by simp [budget] <;> omega⟩
    obtain ⟨s,lo,hi⟩ := pick
    let b := budget s G H A
    obtain ⟨w,hw,h⟩ := transfer (G:=G) (H:=H) (A:=A) s .joint _
      (bits n m b hn hm (Nat.le_trans lo cap)) e
    have pn := Rat.natCast_pos.mpr (show 0<n by omega)
    have hh : ((G+H+A:Nat):Rat) ≤ 3*(b:Rat) := by
      have r := Rat.natCast_le_natCast.mpr hi
      rw [Rat.natCast_mul] at r
      exact r
    have q := ratio _ _ _ _ (auditRate n m b) (auditRate n m (G+H+A))
      pn (show 0≤(m:Rat) by grind) (Rat.natCast_le_natCast.mpr hm)
      (show 0≤(b:Rat) by grind) (Rat.natCast_le_natCast.mpr lo) hh
      (scaledRate _ _ _ pn (by grind) (by grind)) (scaledRate _ _ _ pn (by grind) (by grind))
    exact ⟨w,hw,by grind⟩
  · intro e
    obtain ⟨u,hu,q⟩ := floorBound e G H A hn cap
    obtain ⟨v,hv,r⟩ := transfer (G:=G) (H:=H) (A:=A) .ann .annotation _
      (bits n m A hn hm (by omega)) e
    have t := Sampling.nonnegSq (((G:Rat)+H)/n)
    by_cases z : risk .annotation e v ≤ risk .annotation e u
    · exact ⟨u,hu,by grind⟩
    · exact ⟨v,hv,by grind⟩
end Boundless.Curated.CS_H_CI_0089.Hidden

-- Unnormalized finite prior. l inert positions, r eligible positions,
-- and a,b positive predictive counts for eligible ones and zeros.
namespace Boundless.Curated.CS_H_CI_0089.Hidden
variable {n : Nat}
abbrev Bits (n : Nat) := Fin n → Bool

def put (v : Bits n) (i : Fin n) (x : Bool) : Bits n :=
  fun j => if j=i then x else v j

def urn (F : Bits n → Rat) : List (Fin n) → Bits n → Nat → Nat → Rat → Rat → Rat
  | [],v,_,_,_,_ => F v
  | i::xs,v,l,r,a,b =>
    l * urn F xs (put v i false) (l-1) r a b +
    (r:Rat)*a * urn F xs (put v i true) l (r-1) (a+1) b +
    (r:Rat)*b * urn F xs (put v i false) l (r-1) a (b+1)

theorem commute (v : Bits n) (i j : Fin n) (h : i≠j) (x y : Bool) :
    put (put v i x) j y = put (put v j y) i x := by
  funext k
  unfold put
  grind

theorem swap (F : Bits n → Rat) (i j : Fin n) (h : i≠j) (xs : List (Fin n))
    (v : Bits n) (l r : Nat) (a b : Rat) :
    urn F (i::j::xs) v l r a b = urn F (j::i::xs) v l r a b := by
  simp only [urn,commute v i j h]
  grind

theorem exchange (F : Bits n → Rat) {xs ys : List (Fin n)} (p : xs.Perm ys)
    (distinct : xs.Nodup) (v : Bits n) (l r : Nat) (a b : Rat) :
    urn F xs v l r a b = urn F ys v l r a b := by
  induction p generalizing v l r a b with
  | nil => rfl
  | cons i _ ih =>
    simp only [urn,ih (List.nodup_cons.mp distinct).2]
  | swap i j xs =>
    have h := (List.nodup_cons.mp distinct).1
    exact swap F _ _ (by grind) xs v l r a b
  | trans p _ ih jh => exact (ih distinct _ _ _ _ _).trans (jh (p.nodup_iff.mp distinct) _ _ _ _ _)

theorem restrict (F G : Bits n → Rat) (xs : List (Fin n)) (v : Bits n)
    (l r : Nat) (a b : Rat)
    (h : ∀ u : Bits n, (∀ i, i ∉ xs → u i=v i) → F u=G u) :
    urn F xs v l r a b = urn G xs v l r a b := by
  induction xs generalizing v l r a b with
  | nil => exact h v (by simp)
  | cons i xs ih =>
    have step (x : Bool) (l r : Nat) (a b : Rat) :
        urn F xs (put v i x) l r a b = urn G xs (put v i x) l r a b := by
      apply ih
      intro u hu
      apply h
      intro j hj
      rw [hu j (by grind)]
      unfold put
      grind
    simp only [urn,step]

-- Queries to an already known position may consume a fresh position and
-- ignore its value. Early stopping is handled by the same padding rule.
theorem pad {m : Nat} (p : Reader n (m+1)) (xs : List (Fin n))
    (v : Bits n) (nonempty : xs ≠ []) :
    ∃ i ∈ xs, ∃ next : Bool → Reader n m, ∀ u : Bits n,
      (∀ j, j ∉ xs → u j=v j) → read u p = read u (next (u i)) := by
  obtain ⟨j,hj⟩ := List.exists_mem_of_ne_nil xs nonempty
  cases p with
  | stop z => exact ⟨j,hj,fun _ => .stop z,fun _ _ => rfl⟩
  | ask i f =>
    by_cases e : i ∈ xs
    · exact ⟨i,e,f,fun _ _ => rfl⟩
    · refine ⟨j,hj,fun _ => f (v i),?_⟩
      intro u hu
      rw [read,hu i e]

def continuation (base : Nat → Nat → Rat → Rat → Rat) :
    Nat → Nat → Nat → Rat → Rat → Rat
  | 0,l,r,a,b => base l r a b
  | m+1,l,r,a,b =>
    l * continuation base m (l-1) r a b +
    (r:Rat)*a * continuation base m l (r-1) (a+1) b +
    (r:Rat)*b * continuation base m l (r-1) a (b+1)

theorem mulBound {x y z : Rat} (p : 0≤z) (h : x≤y) : z*x≤z*y := by
  have := Rat.mul_nonneg p (show 0≤y-x by grind)
  grind

theorem adaptive (F : Bits n → Rat → Rat) (base : Nat → Nat → Rat → Rat → Rat)
    (leaf : ∀ (xs : List (Fin n)) (v : Bits n) (l r : Nat) (a b z : Rat),
      xs.Nodup → xs.length=l+r → 0<a → 0<b →
      base l r a b ≤ urn (fun u => F u z) xs v l r a b)
    {m : Nat} (p : Reader n m) (xs : List (Fin n)) (v : Bits n)
    (l r : Nat) (a b : Rat) (nd : xs.Nodup) (len : xs.length=l+r)
    (cap : m≤xs.length) (pa : 0<a) (pb : 0<b) :
    continuation base m l r a b ≤ urn (fun u => F u (read u p)) xs v l r a b := by
  induction m generalizing xs v l r a b with
  | zero =>
    cases p with
    | stop z => exact leaf xs v l r a b z nd len pa pb
  | succ m ih =>
    obtain ⟨i,hi,f,hf⟩ := pad p xs v (by intro e; simp [e] at cap)
    let ys := xs.erase i
    have perm : xs.Perm (i::ys) := List.perm_cons_erase hi
    have sz := perm.length_eq
    rw [List.length_cons] at sz
    obtain ⟨fresh,unique⟩ := List.nodup_cons.mp (perm.nodup_iff.mp nd)
    have one (x : Bool) (L R : Nat) (A B : Rat) (size : ys.length=L+R)
        (ha : 0<A) (hb : 0<B) :
        continuation base m L R A B ≤
        urn (fun u => F u (read u p)) ys (put v i x) L R A B := by
      rw [restrict _ (fun u => F u (read u (f x))) _ _ _ _ _ _ ?_]
      · exact ih (f x) ys _ L R A B unique size (by omega) ha hb
      · intro u hu
        have eq : u i=x := by rw [hu i fresh]; simp [put]
        rw [hf u ?_,eq]
        intro j hj
        have nj : j ∉ i::ys := fun h => hj (perm.mem_iff.mpr h)
        rw [hu j (by grind)]
        unfold put
        grind
    rw [exchange _ perm nd,urn,continuation]
    have inert : (l:Rat)*continuation base m (l-1) r a b ≤
        (l:Rat)*urn (fun u => F u (read u p)) ys (put v i false) (l-1) r a b := by
      by_cases z : l=0
      · simp [z]
      · exact mulBound (by grind) (one false _ _ _ _ (by omega) pa pb)
    by_cases z : r=0
    · subst r; simp at inert ⊢; grind
    · have h1 := mulBound (Rat.mul_nonneg (show 0≤(r:Rat) by grind) (show 0≤a by grind))
        (one true l (r-1) (a+1) b (by omega) (by grind) pb)
      have h0 := mulBound (Rat.mul_nonneg (show 0≤(r:Rat) by grind) (show 0≤b by grind))
        (one false l (r-1) a (b+1) (by omega) pa (by grind))
      grind

theorem updateMass (v : Bits n) (i : Fin n) (x : Bool) :
    total (fun j => bit (put v i x j)) = total (fun j => bit (v j)) - bit (v i) + bit x := by
  have h : i ∈ List.finRange n := by simp
  have p := List.perm_cons_erase h
  have a := List.nodup_cons.mp (p.nodup_iff.mp (List.nodup_finRange n))
  have perm {l k : List Rat} (e : l.Perm k) : l.sum=k.sum := by
    induction e with
    | nil => rfl
    | cons _ _ ih => simp [ih]
    | swap => simp only [List.sum_cons]; grind
    | trans _ _ i j => exact i.trans j
  have eq : ((List.finRange n).erase i).map (fun j => bit (put v i x j)) =
      ((List.finRange n).erase i).map (fun j => bit (v j)) := by
    apply List.map_congr_left
    intro j hj
    have e : j ≠ i := by intro e; subst j; exact a.1 hj
    simp [put,e]
  unfold total
  rw [perm (p.map (fun j => bit (put v i x j))),perm (p.map (fun j => bit (v j)))]
  simp only [List.map_cons,List.sum_cons,eq]
  simp [put]
  grind

theorem strict {x y : Rat} (hx : 0<x) (hy : y<0) : x*y<0 := by
  have := Rat.mul_pos hx (show 0< -y by grind)
  grind

theorem negative (F : Bits n → Rat) (B : Rat)
    (neg : ∀ v, total (fun i => bit (v i)) ≤ B → F v < 0)
    (xs : List (Fin n)) (v : Bits n) (l r : Nat) (a b : Rat)
    (cap : total (fun i => bit (v i)) + r ≤ B)
    (len : xs.length=l+r) (pa : 0<a) (pb : 0<b) :
    urn F xs v l r a b < 0 := by
  induction xs generalizing v l r a b with
  | nil => rw [urn]; exact neg _ (by grind)
  | cons i xs ih =>
    rw [List.length_cons] at len
    have z : 0≤bit (v i) := by cases v i <;> decide +kernel
    have inert : (l:Rat)*urn F xs (put v i false) (l-1) r a b ≤ 0 := by
      by_cases e : l=0
      · simp [e]
      · have s := ih (put v i false) (l-1) r a b
          (by rw [updateMass,show bit false=0 by rfl]; grind) (by omega) pa pb
        have := strict (Rat.natCast_pos.mpr (show 0<l by omega)) s
        grind
    rw [urn]
    by_cases e : r=0
    · subst r
      have s := ih (put v i false) (l-1) 0 a b
        (by rw [updateMass,show bit false=0 by rfl]; grind) (by omega) pa pb
      have t := strict (Rat.natCast_pos.mpr (show 0<l by omega)) s
      simp
      grind
    · have pr := Rat.natCast_pos.mpr (show 0<r by omega)
      have sub : ((r-1:Nat):Rat)+1=(r:Rat) := by
        conv => rhs; rw [show r=r-1+1 by omega]
        simp
      have t := strict (Rat.mul_pos pr pa) (ih (put v i true) l (r-1) (a+1) b
        (by rw [updateMass,show bit true=1 by rfl]; grind) (by omega) (by grind) pb)
      have u := strict (Rat.mul_pos pr pb) (ih (put v i false) l (r-1) a (b+1)
        (by rw [updateMass,show bit false=0 by rfl]; grind) (by omega) pa (by grind))
      grind

theorem additive (F G : Bits n → Rat) (xs : List (Fin n)) (v : Bits n)
    (l r : Nat) (a b : Rat) :
    urn (fun u => F u+G u) xs v l r a b =
    urn F xs v l r a b + urn G xs v l r a b := by
  induction xs generalizing v l r a b with
  | nil => rfl
  | cons i xs ih => simp only [urn,ih]; grind

def excess (R : Rat) (v : Bits n) (z : Rat) :=
  (z-total (fun i => bit (v i))/n)^2-R

theorem fixedWorld (m B : Nat) (R : Rat) (cap : B≤n)
    (det : ∀ p : Reader n m, 0 ≤ urn (fun u => excess R u (read u p))
      (List.finRange n) (fun _ => false) (n-B) B 1 1) :
    Hard n m B R := by
  intro k hk f
  let D := fun (j : Fin k) (u : Bits n) => excess R u (read u (f j))
  let sum := fun (js : List (Fin k)) (u : Bits n) => (js.map (fun j => D j u)).sum
  have pos (js : List (Fin k)) :
      0 ≤ urn (sum js) (List.finRange n) (fun _ => false) (n-B) B 1 1 := by
    induction js with
    | nil =>
      have e (xs : List (Fin n)) (v : Bits n) (l r : Nat) (a b : Rat) :
          urn (sum []) xs v l r a b = 0 := by
        induction xs generalizing v l r a b with
        | nil => rfl
        | cons i xs ih => simp only [urn,ih]; grind
      rw [e]
      grind
    | cons j js ih =>
      change 0 ≤ urn (fun u => D j u + sum js u) _ _ _ _ _ _
      rw [additive]
      have dj : 0 ≤ urn (D j) (List.finRange n) (fun _ => false) (n-B) B 1 1 := det (f j)
      grind
  have scale (u : Bits n) :
      sum (List.finRange k) u = (k:Rat)*(meanLoss f u - R) := by
    let g := fun j => (read u (f j) - total (fun i => bit (u i))/n)^2
    have aux (js : List (Fin k)) :
        sum js u = (js.map g).sum - (js.length:Rat)*R := by
      induction js with
      | nil => simp [sum]; grind
      | cons j js ih =>
        change (g j-R)+sum js u = _
        rw [ih,List.map_cons,List.sum_cons,List.length_cons]
        simp
        grind
    rw [aux,List.length_finRange]
    change _ = (k:Rat)*(((List.finRange k).map g).sum/k-R)
    have := Rat.div_mul_cancel (a:=((List.finRange k).map g).sum)
      (show (k:Rat)≠0 by have := Rat.natCast_pos.mpr hk; grind)
    grind
  apply Classical.byContradiction
  intro no
  have neg (v : Bits n) (h : total (fun i => bit (v i)) ≤ (B:Rat)) :
      sum (List.finRange k) v < 0 := by
    rw [scale]
    apply strict (Rat.natCast_pos.mpr hk)
    have bad : ¬ R ≤ meanLoss f v := fun e => no ⟨v,h,e⟩
    grind
  have lt := negative _ _ neg (List.finRange n) (fun _ => false) (n-B) B 1 1
    (by change total (fun _ : Fin n => (0:Rat)) + B ≤ (B:Rat); rw [zero]; grind)
    (by rw [List.length_finRange]; omega) (by decide) (by decide)
  have := pos (List.finRange k)
  grind
theorem viaContinuation (m B : Nat) (R : Rat) (cap : B≤n) (hm : m≤n)
    (base : Nat → Nat → Rat → Rat → Rat)
    (leaf : ∀ (xs : List (Fin n)) (v : Bits n) (l r : Nat) (a b z : Rat),
      xs.Nodup → xs.length=l+r → 0<a → 0<b →
      base l r a b ≤ urn (fun u => excess R u z) xs v l r a b)
    (root : 0 ≤ continuation base m (n-B) B 1 1) :
    Hard n m B R := by
  apply fixedWorld m B R cap
  intro p
  have q := adaptive (excess R) base leaf p (List.finRange n) (fun _ => false)
    (n-B) B 1 1 (List.nodup_finRange n)
    (by rw [List.length_finRange]; omega) (by simpa using hm) (by decide) (by decide)
  grind
end Boundless.Curated.CS_H_CI_0089.Hidden
-- Bin Huang (@benny108) with OpenAI Codex. CS-H-CI-0089.
namespace Audit
-- Given posterior weights a,b, r unseen eligible positions, predict unseen flips by z.
def risk (a b : Rat) : Nat → Rat → Rat
  | 0,z => z*z
  | r+1,z => (a*risk (a+1) b r (z-1) + b*risk a (b+1) r z)/(a+b)

def form (a b r z : Rat) :=
  let s := a+b
  ((s*z-r*a)^2*(s+1) + r*a*b*(s+r))/(s^2*(s+1))

theorem step (a b r z : Rat) (h : 0<a+b) :
    (a*form (a+1) b r (z-1)+b*form a (b+1) r z)/(a+b) = form a b (r+1) z := by
  unfold form
  simp only [show a+1+b=a+b+1 by grind,show a+(b+1)=a+b+1 by grind]
  have h1 : (a+b+1)^2*(a+b+1+1) ≠ 0 := by simp only [ne_eq, Rat.pow_succ, Rat.pow_zero, Rat.mul_eq_zero]; grind
  have h2 : (a+b)^2*(a+b+1) ≠ 0 := by simp only [ne_eq, Rat.pow_succ, Rat.pow_zero, Rat.mul_eq_zero]; grind
  have clear (x y z t d e : Rat) (hd : d ≠ 0) (he : e ≠ 0) (ht : t ≠ 0)
      (hxy : (a*x+b*y)*e=z*d*t) : (a*(x/d)+b*(y/d))/t=z/e := by
    have q : (a*(x/d)+b*(y/d))/t=(a*x+b*y)/(d*t) := by
      have : d*t ≠ 0 := by simp [ne_eq,Rat.mul_eq_zero,hd,ht]
      grind
    rw [q]
    have : d*t ≠ 0 := by simp [ne_eq,Rat.mul_eq_zero,hd,ht]
    grind
  apply clear _ _ _ _ _ _ h1 h2 (by grind)
  grind

theorem exactRisk (r : Nat) (a b z : Rat) (h : 0<a+b) :
    risk a b r z = form a b r z := by
  induction r generalizing a b z with
  | zero =>
    simp only [risk,form]
    have h2 : (a+b)^2*(a+b+1) ≠ 0 := by
      simp only [ne_eq,Rat.pow_succ,Rat.pow_zero,Rat.mul_eq_zero]
      grind
    grind
  | succ r ih =>
    rw [risk,ih _ _ _ (by grind),ih _ _ _ (by grind),step _ _ _ _ h]
    simp

-- Sum of the posterior products (x+1)(n-x+1), x=0,...,n.
def diag : Nat → Nat → Nat
  | 0,b => b
  | n+1,b => (n+2)*b + diag n (b+1)

theorem products (n b : Nat) :
    6*diag n b = (n+1)*(n+2)*(3*b+n) := by
  induction n generalizing b with
  | zero => simp [diag]; grind
  | succ n ih =>
    rw [diag]
    have := ih (b+1)
    grind

theorem gap (B h t : Rat) :
    (B-h)*(t+2)^2 - (B-t)*(h+2)*(t+2) + (B+2)*(h-t)*(h+2)
      = (B+2)*(h-t)^2 := by grind
end Audit

namespace Boundless.Curated.CS_H_CI_0089.Hidden
variable {n : Nat}
def fac : Nat → Rat
  | 0 => 1
  | k+1 => ((k:Rat)+1)*fac k
def rise : Nat → Rat → Rat
  | 0,_ => 1
  | k+1,s => s*rise k (s+1)
def outside (xs : List (Fin n)) (v : Bits n) :=
  total (fun i => bit (v i)) - (xs.map fun i => bit (v i)).sum
theorem shift (xs : List (Fin n)) (v : Bits n) (i : Fin n) (t : Bool) (h : i ∉ xs) :
    outside xs (put v i t) = outside (i::xs) v + bit t := by
  have e : xs.map (fun j => bit (put v i t j)) = xs.map (fun j => bit (v j)) := by
    apply List.map_congr_left
    intro j hj
    have q : j≠i := by grind
    simp [put,q]
  unfold outside
  rw [e,updateMass,List.map_cons,List.sum_cons]
  grind
theorem mix (a b X Y N R : Rat) (p : 0<a+b) :
    a*(X/N-R)+b*(Y/N-R)=(a+b)*(((a*X+b*Y)/(a+b))/N-R) := by
  have h := Rat.div_mul_cancel (a:=a*X+b*Y) (show a+b≠0 by grind)
  simp only [Rat.div_def] at *
  grind
theorem initial (z t N : Rat) (p : 0<N) :
    (z-t/N)^2=(z*N-t)*(z*N-t)/N^2 := by
  have h := Rat.div_mul_cancel (a:=t) (show N≠0 by grind)
  have g := Rat.div_mul_cancel (a:=(z*N-t)*(z*N-t)) (show N^2≠0 by simp [Rat.pow_succ,Rat.mul_eq_zero]; grind)
  grind
theorem terminal (R z : Rat) (hn : 0<(n:Rat)) (xs : List (Fin n)) (v : Bits n)
    (l r : Nat) (a b : Rat) (nd : xs.Nodup) (len : xs.length=l+r) (pa : 0<a) (pb : 0<b) :
    urn (fun u => excess R u z) xs v l r a b =
    fac xs.length * rise r (a+b) * (Audit.risk a b r (z*n-outside xs v)/(n:Rat)^2-R) := by
  induction xs generalizing v l r a b with
  | nil =>
    simp at len
    have hl : l=0 := by omega
    have hr : r=0 := by omega
    subst l r
    simp [urn,excess,outside,fac,rise,Audit.risk,initial z _ _ hn,Rat.one_mul]; grind
  | cons i xs ih =>
    obtain ⟨ni,nd'⟩ := List.nodup_cons.mp nd
    let F := fun u : Bits n => excess R u z
    let t := z*n-outside (i::xs) v
    let V := fac xs.length * rise r (a+b) * (Audit.risk a b r t/(n:Rat)^2-R)
    have h : (l:Rat)*urn F xs (put v i false) (l-1) r a b = (l:Rat)*V := by
      cases l with
      | zero => simp
      | succ k =>
        unfold F V t
        rw [ih _ _ _ _ _ nd' (by simp at len; omega) pa pb,shift _ _ _ _ ni]
        simp [bit,Rat.add_zero]
    have g : (r:Rat)*a*urn F xs (put v i true) l (r-1) (a+1) b +
        (r:Rat)*b*urn F xs (put v i false) l (r-1) a (b+1) = (r:Rat)*V := by
      cases r with
      | zero => simp [Rat.add_zero]
      | succ k =>
        have e : xs.length=l+k := by simp at len; omega
        unfold F V
        rw [Nat.succ_sub_one,ih _ _ _ _ _ nd' e (by grind) pb,
          ih _ _ _ _ _ nd' e pa (by grind),shift _ _ _ _ ni,shift _ _ _ _ ni,
          show z*n-(outside (i::xs) v+bit true)=t-1 by unfold t; simp [bit]; grind,
          show z*n-(outside (i::xs) v+bit false)=t by simp [t,bit,Rat.add_zero],
          rise,Audit.risk,show a+1+b=a+b+1 by grind,show a+(b+1)=a+b+1 by grind]
        have := mix a b (Audit.risk (a+1) b k (t-1)) (Audit.risk a (b+1) k t) ((n:Rat)^2) R (by grind)
        grind
    rw [urn,Rat.add_assoc,h,g,List.length_cons,fac]
    have eq : (xs.length:Rat)+1=(l:Rat)+r := by
      simpa using congrArg (fun k : Nat => (k:Rat)) len
    unfold V t
    grind
theorem weights (l r : Nat) (s : Rat) (p : 0<s) : 0<fac l * rise r s := by
  apply Rat.mul_pos
  · induction l with
    | zero => simp [fac]; decide
    | succ k ih =>
      rw [fac]
      have : 0≤(k:Rat) := Rat.natCast_nonneg
      exact Rat.mul_pos (by grind) ih
  · induction r generalizing s with
    | zero => simp [rise]; decide
    | succ k ih => exact Rat.mul_pos p (ih _ (by grind))

def variance (r a b : Rat) := r*a*b*(a+b+r)/((a+b)^2*(a+b+1))
def base (n : Nat) (R : Rat) (l r : Nat) (a b : Rat) :=
  fac (l+r)*rise r (a+b)*(variance r a b/(n:Rat)^2-R)

theorem fracLe (x y d : Rat) (p : 0<d) (h : x≤y) : x/d≤y/d := by
  have := Rat.div_mul_cancel (a:=x) (show d≠0 by grind)
  have := Rat.div_mul_cancel (a:=y) (show d≠0 by grind)
  by_cases q : y/d<x/d
  · have := Rat.mul_lt_mul_of_pos_left q p
    grind
  · grind

theorem leaf (R : Rat) (hn : 0<(n:Rat)) (xs : List (Fin n)) (v : Bits n)
    (l r : Nat) (a b z : Rat) (nd : xs.Nodup) (len : xs.length=l+r) (pa : 0<a) (pb : 0<b) :
    base n R l r a b ≤ urn (fun u => excess R u z) xs v l r a b := by
  have p : 0<a+b := by grind
  rw [terminal R z hn xs v l r a b nd len pa pb,Audit.exactRisk _ _ _ _ p,len]
  unfold base
  apply mulBound (by have := weights (l+r) r (a+b) p; grind)
  suffices variance r a b/(n:Rat)^2 ≤ Audit.form a b r (z*n-outside xs v)/(n:Rat)^2 by grind
  apply fracLe _ _ _ (by have := Rat.mul_pos hn hn; grind)
  unfold Audit.form variance
  apply fracLe
  · have ps : 0<(a+b)^2 := by have := Rat.mul_pos p p; grind
    exact Rat.mul_pos ps (by grind)
  · have sq (x : Rat) : 0≤x^2 := by
      by_cases h : 0≤x
      · have := Rat.mul_nonneg h h; grind
      · have q : 0≤ -x := by grind
        have := Rat.mul_nonneg q q; grind
    have := Rat.mul_nonneg (sq ((a+b)*(z*n-outside xs v)-r*a)) (show 0≤a+b+1 by grind)
    grind
end Boundless.Curated.CS_H_CI_0089.Hidden

namespace Boundless.Curated.CS_H_CI_0089.Hidden
def phi (a b : Rat) := a*b/((a+b)*(a+b+1))
theorem martingale (a b : Rat) (p : 0<a+b) :
    a*phi (a+1) b+b*phi a (b+1)=(a+b)*phi a b := by
  unfold phi
  rw [show a+1+b=a+b+1 by grind,show a+(b+1)=a+b+1 by grind]
  have e : (a+b+1)*(a+b+1+1)≠0 := by simp [Rat.mul_eq_zero]; grind
  have f : (a+b)*(a+b+1)≠0 := by simp [Rat.mul_eq_zero]; grind
  grind

def line (w D x : Rat) := (1+w)^2*x-w^2*D
theorem tangent (a b r w : Rat) (pa : 0<a) (pb : 0<b) :
    phi a b*line w (a+b+r) r ≤ variance r a b := by
  have p : 0<a+b := by grind
  have d : 0<(a+b)^2*(a+b+1) :=
    Rat.mul_pos (by have := Rat.mul_pos p p; grind) (by grind)
  have e : (a+b)*(a+b+1)≠0 := by simp [Rat.mul_eq_zero]; grind
  have eq : phi a b*line w (a+b+r) r =
      a*b*(a+b)*line w (a+b+r) r/((a+b)^2*(a+b+1)) := by
    unfold phi
    have : (a+b)^2*(a+b+1)≠0 := by grind
    grind
  rw [eq]
  apply fracLe _ _ _ d
  unfold line
  have sq (x : Rat) : 0≤x^2 := by
    by_cases h : 0≤x
    · have := Rat.mul_nonneg h h; grind
    · have q : 0≤ -x := by grind
      have := Rat.mul_nonneg q q; grind
  have := Rat.mul_nonneg (show 0≤a*b by have := Rat.mul_pos pa pb; grind) (sq (r-w*(a+b)))
  grind

def remaining (t k r : Rat) := r-r*k/t
theorem meanStep (t k r : Rat) (ht : 0<t) (hk : 0≤k) (h : k+1≤t) :
    (t-r)*remaining (t-1) k r + r*remaining (t-1) k (r-1) =
      t*remaining t (k+1) r := by
  unfold remaining
  have hz : t≠0 := by grind
  by_cases e : t=1
  · have : k=0 := by grind
    subst t k
    simp [Rat.div_def]
    grind
  · have : t-1≠0 := by grind
    grind
def value (N R w k t r a b : Rat) :=
  phi a b*line w (a+b+r) (remaining t k r)/N^2-R

theorem average (N R w k t r a b : Rat) (ht : 0<t) (hk : 0≤k) (h : k+1≤t)
    (p : 0<a+b) :
    (t-r)*value N R w k (t-1) r a b + r*
      ((a*value N R w k (t-1) (r-1) (a+1) b+
        b*value N R w k (t-1) (r-1) a (b+1))/(a+b)) =
      t*value N R w (k+1) t r a b := by
  have ma := martingale a b p
  have me := meanStep t k r ht hk h
  have e : a+b≠0 := by grind
  unfold value
  rw [show a+1+b+(r-1)=a+b+r by grind,show a+(b+1)+(r-1)=a+b+r by grind]
  unfold line
  simp only [Rat.div_def]
  have := Rat.div_mul_cancel (a:=1) e
  simp only [Rat.div_def] at this
  grind

def potential (N R w : Rat) (k l r : Nat) (a b : Rat) :=
  fac (l+r)*rise r (a+b)*value N R w k ((l:Rat)+r) r a b

theorem boundary (n l r : Nat) (R w a b : Rat) (hn : 0<(n:Rat)) (pa : 0<a) (pb : 0<b) :
    potential n R w 0 l r a b ≤ base n R l r a b := by
  apply mulBound (by have := weights (l+r) r (a+b) (by grind); grind)
  unfold value remaining
  have := fracLe _ _ ((n:Rat)^2) (by have := Rat.mul_pos hn hn; grind) (tangent a b r w pa pb)
  simp only [show ((0:Nat):Rat)=0 by rfl,Rat.mul_zero,Rat.div_def,Rat.zero_mul] at *
  rw [show (r:Rat)-0=r by grind]
  grind
theorem castSucc (j : Nat) : ((j+1:Nat):Rat)=(j:Rat)+1 := by simp
theorem recurrence (N R w : Rat) (k l r : Nat) (a b : Rat) (hk : k+1≤l+r)
    (pa : 0<a) (pb : 0<b) :
    potential N R w (k+1) l r a b =
    l * potential N R w k (l-1) r a b +
    (r:Rat)*a * potential N R w k l (r-1) (a+1) b +
    (r:Rat)*b * potential N R w k l (r-1) a (b+1) := by
  let t := (l:Rat)+r
  let f := fac (l+r-1)*rise r (a+b)
  have e : (l:Rat)*potential N R w k (l-1) r a b =
      f*((t-r)*value N R w k (t-1) r a b) := by
    unfold potential f t
    cases l with
    | zero => simp; grind
    | succ j =>
      rw [show j+1+r-1=j+r by omega,Nat.succ_sub_one,castSucc]
      grind
  have g : (r:Rat)*a * potential N R w k l (r-1) (a+1) b +
      (r:Rat)*b * potential N R w k l (r-1) a (b+1) =
      f*(r*((a*value N R w k (t-1) ((r:Rat)-1) (a+1) b+
        b*value N R w k (t-1) ((r:Rat)-1) a (b+1))/(a+b))) := by
    unfold potential f t
    cases r with
    | zero => simp; grind
    | succ j =>
      rw [show l+(j+1)-1=l+j by omega,Nat.succ_sub_one,castSucc,rise,
        show a+1+b=a+b+1 by grind,show a+(b+1)=a+b+1 by grind]
      have : a+b≠0 := by grind
      grind
  have ht : (k:Rat)+1≤t := by
    unfold t
    simpa using (Rat.natCast_le_natCast.mpr hk)
  have kn : 0≤(k:Rat) := Rat.natCast_nonneg
  rw [Rat.add_assoc,e,g,← Rat.mul_add,average _ _ _ _ _ _ _ _ (by grind) kn ht (by grind)]
  have eq : fac (l+r)=t*fac (l+r-1) := by
    conv => lhs; rw [show l+r=l+r-1+1 by omega,fac]
    have q := congrArg (fun j : Nat => (j:Rat)) (show l+r-1+1=l+r by omega)
    simp at q
    unfold t
    rw [q]
  unfold potential f
  rw [eq,castSucc]
  unfold t
  grind

theorem bound (n : Nat) (R w : Rat) (hn : 0<(n:Rat)) (k l r : Nat) (a b : Rat)
    (hk : k≤l+r) (pa : 0<a) (pb : 0<b) :
    potential n R w k l r a b ≤ continuation (base n R) k l r a b := by
  induction k generalizing l r a b with
  | zero => exact boundary n l r R w a b hn pa pb
  | succ k ih =>
    rw [recurrence _ _ _ _ _ _ _ _ hk pa pb,continuation]
    have hl : 0≤(l:Rat) := Rat.natCast_nonneg
    have hr : 0≤(r:Rat) := Rat.natCast_nonneg
    have x := mulBound hl (ih (l-1) r a b (by omega) pa pb)
    have y := mulBound (Rat.mul_nonneg hr (show 0≤a by grind))
      (ih l (r-1) (a+1) b (by omega) (by grind) pb)
    have z := mulBound (Rat.mul_nonneg hr (show 0≤b by grind))
      (ih l (r-1) a (b+1) (by omega) pa (by grind))
    grind
end Boundless.Curated.CS_H_CI_0089.Hidden

namespace Boundless.Curated.CS_H_CI_0089.Hidden
open UpperBound
theorem lineLower (x y : Rat) (hx : 0≤x) (hy : 0≤y) :
    x*(x+y) ≤ 2*(1+y)*line (x/(2+y)) (2+(x+y)) x := by
  have q := Rat.div_mul_cancel (a:=x) (show 2+y≠0 by grind)
  have e : (2+y)*line (x/(2+y)) (2+(x+y)) x=x*(2+x+y) := by
    unfold line
    grind
  apply cancel (show 0<2+y by grind)
  have a := Rat.mul_nonneg hx (show 0≤4+4*y by grind)
  have b := Rat.mul_nonneg (Rat.mul_nonneg hx (show 0≤x+y by grind)) hy
  suffices ∀ L : Rat, (2+y)*L=x*(2+x+y) →
      (2+y)*(x*(x+y))≤(2+y)*(2*(1+y)*L) from this _ e
  intro L hL
  have u : (2+y)*(2*(1+y)*L)=(2+y)*(x*(x+y))+x*(4+4*y)+x*(x+y)*y := by grind
  rw [u]
  grind

theorem startValue (n m b : Rat) (hn : 0<n) (hm : 0≤m) (hb : 0≤b) (mn : m≤n) :
    ∃ w : Rat, 0≤value n (((b/n)^2*(1-m/n)/(1+m*b/n))/12) w m n b 1 1 := by
  let y := b*m/n
  let x := remaining n m b
  have nz : n≠0 := by grind
  have q : y*n=b*m := Rat.div_mul_cancel nz
  have eq : x+y=b := by unfold x remaining y; grind
  have hy : 0≤y := by
    apply cancel hn
    have := Rat.mul_nonneg hb hm
    grind
  have hx : 0≤x := by
    apply cancel hn
    have := Rat.mul_nonneg hb (show 0≤n-m by grind)
    grind
  refine ⟨x/(2+y),?_⟩
  have h := lineLower x y hx hy
  rw [eq] at h
  have v := scale (show 0≤n by grind) h
  have ns : 0<n^2 := by have := Rat.mul_pos hn hn; grind
  have np : 0<n+m*b := by have := Rat.mul_nonneg hm hb; grind
  have s := scaledRate n m b hn hm hb
  unfold value
  rw [show phi 1 1=1/6 by decide +kernel,show (1:Rat)+1=2 by decide +kernel]
  apply cancel (Rat.mul_pos (Rat.mul_pos ns np) (show (0:Rat)<12 by decide))
  have f := Rat.div_mul_cancel (a:=1/6*line (x/(2+y)) (2+b) x) (show n^2≠0 by grind)
  have g := Rat.div_mul_cancel (a:=(b/n)^2*(1-m/n)/(1+m*b/n)) (show (12:Rat)≠0 by decide)
  change _ * (0:Rat) ≤ _ * (1/6*line (x/(2+y)) (2+b) x/n^2-_)
  have clear (L A C D : Rat) (hv : n*(x*b)≤n*(2*(1+y)*L))
      (hs : n^2*(n+m*b)*A=b^2*(n-m)) (hf : C*n^2=1/6*L) (hg : D*12=A) :
      n^2*(n+m*b)*12*0 ≤ n^2*(n+m*b)*12*(C-D) := by
    have hp : (1:Rat)/6*6=1 := by decide +kernel
    have u : n^2*(n+m*b)*12*(C-D)=n*(2*(1+y)*L)-n*(x*b) := by grind
    rw [u]
    grind
  exact clear _ _ _ _ v s f g

theorem binary : BitClaim := by
  intro n m b hn hm hb
  have p : 0<(n:Rat) := Rat.natCast_pos.mpr (by omega)
  obtain ⟨w,hw⟩ := startValue n m b p Rat.natCast_nonneg Rat.natCast_nonneg
    (Rat.natCast_le_natCast.mpr hm)
  let R := auditRate n m b / 12
  apply viaContinuation m b R hb hm (base n R) (leaf R p)
  have h := bound n R w p m (n-b) b 1 1 (by omega) (by decide) (by decide)
  have g : 0≤potential n R w m (n-b) b 1 1 := by
    unfold potential
    have e : ((n-b:Nat):Rat)+b=n := by
      simpa using congrArg (fun j : Nat => (j:Rat)) (show n-b+b=n by omega)
    rw [e]
    exact Rat.mul_nonneg (by have := weights (n-b+b) b (1+1) (by grind); grind) hw
  grind

theorem solved : OpenProblem := main binary
end Boundless.Curated.CS_H_CI_0089.Hidden

theorem BR.solution : Boundless.Curated.CS_H_CI_0089.OpenProblem := by
  exact Boundless.Curated.CS_H_CI_0089.Hidden.solved
#print axioms BR.solution
