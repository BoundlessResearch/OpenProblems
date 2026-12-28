import Boundless.Problems.Curated.CS_H_CI_0086
-- Bin Huang (@benny108), assisted by OpenAI Codex. CS-H-CI-0086.
namespace Boundless.Curated.CS_H_CI_0086
variable {n : Nat}

theorem constant (hn : 0<n) (x : Rat) : mean (fun _ : Fin n => x)=x := by
  have aux (l : List (Fin n)) : (l.map (fun _ => x)).sum = (l.length : Rat)*x := by
    induction l with
    | nil => simp
    | cons a l ih =>
      rw [List.map_cons,List.sum_cons,List.length_cons,ih]
      simp
      grind
  unfold mean
  rw [aux,List.length_finRange]
  have : (n:Rat)≠0 := by have := Rat.natCast_pos.mpr hn; grind
  grind

def alt (d : Rat) (background : Bool) (x y : Rat) :=
  if background then min x (max 0 (d-y)) else max 0 (x-(1-d))

def witness (n : Nat) (d : Rat) (background active : Bool) : World n where
  text _ b := if b then "B" else "A"
  label s := s == "B"
  g s := if s == "B" then (if background then 1 else 1-d) else 0
  h s := if s == "B" then (if background then d else 0) else 0
  context _ := 0
  response _ x y := if active then alt d background x y else 0

theorem indistinguishable (hn : 0<n) (d : Rat) (hd : unit d) (bg : Bool) :
    (∀ a b, observe (witness n d bg false) a b = observe (witness n d bg true) a b) ∧
    effect (witness n d bg false)=0 ∧ effect (witness n d bg true)=d := by
  unfold unit at hd
  have zero (b : Bool) :
      let w := witness n d bg true
      let s := w.text (⟨0,hn⟩) b
      alt d bg (w.g s) (w.h s)=0 := by
    cases b <;> cases bg <;> simp [witness,alt] <;> grind
  constructor
  · intro a b
    unfold observe
    congr 1
    funext i
    split
    · congr 1
      funext j
      exact (zero j).symm
    · rfl
  · unfold effect
    simp only [witness,ite_true,Bool.false_eq_true,ite_false,constant hn]
    cases bg <;> simp [alt] <;> grind
end Boundless.Curated.CS_H_CI_0086
namespace Boundless.Curated.CS_H_CI_0086

theorem feasible {n : Nat} (hn : 0<n) (G H d : Rat) (g : unit G) (h : unit H)
    (bg active : Bool) (ed : d = if bg then H else G) :
    valid (witness n d bg active) G H := by
  subst d
  unfold unit at g h
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · intro i; simp [witness]
  · intro i; simp [witness,unit]; grind
  · intro i b; cases b <;> cases bg <;> simp [witness,unit] <;> grind
  · intro i x y hx hy
    unfold unit at *
    cases active <;> cases bg <;> simp [witness,alt] <;> grind
  · intro i x y u v hx hy hu hv
    cases active <;> cases bg <;> simp [witness,alt,gap] <;> grind
  · intro b
    cases b <;> cases bg <;> simp [witness,arm,constant hn,gap] <;> grind
  · intro b
    cases b <;> cases bg <;> simp [witness,constant hn,gap] <;> grind
end Boundless.Curated.CS_H_CI_0086
namespace Boundless.Curated.CS_H_CI_0086
variable {n : Nat}
theorem averagePair (p : Rat) (hp : unit p) (f g : Mask n → Rat) (r : Rat)
    (h : ∀ a, r ≤ f a + g a) : r ≤ expect p f + expect p g := by
  have recBound (xs : List (Fin n)) (a : Mask n) :
      r ≤ integrate p f xs a + integrate p g xs a := by
    induction xs generalizing a with
    | nil => exact h a
    | cons i xs ih =>
      have mul (z : Rat) (hz : 0≤z) (u : Mask n) :
          z*r ≤ z*(integrate p f xs u + integrate p g xs u) := by
        have := Rat.mul_nonneg hz (show 0≤integrate p f xs u + integrate p g xs u-r by
          have := ih u; grind)
        grind
      have x := mul p hp.1 (fun j => if j=i then true else a j)
      have y := mul (1-p) (by have := hp.2; grind) (fun j => if j=i then false else a j)
      rw [integrate,integrate]
      grind
  exact recBound _ _

theorem biasFloor (hn : 0<n) (p q G H : Rat) (hp : unit p) (hq : unit q)
    (g : unit G) (h : unit H) (e : Data n → Rat) :
    ∃ w, valid w G H ∧ (G+H)^2 ≤ 16*risk p q e w := by
  let bg := decide (G≤H)
  let d := if bg then H else G
  have hd : unit d := by unfold d; split <;> assumption
  have sq (x : Rat) : 0≤x^2 := by
    by_cases t : 0≤x
    · have := Rat.mul_nonneg t t; grind
    · have a : 0≤ -x := by grind
      have := Rat.mul_nonneg a a; grind
  have big : (G+H)^2 ≤ 4*d^2 := by
    have t : G+H ≤ 2*d := by unfold d bg; simp; grind
    have := Rat.mul_nonneg (show 0≤2*d-(G+H) by grind)
      (show 0≤2*d+(G+H) by have := g.1; have := h.1; grind)
    grind
  obtain ⟨same,u,v⟩ := indistinguishable hn d hd bg
  have low : d^2/2 ≤ risk p q e (witness n d bg false) + risk p q e (witness n d bg true) := by
    apply averagePair p hp
    intro a
    apply averagePair q hq
    intro b
    rw [same,u,v]
    have := sq (2*e (observe (witness n d bg true) a b)-d)
    have := Rat.div_mul_cancel (a:=d^2) (show (2:Rat)≠0 by decide)
    grind
  have t := Rat.div_mul_cancel (a:=d^2) (show (2:Rat)≠0 by decide)
  by_cases z : (G+H)^2 ≤ 16*risk p q e (witness n d bg false)
  · exact ⟨_,feasible hn G H d g h bg false rfl,z⟩
  · exact ⟨_,feasible hn G H d g h bg true rfl,by grind⟩
end Boundless.Curated.CS_H_CI_0086

namespace Boundless.Curated.CS_H_CI_0086
variable {n : Nat}
def sumOn (xs : List (Fin n)) (x : Fin n → Rat) := (xs.map x).sum
def ss (xs : List (Fin n)) (x : Fin n → Rat) := sumOn xs (fun i => (x i)^2)
def mask (a : Mask n) (x : Fin n → Rat) := fun i => if a i then x i else 0

theorem frozen (p : Rat) (F G : Mask n → Rat) (xs : List (Fin n)) (a : Mask n)
    (i : Fin n) (ni : i ∉ xs) (h : ∀ b, b i=a i → F b=G b) :
    integrate p F xs a = integrate p G xs a := by
  induction xs generalizing a with
  | nil => exact h a rfl
  | cons j xs ih =>
    simp at ni
    rw [integrate,integrate]
    have t (v : Bool) := ih (fun k => if k=j then v else a k) ni.2
      (by intro b e; apply h; simpa [ni.1] using e)
    rw [t true,t false]

theorem moments (p A B z : Rat) (xs : List (Fin n)) (x : Fin n → Rat)
    (a : Mask n) (nd : xs.Nodup) :
    integrate p (fun b => (A*sumOn xs (mask b x)-z)^2+B*ss xs (mask b x)) xs a =
      (A*p*sumOn xs x-z)^2+(A^2*p*(1-p)+B*p)*ss xs x := by
  induction xs generalizing a z with
  | nil => simp [integrate,sumOn,ss]
  | cons i xs ih =>
    obtain ⟨ni,d⟩ := List.nodup_cons.mp nd
    let u := fun v (j : Fin n) => if j=i then v else a j
    have step (v : Bool) :
        integrate p (fun b => (A*sumOn (i::xs) (mask b x)-z)^2+B*ss (i::xs) (mask b x))
          xs (u v) =
          (A*p*sumOn xs x-(z-A*(if v then x i else 0)))^2+
          (A^2*p*(1-p)+B*p)*ss xs x+B*(if v then x i else 0)^2 := by
      have shift (F : Mask n → Rat) (c : Rat) (l : List (Fin n)) (b : Mask n) :
          integrate p (fun m => F m+c) l b = integrate p F l b+c := by
        induction l generalizing b with
        | nil => rfl
        | cons j l recH => rw [integrate,integrate,recH,recH]; grind
      rw [← ih _ (u v) d,← shift]
      apply frozen _ _ _ _ _ i ni
      intro b e
      simp only [u,ite_true] at e
      simp only [sumOn,ss,mask,List.map_cons,List.sum_cons,e]
      grind
    rw [integrate,step true,step false]
    simp only [sumOn,ss,List.map_cons,List.sum_cons,ite_true,Bool.false_eq_true,ite_false]
    grind

abbrev allI (n : Nat) := List.finRange n
theorem overlap (p q A z : Rat) (x : Fin n → Rat) :
    (expect p fun a => expect q fun b =>
      (A*sumOn (allI n) (mask b (mask a x))-z)^2) =
    (A*(p*q)*sumOn (allI n) x-z)^2+A^2*(p*q)*(1-p*q)*ss (allI n) x := by
  have h (a : Mask n) := moments q A 0 z (allI n) (mask a x) (fun _ => false) (List.nodup_finRange n)
  simp only [allI,Rat.zero_mul,Rat.add_zero] at h
  unfold expect
  simp only [h]
  rw [moments _ _ _ _ _ _ _ (List.nodup_finRange n)]
  grind

def render (w : World n) (i : Fin n) (j : Bool) :=
  let s := w.text i j
  w.response i (w.g s) (w.h s)

def orient (b : Bool) (y : Bool → Rat) :=
  if b then y true - y false else y false - y true
def signed (w : World n) (i : Fin n) := orient (w.label (w.text i true)) (render w i)
def sample (d : Data n) (i : Fin n) :=
  match d.training i,d.outcomes i with
  | some t,some y => orient (t true) y
  | _,_ => 0
def estimate (A : Rat) (d : Data n) := A*sumOn (allI n) (sample d)

theorem identity (p q A : Rat) (w : World n) :
    risk p q (estimate A) w =
      (A*(p*q)*sumOn (allI n) (signed w)-effect w)^2+
      A^2*(p*q)*(1-p*q)*ss (allI n) (signed w) := by
  have h (a b : Mask n) : sample (observe w a b)=mask b (mask a (signed w)) := by
    funext i
    cases ha : a i <;> cases hb : b i <;> simp [sample,observe,mask,ha,hb,signed] <;> rfl
  unfold risk estimate
  simp only [h]
  exact overlap _ _ _ _ _

def target (w : World n) (i : Fin n) :=
  w.response i 1 (w.context i) - w.response i 0 (w.context i)
def eg (w : World n) (b : Bool) (i : Fin n) :=
  gap (w.g (w.text i b)) (arm (w.label (w.text i b)))
def eh (w : World n) (b : Bool) (i : Fin n) :=
  gap (w.h (w.text i b)) (w.context i)

theorem point {w : World n} {G H : Rat} (hw : valid w G H) (i : Fin n) :
    gap (signed w i) (target w i) ≤ eg w false i + eg w true i + eh w false i + eh w true i ∧
    -1 ≤ target w i ∧ target w i ≤ 1 ∧ (signed w i)^2 ≤ 1 := by
  obtain ⟨labels,ctx,coords,rng,lip,_,_⟩ := hw
  have r (b : Bool) : unit (render w i b) := rng i _ _ (coords i b).1 (coords i b).2
  have t (b : Bool) : unit (arm b) := by cases b <;> unfold arm unit <;> grind
  have bound (b : Bool) :
      gap (render w i b) (w.response i (arm (w.label (w.text i b))) (w.context i)) ≤
        eg w b i + eh w b i :=
    lip i _ _ _ _ (coords i b).1 (coords i b).2 (t _) (ctx i)
  have a := bound true
  have b := bound false
  have h := labels i
  have y : unit (w.response i 1 (w.context i)) := rng i _ _ (t true) (ctx i)
  have z : unit (w.response i 0 (w.context i)) := rng i _ _ (t false) (ctx i)
  have f := r false
  have g := r true
  unfold unit at y z f g
  have sq (x : Rat) (l : -1≤x) (u : x≤1) : x^2≤1 := by
    have := Rat.mul_nonneg (show 0≤1-x by grind) (show 0≤1+x by grind)
    grind
  refine ⟨?_,by unfold target; grind,by unfold target; grind,sq _ ?_ ?_⟩
  · unfold signed orient target gap
    unfold arm gap at a b
    grind
  · unfold signed orient; grind
  · unfold signed orient; grind

theorem aggregate {w : World n} {G H : Rat} (hw : valid w G H) (l : List (Fin n)) :
    gap (sumOn l (signed w)) (sumOn l (target w)) ≤
      sumOn l (eg w false)+sumOn l (eg w true)+sumOn l (eh w false)+sumOn l (eh w true) ∧
    -(l.length:Rat) ≤ sumOn l (target w) ∧ sumOn l (target w) ≤ l.length ∧
    ss l (signed w) ≤ l.length := by
  induction l with
  | nil => simp [sumOn,ss,gap]; grind
  | cons i l ih =>
    have := point hw i
    simp only [ss,sumOn,List.map_cons,List.sum_cons,List.length_cons,gap] at *
    simp only [Rat.natCast_add] at *
    grind

theorem times {x y a : Rat} (ha : 0≤a) (h : x≤y) : a*x≤a*y := by
  have := Rat.mul_nonneg ha (show 0≤y-x by grind)
  grind
theorem cancelPos {x y a : Rat} (ha : 0<a) (h : a*x≤a*y) : x≤y := by
  by_cases q : y<x
  · have := Rat.mul_lt_mul_of_pos_left q ha; grind
  · grind

theorem geometry (hn : 0<(n:Rat)) {w : World n} {G H : Rat} (hw : valid w G H) :
    gap (mean (signed w)) (effect w) ≤ 2*(G+H) ∧
    -1≤effect w ∧ effect w≤1 ∧ ss (allI n) (signed w) ≤ n := by
  have h := aggregate hw (allI n)
  have e (x : Fin n → Rat) : (n:Rat)*mean x=sumOn (allI n) x := by
    have := Rat.div_mul_cancel (a:=sumOn (allI n) x) (show (n:Rat)≠0 by grind)
    change (n:Rat)*(sumOn (allI n) x/n)=_
    grind
  have gb (b : Bool) : sumOn (allI n) (eg w b) ≤ n*G := by
    rw [← e]
    exact times (by grind) (hw.2.2.2.2.2.1 b)
  have hb (b : Bool) : sumOn (allI n) (eh w b) ≤ n*H := by
    rw [← e]
    exact times (by grind) (hw.2.2.2.2.2.2 b)
  rw [show (allI n).length=n from List.length_finRange] at h
  have f : (n:Rat)*effect w=sumOn (allI n) (target w) := e _
  have a := gb true
  have b := gb false
  have c := hb true
  have d := hb false
  have m := e (signed w)
  have bound : gap (sumOn (allI n) (signed w)) (sumOn (allI n) (target w)) ≤
      (n:Rat)*(2*(G+H)) := by
    apply Rat.le_trans h.1
    grind
  refine ⟨cancelPos hn ?_,cancelPos hn ?_,cancelPos hn ?_,h.2.2.2⟩
  · unfold gap at bound ⊢
    have mulSub (x y : Rat) : (n:Rat)*(x-y)=n*x-n*y := by grind
    split <;> rw [mulSub,m,f] <;> grind
  · rw [f]; grind
  · rw [f]; grind

theorem squareBound (x D : Rat) (l : -D≤x) (u : x≤D) : x^2≤D^2 := by
  have := Rat.mul_nonneg (show 0≤D-x by grind) (show 0≤D+x by grind)
  grind

def weight (N s : Rat) := if 1≤2*N*s then 1/(N*s) else 0

theorem varianceBound (N s Q : Rat) (_hn : 0<N) (hs : unit s) (hq : Q≤N)
    (big : 1≤2*N*s) :
    (1/(N*s))^2*s*(1-s)*Q ≤ 3*((1-s)/(1+N*s)) := by
  have t : 0<N*s := by grind
  have z := Rat.div_mul_cancel (a:=1) (show N*s≠0 by grind)
  have d := Rat.div_mul_cancel (a:=1-s) (show 1+N*s≠0 by grind)
  have r := times (show 0≤1-s by have := hs.2; grind) big
  have j := times (Rat.mul_nonneg hs.1 (show 0≤1-s by have := hs.2; grind)) hq
  have u := times (show 0≤1+N*s by grind) j
  have v := times (show 0≤N*s by grind) r
  apply cancelPos (Rat.mul_pos (Rat.mul_pos t t) (show 0<1+N*s by grind))
  have aux (A R : Rat) (az : A*(N*s)=1) (dr : R*(1+N*s)=1-s) :
      N*s*(N*s)*(1+N*s)*(A^2*s*(1-s)*Q) ≤ N*s*(N*s)*(1+N*s)*(3*R) := by
    rw [show N*s*(N*s)*(1+N*s)*(A^2*s*(1-s)*Q)=(1+N*s)*(s*(1-s)*Q) by grind,
      show N*s*(N*s)*(1+N*s)*(3*R)=3*(N*s)*(N*s)*(1-s) by grind]
    grind
  exact aux _ _ z d

theorem numeric (N s D x y Q : Rat) (hn : 0<N) (one : 1≤N) (hs : unit s)
    (bias : gap (x/N) y ≤ 2*D) (lo : -1≤y) (hi : y≤1) (hq : Q≤N) :
    (weight N s*s*x-y)^2+(weight N s)^2*s*(1-s)*Q ≤ 4*(D^2+(1-s)/(1+N*s)) := by
  have ns := Rat.mul_nonneg (show 0≤N by grind) hs.1
  have den : 0<1+N*s := by grind
  have d := Rat.div_mul_cancel (a:=1-s) (show 1+N*s≠0 by grind)
  have r : 0≤(1-s)/(1+N*s) := by
    apply cancelPos den
    have := hs.2
    grind
  unfold weight
  split
  next big =>
    have a := varianceBound N s Q hn hs hq big
    have eq : 1/(N*s)*s*x=x/N := by
      have z : N*s≠0 := by grind
      have nz : N≠0 := by grind
      grind
    rw [eq]
    unfold gap at bias
    have b := squareBound (x/N-y) (2*D) (by grind) (by grind)
    grind
  next small =>
    have t := times hs.1 one
    have h : 1≤3*((1-s)/(1+N*s)) := by
      apply cancelPos den
      grind
    have a := squareBound y 1 lo hi
    have b : 0≤D^2 := by
      by_cases q : 0≤D
      · have := Rat.mul_nonneg q q; grind
      · have z : 0≤ -D := by grind
        have := Rat.mul_nonneg z z; grind
    grind

theorem dictionaryUpper (hn : 0<n) (p q G H : Rat) (hp : unit p) (hq : unit q) :
    ∃ e : Data n → Rat, ∀ w, valid w G H → risk p q e w ≤ 4 * rate n p q G H := by
  refine ⟨estimate (weight n (p*q)),?_⟩
  intro w hw
  have hn' : 0<(n:Rat) := Rat.natCast_pos.mpr hn
  have one : 1≤(n:Rat) := by
    simpa using Rat.natCast_le_natCast.mpr (show 1≤n by omega)
  have s : unit (p*q) := by
    have := times hp.1 hq.2
    exact ⟨Rat.mul_nonneg hp.1 hq.1,by have := hp.2; grind⟩
  obtain ⟨a,b,c,d⟩ := geometry hn' hw
  rw [identity]
  unfold rate
  rw [show (n:Rat)*p*q=n*(p*q) by grind]
  exact numeric n (p*q) (G+H) (sumOn (allI n) (signed w)) (effect w)
    (ss (allI n) (signed w)) hn' one s a b c d
end Boundless.Curated.CS_H_CI_0086

namespace Boundless.Curated.CS_H_CI_0086.Prior
variable {n k : Nat}
def token (i : Fin n) (b : Bool) :=
  String.ofList ((if b then 'b' else 'a') :: List.replicate i.val 'x')

def label (u : Mask n) (s : String) :=
  let j := s.length-1
  if h : j<n then (s.toList.head? == some 'b') ^^ u ⟨j,h⟩ else false

theorem readLabel (u : Mask n) (i : Fin n) (b : Bool) :
    label u (token i b) = (b ^^ u i) := by
  have len : (token i b).length-1=i.val := by
    unfold token
    rw [String.length_ofList,List.length_cons,List.length_replicate]
    omega
  unfold label
  simp only [len,dite_eq_left i.isLt]
  cases b <;> simp [token]

def sign (b : Bool) : Rat := if b then 1 else -1
def model (u v : Mask n) : World n where
  text := token
  label := label u
  g s := arm (label u s)
  h _ := 0
  context _ := 0
  response i x _ := if v i then x else 1-x

theorem legal (hn : 0<n) (u v : Mask n) {G H : Rat} (g : unit G) (h : unit H) :
    valid (model u v) G H := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · intro i; simp [model,readLabel]
  · intro i; simp [model,unit]; grind
  · intro i b; simp [model,unit,arm]; grind
  · intro i x y hx hy; unfold unit at *; simp [model]; grind
  · intro i x y a b hx hy ha hb; simp [model,gap]; grind
  · intro b
    have z (x : Rat) : gap x x=0 := by unfold gap; grind
    simp only [model,z,constant hn]
    exact g.1
  · intro b
    have z : gap 0 0=0 := by unfold gap; grind
    simp only [model,z,constant hn]
    exact h.1

theorem contrast (u v : Mask n) : effect (model u v) = mean (fun i => sign (v i)) := by
  apply congrArg mean
  funext i
  simp only [model,sign]
  grind

def flip (u s : Mask n) : Mask n := fun i => u i ^^ s i
def adjust (b s : Mask n) : Mask n := fun i => b i && s i

theorem invisible (a b u v s : Mask n) (miss : ∀ i, a i → b i → s i = false) :
    observe (model (flip u (adjust b s)) (flip v s)) a b = observe (model u v) a b := by
  unfold observe
  congr 1
  · funext i
    split
    · congr 1
      funext j
      simp only [model,readLabel,flip,adjust]
      have z : (b i && s i)=false := by have := miss i; grind
      rw [z]; simp
    · rfl
  · funext i
    split
    · congr 1
      funext j
      simp only [model,readLabel,flip,adjust,arm]
      have aux (x y z t : Bool) :
          (if y ^^ z then (if t ^^ (x ^^ z) then (1:Rat) else 0)
           else 1-(if t ^^ (x ^^ z) then 1 else 0)) =
          (if y then (if t ^^ x then (1:Rat) else 0) else 1-(if t ^^ x then 1 else 0)) := by
        cases x <;> cases y <;> cases z <;> cases t <;> decide +kernel
      rw [show b i=true by assumption,Bool.true_and]
      exact aux _ _ _ _
    · rfl

def fair {m : Nat} (f : Mask m → Rat) := expect (1/2) f

theorem symmetry (s : Mask n) (F : Mask n → Rat) :
    fair (fun u => F (flip u s)) = fair F := by
  have aux (l : List (Fin n)) (u : Mask n) :
      integrate (1/2) (fun a => F (flip a s)) l u = integrate (1/2) F l (flip u s) := by
    induction l generalizing u with
    | nil => rfl
    | cons i l ih =>
      have e (b : Bool) : flip (fun j => if j=i then b else u j) s =
          fun j => if j=i then b ^^ s i else flip u s j := by
        funext j
        by_cases h : j=i <;> simp [h,flip]
      rw [integrate,integrate,ih,ih,e,e]
      cases s i <;> simp only [Bool.xor_false,Bool.xor_true,Bool.not_true,Bool.not_false]
      · have : (1:Rat)/2=1-1/2 := by decide +kernel
        grind
  have forget (l : List (Fin n)) (u v : Mask n) (eq : ∀ i, i ∉ l → u i=v i) :
      integrate (1/2) F l u = integrate (1/2) F l v := by
    induction l generalizing u v with
    | nil =>
      have : u=v := funext fun i => eq i (by simp)
      rw [this]
    | cons i l ih =>
      rw [integrate,integrate]
      have t (b : Bool) := ih (fun j => if j=i then b else u j) (fun j => if j=i then b else v j)
        (by intro j hj; split <;> grind)
      rw [t,t]
  unfold fair expect
  rw [aux]
  exact forget _ _ _ (by simp)

theorem linear (p A B : Rat) (f g : Mask n → Rat) :
    expect p (fun a => A*f a+B*g a)=A*expect p f+B*expect p g := by
  have aux (l : List (Fin n)) (a : Mask n) :
      integrate p (fun b => A*f b+B*g b) l a =
      A*integrate p f l a + B*integrate p g l a := by
    induction l generalizing a with
    | nil => rfl
    | cons i l ih => rw [integrate,integrate,integrate,ih,ih]; grind
  exact aux _ _

theorem order (p : Rat) (hp : unit p) (f g : Mask n → Rat) (h : ∀ a, f a≤g a) :
    expect p f≤expect p g := by
  have aux (l : List (Fin n)) (a : Mask n) : integrate p f l a≤integrate p g l a := by
    induction l generalizing a with
    | nil => exact h a
    | cons i l ih =>
      have t := times hp.1 (ih (fun j => if j=i then true else a j))
      have d := times (show 0≤1-p by have := hp.2; grind) (ih (fun j => if j=i then false else a j))
      rw [integrate,integrate]
      grind
  exact aux _ _

theorem add (p : Rat) (f g : Mask n → Rat) :
    expect p (fun a => f a + g a) = expect p f + expect p g := by
  simpa only [Rat.one_mul] using linear p 1 1 f g

theorem pureE (p x : Rat) : expect p (fun _ : Mask n => x)=x := by
  have aux (l : List (Fin n)) (a : Mask n) : integrate p (fun _ => x) l a=x := by
    induction l generalizing a with
    | nil => rfl
    | cons i l ih => rw [integrate,ih,ih]; grind
  exact aux _ _

def signs (group : Fin n → Fin k) (v : Mask k) := fun i => v (group i)
def hidden (group : Fin n → Fin k) (s v : Mask k) :=
  sumOn (allI n) (fun i => if s (group i) then sign (v (group i)) else 0)
def loss (e : Data n → Rat) (a b : Mask n) (group : Fin n → Fin k)
    (v : Mask k) (u : Mask n) :=
  let w := model u (signs group v)
  (e (observe w a b)-effect w)^2

theorem shift (group : Fin n → Fin k) (s v : Mask k) :
    sumOn (allI n) (fun i => sign (v (group i))) -
    sumOn (allI n) (fun i => sign (flip v s (group i))) = 2*hidden group s v := by
  unfold hidden sumOn
  induction allI n with
  | nil => simp; grind
  | cons i l ih =>
    have z (x y : Bool) : sign x-sign (x ^^ y)=2*(if y then sign x else 0) := by
      cases x <;> cases y <;> decide +kernel
    have t := z (v (group i)) (s (group i))
    simp only [List.map_cons,List.sum_cons,flip] at ih ⊢
    grind

theorem sqPos (x : Rat) : 0≤x^2 := by
  by_cases h : 0≤x
  · have := Rat.mul_nonneg h h; grind
  · have y : 0≤ -x := by grind
    have := Rat.mul_nonneg y y; grind

theorem two (hn : 0<(n:Rat)) (e : Data n → Rat) (a b : Mask n)
    (group : Fin n → Fin k) (s v : Mask k) (u : Mask n)
    (miss : ∀ i, a i → b i → s (group i)=false) :
    2*(hidden group s v)^2 ≤ (n:Rat)^2*(loss e a b group v u +
      loss e a b group (flip v s) (flip u (adjust b (signs group s))) ) := by
  have eq := invisible a b u (signs group v) (signs group s) miss
  have mul (f : Fin n → Rat) : (n:Rat)*mean f=sumOn (allI n) f := by
    have := Rat.div_mul_cancel (a:=sumOn (allI n) f) (show (n:Rat)≠0 by grind)
    change (n:Rat)*(sumOn (allI n) f/n)=_
    grind
  have aux (x y z h : Rat) (d : (n:Rat)*y-n*z=2*h) :
      2*h^2≤(n:Rat)^2*((x-y)^2+(x-z)^2) := by
    have := sqPos ((n:Rat)*(2*x-y-z))
    have eqn : 2*((n:Rat)^2*((x-y)^2+(x-z)^2)) =
        ((n:Rat)*y-n*z)^2 + ((n:Rat)*(2*x-y-z))^2 := by grind
    rw [d] at eqn
    have le : (2*h)^2 ≤ 2*((n:Rat)^2*((x-y)^2+(x-z)^2)) := by rw [eqn]; grind
    have t : (2*h)^2=2*(2*h^2) := by grind
    rw [t] at le
    exact cancelPos (by decide +kernel) le
  change observe (model _ (signs group (flip v s))) _ _ = _ at eq
  unfold loss
  simp only [eq,contrast]
  apply aux
  rw [mul,mul]
  exact shift _ _ _

theorem scale (p c : Rat) (F : Mask n → Rat) :
    expect p (fun a => c*F a)=c*expect p F := by
  simpa only [Rat.zero_mul,Rat.add_zero] using linear p c 0 F F

theorem posterior (hn : 0<(n:Rat)) (e : Data n → Rat) (a b : Mask n)
    (group : Fin n → Fin k) (s : Mask k)
    (miss : ∀ i, a i → b i → s (group i)=false) :
    fair (fun v => (hidden group s v)^2) ≤
      (n:Rat)^2*fair (fun v => fair (loss e a b group v)) := by
  let F := fun v => fair (loss e a b group v)
  have hp : unit (1/2) := by unfold unit; decide +kernel
  have each (v : Mask k) : 2*(hidden group s v)^2 ≤ (n:Rat)^2*(F v + F (flip v s)) := by
    have t := order _ hp _ _ (two hn e a b group s v · miss)
    rw [pureE,scale,add] at t
    have q := symmetry (adjust b (signs group s)) (loss e a b group (flip v s))
    unfold fair at q
    rw [q] at t
    exact t
  have z := order _ hp _ _ each
  rw [scale,scale,add] at z
  have r := symmetry s F
  unfold fair at r
  rw [r] at z
  change _ ≤ (n:Rat)^2*fair F
  unfold fair
  grind

theorem sumExpect (p : Rat) (xs : List (Fin n)) (F : Mask k → Fin n → Rat) :
    expect p (fun a => sumOn xs (F a)) = sumOn xs (fun i => expect p (fun a => F a i)) := by
  unfold sumOn
  induction xs with
  | nil => simp only [List.map_nil,List.sum_nil,pureE]
  | cons i xs ih => simp only [List.map_cons,List.sum_cons,add,ih]

theorem sumMul (xs : List (Fin n)) (f : Fin n → Rat) (y : Rat) :
    sumOn xs f*y=sumOn xs (fun i => f i*y) := by
  unfold sumOn
  induction xs with
  | nil => simp
  | cons i xs ih => simp only [List.map_cons,List.sum_cons]; grind

theorem expand (xs : List (Fin n)) (f : Fin n → Rat) :
    (sumOn xs f)^2=sumOn xs (fun i => sumOn xs (fun j => f j*f i)) := by
  rw [show (sumOn xs f)^2=sumOn xs f*sumOn xs f by grind,sumMul]
  unfold sumOn
  apply congrArg List.sum
  apply List.map_congr_left
  intro i _
  rw [show f i*(xs.map f).sum=(xs.map f).sum*f i by grind]
  exact sumMul _ _ _

def bit (s v : Mask k) (i : Fin k) := if s i then sign (v i) else 0

theorem cross (s : Mask k) (i j : Fin k) :
    fair (fun v => bit s v j * bit s v i) = if j=i ∧ s i then 1 else 0 := by
  by_cases e : j=i
  · subst j
    have t (v : Mask k) : bit s v i * bit s v i = if s i then 1 else 0 := by
      unfold bit sign
      grind
    simp only [t,fair,pureE,true_and]
  · let m := fun l => decide (l=i)
    let f := fun v => bit s v j * bit s v i
    have z := symmetry m f
    have a (v : Mask k) : f (flip v m) = (-1)*f v := by
      simp [f,flip,m,bit,sign,e]
      grind
    unfold fair at z
    simp only [a,scale] at z
    simp only [e,false_and,ite_false]
    change expect (1/2) f=0
    grind

def pairs (group : Fin n → Fin k) (s : Mask k) :=
  sumOn (allI n) fun i => sumOn (allI n) fun j =>
    if group j=group i ∧ s (group i) then 1 else 0

theorem pairCount (group : Fin n → Fin k) (s : Mask k) :
    fair (fun v => (hidden group s v)^2)=pairs group s := by
  unfold fair hidden pairs
  simp only [expand,sumExpect]
  apply congrArg List.sum
  apply List.map_congr_left
  intro i _
  apply congrArg List.sum
  apply List.map_congr_left
  intro j _
  exact cross s _ _

theorem commute (p q : Rat) (F : Mask n → Mask k → Rat) :
    (expect p fun a => expect q (F a)) = expect q (fun b => expect p (fun a => F a b)) := by
  have aux (xs : List (Fin n)) (u : Mask n) :
      integrate p (fun a => expect q (F a)) xs u =
        expect q (fun b => integrate p (fun a => F a b) xs u) := by
    induction xs generalizing u with
    | nil => rfl
    | cons i xs ih =>
      rw [integrate,ih,ih]
      simp only [integrate,linear]
  exact aux _ _

theorem attain (F : Mask n → Rat) : ∃ u, fair F ≤ F u := by
  have aux (xs : List (Fin n)) (u : Mask n) : ∃ v, integrate (1/2) F xs u ≤ F v := by
    induction xs generalizing u with
    | nil => exact ⟨u, Rat.le_refl⟩
    | cons i xs ih =>
      obtain ⟨v,hv⟩ := ih (fun j => if j=i then true else u j)
      obtain ⟨w,hw⟩ := ih (fun j => if j=i then false else u j)
      rw [integrate]
      have h : 0≤(1:Rat)/2 := by decide +kernel
      have g : 0≤1-(1:Rat)/2 := by decide +kernel
      by_cases q : F v≤F w
      · have := times h (Rat.le_trans hv q)
        have := times g hw
        exact ⟨w,by grind⟩
      · have := times g (Rat.le_trans hw (show F w≤F v by grind))
        have := times h hv
        exact ⟨v,by grind⟩
  exact aux _ _

theorem swapPanels (p q : Rat) (F : Mask n → Mask n → Mask k → Rat) :
    (expect p fun a => expect q fun b => fair (F a b)) =
      fair (fun v => expect p fun a => expect q fun b => F a b v) := by
  unfold fair
  have h (a : Mask n) := commute q (1/2) (F a)
  simp only [h]
  exact commute _ _ _

theorem blockLower (hn : 0<n) (p q G H : Rat) (hp : unit p) (hq : unit q)
    (g : unit G) (h : unit H) (group : Fin n → Fin k) (e : Data n → Rat)
    (s : Mask n → Mask n → Mask k)
    (miss : ∀ a b i, a i → b i → s a b (group i)=false) :
    ∃ w, valid w G H ∧
      (expect p fun a => expect q fun b => pairs group (s a b)) ≤ (n:Rat)^2*risk p q e w := by
  have nz := Rat.natCast_pos.mpr hn
  let F := fun a b v => fair (loss e a b group v)
  have hh (a b : Mask n) : pairs group (s a b) ≤ (n:Rat)^2 * fair (F a b) := by
    rw [← pairCount]
    exact posterior nz e a b group _ (miss a b)
  have lo := order p hp _ _ (fun a => order q hq _ _ (hh a))
  simp only [scale] at lo
  rw [swapPanels p q F] at lo
  obtain ⟨v,hv⟩ := attain (fun v => expect p fun a => expect q fun b => F a b v)
  unfold F at hv
  have z := swapPanels p q (fun a b => loss e a b group v)
  rw [z] at hv
  obtain ⟨u,hu⟩ := attain (fun u => expect p fun a => expect q fun b => loss e a b group v u)
  refine ⟨model u (signs group v),legal hn _ _ g h,?_⟩
  exact Rat.le_trans lo (times (by have := Rat.mul_pos nz nz; grind) (Rat.le_trans hv hu))
end Boundless.Curated.CS_H_CI_0086.Prior

namespace Boundless.Curated.CS_H_CI_0086.Prior
variable {n : Nat}

theorem marginal (p : Rat) (i : Fin n) :
    expect p (fun a => if a i then 1 else 0) = p := by
  let F := fun a : Mask n => if a i then (1:Rat) else 0
  have aux (xs : List (Fin n)) (a : Mask n) :
      integrate p F xs a = if i ∈ xs then p else F a := by
    induction xs generalizing a with
    | nil => simp [integrate]
    | cons j xs ih =>
      rw [integrate,ih,ih]
      unfold F
      by_cases e : i=j
      · subst j; by_cases h : i ∈ xs <;> simp [h] <;> grind
      · by_cases h : i ∈ xs <;> simp [h,e] <;> grind
  change integrate p F (allI n) (fun _ => false) = p
  rw [aux,ite_eq_left (by simp [allI])]

def hit (a b : Mask n) (i : Fin n) : Rat := if a i then (if b i then 1 else 0) else 0
def avg (p q : Rat) (F : Mask n → Mask n → Rat) := expect p fun a => expect q (F a)

theorem hitProb (p q : Rat) (i : Fin n) : avg p q (fun a b => hit a b i)=p*q := by
  have aux (a : Mask n) : expect q (fun b => hit a b i)=q*(if a i then 1 else 0) := by
    cases h : a i <;> simp [hit,h,pureE,marginal]
  unfold avg
  simp only [aux,scale,marginal]
  grind

theorem avgSum (p q : Rat) (xs : List (Fin n)) (f : Mask n → Mask n → Fin n → Rat) :
    avg p q (fun a b => sumOn xs (f a b))=sumOn xs (fun i => avg p q (fun a b => f a b i)) := by
  unfold avg
  simp only [sumExpect]

theorem avgLe {p q : Rat} (hp : unit p) (hq : unit q) (f g : Mask n → Mask n → Rat)
    (h : ∀ a b, f a b ≤ g a b) : avg p q f ≤ avg p q g :=
  order _ hp _ _ (fun a => order _ hq _ _ (h a))

theorem constSum (xs : List (Fin n)) (x : Rat) :
    sumOn xs (fun _ => x) = (xs.length:Rat)*x := by
  unfold sumOn
  induction xs with
  | nil => simp
  | cons i xs ih => rw [List.map_cons,List.sum_cons,ih,List.length_cons]; simp; grind

theorem countSum (xs : List (Fin n)) (P : Fin n → Bool) (x : Rat) :
    sumOn xs (fun i => if P i then x else 0) = ((xs.filter P).length:Rat)*x := by
  unfold sumOn
  induction xs with
  | nil => simp
  | cons i xs ih =>
    rw [List.map_cons,List.sum_cons,ih,List.filter_cons]
    cases h : P i <;> simp <;> grind

theorem monoSum (xs : List (Fin n)) (f g : Fin n → Rat) (h : ∀ i, f i ≤ g i) :
    sumOn xs f≤sumOn xs g := by
  unfold sumOn
  induction xs with
  | nil => exact Rat.le_refl
  | cons i xs ih => rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons]; have := h i; grind

def unseen (xs : List (Fin n)) (a b : Mask n) :=
  !(xs.any fun i => a i && b i)

theorem unionBound (xs : List (Fin n)) (a b : Mask n) :
    1 ≤ (if unseen xs a b then (1:Rat) else 0) + sumOn xs (hit a b) := by
  have pos (l : List (Fin n)) : 0 ≤ sumOn l (hit a b) := by
    have t := monoSum l (fun _ => 0) (hit a b) (by intro i; unfold hit; grind)
    rw [constSum] at t
    grind
  unfold unseen sumOn
  induction xs with
  | nil => simp; grind
  | cons i xs ih =>
    have := pos xs
    unfold sumOn at this
    simp only [List.map_cons,List.sum_cons,List.any_cons]
    by_cases ha : a i = true <;> by_cases hb : b i = true <;> simp [hit,ha,hb] at * <;> grind

theorem probMiss {p q : Rat} (hp : unit p) (hq : unit q) (xs : List (Fin n)) :
    1-xs.length*(p*q) ≤ avg p q (fun a b => if unseen xs a b then 1 else 0) := by
  have h := avgLe hp hq _ _ (unionBound xs)
  have e := avgSum p q xs hit
  simp only [hitProb,constSum] at e
  unfold avg at *
  simp only [pureE,add] at h
  grind

def bucket (d : Nat) (i : Fin n) : Fin n :=
  ⟨i.val/d, Nat.lt_of_le_of_lt (Nat.div_le_self _ _) i.isLt⟩
def members (d : Nat) (i : Fin n) := (allI n).filter (fun j => decide (bucket d j=i))
def missing (d : Nat) (a b : Mask n) : Mask n := fun i => unseen (members d i) a b

theorem validMiss (d : Nat) (a b : Mask n) (i : Fin n) (ha : a i) (hb : b i) :
    missing d a b (bucket d i)=false := by
  have h : i ∈ members d (bucket d i) := by simp [members,allI]
  have t : (members d (bucket d i)).any (fun j => a j && b j) := by
    exact List.any_eq_true.mpr ⟨i,h,by simp [ha,hb]⟩
  simp [missing,unseen,t]

theorem countRange (P : Nat → Bool) :
    ((allI n).filter (fun i => P i.val)).length=((List.range n).filter P).length := by
  have e : (allI n).map Fin.val=List.range n := by
    apply List.ext_getElem (by simp [allI])
    intro i hi hj
    simp [allI]
  rw [← e,List.filter_map,List.length_map]
  rfl

theorem full (d : Nat) (hd : 0<d) (i : Fin n) (hi : i.val+d≤n) :
    (members d (bucket d i)).length=d := by
  let k := i.val/d
  let P := fun j : Nat => decide (j/d=k)
  have z : k*d+d≤n := by have : k*d≤i.val := Nat.div_mul_le_self _ _; omega
  unfold members
  simp only [bucket,Fin.mk.injEq]
  rw [countRange (n:=n) P]
  have l : (List.range (k*d)).filter P=[] := by
    apply List.filter_eq_nil_iff.mpr
    intro j hj
    have := (Nat.div_lt_iff_lt_mul hd).mpr (List.mem_range.mp hj)
    simp [P,Nat.ne_of_lt this]
  have m : ((List.range d).map (fun t => k*d+t)).filter P =
      (List.range d).map (fun t => k*d+t) := by
    apply List.filter_eq_self.mpr
    intro j hj
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hj
    have ht' := List.mem_range.mp ht
    exact decide_eq_true (Nat.div_eq_of_lt_le (by omega) (by rw [Nat.succ_mul]; omega))
  have r : ((List.range (n-(k*d+d))).map (fun t => k*d+d+t)).filter P=[] := by
    apply List.filter_eq_nil_iff.mpr
    intro j hj
    obtain ⟨t,_,rfl⟩ := List.mem_map.mp hj
    have u : k+1≤(k*d+d+t)/d := (Nat.le_div_iff_mul_le hd).mpr (by rw [Nat.succ_mul]; omega)
    simp [P,show (k*d+d+t)/d≠k by omega]
  have split : List.range n=List.range (k*d+d) ++ (List.range (n-(k*d+d))).map
      (fun t => k*d+d+t) := by rw [← List.range_add,Nat.add_sub_of_le z]
  rw [split,List.range_add,List.filter_append,List.filter_append,l,m,r]
  simp

def row (d : Nat) (a b : Mask n) (i : Fin n) :=
  sumOn (allI n) fun j =>
    if bucket d j=bucket d i ∧ missing d a b (bucket d i) then 1 else 0

theorem evalRow (d : Nat) (a b : Mask n) (i : Fin n) :
    row d a b i = ((members d (bucket d i)).length:Rat) *
      (if unseen (members d (bucket d i)) a b then 1 else 0) := by
  unfold row missing members
  rw [← countSum (allI n) (fun j => decide (bucket d j=bucket d i))]
  apply congrArg List.sum
  apply List.map_congr_left
  intro j _
  simp only [decide_eq_true_eq]
  grind

theorem estimateRow {p q : Rat} (hp : unit p) (hq : unit q)
    (d : Nat) (hd : 0<d) (i : Fin n) :
    (if i.val+d≤n then (d:Rat)*(1-d*(p*q)) else 0) ≤
      avg p q (fun a b => row d a b i) := by
  simp only [evalRow,avg,scale]
  split
  next hi =>
    have t := probMiss hp hq (members d (bucket d i))
    rw [full d hd i hi] at t ⊢
    exact times Rat.natCast_nonneg t
  next =>
    have t := avgLe hp hq (fun _ _ : Mask n => 0)
      (fun a b => if unseen (members d (bucket d i)) a b then 1 else 0)
      (by intro a b; grind)
    simp only [avg,pureE] at t
    exact Rat.mul_nonneg Rat.natCast_nonneg t

theorem prefixSize (d : Nat) (hd : 0<d) (dn : d≤n) :
    ((allI n).filter (fun i => decide (i.val+d≤n))).length = n+1-d := by
  rw [countRange (fun j => decide (j+d≤n))]
  let m := n+1-d
  let P := fun i => decide (i+d≤n)
  have e : List.range n = List.range m ++ (List.range (n-m)).map (fun t => m+t) := by
    rw [← List.range_add,Nat.add_sub_of_le (by omega)]
  have a : (List.range m).filter P=List.range m := by
    apply List.filter_eq_self.mpr
    intro i hi
    have := List.mem_range.mp hi
    exact decide_eq_true (by omega)
  have b : ((List.range (n-m)).map (fun t => m+t)).filter P=[] := by
    apply List.filter_eq_nil_iff.mpr
    intro i hi
    obtain ⟨t,_,rfl⟩ := List.mem_map.mp hi
    simp [P]; omega
  rw [e,List.filter_append,a,b]
  simp [m]

theorem rawLower (hn : 0<n) (p q G H : Rat) (hp : unit p) (hq : unit q)
    (g : unit G) (h : unit H) (e : Data n → Rat) (d : Nat) (hd : 0<d) (dn : d≤n) :
    ∃ w, valid w G H ∧ ((n+1-d:Nat):Rat)*(d*(1-d*(p*q))) ≤ (n:Rat)^2*risk p q e w := by
  obtain ⟨w,hw,t⟩ := blockLower hn p q G H hp hq g h (bucket d) e (missing d) (validMiss d)
  refine ⟨w,hw,Rat.le_trans ?_ t⟩
  change _ ≤ avg p q (fun a b => sumOn (allI n) (row d a b))
  rw [avgSum]
  have r := monoSum (allI n) _ _ (estimateRow hp hq d hd)
  have l := countSum (allI n) (fun i => decide (i.val+d≤n)) ((d:Rat)*(1-d*(p*q)))
  rw [prefixSize d hd dn] at l
  simp only [decide_eq_true_eq] at l
  rw [← l]
  exact r

theorem maximal (P : Nat → Prop) (one : P 1) (n : Nat) (hn : 0<n) :
    ∃ d : Nat, 0<d ∧ d≤n ∧ P d ∧ (d=n ∨ ¬P (d+1)) := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases a : P (n+1)
    · exact ⟨_,hn,Nat.le_refl _,a,Or.inl rfl⟩
    have t : 0<n := by by_cases e : n=0; subst n; contradiction; omega
    obtain ⟨d,hd,dn,h,q⟩ := ih t
    exact ⟨d,hd,by omega,h,Or.inr (by rcases q with rfl|q <;> assumption)⟩

theorem chooseSize (hn : 0<n) (s : Rat) (hs : unit s) (small : 2*s≤1) :
    ∃ d : Nat, 0<d ∧ d≤n ∧ (n:Rat) ≤ 2*((n+1-d:Nat):Rat) ∧
      2*d*s≤1 ∧ (n:Rat)≤4*d*(1+n*s) := by
  let P := fun j : Nat => 2*j≤n+1 ∧ 2*(j:Rat)*s≤1
  have a : P 1 := ⟨by omega,by simpa using small⟩
  obtain ⟨d,hd,dn,⟨u,v⟩,q⟩ := maximal P a n hn
  have pd : 0<(d:Rat) := Rat.natCast_pos.mpr hd
  have pn : 0<(n:Rat) := Rat.natCast_pos.mpr hn
  have t := Rat.mul_nonneg (show 0≤(d:Rat) by grind) (Rat.mul_nonneg (show 0≤(n:Rat) by grind) hs.1)
  have lb : (n:Rat)≤2*((n+1-d:Nat):Rat) := by
    have r := Rat.natCast_le_natCast.mpr (show n≤(n+1-d)+(n+1-d) by omega)
    simp at r
    grind
  refine ⟨d,hd,dn,lb,v,?_⟩
  by_cases z : n≤4*d
  · have z' := Rat.natCast_le_natCast.mpr z
    simp at z'
    grind
  have e : ¬2*((d+1:Nat):Rat)*s≤1 := by
    intro e
    rcases q with eq|no
    · omega
    · exact no ⟨by omega,e⟩
  have d1 : 1≤(d:Rat) := by simpa using Rat.natCast_le_natCast.mpr (show 1≤d by omega)
  simp at e
  have r := times hs.1 d1
  have f := times (show 0≤(n:Rat) by grind) (show 1≤4*(d:Rat)*s by grind)
  grind

theorem sparseCase (N D M s R : Rat) (pn : 0<N) (pd : 0<D) (hs : unit s)
    (m : N≤2*M) (v : 2*D*s≤1) (t : N≤4*D*(1+N*s))
    (h : M*(D*(1-D*s))≤N^2*R) :
    (1-s)/(1+N*s) ≤ 16*R := by
  have a := times (show 0≤M*D by exact Rat.mul_nonneg (by grind) (by grind))
    (show 1≤2*(1-D*s) by grind)
  have b := times (show 0≤D by grind) m
  have c : D ≤ 4*N*R := by
    apply cancelPos pn
    grind
  have p : 0<1+N*s := by
    have := Rat.mul_nonneg (show 0≤N by grind) hs.1
    grind
  have d := times (show 0≤1+N*s by grind) c
  have f : 1≤(1+N*s)*(16*R) := by
    apply cancelPos pn
    grind
  have z := Rat.div_mul_cancel (a:=1-s) (show 1+N*s≠0 by grind)
  apply cancelPos p
  have := hs.1
  grind

theorem denseCase (N s R : Rat) (pn : 0<N) (hs : unit s)
    (big : ¬2*s≤1) (h : N*(1-s)≤N^2*R) :
    (1-s)/(1+N*s) ≤ 16*R := by
  have a : 1-s≤N*R := by apply cancelPos pn; grind
  have b : 0≤R := by apply cancelPos pn; have := hs.2; grind
  have c := times b (show N≤16*(1+N*s) by
    have := times (show 0≤N by grind) (show 1≤2*s by grind)
    grind)
  have p : 0<1+N*s := by
    have := Rat.mul_nonneg (show 0≤N by grind) hs.1
    grind
  have z := Rat.div_mul_cancel (a:=1-s) (show 1+N*s≠0 by grind)
  apply cancelPos p
  grind

theorem sampling (hn : 0<n) (p q G H : Rat) (hp : unit p) (hq : unit q)
    (g : unit G) (h : unit H) (e : Data n → Rat) :
    ∃ w, valid w G H ∧ (1-p*q)/(1+(n:Rat)*p*q) ≤ 16*risk p q e w := by
  have pn := Rat.natCast_pos.mpr hn
  have hs : unit (p*q) := by
    have := times hp.1 hq.2
    exact ⟨Rat.mul_nonneg hp.1 hq.1,by have := hp.2; grind⟩
  rw [show (n:Rat)*p*q=n*(p*q) by grind]
  by_cases small : 2*(p*q)≤1
  · obtain ⟨d,hd,dn,m,v,t⟩ := chooseSize hn _ hs small
    obtain ⟨w,hw,b⟩ := rawLower hn p q G H hp hq g h e d hd dn
    exact ⟨w,hw,sparseCase _ _ _ _ _ pn (Rat.natCast_pos.mpr hd) hs m v t b⟩
  · obtain ⟨w,hw,b⟩ := rawLower hn p q G H hp hq g h e 1 (by decide) hn
    refine ⟨w,hw,denseCase _ _ _ pn hs small ?_⟩
    simpa using b

theorem solved : OpenProblem := by
  refine ⟨1/32,4,by decide +kernel,by decide +kernel,?_⟩
  intro n p q G H hn hp hq g h
  refine ⟨dictionaryUpper hn p q G H hp hq,?_⟩
  intro e
  obtain ⟨x,hx,a⟩ := biasFloor hn p q G H hp hq g h e
  obtain ⟨y,hy,b⟩ := sampling hn p q G H hp hq g h e
  have c : (1:Rat)/32*32=1 := by decide +kernel
  unfold rate
  by_cases r : risk p q e x ≤ risk p q e y
  · exact ⟨y,hy,by grind⟩
  · exact ⟨x,hx,by grind⟩
end Boundless.Curated.CS_H_CI_0086.Prior

theorem BR.solution : Boundless.Curated.CS_H_CI_0086.OpenProblem := by
  exact Boundless.Curated.CS_H_CI_0086.Prior.solved
#print axioms BR.solution
