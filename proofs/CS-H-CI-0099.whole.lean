import Boundless.Problems.Curated.CS_H_CI_0099
-- Bin Huang (@benny108), assisted by OpenAI Codex. CS-H-CI-0099, promoted in #1445.
namespace Boundless.Curated.CS_H_CI_0099
open Skill
def noisy (v : Bool) : Rat := if v then 3/4 else 1/4
def exactBit (v : Bool) : Rat := if v then 1 else 0
def firstWorld (c : Skill) : Model where
  mass _ := 1/8
  probe _ _ := noisy
  correct s := exactBit (read s c)
def secondWorld (c : Skill) : Model where
  mass _ := 1/8
  probe i j := if i=c ∧ j=false then exactBit else noisy
  correct s := noisy (read s c)

theorem legalPair (c : Skill) :
    valid (1/8) (1/2) (firstWorld c) ∧ valid (1/8) (1/2) (secondWorld c) := by
  have h (v : Bool) : unit (noisy v) ∧ unit (exactBit v) := by
    cases v <;> unfold unit <;> decide +kernel
  have a : noisy false+1/2≤noisy true := by decide +kernel
  have b : exactBit false+1/2≤exactBit true := by decide +kernel
  constructor
  · exact ⟨by simp only [sum8,firstWorld]; decide +kernel,fun _ => Rat.le_refl,
      fun _ => (h _).2,fun _ _ _ => (h _).1,fun _ _ => a⟩
  · refine ⟨?_,fun _ => Rat.le_refl,fun _ => (h _).1,?_,?_⟩
    · simp only [secondWorld,sum8]; decide +kernel
    · intro i j v
      simp only [secondWorld]
      split <;> exact (by have := h v; grind)
    · intro i j
      simp only [secondWorld]
      split <;> assumption

theorem singleMatch (c : Skill) (T : Test) (miss : T c true=none) (b : Bool) :
    moment (firstWorld c) T b = moment (secondWorld c) T b := by
  cases h : T c false <;> cases c <;> cases b <;>
    simp [moment,sum8,pair,firstWorld,secondWorld,read,miss,h,factor,noisy,exactBit] <;> grind

theorem necessity (c : Skill) : ∃ m l : Model, valid (1/8) (1/2) m ∧ valid (1/8) (1/2) l ∧
    (∀ T, allowed T → T c true = none → ∀ b, moment m T b = moment l T b) ∧
    ∀ s, contribution m c s = 1 ∧ contribution l c s = 1/2 := by
  refine ⟨firstWorld c,secondWorld c,(legalPair c).1,(legalPair c).2,
    fun T _ h b => singleMatch c T h b,?_⟩
  intro s
  cases c <;> simp [contribution,firstWorld,secondWorld,setBit,read,noisy,exactBit] <;> decide +kernel
end Boundless.Curated.CS_H_CI_0099

namespace Boundless.Curated.CS_H_CI_0099
open Skill

def isolate (m l : Model) (s : State) : Test :=
  fun c j => some ((if j then l else m).probe c j (!(read s c)))

theorem admissible {a g : Rat} {m l : Model} (hm : valid a g m) (hl : valid a g l)
    (s : State) : allowed (isolate m l s) := by
  intro c j t h
  unfold isolate at h
  cases j <;> simp at h <;> subst t
  · exact hm.2.2.2.1 _ _ _
  · exact hl.2.2.2.1 _ _ _

theorem uniqueSum (F : State → Rat) (s : State) (h : ∀ t, t≠s → F t=0) :
    sum8 F=F s := by
  have e : F = fun t => if t=s then F s else 0 := by
    funext t
    split
    · grind
    · exact h t (by assumption)
  conv => lhs; rw [e]
  obtain ⟨x,y,z⟩ := s
  cases x <;> cases y <;> cases z <;> simp [sum8,Rat.add_zero,Rat.zero_add]

def load (m : Model) (T : Test) (s : State) :=
  m.mass s * pair m s T knowledge * pair m s T reasoning * pair m s T prior

theorem isolateMoment (m l z : Model) (s : State) (b : Bool) (hz : z=m ∨ z=l) :
    moment z (isolate m l s) b =
      load z (isolate m l s) s * (if b then z.correct s else 1) := by
  apply uniqueSum _ s
  intro t ne
  have kill (c : Skill) (d : read t c≠read s c) : pair z t (isolate m l s) c=0 := by
    have e : (!(read s c))=read t c := by cases h : read s c <;> cases i : read t c <;> grind
    rcases hz with rfl|rfl <;> simp [pair,isolate,factor,e] <;> grind
  have u : read t knowledge≠read s knowledge ∨ read t reasoning≠read s reasoning ∨
      read t prior≠read s prior := by cases t; cases s; simp [read] at *; grind
  rcases u with h|h|h
  · rw [kill knowledge h]; grind
  · rw [kill reasoning h]; grind
  · rw [kill prior h]; grind
end Boundless.Curated.CS_H_CI_0099

namespace Boundless.Curated.CS_H_CI_0099
open Skill
variable {a g d : Rat} {m l : Model}
theorem scale {x y z : Rat} (p : 0≤z) (h : x≤y) : z*x≤z*y := by
  have := Rat.mul_nonneg p (show 0≤y-x by grind)
  grind

theorem product {x y X Y : Rat} (p : 0≤x) (q : 0≤y) (u : x≤X) (v : y≤Y) :
    x*y ≤ X*Y := by
  have := scale p v
  have := scale (show 0≤Y by grind) u
  grind

theorem sumLower (f : State → Rat) (h : ∀ s, 0≤f s) (s : State) : f s ≤ sum8 f := by
  have aux (x y z : Bool) := h ⟨x,y,z⟩
  have := aux false false false
  have := aux false false true
  have := aux false true false
  have := aux false true true
  have := aux true false false
  have := aux true false true
  have := aux true true false
  have := aux true true true
  obtain ⟨i,j,k⟩ := s
  unfold sum8
  cases i <;> cases j <;> cases k <;> grind

def single (c : Skill) : Test := fun i j => if i=c ∧ j=true then some 0 else none
def marginal (m : Model) (c : Skill) :=
  sum8 (fun s => m.mass s * m.probe c true (read s c))

theorem observable (c : Skill) (m : Model) : moment m (single c) false = marginal m c := by
  unfold moment marginal
  apply congrArg sum8
  funext s
  cases c <;> simp [single,pair,factor] <;> grind

theorem margins (pa : 0<a) (pg : 0<g) (hm : valid a g m) (c : Skill) :
    m.probe c true false+a*g ≤ marginal m c ∧
    marginal m c+a*g ≤ m.probe c true true := by
  let lo := m.probe c true false
  let hi := m.probe c true true
  have sep : lo+g ≤ hi := hm.2.2.2.2 c true
  have pos (s : State) : 0≤m.mass s := by have := hm.2.1 s; grind
  have loP (s : State) : 0≤m.mass s*(m.probe c true (read s c)-lo) := by
    apply Rat.mul_nonneg (pos s)
    change m.probe c true false + g ≤ m.probe c true true at sep
    unfold lo
    cases read s c <;> grind
  have hiP (s : State) : 0≤m.mass s*(hi-m.probe c true (read s c)) := by
    apply Rat.mul_nonneg (pos s)
    change m.probe c true false + g ≤ m.probe c true true at sep
    unfold hi
    cases read s c <;> grind
  let F := fun s => m.mass s*(m.probe c true (read s c)-lo)
  let G := fun s => m.mass s*(hi-m.probe c true (read s c))
  have e : sum8 F = marginal m c-lo := by
    have eq : sum8 F=marginal m c-sum8 m.mass*lo := by unfold F marginal sum8; grind
    rw [eq,hm.1]; grind
  have f : sum8 G = hi-marginal m c := by
    have eq : sum8 G=sum8 m.mass*hi-marginal m c := by unfold G marginal sum8; grind
    rw [eq,hm.1]; grind
  let top : State := ⟨true,true,true⟩
  let bot : State := ⟨false,false,false⟩
  have u := Rat.le_trans (product (show 0≤a by grind) (show 0≤g by grind)
    (hm.2.1 top) (show g≤hi-lo by grind)) (show m.mass top*(hi-lo) ≤ sum8 F by
      have h := sumLower F loP top
      have ht : read top c=true := by cases c <;> rfl
      unfold F at h ⊢; rw [ht] at h; exact h)
  have v := Rat.le_trans (product (show 0≤a by grind) (show 0≤g by grind)
    (hm.2.1 bot) (show g≤hi-lo by grind)) (show m.mass bot*(hi-lo) ≤ sum8 G by
      have h := sumLower G hiP bot
      have ht : read bot c=false := by cases c <;> rfl
      unfold G at h ⊢; rw [ht] at h; exact h)
  rw [e] at u
  rw [f] at v
  change lo+a*g ≤ _ ∧ _ ≤ hi
  grind

theorem pairLower (pa : 0<a) (pg : 0<g) (hm : valid a g m) (hl : valid a g l)
    (h : agree d m l) (small : 2*d≤a*g) (s : State) (c : Skill) :
    a*g*g ≤ 2*pair m s (isolate m l s) c := by
  have ok : allowed (single c) := by
    intro i j t ht
    unfold single at ht
    split at ht
    · simp at ht; subst t; unfold unit; grind
    · contradiction
  have z := h _ ok false
  rw [observable,observable] at z
  unfold close at z
  obtain ⟨u,v⟩ := margins pa pg hm c
  obtain ⟨w,x⟩ := margins pa pg hl c
  have f := hm.2.2.2.2 c false
  have t : 0≤a*g := by have := Rat.mul_pos pa pg; grind
  simp only [pair,isolate,Bool.false_eq_true,ite_false,ite_true,factor]
  cases read s c
  · have := product t (show 0≤g by grind)
      (show a*g≤2*(l.probe c true true-m.probe c true false) by grind)
      (show g≤m.probe c false true-m.probe c false false by grind)
    simp only [Bool.not_false]
    grind
  · have := product t (show 0≤g by grind)
      (show a*g≤2*(m.probe c true true-l.probe c true false) by grind)
      (show g≤m.probe c false true-m.probe c false false by grind)
    simp only [Bool.not_true]
    grind

theorem loadLower (pa : 0<a) (pg : 0<g) (hm : valid a g m) (hl : valid a g l)
    (h : agree d m l) (small : 2*d≤a*g) (s : State) :
    a^4*g^6 ≤ 8*load m (isolate m l s) s := by
  let t := a*g*g
  have p : 0≤t := by have : 0<t := Rat.mul_pos (Rat.mul_pos pa pg) pg; grind
  have e := pairLower pa pg hm hl h small s
  have x := product (show 0≤a by grind) p (hm.2.1 s) (e knowledge)
  have y := product p p (e reasoning) (e prior)
  have u := product (Rat.mul_nonneg (show 0≤a by grind) p) (Rat.mul_nonneg p p) x y
  unfold load
  unfold t at *
  grind

theorem denominator (ha : unit a) (hg : unit g) (pa : 0<a) (pg : 0<g) :
    0<a^4*g^6 ∧ a^4*g^6 ≤ a*g := by
  have powers (x : Rat) (h : unit x) (p : 0<x) (n : Nat) :
      0<x^n ∧ x^(n+1)≤x := by
    induction n with
    | zero => simp; grind
    | succ n ih =>
      have pos := Rat.mul_pos ih.1 p
      have step := scale h.1 ih.2
      have endp := scale h.1 h.2
      simp only [Rat.pow_succ] at *; grind
  have u := powers a ha pa 3
  have v := powers g hg pg 5
  have z := Rat.mul_pos (Rat.mul_pos u.1 pa) (Rat.mul_pos v.1 pg)
  exact ⟨by grind,product (by have := Rat.mul_pos u.1 pa; grind)
    (by have := Rat.mul_pos v.1 pg; grind) u.2 v.2⟩

theorem cancel {x y z : Rat} (p : 0<z) (le : z*x≤z*y) : x≤y := by
  by_cases e : y<x
  · have := Rat.mul_lt_mul_of_pos_left e p
    grind
  · grind

theorem compare (D A B x y : Rat) (p : 0<D) (lo : D≤8*A) (hy : unit y)
    (c : close d A B) (v : close d (A*x) (B*y)) : close (16*d/D) x y := by
  unfold close at *
  have u := scale hy.1 c.1
  have w := scale hy.1 c.2
  have hd : 0≤d := by grind
  have r := scale hd hy.2
  have z := Rat.div_mul_cancel (a:=16*d) (show D≠0 by grind)
  have aux (t : Rat) (e : A*t≤2*d) : t≤16*d/D := by
    apply cancel p
    by_cases ht : 0≤t
    · have := scale ht lo; grind
    · have := scale (show 0≤D by grind) (show t≤0 by grind); grind
  exact ⟨aux _ (by grind),aux _ (by grind)⟩

theorem stable (ha : unit a) (pa : 0<a) (hg : unit g) (pg : 0<g)
    (hm : valid a g m) (hl : valid a g l) (h : agree d m l) (s : State) :
    close (16*d/(a^4*g^6)) (m.correct s) (l.correct s) := by
  obtain ⟨p,u⟩ := denominator ha hg pa pg
  by_cases small : 2*d≤a*g
  · let T := isolate m l s
    have x := h T (admissible hm hl s) false
    have y := h T (admissible hm hl s) true
    have e := isolateMoment m l m s
    have f := isolateMoment m l l s
    unfold T at x y
    simp only [e _ (Or.inl rfl),f _ (Or.inr rfl),Bool.false_eq_true,ite_false,ite_true,
      Rat.mul_one] at x y
    exact compare _ _ _ _ _ p (loadLower pa pg hm hl h small s) (hl.2.2.1 s) x y
  · have z := Rat.div_mul_cancel (a:=16*d) (show a^4*g^6≠0 by grind)
    have one : 1≤16*d/(a^4*g^6) := by apply cancel p; grind
    have x := hm.2.2.1 s
    have y := hl.2.2.1 s
    unfold unit at x y
    unfold close
    grind

theorem solved : OpenProblem := by
  refine ⟨?_,necessity⟩
  intro a g d ha pa hg pg _ m l hm hl h
  have t := stable ha pa hg pg hm hl h
  refine ⟨t,?_⟩
  intro c s
  have u := t (setBit s c true)
  have v := t (setBit s c false)
  unfold contribution
  unfold close at *
  rw [show 32*d/(a^4*g^6) = 2*(16*d/(a^4*g^6)) by simp only [Rat.div_def]; grind]
  grind
end Boundless.Curated.CS_H_CI_0099
theorem BR.solution : Boundless.Curated.CS_H_CI_0099.OpenProblem := by
  exact Boundless.Curated.CS_H_CI_0099.solved
#print axioms BR.solution
