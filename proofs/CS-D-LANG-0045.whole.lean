import Boundless.Problems.ReserveLean.W15SoftwareCcra
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Data.Rat.Cast.Defs
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

open Reserve.W15.CCRA
namespace Lanes
noncomputable section
variable {r s : ℕ}
abbrev V (r : ℕ) := Fin r → ℚ
abbrev Word := List Bool

def Axis (i : Fin r) (v w : V r) := ∀ j, j ≠ i → w j = v j

def Routes (d : Fin r → Fin r) (F : V r → V r) :=
  ∀ i v, ∃ a b : ℚ, ∀ w, Axis i v w →
    Axis (d i) (F v) (F w) ∧ F w (d i) = a * w i + b

theorem chain {F G : V r → V r} {d e} (h : Routes d F) (g : Routes e G) :
    Routes (e ∘ d) (G ∘ F) := by
  intro i v
  obtain ⟨a,b,h⟩ := h i v
  obtain ⟨u,t,g⟩ := g (d i) (F v)
  refine ⟨u*a,u*b+t,fun w hw => ?_⟩
  obtain ⟨hs,he⟩ := h w hw
  obtain ⟨gs,ge⟩ := g _ hs
  refine ⟨gs,?_⟩
  change G (F w) (e (d i)) = _
  rw [ge,he]
  ring

theorem lin (i : Fin r) (v : V r) (e : Expr r) (h : e.occurrences i ≤ 1) :
    ∃ a b : ℚ, (e.occurrences i = 0 → a = 0) ∧ ∀ w, Axis i v w → e.value w = a*w i+b := by
  induction e with
  | constant c => exact ⟨0,c,fun _ => rfl,by simp [Expr.value]⟩
  | «variable» j =>
    by_cases he : i = j
    · subst j
      exact ⟨1,0,by simp [Expr.occurrences],by simp [Expr.value]⟩
    exact ⟨0,v j,fun _ => rfl,fun w hw => by simp [Expr.value,hw j (Ne.symm he)]⟩
  | add x y ih jh =>
    simp only [Expr.occurrences] at h ⊢
    obtain ⟨a,b,ha,hx⟩ := ih (by omega)
    obtain ⟨c,d,hc,hy⟩ := jh (by omega)
    refine ⟨a+c,b+d,fun eq => by rw [ha (by omega),hc (by omega),add_zero],fun w hw => ?_⟩
    rw [Expr.value,hx _ hw,hy _ hw]
    ring
  | multiply x y ih jh =>
    simp only [Expr.occurrences] at h ⊢
    obtain ⟨a,b,ha,hx⟩ := ih (by omega)
    obtain ⟨c,d,hc,hy⟩ := jh (by omega)
    refine ⟨a*d+c*b,b*d,fun eq => by rw [ha (by omega),hc (by omega)];ring,fun w hw => ?_⟩
    rw [Expr.value,hx _ hw,hy _ hw]
    rcases show x.occurrences i = 0 ∨ y.occurrences i = 0 by omega with he|he
    · rw [ha he];ring
    · rw [hc he];ring

theorem routeOne (f : Fin r → Expr r) (h : ∀ i, ((List.finRange r).map fun j =>
    (f j).occurrences i).foldl (· + ·) 0 ≤ 1) :
    ∃ d, Routes d (fun v j => (f j).value v) := by
  have own (i : Fin r) : ∃ k : Fin r, ∀ j, (f j).occurrences i ≤ 1 ∧
      (j ≠ k → (f j).occurrences i = 0) := by
    specialize h i
    rw [← List.sum_eq_foldl] at h
    generalize hl : List.finRange r = l at h
    suffices aux : ∃ k : Fin r, ∀ j ∈ l, (f j).occurrences i ≤ 1 ∧
        (j ≠ k → (f j).occurrences i = 0) by
      obtain ⟨k,hk⟩ := aux
      exact ⟨k,fun j => hk j (hl ▸ List.mem_finRange j)⟩
    clear hl
    induction l with
    | nil => exact ⟨i,by simp⟩
    | cons a l ih =>
      simp only [List.map_cons,List.sum_cons] at h
      obtain ⟨k,hk⟩ := ih (by omega)
      by_cases he : (f a).occurrences i = 0
      · exact ⟨k,by simp [he];exact hk⟩
      refine ⟨a,fun j hj => ?_⟩
      rcases List.mem_cons.mp hj with rfl|hj
      · exact ⟨by omega,by simp⟩
      have hs := List.single_le_sum (l := l.map (fun z => (f z).occurrences i))
        (fun z _ => Nat.zero_le _) _ (List.mem_map_of_mem hj)
      exact ⟨by omega,fun _ => by omega⟩
  choose d hd using own
  refine ⟨d,fun i v => ?_⟩
  obtain ⟨a,b,_,hx⟩ := lin i v (f (d i)) (hd i _).1
  refine ⟨a,b,fun w hw => ⟨fun j hj => ?_, hx w hw⟩⟩
  obtain ⟨u,t,hu,hy⟩ := lin i v (f j) (hd i j).1
  simp only [hy w hw,hy v (fun _ _ => rfl),hu ((hd i j).2 hj),zero_mul]

abbrev Color (s r : ℕ) := Fin s → Fin s × (Fin r → Fin r)
variable (c : CRA s r)
def readW (w : Word) (q : Fin s) (v : V r) := w.foldl (advance c) (q,v)
def Has (w : Word) (D : Color s r) :=
  ∀ q, ∃ F, Routes (D q).2 F ∧ ∀ v, readW c w q v = ((D q).1,F v)

def seqC (D E : Color s r) : Color s r := fun q =>
  ((E (D q).1).1,(E (D q).1).2 ∘ (D q).2)

theorem app {x y : Word} {D E} (hx : Has c x D) (hy : Has c y E) :
    Has c (x++y) (seqC D E) := by
  intro q
  obtain ⟨F,hf,h⟩ := hx q
  obtain ⟨G,hg,g⟩ := hy (D q).1
  refine ⟨G ∘ F,chain (d := (D q).2) (e := (E (D q).1).2) hf hg,fun v => ?_⟩
  unfold readW
  rw [List.foldl_append,show x.foldl (advance c) (q,v) = _ from h v]
  exact g _

theorem color (hc : Copyless c) (w : Word) : ∃ D, Has c w D := by
  induction w with
  | nil =>
    refine ⟨fun q => (q,id),fun _ => ⟨id,?_,fun _ => rfl⟩⟩
    exact fun _ _ => ⟨1,0,fun _ h => ⟨h,by simp⟩⟩
  | cons b w ih =>
    obtain ⟨D,h⟩ := ih
    choose d hd using fun q => routeOne (c.update q b) (hc.1 q b)
    have one : Has c [b] (fun q => (c.nextState q b,d q)) :=
      fun q => ⟨_,hd q,fun _ => rfl⟩
    exact ⟨_,app c one h⟩

def rep (w : Word) : ℕ → Word
  | 0 => []
  | n+1 => w ++ rep w n

theorem lengths (w : Word) (n : ℕ) :
    (rep w n).length = n*w.length ∧ (rep w n).count true = n*w.count true := by
  induction n with
  | zero => simp [rep]
  | succ n ih => simp [rep,ih.1,ih.2,Nat.succ_mul,add_comm]

def powers (D : Color s r) : ℕ → Color s r
  | 0 => fun q => (q,id)
  | n+1 => seqC D (powers D n)

theorem powadd (D : Color s r) (m n : ℕ) :
    powers D (m+n) = seqC (powers D m) (powers D n) := by
  induction m with
  | zero => rw [zero_add];rfl
  | succ m ih => rw [Nat.succ_add,powers,ih,powers];rfl

theorem idem (D : Color s r) : ∃ k : ℕ, 0 < k ∧
    seqC (powers D k) (powers D k) = powers D k := by
  obtain ⟨i,j,ne,e⟩ := Finite.exists_ne_map_eq_of_infinite (powers D)
  wlog h : i < j generalizing i j
  · exact this j i ne.symm e.symm (by omega)
  let b := j-i
  have hp (n : ℕ) (hn : i ≤ n) : powers D (n+b) = powers D n := by
    rw [show n+b = j+(n-i) by unfold b;omega,powadd,← e,← powadd,Nat.add_sub_of_le hn]
  let k := (i+1)*b
  have hk : i < k := Nat.lt_of_succ_le (Nat.le_mul_of_pos_right _ (by unfold b;omega))
  have aux (t : ℕ) : powers D (k+t*b) = powers D k := by
    induction t with
    | zero => simp
    | succ t ih => rw [Nat.succ_mul,← add_assoc,hp _ (by omega),ih]
  exact ⟨k,by omega,by rw [← powadd];exact aux (i+1)⟩

theorem pumped {w : Word} {D} (hw : Has c w D) (n : ℕ) :
    Has c (rep w (n+1)) (powers D (n+1)) := by
  induction n with
  | zero => simpa [powers,rep,show seqC D (fun q => (q,id)) = D by rfl] using hw
  | succ n ih => exact app c hw ih

theorem blocks (hc : Copyless c) :
    ∃ (x y : Word) (D : Color s r), Has c x D ∧ Has c y D ∧ seqC D D = D ∧
      x.length * y.count true ≠ y.length * x.count true := by
  let w (n : ℕ) := true :: List.replicate n false
  choose E he using fun n => color c hc (w n)
  obtain ⟨i,j,hij,eq⟩ := Finite.exists_ne_map_eq_of_infinite E
  obtain ⟨k,hk,hi⟩ := idem (E i)
  cases k with
  | zero => omega
  | succ k =>
    refine ⟨_,_,_,pumped c (he i) k,pumped c (eq.symm ▸ he j : Has c (w j) (E i)) k,hi,?_⟩
    rw [(lengths _ _).1,(lengths _ _).2,(lengths _ _).1,(lengths _ _).2]
    have h0 (n : ℕ) : (List.replicate n false).count true = 0 := by
      induction n with
      | zero => rfl
      | succ n ih => simp [List.replicate_succ,ih]
    simp only [w,List.length_cons,List.length_replicate,List.count_cons_self,h0,zero_add,mul_one]
    intro h
    have hh := Nat.eq_of_mul_eq_mul_right hk h
    have := Nat.eq_of_mul_eq_mul_left hk hh
    omega

theorem localEq {d : Fin r → Fin r} {F} (hf : Routes d F) (j : Fin r) (v w : V r)
    (hs : ∀ i, d i = j → w i = v i) : F w j = F v j := by
  classical
  let mix (t : Finset (Fin r)) (i : Fin r) := if i ∈ t then w i else v i
  have aux (t : Finset (Fin r)) : F (mix t) j = F v j := by
    induction t using Finset.induction_on with
    | empty => simp [show mix ∅ = v by ext;simp [mix]]
    | @insert a t _ ih =>
      rw [← ih]
      by_cases e : d a = j
      · have eq : mix (insert a t) = mix t := by
          funext i
          by_cases ha : i = a
          · subst i;simp [mix,hs a e]
          simp [mix,ha]
        rw [eq]
      obtain ⟨_,_,h⟩ := hf a (mix t)
      exact (h (mix (insert a t)) (by intro i hi;simp [mix,hi])).1 j (Ne.symm e)
  simpa [show mix Finset.univ = w by ext;simp [mix]] using aux Finset.univ

def Box (d : Fin r → Fin r) (v : V r) (x : V r) := ∀ j, d j ≠ j → x j = v j

theorem diag {d : Fin r → Fin r} {F} (hf : Routes d F) (hd : ∀ i,d (d i) = d i)
    (v : V r) (j : Fin r) :
    ∃ a b : ℚ, ∀ x, Box d v x → F x j = a*x j+b := by
  by_cases e : d j = j
  · obtain ⟨a,b,h⟩ := hf j v
    refine ⟨a,b,fun x hx => ?_⟩
    let w : V r := fun i => if i = j then x j else v i
    have he := (h w (by intro i hi;simp [w,hi])).2
    rw [e,show w j = x j by simp [w]] at he
    rw [← he]
    apply localEq hf
    intro i hi
    by_cases h' : i = j
    · subst i;simp [w]
    simp [w,h',hx i (by rw [hi];exact Ne.symm h')]
  refine ⟨0,F v j,fun x _ => ?_⟩
  rw [zero_mul,zero_add]
  exact localEq hf j v x (fun i hi => False.elim (e (hi ▸ hd i)))

theorem boxOut {d : Fin r → Fin r} {F} (hf : Routes d F) (hd : ∀ i,d (d i) = d i)
    (x : V r) : Box d (F 0) (F x) := by
  intro j e
  exact localEq hf j 0 x (fun i hi => False.elim (e (hi ▸ hd i)))

variable {p : ℕ} [Fact p.Prime]

def Good (p : ℕ) (x : ℚ) := (x.den : ZMod p) ≠ 0

theorem gd {x y z : ℚ} (hx : Good p x) (hy : Good p y) (h : z.den ∣ x.den*y.den) :
    Good p z := by
  intro eq
  have h0 := (ZMod.natCast_eq_zero_iff _ _).mp eq
  have hm := (ZMod.natCast_eq_zero_iff _ _).mpr (dvd_trans h0 h)
  rw [Nat.cast_mul] at hm
  exact mul_ne_zero hx hy hm

theorem bounded {p : ℕ} {x : ℚ} (h : x.den < p) : Good p x := by
  intro eq
  exact Nat.not_dvd_of_pos_of_lt x.den_pos h ((ZMod.natCast_eq_zero_iff _ _).mp eq)

def limitE : Expr r → ℕ
  | .constant t => t.den
  | .variable _ => 0
  | .add a b | .multiply a b => max (limitE a) (limitE b)

theorem outEq {v w : V r} (h : ∀ i, Good p (v i) ∧ Good p (w i) ∧
    (v i : ZMod p) = (w i : ZMod p)) (e : Expr r) (he : limitE e < p) :
    Good p (e.value v) ∧ Good p (e.value w) ∧
      (e.value v : ZMod p) = (e.value w : ZMod p) := by
  induction e with
  | constant a => exact ⟨bounded he,bounded he,rfl⟩
  | «variable» i => exact h i
  | add x y ix iy =>
    obtain ⟨a,b,t⟩ := ix (max_lt_iff.mp he).1
    obtain ⟨d,f,u⟩ := iy (max_lt_iff.mp he).2
    rw [Expr.value,Expr.value]
    refine ⟨gd a d (Rat.add_den_dvd _ _),gd b f (Rat.add_den_dvd _ _),?_⟩
    rw [Rat.cast_add_of_ne_zero a d,Rat.cast_add_of_ne_zero b f,t,u]
  | multiply x y ix iy =>
    obtain ⟨a,b,t⟩ := ix (max_lt_iff.mp he).1
    obtain ⟨d,f,u⟩ := iy (max_lt_iff.mp he).2
    rw [Expr.value,Expr.value]
    refine ⟨gd a d (Rat.mul_den_dvd _ _),gd b f (Rat.mul_den_dvd _ _),?_⟩
    rw [Rat.cast_mul_of_ne_zero a d,Rat.cast_mul_of_ne_zero b f,t,u]

def aff {K : Type} [Field K] (a b x : K) := a*x+b

theorem powerDiff (a b x y : ZMod p) (n : ℕ) :
    (aff a b)^[n] x - (aff a b)^[n] y = a^n*(x-y) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',pow_succ']
    unfold aff at *
    linear_combination a*ih

theorem exchange (a b d e x : ZMod p) :
    let f := aff a b
    let g := aff d e
    let k := p-1
    g (f (g^[k] (f^[k] x))) = g (f (f^[k] (g^[k] x))) := by
  intro f g k
  by_cases ha : a = 0
  · simp [f,aff,ha]
  by_cases hd : d = 0
  · simp [g,aff,hd]
  have t := powerDiff a b (g^[k] x) x k
  have u := powerDiff d e (f^[k] x) x k
  rw [show a^k = 1 from ZMod.pow_card_sub_one_eq_one ha,one_mul] at t
  rw [show d^k = 1 from ZMod.pow_card_sub_one_eq_one hd,one_mul] at u
  apply congrArg g
  apply congrArg f
  change f^[k] (g^[k] x) - f^[k] x = _ at t
  change g^[k] (f^[k] x) - g^[k] x = _ at u
  linear_combination u-t

theorem liftIter {a b x : ℚ} (ha : Good p a) (hb : Good p b) (hx : Good p x) (n : ℕ) :
    Good p ((aff a b)^[n] x) ∧
    ((aff a b)^[n] x : ZMod p) = (aff (a : ZMod p) (b : ZMod p))^[n] (x : ZMod p) := by
  induction n with
  | zero => exact ⟨hx,rfl⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
    have hm := gd ha ih.1 (Rat.mul_den_dvd _ _)
    refine ⟨gd hm hb (Rat.add_den_dvd _ _),?_⟩
    change ((a * (aff a b)^[n] x + b : ℚ) : ZMod p) = _
    rw [Rat.cast_add_of_ne_zero hm hb,Rat.cast_mul_of_ne_zero ha ih.1,ih.2]
    rfl

theorem liftSwap {a b d e x : ℚ} (ha : Good p a) (hb : Good p b) (hd : Good p d)
    (he : Good p e) (hx : Good p x) :
    let f := aff a b
    let g := aff d e
    let k := p-1
    let y := g (f (g^[k] (f^[k] x)))
    let z := g (f (f^[k] (g^[k] x)))
    Good p y ∧ Good p z ∧ (y : ZMod p) = (z : ZMod p) := by
  intro f g k y z
  obtain ⟨h1,e1⟩ := liftIter ha hb hx k
  obtain ⟨h2,e2⟩ := liftIter hd he h1 k
  obtain ⟨h3,e3⟩ := liftIter ha hb h2 1
  obtain ⟨h4,e4⟩ := liftIter hd he h3 1
  obtain ⟨j1,t1⟩ := liftIter hd he hx k
  obtain ⟨j2,t2⟩ := liftIter ha hb j1 k
  obtain ⟨j3,t3⟩ := liftIter ha hb j2 1
  obtain ⟨j4,t4⟩ := liftIter hd he j3 1
  refine ⟨h4,j4,e4.trans (Eq.trans ?_ t4.symm)⟩
  rw [e3,e2,e1,t3,t2,t1]
  exact exchange _ _ _ _ _

def Goes (q : Fin s) (w : Word) (F : V r → V r) := ∀ v, readW c w q v = (q,F v)

theorem goApp {q : Fin s} {w u : Word} {F G} (h : Goes c q w F) (g : Goes c q u G) :
    Goes c q (w++u) (G ∘ F) := by
  intro v
  unfold readW
  rw [List.foldl_append,show w.foldl (advance c) (q,v) = _ from h v]
  exact g _

theorem goRep {q : Fin s} {w : Word} {F} (h : Goes c q w F) (n : ℕ) :
    Goes c q (rep w n) (F^[n]) := by
  induction n with
  | zero => exact fun _ => rfl
  | succ n ih => exact goApp c h ih

def ClosedOn (S : V r → Prop) (F : V r → V r) (a b : V r) :=
  ∀ v, S v → S (F v) ∧ ∀ i, F v i = aff (a i) (b i) (v i)

theorem walk {S : V r → Prop} {F a b} (h : ClosedOn S F a b) {v} (hv : S v) (n : ℕ) :
    S (F^[n] v) ∧ ∀ i, F^[n] v i = (aff (a i) (b i))^[n] (v i) := by
  induction n with
  | zero => exact ⟨hv,fun _ => rfl⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    obtain ⟨hs,he⟩ := h _ ih.1
    exact ⟨hs,fun i => by rw [he,ih.2,Function.iterate_succ_apply']⟩

def pos (w : Word) := positionSumAux 1 w

theorem shift (w : Word) (m n : ℕ) :
    positionSumAux (m+n) w = positionSumAux m w + n*w.count true := by
  induction w generalizing m with
  | nil => simp [positionSumAux]
  | cons h w ih =>
    cases h <;> simp [positionSumAux,show m+n+1=m+1+n by omega,ih (m+1),Nat.mul_add]; omega

theorem pp (u v : Word) : pos (u++v) = pos u + pos v + u.length * v.count true := by
  have aux (w : Word) (n : ℕ) :
      positionSumAux n (w++v) = positionSumAux n w + positionSumAux (n+w.length) v := by
    induction w generalizing n with
    | nil => simp [positionSumAux]
    | cons h w ih => simp [positionSumAux,ih,show n+1+w.length = n+(w.length+1) by omega,add_assoc]
  unfold pos
  rw [aux,shift,add_assoc]

theorem posDelta (z u v t : Word) :
    pos (z++(u++v++t)) + v.length * u.count true =
    pos (z++(v++u++t)) + u.length * v.count true := by
  simp only [pp,List.length_append,List.count_append]
  ring

def start (z : Word) := readW c z c.initialState c.initialValues

theorem sound (correct : ∀ w, evaluate c w = positionSum w) {z : Word} {q v}
    (h : start c z = (q,v)) {x F} (g : Goes c q x F) :
    (c.output q).value (F v) = (pos (z++x) : ℚ) := by
  have hc := correct (z++x)
  unfold evaluate at hc
  rw [List.foldl_append,show z.foldl (advance c) (c.initialState,c.initialValues) = _ from h,
    show x.foldl (advance c) (q,v) = _ from g v] at hc
  exact hc

theorem separate (z x y t : Word) (h : x.length*y.count true ≠ y.length*x.count true)
    (hx : x.length*y.count true < p) (hy : y.length*x.count true < p) :
    let u := rep x (p-1)
    let v := rep y (p-1)
    (pos (z++(u++v++t)) : ZMod p) ≠ (pos (z++(v++u++t)) : ZMod p) := by
  intro u v eq
  have hh := congrArg (fun n : ℕ => (n : ZMod p)) (posDelta z u v t)
  rw [Nat.cast_add,Nat.cast_add,eq] at hh
  have he := add_left_cancel hh
  unfold u v at he
  rw [(lengths _ _).1,(lengths _ _).2,(lengths _ _).1,(lengths _ _).2] at he
  have hp := (Fact.out : p.Prime).pos
  have hm : ((p-1 : ℕ) : ZMod p) = -1 := by
    rw [Nat.cast_sub hp,Nat.cast_one,ZMod.natCast_self,zero_sub]
  simp only [Nat.cast_mul,hm,neg_one_mul,neg_mul_neg] at he
  rw [← Nat.cast_mul,← Nat.cast_mul] at he
  apply h
  simpa only [ZMod.val_natCast_of_lt hx,ZMod.val_natCast_of_lt hy] using congrArg ZMod.val he.symm

theorem obstruction (correct : ∀ w, evaluate c w = positionSum w)
    {z x y : Word} {q v F G S a b d e}
    (h : start c z = (q,v)) (hv : S v)
    (hx : Goes c q x F) (hy : Goes c q y G)
    (hf : ClosedOn S F a b) (hg : ClosedOn S G d e)
    (ne : x.length*y.count true ≠ y.length*x.count true) : False := by
  let lim (i : Fin r) := max (v i).den (max (a i).den (max (b i).den (max (d i).den (e i).den)))
  obtain ⟨p,hl,prime⟩ := Nat.exists_infinite_primes
    (max (Finset.univ.sup lim) (max (limitE (c.output q))
      (max (x.length*y.count true) (y.length*x.count true))) + 1)
  let : Fact p.Prime := ⟨prime⟩
  have hl' := max_lt_iff.mp (Nat.lt_of_succ_le hl)
  obtain ⟨he,hm⟩ := max_lt_iff.mp hl'.2
  let k := p-1
  have hs := goApp c hx hy
  have h1 := sound c correct h (goApp c (goApp c (goRep c hx k) (goRep c hy k)) hs)
  have h2 := sound c correct h (goApp c (goApp c (goRep c hy k) (goRep c hx k)) hs)
  simp only [Function.comp_apply] at h1 h2
  have hv1 := walk hf hv k
  have hv2 := walk hg hv1.1 k
  have hw1 := walk hg hv k
  have hw2 := walk hf hw1.1 k
  have hall (i : Fin r) :
      let u := G (F (G^[k] (F^[k] v))) i
      let w := G (F (F^[k] (G^[k] v))) i
      Good p u ∧ Good p w ∧ (u : ZMod p) = (w : ZMod p) := by
    have hi : lim i < p := lt_of_le_of_lt (Finset.le_sup (Finset.mem_univ i)) hl'.1
    simp only [lim,max_lt_iff] at hi
    dsimp only
    rw [(hg _ (hf _ hv2.1).1).2,(hf _ hv2.1).2,hv2.2,hv1.2,
      (hg _ (hf _ hw2.1).1).2,(hf _ hw2.1).2,hw2.2,hw1.2]
    exact liftSwap (bounded hi.2.1) (bounded hi.2.2.1) (bounded hi.2.2.2.1)
      (bounded hi.2.2.2.2) (bounded hi.1)
  have ho := (outEq hall _ he).2.2
  rw [h1,h2,Rat.cast_natCast,Rat.cast_natCast] at ho
  exact separate z x y (x++y) ne (max_lt_iff.mp hm).1 (max_lt_iff.mp hm).2 ho

theorem loops (hc : Copyless c) (correct : ∀ w, evaluate c w = positionSum w) : False := by
  obtain ⟨u,w,D,hu,hw,hi,ne⟩ := blocks c hc
  let q := (D c.initialState).1
  have he (t : Fin s) := congrFun hi t
  have hq : (D q).1 = q := by
    have hh := congrArg Prod.fst (he c.initialState)
    exact hh
  let d := (D q).2
  have hd (i : Fin r) : d (d i) = d i := by
    have eq := congrArg Prod.snd (he q)
    change ((D (D q).1).2 ∘ d) = d at eq
    rw [hq] at eq
    exact congrFun eq i
  obtain ⟨I,_,hI⟩ := hu c.initialState
  obtain ⟨F,hf,hF⟩ := hu q
  obtain ⟨G,hg,hG⟩ := hw q
  have hu' : Goes c q u F := by intro v;rw [hF,hq]
  have hw' : Goes c q w G := by intro v;rw [hG,hq]
  let z := u++u
  let v := F (I c.initialValues)
  have hz : start c z = (q,v) := by
    unfold start readW z
    rw [List.foldl_append,show u.foldl (advance c) (c.initialState,c.initialValues) =
        (q,I c.initialValues) from hI _]
    exact hu' _
  let S := Box d (F 0)
  have close (J : V r → V r) (hj : Routes d J) : ∃ a b, ClosedOn S (F ∘ J) a b := by
    have rr : Routes d (F ∘ J) := by
      have rt := chain (d := d) (e := d) hj hf
      rwa [show d ∘ d = d from funext hd] at rt
    choose a b hh using diag rr hd (F 0)
    exact ⟨a,b,fun t ht => ⟨boxOut hf hd _,fun i => hh i t ht⟩⟩
  obtain ⟨a,b,h1⟩ := close F hf
  obtain ⟨e,f,h2⟩ := close G hg
  apply obstruction c correct hz (show S v from boxOut hf hd _)
    (goApp c hu' hu') (goApp c hw' hu') h1 h2
  simp only [List.length_append,List.count_append]
  intro eq
  apply ne
  nlinarith

end
end Lanes

theorem BR.solution : Reserve.W15.CCRA.PositionSumNotCopyless := by
  intro s r c hc
  by_contra! h
  exact Lanes.loops c hc h
