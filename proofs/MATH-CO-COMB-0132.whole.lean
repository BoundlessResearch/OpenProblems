import Boundless.Problems.Curated.AlternatingSkeletonMaxReadings
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.List.Rotate
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.MvPowerSeries.Inverse

/-
MATH-CO-COMB-0132 (whole) — Alternating connectives maximize Boolean readings.
Solution author and AI operator: @liucy0417. AI assistance: OpenAI Codex (GPT-6).
Problem: S. Turaev, arXiv:2611.01825v2, Section 9, question (1).
Statement: Boundless Research. The stronger increment conjecture 7.12 is
proved separately below, with the two additional equality words.

First associate equal gates to the left and prove uniqueness from Boolean
semantics. Count constrained roots by a cyclic weight. The cut matrix of
this weight is a Gram matrix, so reflection bounds even circles. Its sharp
even runner-up bounds odd circles via a strict power-series inequality.
Compare final blocks in the linear convolution and transport the resulting
cardinality inequality back to the actual Boolean functions.

Main results: Readings.circular, Readings.theorem_one, Readings.sharp_increment,
Readings.conjecture712 and Readings.solved.
-/

section
/-! Uniqueness from Boolean semantics by detecting the last root split.
    No tree enumeration, normal-form uniqueness or counting hypothesis is used. -/
namespace Readings
open Boundless.Problems.Curated.AlternatingSkeletonMaxReadings
abbrev Word := List Bool
abbrev Assignment := ℕ → Bool

def gate (i a b : Bool) : Bool := if i then a || b else a && b

@[simp] lemma absorbL (i a : Bool) : gate i i a = i := by cases i <;> simp [gate]
@[simp] lemma absorbR (i a : Bool) : gate i a i = i := by cases i <;> simp [gate]
@[simp] lemma neutralL (i a : Bool) : gate i (!i) a = a := by cases i <;> simp [gate]
@[simp] lemma neutralR (i a : Bool) : gate i a (!i) = a := by cases i <;> simp [gate]
@[simp] lemma idem (i a : Bool) : gate i a a = a := by cases i <;> simp [gate]
lemma gassoc (i a b c : Bool) : gate i a (gate i b c) = gate i (gate i a b) c := by
  cases i <;> simp [gate, Bool.and_assoc, Bool.or_assoc]

inductive Tree
  | tip
  | bin (i : Bool) (l r : Tree)
  deriving DecidableEq
namespace Tree
def sz : Tree → ℕ
  | tip => 1
  | bin _ l r => l.sz + r.sz
def ops : Tree → Word
  | tip => []
  | bin i l r => l.ops ++ i :: r.ops
def ok (i : Bool) : Tree → Prop
  | tip => True
  | bin j _ _ => j ≠ i
def norm : Tree → Prop
  | tip => True
  | bin i l r => l.norm ∧ r.norm ∧ ok i r
def ev : Tree → ℕ → Assignment → Bool
  | tip, o, a => a o
  | bin i l r, o, a => gate i (l.ev o a) (r.ev (o+l.sz) a)

lemma pos (t : Tree) : 0 < t.sz := by induction t <;> simp only [sz] <;> omega
lemma size (t : Tree) : t.sz = t.ops.length + 1 := by
  induction t <;> simp_all [ops, sz]; omega
lemma local_ev (t : Tree) (o : ℕ) {a b : Assignment}
    (h : ∀ j, o ≤ j → j < o+t.sz → a j = b j) : t.ev o a = t.ev o b := by
  induction t generalizing o with
  | tip => exact h o le_rfl (by simp [sz])
  | bin i l r il ir =>
    simp only [ev]
    simp only [sz] at h
    rw [il o (fun j hj hk => h j hj (by omega)),
        ir (o+l.sz) (fun j hj hk => h j (by omega) (by omega))]
lemma constant (t : Tree) (o : ℕ) (a : Assignment) (c : Bool)
    (h : ∀ j, o ≤ j → j < o+t.sz → a j = c) : t.ev o a = c := by
  induction t generalizing o with
  | tip => exact h o le_rfl (by simp [sz])
  | bin i l r il ir =>
    simp only [ev]
    simp only [sz] at h
    rw [il o (fun j hj hk => h j hj (by omega)),
        ir (o+l.sz) (fun j hj hk => h j (by omega) (by omega)), idem]

/-- The leftmost variable can always be made influential. -/
lemma first (t : Tree) (o : ℕ) :
    ∃ a b, t.ev o a ≠ t.ev o b ∧ ∀ j, o < j → a j = b j := by
  induction t with
  | tip =>
    exact ⟨fun _ => false, fun j => decide (j = o), by simp [ev],
      fun j hj => by simp [Nat.ne_of_gt hj]⟩
  | bin i l r il _ =>
    obtain ⟨a,b,h,he⟩ := il
    let x : Assignment := fun j => if j < o+l.sz then a j else !i
    let y : Assignment := fun j => if j < o+l.sz then b j else !i
    refine ⟨x,y,?_,fun j hj => by simp [x,y,he j hj]⟩
    simp only [ev]
    rw [r.constant _ x (!i) (fun j hj _ => ite_eq_right (by omega)),
        r.constant _ y (!i) (fun j hj _ => ite_eq_right (by omega)), neutralR, neutralR,
        l.local_ev (a:=x) (b:=a) o (fun j _ hj => ite_eq_left hj),
        l.local_ev (a:=y) (b:=b) o (fun j _ hj => ite_eq_left hj)]
    exact h

/-- At a later cut the right subtree of a canonical node cannot be cut
    again with the original root sign. -/
lemma no_later {l r p q : Tree} {i j : Bool} {o : ℕ}
    (adm : ok i r) (len : l.sz+r.sz = p.sz+q.sz) (lt : l.sz < p.sz)
    (eq : ∀ a, (bin i l r).ev o a = (bin j p q).ev o a) : False := by
  simp only [ev] at eq
  let x : Assignment := fun k => if k < o+p.sz then i else j
  have hij := eq x
  rw [l.constant _ x i (fun k _ hk => ite_eq_left (by omega)),
      q.constant _ x j (fun k hk _ => ite_eq_right (by omega)), absorbL, absorbR] at hij
  subst j
  cases r with
  | tip => have := q.pos; simp [sz] at len; omega
  | bin k s t =>
    simp only [ok] at adm
    have hk : k = !i := by cases k <;> cases i <;> simp_all
    subst k
    simp only [ev] at eq
    by_cases h : l.sz + s.sz ≤ p.sz
    · let y : Assignment := fun k => if k < o+p.sz then !i else i
      have e := eq y
      rw [l.constant _ y (!i) (fun k _ hk => ite_eq_left (by omega)),
          s.constant _ y (!i) (fun k _ hk => ite_eq_left (by omega)),
          q.constant _ y i (fun k hk _ => ite_eq_right (by omega)), absorbL, neutralL, absorbR] at e
      cases i <;> contradiction
    · -- Fixing the tail to the neutral value masks the whole first part
      -- of the right child. A later split would therefore ignore its first atom.
      have mask (a : Assignment) (ha : ∀ k, o ≤ k → k < o+l.sz → a k = !i) :
          p.ev o a = !i := by
        let z : Assignment := fun k => if k < o+p.sz then a k else !i
        have e := eq z
        rw [l.constant _ z (!i) (fun k hl hu => (ite_eq_left (by omega) : z k = a k).trans (ha k hl hu)),
            t.constant _ z (!i) (fun k hk _ => ite_eq_right (by omega)),
            q.constant _ z (!i) (fun k hk _ => ite_eq_right (by omega)),
            p.local_ev (a:=z) (b:=a) o (fun k _ hu => ite_eq_left hu),
            absorbR, neutralL, neutralR] at e
        exact e.symm
      obtain ⟨a,b,he,hs⟩ := (bin (!i) s t).first (o+l.sz)
      have force (a : Assignment) : (bin (!i) s t).ev (o+l.sz) a = q.ev (o+p.sz) a := by
        let z : Assignment := fun k => if k < o+l.sz then !i else a k
        have hz (k : ℕ) (_ : o ≤ k) (hu : k < o+l.sz) : z k = !i := ite_eq_left hu
        have e := eq z
        rw [l.constant _ z (!i) hz, mask z hz, neutralL, neutralL] at e
        exact ((bin (!i) s t).local_ev (a:=a) (b:=z) _ (fun k hk _ => (ite_eq_right (by omega)).symm)).trans
          (e.trans (q.local_ev (a:=z) (b:=a) _ (fun k hk _ => ite_eq_right (by omega))))
      exact he ((force a).trans ((q.local_ev _ (fun k hk _ => hs k (by omega))).trans (force b).symm))

theorem unique {t u : Tree} {o : ℕ} (ht : t.norm) (hu : u.norm) (hw : t.ops = u.ops)
    (he : ∀ a, t.ev o a = u.ev o a) : t = u := by
  have hl : t.sz = u.sz := by rw [t.size,u.size,hw]
  induction t generalizing o u with
  | tip =>
    cases u with
    | tip => rfl
    | bin i p q => have := p.pos; have := q.pos; simp only [sz] at hl; omega
  | bin i l r L R =>
    cases u with
    | tip => have := l.pos; have := r.pos; simp only [sz] at hl; omega
    | bin j p q =>
      simp only [norm] at ht hu
      simp only [ops] at hw
      simp only [sz] at hl
      have ll : l.sz = p.sz := by
        rcases lt_trichotomy l.sz p.sz with h | h | h
        · exact (no_later ht.2.2 hl h he).elim
        · exact h
        · exact (no_later hu.2.2 hl.symm h (fun a => (he a).symm)).elim
      obtain ⟨hw1,hw2⟩ := List.append_inj hw (by have := l.size; have := p.size; omega)
      obtain ⟨rfl,hw3⟩ := List.cons.inj hw2
      simp only [ev, ←ll] at he
      have el : l = p := by
        apply L (o:=o) ht.1 hu.1 hw1
        case hl => exact ll
        intro a
        let z : Assignment := fun k => if k < o+l.sz then a k else !i
        have e := he z
        rw [l.local_ev (a:=z) (b:=a) o (fun k _ h => ite_eq_left h),
            p.local_ev (a:=z) (b:=a) o (fun k _ h => ite_eq_left (by omega)),
            r.constant _ z (!i) (fun k h _ => ite_eq_right (by omega)),
            q.constant _ z (!i) (fun k h _ => ite_eq_right (by omega)), neutralR, neutralR] at e
        exact e
      subst p
      have er : r = q := by
        apply R (o:=o+l.sz) ht.2.1 hu.2.1 hw3
        case hl => omega
        intro a
        let z : Assignment := fun k => if k < o+l.sz then !i else a k
        have e := he z
        rw [l.constant _ z (!i) (fun k _ h => ite_eq_left h),
            r.local_ev (a:=z) (b:=a) _ (fun k h _ => ite_eq_right (by omega)),
            q.local_ev (a:=z) (b:=a) _ (fun k h _ => ite_eq_right (by omega)), neutralL, neutralL] at e
        exact e
      rw [er]

/-- Graft two normal trees, associating a matching right child to the left. -/
lemma join_exists (i : Bool) (l r : Tree) (hl : l.norm) (hr : r.norm) :
    ∃ t : Tree, t.norm ∧ t.ops = (bin i l r).ops ∧
      ∀ o a, t.ev o a = (bin i l r).ev o a := by
  induction r generalizing l with
  | tip => exact ⟨bin i l tip, ⟨hl,hr,trivial⟩, rfl, fun _ _ => rfl⟩
  | bin j p q lp _ =>
    by_cases eq : j = i
    · subst j
      obtain ⟨s,hs,hw,he⟩ := lp l hl hr.1
      have len : s.sz = l.sz + p.sz := by rw [s.size,hw,←size]; rfl
      refine ⟨bin i s q,⟨hs,hr.2.1,hr.2.2⟩,?_,?_⟩
      · simp [ops,hw]
      · intro o a
        simp only [ev,he,len,Nat.add_assoc,gassoc]
    · exact ⟨bin i l (bin j p q), ⟨hl,hr,eq⟩, rfl, fun _ _ => rfl⟩

end Tree

def block (w : Assignment) (o d : ℕ) : Word := List.ofFn fun j : Fin d => w (o+j.val)
@[simp] lemma block_len (w : Assignment) (o d : ℕ) : (block w o d).length = d := by simp [block]
lemma block_split (w : Assignment) (o d e : ℕ) :
    block w o (d+1+e) = block w o d ++ (w (o+d)) :: block w (o+(d+1)) e := by
  rw [Nat.add_assoc, Nat.add_comm 1 e]
  unfold block
  rw [List.ofFn_add, List.ofFn_succ]
  simp [Fin.natAdd, Nat.add_left_comm, Nat.add_comm]

open _root_.Readings.Tree
lemma normalize {n : ℕ} (b : Bracketing n) (w : Assignment) (o : ℕ) :
    ∃ t : Tree, t.norm ∧ t.sz = n ∧ t.ops = block w o (n-1) ∧ ∀ a, t.ev o a = evalAt w o a b := by
  induction b generalizing o with
  | leaf => exact ⟨tip,trivial,rfl,by simp [ops,block], fun _ => rfl⟩
  | @node l r hl hr a b ia ib =>
    obtain ⟨p,hp,ps,po,pe⟩ := ia o
    obtain ⟨q,hq,qs,qo,qe⟩ := ib (o+l)
    obtain ⟨t,ht,hw,he⟩ := join_exists (w (o+l-1)) p q hp hq
    refine ⟨t,ht,?_,?_,?_⟩
    · rw [t.size,hw,←size,sz,ps,qs]
    · rw [hw,show l+r-1 = l-1+1+(r-1) by omega, block_split, ops, po, qo,
          show l-1+1 = l by omega, show o+(l-1) = o+l-1 by omega]
    · intro x
      rw [he, ev, ps, pe, qe, evalAt]; rfl

lemma refine_tree (t : Tree) (w : Assignment) (o : ℕ) (hw : t.ops = block w o (t.sz-1)) :
    ∃ b : Bracketing t.sz, ∀ a, t.ev o a = evalAt w o a b := by
  induction t generalizing o with
  | tip => exact ⟨.leaf,fun _ => rfl⟩
  | bin i l r L R =>
    have := l.pos
    have := r.pos
    rw [ops, sz, show l.sz+r.sz-1 = l.sz-1+1+(r.sz-1) by omega,block_split,
        show l.sz-1+1 = l.sz by omega, show o+(l.sz-1) = o+l.sz-1 by omega] at hw
    obtain ⟨hw1,hw2⟩ := List.append_inj hw (by rw [block_len]; have := l.size; omega)
    obtain ⟨rfl,hw3⟩ := List.cons.inj hw2
    obtain ⟨a,ha⟩ := L o hw1
    obtain ⟨b,hb⟩ := R (o+l.sz) hw3
    refine ⟨.node l.pos r.pos a b, fun x => ?_⟩
    rw [ev,ha,hb]; rfl

abbrev Forms (v : Word) := { t : Tree // t.norm ∧ t.ops = v }
abbrev Classes (n : ℕ) (w : Assignment) :=
  { f : (Fin n → Bool) → Bool // Realised n w f }
def pad {n : ℕ} (a : Fin n → Bool) (i : ℕ) : Bool := if h : i < n then a ⟨i,h⟩ else false
def denote (n : ℕ) (t : Tree) (a : Fin n → Bool) := t.ev 0 (pad a)

lemma inj_denote {v : Word} (n : ℕ) (hn : v.length + 1 = n) :
    Function.Injective (fun t : Forms v => denote n t.val) := by
  intro t u eq
  refine Subtype.ext (unique (o:=0) t.2.1 u.2.1 (t.2.2.trans u.2.2.symm) ?_)
  intro a
  let b : Fin n → Bool := fun j => a j.val
  have eq' : t.val.ev 0 (pad b) = u.val.ev 0 (pad b) := congrFun eq b
  have same (x : Forms v) : x.val.ev 0 a = x.val.ev 0 (pad b) := by
    apply local_ev
    intro j _ hj
    rw [x.val.size,x.2.2,hn,Nat.zero_add] at hj
    simp [pad,hj,b]
  exact (same t).trans (eq'.trans (same u).symm)

noncomputable instance formsFintype (v : Word) : Fintype (Forms v) :=
  Fintype.ofInjective _ (inj_denote (v.length+1) rfl (v:=v))

theorem denote_real {n : ℕ} (hn : 0 < n) {w : Assignment} (t : Forms (block w 0 (n-1))) :
    Realised n w (denote n t.val) := by
  obtain ⟨t,ht,hw⟩ := t
  have len : t.sz = n := by rw [t.size,hw,block_len]; omega
  change Realised n w (denote n t)
  subst n
  obtain ⟨b,e⟩ := refine_tree t w 0 hw
  exact ⟨b, fun a => e (pad a)⟩

/-- A genuine equivalence with the problem's actual distinct Boolean functions. -/
noncomputable def semantics {n : ℕ} (hn : 0 < n) (w : Assignment) :
    Forms (block w 0 (n-1)) ≃ Classes n w := by
  let f : Forms (block w 0 (n-1)) → Classes n w :=
    fun t => ⟨denote n t.val,denote_real hn t⟩
  apply Equiv.ofBijective f
  constructor
  · intro t u h
    exact inj_denote (v:=block w 0 (n-1)) n (by rw [block_len]; omega)
      (congrArg Subtype.val h : denote n t.val = denote n u.val)
  · rintro ⟨g,b,he⟩
    obtain ⟨t,ht,_,hw,et⟩ := normalize b w 0
    refine ⟨⟨t,ht,hw⟩,Subtype.ext (funext fun a => ?_)⟩
    exact (et (pad a)).trans (he a).symm
end Readings
end

section
/-! Reflection from the two root decompositions

All coefficients are natural numbers. The convolution laws below use only finite
splits of a fixed word. The vector q is indexed with the **last** root first.
This reverses the coordinate names on both sides of the Gram identity.
-/
namespace Cut
abbrev W := List Bool
abbrev Series := W → ℕ

def star (w : W) : W := w.reverse.map Bool.not

@[simp] theorem star_star (w : W) : star (star w) = w := by
  simp [star, List.map_reverse, Function.comp_def]

@[simp] theorem star_length (w : W) : (star w).length = w.length := by
  simp [star]

@[simp] theorem star_ne_nil {w : W} : star w ≠ [] ↔ w ≠ [] := by
  simp [star]

@[simp] theorem star_snoc (w : W) (a : Bool) : star (w ++ [a]) = (!a) :: star w := by
  simp [star]

def unit : Series
  | [] => 1
  | _ :: _ => 0

def letter (i : Bool) : Series
  | [a] => if a = i then 1 else 0
  | _ => 0

def conv (f g : Series) : Series
  | [] => f [] * g []
  | a :: w => f [] * g (a :: w) + conv (fun v => f (a :: v)) g w


theorem conv_ladd (f g h : Series) : (Cut.conv (f + g) h) = (Cut.conv f h) + (Cut.conv g h) := by
  funext w
  induction w generalizing f g with
  | nil => simp [conv, add_mul]
  | cons a w ih =>
    have e := ih (fun v => f (a :: v)) (fun v => g (a :: v))
    simp only [conv, Pi.add_apply]
    simp only [Pi.add_apply] at e
    change conv (fun v => f (a :: v) + g (a :: v)) h w = _ at e
    rw [e]
    ring

theorem conv_radd (f g h : Series) : (Cut.conv f (g + h)) = (Cut.conv f g) + (Cut.conv f h) := by
  funext w
  induction w generalizing f with
  | nil => simp [conv, mul_add]
  | cons a w ih =>
    simp only [conv, Pi.add_apply]
    rw [ih (fun v => f (a :: v))]
    simp only [Pi.add_apply]
    ring

theorem conv_lscale (k : ℕ) (f g : Series) :
    (Cut.conv (fun u => k * f u) g) = fun w => k * ((Cut.conv f g)) w := by
  funext w
  induction w generalizing f with
  | nil => simp [conv, mul_assoc]
  | cons a w ih =>
    simp only [conv]
    rw [ih (fun v => f (a :: v))]
    ring

theorem conv_assoc (f g h : Series) : (Cut.conv ((Cut.conv f g)) h) = (Cut.conv f ((Cut.conv g h))) := by
  funext w
  induction w generalizing f with
  | nil => simp [conv, mul_assoc]
  | cons a w ih =>
    simp only [conv]
    have e : (fun v => f [] * g (a :: v) + conv (fun t => f (a :: t)) g v) =
        (fun v => f [] * g (a :: v)) + conv (fun t => f (a :: t)) g := rfl
    rw [e, conv_ladd, Pi.add_apply, conv_lscale, ih (fun t => f (a :: t))]
    ring

@[simp] theorem zero_conv (f : Series) : (Cut.conv (0 : Series) f) = 0 := by
  funext w
  induction w with
  | nil => simp [conv]
  | cons a w ih =>
    change 0 * _ + ((Cut.conv (0 : Series) f)) w = 0
    simpa using ih

@[simp] theorem conv_zero (f : Series) : (Cut.conv f (0 : Series)) = 0 := by
  funext w
  induction w generalizing f with
  | nil => simp [conv]
  | cons a w ih => simp [conv, ih]

@[simp] theorem unit_conv (f : Series) : (Cut.conv unit f) = f := by
  funext w
  cases w with
  | nil => simp [conv, unit]
  | cons a w =>
    change 1 * f (a :: w) + ((Cut.conv (0 : Series) f)) w = _
    simp

@[simp] theorem conv_unit (f : Series) : (Cut.conv f unit) = f := by
  funext w
  induction w generalizing f with
  | nil => simp [conv, unit]
  | cons a w ih => simp [conv, unit, ih]

def d (a : Bool) (f : Series) : Series := fun w => f (w ++ [a])

@[simp] theorem d_add (a : Bool) (f g : Series) : d a (f + g) = d a f + d a g := rfl

@[simp] theorem d_unit (a : Bool) : d a unit = 0 := by
  funext w
  cases w <;> rfl

@[simp] theorem d_letter (a i : Bool) :
    d a (letter i) = if a = i then unit else (0 : Series) := by
  funext w
  cases w with
  | nil => simp [d, letter, unit, apply_ite (fun f : Series => f [])]
  | cons b w =>
    cases w <;> cases a <;> cases i <;> rfl

theorem d_conv (a : Bool) (f g : Series) (w : W) :
    d a ((Cut.conv f g)) w = ((Cut.conv f (d a g))) w + d a f w * g [] := by
  induction w generalizing f with
  | nil => simp [d, conv]
  | cons b w ih =>
    simp only [d, List.cons_append, conv] at *
    rw [ih (fun v => f (b :: v))]
    ring

theorem d_conv_zero (a : Bool) (f g : Series) (e : g [] = 0) :
    d a ((Cut.conv f g)) = (Cut.conv f (d a g)) := by
  funext w
  rw [d_conv, e, mul_zero, add_zero]

theorem d_conv_one (a : Bool) (f g : Series) (e : g [] = 1) :
    d a ((Cut.conv f g)) = (Cut.conv f (d a g)) + d a f := by
  funext w
  rw [d_conv, e, mul_one, Pi.add_apply]

theorem d_post (a i : Bool) (f : Series) :
    d a ((Cut.conv f (letter i))) = if a = i then f else (0 : Series) := by
  rw [d_conv_zero _ _ _ (by rfl), d_letter]
  split <;> simp

theorem letter_conv_cons (i a : Bool) (f : Series) (w : W) :
    ((Cut.conv (letter i) f)) (a :: w) = if a = i then f w else 0 := by
  have e : (fun v => letter i (a :: v)) = d a (letter i) := by
    funext v
    cases v with
    | nil => rfl
    | cons b v => cases v <;> rfl
  change 0 * _ + ((Cut.conv (fun v => letter i (a :: v)) f)) w = _
  rw [e, d_letter]
  split <;> simp

def X (R : Bool → Series) (i : Bool) : Series := unit + R i
def F (R : Bool → Series) : Series := unit + (R false + R true)
def G (R : Bool → Series) : Series := (Cut.conv (X R true) (letter false)) + (Cut.conv (X R false) (letter true))

/-- The two root decompositions of (2), and the definition of H. -/
structure Laws (R : Bool → Series) (H : Series) : Prop where
  empty : ∀ i, R i [] = 0
  first : ∀ i, R i = (Cut.conv ((Cut.conv (X R (!i)) (letter i))) (F R))
  last : ∀ i, R i = (Cut.conv (F R) ((Cut.conv (letter i) (X R (!i)))))
  head : H = (Cut.conv (letter false) (X R true)) + (Cut.conv (letter true) (X R false))

variable {R : Bool → Series} {H : Series}

theorem laws_first (h : Laws R H) : R false + R true = (Cut.conv (G R) (F R)) := by
  unfold G
  rw [conv_ladd]
  exact congrArg₂ (· + ·) (h.first false) (h.first true)

theorem laws_last (h : Laws R H) : R false + R true = (Cut.conv (F R) H) := by
  rw [h.head, conv_radd]
  exact congrArg₂ (· + ·) (h.last false) (h.last true)

theorem head_tail (h : Laws R H) : G R = H := by
  have h₁ : (Cut.conv (G R) (F R)) = (Cut.conv (F R) H) := (laws_first h).symm.trans (laws_last h)
  have h₂ : F R = unit + (Cut.conv (F R) H) := congrArg (unit + ·) (laws_last h)
  have h₃ : F R = unit + (Cut.conv (G R) (F R)) := congrArg (unit + ·) (laws_first h)
  apply add_right_cancel (b := (Cut.conv ((Cut.conv (G R) (F R))) H))
  calc
    G R + (Cut.conv ((Cut.conv (G R) (F R))) H) = (Cut.conv (G R) (unit + (Cut.conv (F R) H))) := by
      rw [conv_radd, conv_unit, conv_assoc]
    _ = (Cut.conv (F R) H) := by rw [← h₂, h₁]
    _ = H + (Cut.conv ((Cut.conv (G R) (F R))) H) := by
      conv => lhs; rw [h₃, conv_ladd, unit_conv]

theorem d_H (h : Laws R H) (i : Bool) : d i H = X R (!i) := by
  rw [← head_tail h]
  unfold G
  cases i <;> simp [d_post]

theorem cyclic (h : Laws R H) (i : Bool) (w : W) : H (i :: w) = H (w ++ [i]) := by
  change H (i :: w) = d i H w
  rw [d_H h, h.head]
  cases i <;> simp [letter_conv_cons]

theorem d_F (h : Laws R H) (a : Bool) : d a (F R) = (Cut.conv (F R) (X R (!a))) := by
  have H0 : H [] = 0 := by simp [h.head, conv, letter]
  have e : F R = unit + (Cut.conv (F R) H) := congrArg (unit + ·) (laws_last h)
  conv => lhs; rw [e, d_add, d_unit, zero_add, d_conv_zero _ _ _ H0, d_H h]

theorem d_R (h : Laws R H) (a i : Bool) :
    d a (R i) = (Cut.conv (R i) (X R (!a))) + (if a = i then X R (!i) else 0) := by
  have e : F R [] = 1 := by simp [F, h.empty, unit]
  conv => lhs; rw [h.first i, d_conv_one _ _ _ e, d_F h, d_post, ← conv_assoc, ← h.first i]

/-- With the last block indexed first, q is the iterated convolution of root counts. -/
def q (R : Bool → Series) : W → Series
  | [] => unit
  | i :: s => (Cut.conv (q R s) (R i))

@[simp] theorem q_empty (h : Laws R H) (s : W) :
    q R s [] = if s = [] then 1 else 0 := by
  cases s <;> simp [q, unit, conv, h.empty]

theorem q_single (R : Bool → Series) (i : Bool) : q R [i] = R i := by simp [q]

/-- The two complementary transitions will be adjoints on nonempty words. -/
theorem transfer (h : Laws R H) (u : W) (a i : Bool) (s : W) :
    q R (i :: s) (u ++ [a]) =
      q R (i :: s) u + q R ((!a) :: i :: s) u +
      (if a = i then q R s u + q R ((!a) :: s) u else 0) := by
  change d a ((Cut.conv (q R s) (R i))) u = _
  rw [d_conv_zero _ _ _ (h.empty i), d_R h, conv_radd, ← conv_assoc]
  by_cases e : a = i
  · subst i
    simp only [ite_true, X, conv_radd, conv_unit, Pi.add_apply, q]
  · simp only [e, ite_false, X, conv_radd, conv_unit, conv_zero, Pi.add_apply, q, Pi.zero_apply]

theorem support (h : Laws R H) {u s : W} (e : u.length < s.length) : q R s u = 0 := by
  induction u using List.reverseRecOn generalizing s with
  | nil =>
    have w : s ≠ [] := by intro hh; simp [hh] at e
    simp [q_empty h, w]
  | append_singleton u a ih =>
    cases s with
    | nil => simp at e
    | cons i s =>
      simp at e
      have h₁ : q R (i :: s) u = 0 := ih (by simp; omega)
      have h₂ : q R ((!a) :: i :: s) u = 0 := ih (by simp; omega)
      have h₃ : q R s u = 0 := ih (by omega)
      have h₄ : q R ((!a) :: s) u = 0 := ih (by simp; omega)
      simp [transfer h, h₁, h₂, h₃, h₄]

theorem leading (h : Laws R H) {u s : W} (e : u.length = s.length) :
    q R s u = if s = u.reverse then 1 else 0 := by
  induction u using List.reverseRecOn generalizing s with
  | nil => rw [q_empty h]; rfl
  | append_singleton u a ih =>
    cases s with
    | nil => simp at e
    | cons i s =>
      simp at e
      have h₁ : q R (i :: s) u = 0 := support h (by simp; omega)
      have h₂ : q R ((!a) :: i :: s) u = 0 := support h (by simp; omega)
      have h₃ : q R ((!a) :: s) u = 0 := support h (by simp; omega)
      rw [transfer h, h₁, h₂, h₃, ih (by omega)]
      by_cases eq : a = i
      · simp [eq]
      · simp [eq, Ne.symm eq]

/-- Rotation by any number of letters. -/
theorem rotate (h : Laws R H) (w : W) (n : ℕ) : H (w.rotate n) = H w := by
  induction n generalizing w with
  | zero => simp
  | succ n ih =>
    cases w with
    | nil => simp
    | cons a w => rw [List.rotate_cons_succ, ih, cyclic h]

def stackSet : ℕ → Finset W
  | 0 => {[]}
  | n+1 => insert [] (((stackSet n).image (List.cons false)) ∪
                         ((stackSet n).image (List.cons true)))

@[simp] theorem mem_stackSet (s : W) (n : ℕ) : s ∈ stackSet n ↔ s.length ≤ n := by
  induction n generalizing s with
  | zero => simp [stackSet]
  | succ n ih =>
    cases s with
    | nil => simp [stackSet]
    | cons a s => cases a <;> simp [stackSet, ih]

def V (R : Bool → Series) (w : W) : Series := fun s => q R s w
def down (i : Bool) (f : Series) : Series := fun s => f (i :: s)
def pair (n : ℕ) (f g : Series) : ℕ := ∑ s ∈ stackSet n, f s * g s

theorem pair_comm (n : ℕ) (f g : Series) : pair n f g = pair n g f := by
  unfold pair
  exact Finset.sum_congr rfl (fun i _ => mul_comm (f i) (g i))

theorem pair_add_left (n : ℕ) (f g t : Series) : pair n (f + g) t = pair n f t + pair n g t := by
  simp [pair, add_mul, Finset.sum_add_distrib]

@[simp] theorem pair_zero_left (n : ℕ) (g : Series) : pair n 0 g = 0 := by simp [pair]

theorem pair_succ (n : ℕ) (f g : Series) :
    pair (n+1) f g = f [] * g [] +
      (pair n (down false f) (down false g) + pair n (down true f) (down true g)) := by
  have h₀ : [] ∉ ((stackSet n).image (List.cons false) ∪ (stackSet n).image (List.cons true)) := by
    simp
  have hd : Disjoint ((stackSet n).image (List.cons false)) ((stackSet n).image (List.cons true)) := by
    rw [Finset.disjoint_left]
    intro s hs
    rcases Finset.mem_image.mp hs with ⟨w, _, rfl⟩
    simp
  have hi (a : Bool) : Set.InjOn (List.cons a) (↑(stackSet n) : Set W) := by
    intro x _ y _ exy
    exact (List.cons.inj exy).2
  unfold pair
  rw [stackSet, Finset.sum_insert h₀, Finset.sum_union hd, Finset.sum_image (hi false),
    Finset.sum_image (hi true)]
  rfl

theorem down_push (h : Laws R H) (u : W) (a i : Bool) :
    down i (V R (u ++ [a])) =
      down i (V R u) + down i (down (!a) (V R u)) +
        (if a = i then V R u + down (!a) (V R u) else 0) := by
  funext s
  by_cases e : a = i <;> simp [V, down, transfer h, e]

theorem pair_push (h : Laws R H) (u : W) (a : Bool) (g : Series) (hg : g [] = 0) (n : ℕ) :
    pair (n+1) (V R (u ++ [a])) g =
      pair (n+1) (V R u) g + pair (n+1) (down (!a) (V R u)) g +
      pair n (V R u) (down a g) + pair n (down (!a) (V R u)) (down a g) := by
  cases a <;> simp only [pair_succ, hg, mul_zero, down_push h, Bool.not_false, Bool.not_true,
    Bool.false_eq_true, Bool.true_eq_false, ite_true, ite_false, pair_add_left, pair_zero_left] <;> ring

theorem pair_trim_left (h : Laws R H) {n : ℕ} {u : W} (hu : u.length ≤ n) (g : Series) :
    pair (n+1) (V R u) g = pair n (V R u) g := by
  symm
  apply Finset.sum_subset
  · intro s hs
    rw [mem_stackSet] at hs ⊢
    omega
  · intro s _ hs
    rw [mem_stackSet] at hs
    have e : V R u s = 0 := support h (by omega)
    exact mul_eq_zero_of_left e _

theorem pair_trim_right (h : Laws R H) {n : ℕ} {u : W} (hu : u.length ≤ n) (g : Series) :
    pair (n+1) g (V R u) = pair n g (V R u) := by
  rw [pair_comm, pair_trim_left h hu, pair_comm]

@[simp] theorem V_nil {w : W} (R : Bool → Series) (hw : w ≠ []) : V R w [] = 0 := by
  cases w with
  | nil => contradiction
  | cons => rfl

/-- The reflection step. The common cutoff can accommodate either extension. -/
theorem adjoint (h : Laws R H) {n : ℕ} {u v : W} (hu : u ≠ []) (hv : v ≠ [])
    (bu : u.length ≤ n) (bv : v.length ≤ n) (a : Bool) :
    pair (n+1) (V R (u ++ [!a])) (V R v) =
    pair (n+1) (V R u) (V R (v ++ [a])) := by
  rw [pair_push h u (!a) _ (V_nil R hv), pair_comm _ (V R u) (V R (v ++ [a])),
    pair_push h v a _ (V_nil R hu), Bool.not_not]
  rw [pair_trim_left h bu, pair_trim_right h bv, pair_trim_left h bv, pair_trim_right h bu]
  rw [pair_comm n (V R v) (V R u), pair_comm n (down (!a) (V R v)) (V R u),
    pair_comm n (V R v) (down a (V R u)),
    pair_comm n (down (!a) (V R v)) (down a (V R u))]
  ring

theorem V_single (h : Laws R H) (a : Bool) (s : W) :
    V R [a] s = if s = [a] then 1 else 0 := by
  by_cases e : s.length = 1
  · have hs : [a].length = s.length := e.symm
    simpa [V] using leading h hs
  · by_cases es : s = []
    · subst s; rfl
    · have ne : s ≠ [a] := by intro x; simp [x] at e
      have hl : s.length ≠ 0 := by simpa using es
      have z : V R [a] s = 0 := support h (by simp; omega)
      simp [ne,z]

theorem pair_single (h : Laws R H) (u : W) (a : Bool) (n : ℕ) (hn : 1 ≤ n) :
    pair n (V R u) (V R [a]) = R a u := by
  unfold pair
  rw [Finset.sum_eq_single_of_mem [a] (by simpa using hn)]
  · rw [V_single h]
    simp [V, q_single]
  · intro s _ es
    simp [V_single h a s, es]

/-- Equation (8) with an arbitrary sufficiently large degree cutoff. -/
theorem gram (h : Laws R H) {u v : W} (hu : u ≠ []) (hv : v ≠ [])
    {n : ℕ} (hn : u.length + v.length ≤ n) :
    H (u ++ star v) = pair n (V R u) (V R v) := by
  induction v using List.reverseRecOn generalizing u n with
  | nil => contradiction
  | append_singleton v a ih =>
    by_cases e : v = []
    · subst v
      simp at hn
      rw [List.nil_append, pair_single h u a n (by omega)]
      change d (!a) H u = R a u
      rw [d_H h, Bool.not_not]
      cases u with
      | nil => contradiction
      | cons => simp [X, unit]
    · simp at hn
      cases n with
      | zero => omega
      | succ n =>
        rw [← adjoint h hu e (by omega) (by omega) a, star_snoc]
        have he : u ++ (!a) :: star v = (u ++ [!a]) ++ star v := by simp
        rw [he]
        apply ih (by simp) e
        simp; omega

theorem cauchy (s : Finset W) (f g : Series) :
    (∑ i ∈ s, f i * g i)^2 ≤ (∑ i ∈ s, f i * f i) * (∑ i ∈ s, g i * g i) := by
  simpa only [pow_two] using Finset.sum_mul_sq_le_sq_mul_sq s f g

/-- Removing a coordinate where f=1 and g=0 leaves the cross term unchanged
and reduces just the first squared norm. -/
theorem cauchy_strict (s : Finset W) (f g : Series)
    (ha : ∃ a ∈ s, f a = 1 ∧ g a = 0) (hb : ∃ b ∈ s, g b = 1) :
    (∑ i ∈ s, f i * g i)^2 < (∑ i ∈ s, f i * f i) * (∑ i ∈ s, g i * g i) := by
  rcases ha with ⟨a, ma, fa, ga⟩
  rcases hb with ⟨b, mb, gb⟩
  have pos : 0 < ∑ i ∈ s, g i * g i := by
    apply Finset.sum_pos' (fun _ _ => Nat.zero_le _)
    exact ⟨b, mb, by rw [gb]; decide⟩
  have hfg := s.sum_erase_add (fun i => f i * g i) ma
  have hff := s.sum_erase_add (fun i => f i * f i) ma
  have hgg := s.sum_erase_add (fun i => g i * g i) ma
  simp only [fa, ga, mul_zero, add_zero, one_mul] at hfg hff hgg
  have le := cauchy (s.erase a) f g
  rw [hfg, hgg] at le
  rw [← hff]
  exact lt_of_le_of_lt le (Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) pos)

theorem V_leading (h : Laws R H) (u : W) : V R u u.reverse = 1 := by
  unfold V
  rw [leading h (by simp)]
  simp

theorem pair_strict_left (h : Laws R H) {u v : W} {n : ℕ} (bu : u.length ≤ n)
    (bv : v.length ≤ u.length) (e : u ≠ v) :
    (pair n (V R u) (V R v))^2 <
      pair n (V R u) (V R u) * pair n (V R v) (V R v) := by
  apply cauchy_strict
  · refine ⟨u.reverse, by simpa using bu, V_leading h u, ?_⟩
    rcases Nat.lt_or_eq_of_le bv with hl | hl
    · exact support h (by simpa using hl)
    · have ne : u.reverse ≠ v.reverse := fun he => e (List.reverse_injective he)
      unfold V
      rw [leading h (by simpa using hl)]
      simp [ne]
  · exact ⟨v.reverse, by simp; omega, V_leading h v⟩

theorem pair_strict (h : Laws R H) {u v : W} {n : ℕ}
    (bu : u.length ≤ n) (bv : v.length ≤ n) (e : u ≠ v) :
    (pair n (V R u) (V R v))^2 <
      pair n (V R u) (V R u) * pair n (V R v) (V R v) := by
  rcases le_total v.length u.length with hl | hl
  · exact pair_strict_left h bu hl e
  · rw [pair_comm, mul_comm]
    exact pair_strict_left h bv hl e.symm

theorem reflect (h : Laws R H) {u v : W} (hu : u ≠ []) (hv : v ≠ []) :
    H (u ++ v) ^ 2 ≤ H (u ++ star u) * H (star v ++ v) := by
  let n := 2 * (u.length + v.length)
  have hsv := star_ne_nil.mpr hv
  have h₁ := gram h hu hsv (n := n) (by simp [n]; omega)
  have h₂ := gram h hu hu (n := n) (by unfold n; omega)
  have h₃ := gram h hsv hsv (n := n) (by simp [n]; omega)
  rw [star_star] at h₁ h₃
  rw [h₁, h₂, h₃]
  exact cauchy (stackSet n) (V R u) (V R (star v))

/-- The strict version actually does not need matching lengths. -/
theorem reflect_strict_of_ne (h : Laws R H) {u v : W} (hu : u ≠ []) (hv : v ≠ [])
    (hne : u ≠ star v) :
    H (u ++ v) ^ 2 < H (u ++ star u) * H (star v ++ v) := by
  let n := 2 * (u.length + v.length)
  have hsv := star_ne_nil.mpr hv
  have h₁ := gram h hu hsv (n := n) (by simp [n]; omega)
  have h₂ := gram h hu hu (n := n) (by unfold n; omega)
  have h₃ := gram h hsv hsv (n := n) (by simp [n]; omega)
  rw [star_star] at h₁ h₃
  rw [h₁, h₂, h₃]
  exact pair_strict h (by unfold n; omega) (by simp [n]; omega) hne

theorem reflect_strict (h : Laws R H) {u v : W} (hu : u ≠ []) (hv : v ≠ [])
    (_hlen : u.length = v.length) (hne : u ≠ star v) :
    H (u ++ v) ^ 2 < H (u ++ star u) * H (star v ++ v) :=
  reflect_strict_of_ne h hu hv hne

theorem reflect_eq_iff (h : Laws R H) {u v : W} (hu : u ≠ []) (hv : v ≠ []) :
    H (u ++ v) ^ 2 = H (u ++ star u) * H (star v ++ v) ↔ u = star v := by
  constructor
  · intro e
    by_contra ne
    exact (Nat.ne_of_lt (reflect_strict_of_ne h hu hv ne)) e
  · intro e
    subst u
    rw [star_star, pow_two]

/-! A single root recurrence suffices. -/

/-- A distinguished letter separates two strictly shorter words. -/
theorem pivot_congr {f g f' g' : Series} {w : W} (i : Bool)
    (hf : ∀ t : W, t.length < w.length → f t = f' t)
    (hg : ∀ t : W, t.length < w.length → g t = g' t) :
    ((Cut.conv f ((Cut.conv (letter i) g)))) w = ((Cut.conv f' ((Cut.conv (letter i) g')))) w := by
  induction w generalizing f f' with
  | nil => simp [conv, letter]
  | cons a w ih =>
    conv => lhs; rw [conv, letter_conv_cons]
    conv => rhs; rw [conv, letter_conv_cons]
    rw [hf [] (by simp), hg w (by simp)]
    congr 1
    exact ih (fun t ht => hf (a :: t) (by simp; omega)) (fun t ht => hg t (by simp; omega))

theorem F_expand (R : Bool → Series) (i : Bool) : F R = X R (!i) + R i := by
  cases i <;> simp only [F, X, Bool.not_true, Bool.not_false] <;> ac_rfl

theorem fixed_right {f g p b : Series} (i : Bool)
    (hf : f = p + (Cut.conv f ((Cut.conv (letter i) b)))) (hg : g = p + (Cut.conv g ((Cut.conv (letter i) b)))) : f = g := by
  suffices e : ∀ n, ∀ w : W, w.length = n → f w = g w from funext (fun w => e _ w rfl)
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro w ew
    rw [hf, hg, Pi.add_apply, Pi.add_apply]
    congr 1
    exact pivot_congr i (fun t ht => ih t.length (by omega) t rfl) (fun _ _ => rfl)

theorem first_of_last (last : ∀ i, R i = (Cut.conv (F R) ((Cut.conv (letter i) (X R (!i)))))) (i : Bool) :
    R i = (Cut.conv ((Cut.conv (X R (!i)) (letter i))) (F R)) := by
  apply fixed_right (p := (Cut.conv (X R (!i)) ((Cut.conv (letter i) (X R (!i)))))) (b := X R (!i)) i
  · conv => lhs; rw [last i, F_expand R i, conv_ladd]
  · conv => lhs; rw [F_expand R i, conv_radd, last i]
    simp only [conv_assoc]

theorem laws_of_last (last : ∀ i, R i = (Cut.conv (F R) ((Cut.conv (letter i) (X R (!i))))))
    (head : H = (Cut.conv (letter false) (X R true)) + (Cut.conv (letter true) (X R false))) : Laws R H where
  empty i := by rw [last i]; simp [conv, letter]
  first := first_of_last last
  last := last
  head := head

theorem H_cons (h : Laws R H) (i : Bool) (w : W) : H (i :: w) = X R (!i) w := by
  rw [cyclic h]
  exact congrFun (d_H h i) w

theorem H_snoc (h : Laws R H) (i : Bool) (w : W) : H (w ++ [i]) = X R (!i) w :=
  congrFun (d_H h i) w

theorem H_empty (h : Laws R H) : H [] = 0 := by simp [h.head, conv, letter]

def twist (f : Series) : Series := fun w => f (w.map Bool.not)

theorem twist_conv (f g : Series) : twist ((Cut.conv f g)) = (Cut.conv (twist f) (twist g)) := by
  funext w
  induction w generalizing f with
  | nil => rfl
  | cons a w ih =>
    simp only [twist, List.map_cons, List.map_nil, conv] at *
    rw [ih (fun t => f ((!a) :: t))]
    rfl

theorem twist_letter (i : Bool) : twist (letter (!i)) = letter i := by
  funext w
  cases w with
  | nil => rfl
  | cons a w => cases w <;> cases a <;> cases i <;> rfl

theorem flip_R (h : Laws R H) (i : Bool) (w : W) : R (!i) (w.map Bool.not) = R i w := by
  suffices e : ∀ n, ∀ w : W, w.length = n → ∀ i, twist (R (!i)) w = R i w from e _ w rfl i
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro s es j
    have ee := congrArg twist (h.last (!j))
    rw [twist_conv, twist_conv, twist_letter] at ee
    rw [ee, h.last j]
    apply pivot_congr j
    · intro t ht
      have e0 := ih t.length (by omega) t rfl false
      have e1 := ih t.length (by omega) t rfl true
      cases t <;> simp [twist, F, unit] at e0 e1 ⊢
      omega
    · intro t ht
      have e0 := ih t.length (by omega) t rfl (!j)
      cases t <;> simp [twist, X, unit] at e0 ⊢ <;> exact e0

theorem flip (h : Laws R H) (w : W) : H (w.map Bool.not) = H w := by
  cases w with
  | nil => rfl
  | cons a w =>
    rw [List.map_cons, H_cons h, H_cons h]
    have e := flip_R h (!a) w
    cases w <;> simp [X, unit] at e ⊢ <;> exact e

theorem flip_F (h : Laws R H) (w : W) : F R (w.map Bool.not) = F R w := by
  have e0 := flip_R h false w
  have e1 := flip_R h true w
  cases w <;> simp [F,unit] at e0 e1 ⊢
  omega

theorem H_star (h : Laws R H) (w : W) : H (star w) = H w := by
  cases w with
  | nil => rfl
  | cons a w =>
    by_cases e : w = []
    · subst w
      simp [star, H_cons h, X, unit, h.empty]
    · have hv : star w ≠ [] := star_ne_nil.mpr e
      have hu : [a] ≠ [] := by simp
      have h₁ := gram h hv hu (n := w.length + 1) (by simp)
      have h₂ := gram h hu hv (n := w.length + 1) (by simp; omega)
      rw [star_star] at h₂
      have h₃ := h₁.trans ((pair_comm _ _ _).trans h₂.symm)
      simpa [star] using h₃

theorem H_reverse (h : Laws R H) (w : W) : H w.reverse = H w :=
  (flip h w.reverse).symm.trans (H_star h w)

end Cut
end

section
/-! Deriving both cut identities from the actual finite types of normal forms. -/
open Cut
namespace Readings
open _root_.Readings.Tree
noncomputable section
open Classical
def total (w : Word) := Fintype.card (Forms w)
abbrev Root (i : Bool) (w : Word) := {t : Forms w // ¬ ok i t.val}
abbrev Child (i : Bool) (w : Word) := {t : Forms w // ok i t.val}
def R (i : Bool) (w : Word) := Fintype.card (Root i w)
def H : Cut.Series := (Cut.conv (letter false) (X R true)) + (Cut.conv (letter true) (X R false))

lemma nil_tip (t : Forms []) : t.val = tip := by
  rcases t with ⟨(_|⟨i,l,r⟩),h,hw⟩
  · rfl
  · simp [ops] at hw

@[simp] theorem Rnil (i : Bool) : R i [] = 0 := by
  apply Fintype.card_eq_zero_iff.mpr
  refine ⟨fun t => t.2 ?_⟩
  rw [nil_tip]; trivial

@[simp] theorem tnil : total [] = 1 :=
  Fintype.card_eq_one_iff.mpr ⟨⟨tip,trivial,rfl⟩,fun y => Subtype.ext (nil_tip y)⟩

theorem decomp (i : Bool) (w : Word) :
    total w = Fintype.card (Child i w) + R i w := by
  unfold total R
  rw [← Fintype.card_sum]
  exact Fintype.card_congr (Equiv.sumCompl (fun t : Forms w => ok i t.val)).symm

theorem child_card (i : Bool) (w : Word) :
    Fintype.card (Child i w) = X R (!i) w := by
  cases w with
  | nil =>
    have h := decomp i []
    rw [tnil,Rnil,add_zero] at h
    simp [X,unit,h.symm]
  | cons a w =>
    have aux (t : Forms (a::w)) : ok i t.val ↔ ¬ok (!i) t.val := by
      rcases t with ⟨(_|⟨j,l,r⟩),ht,hw⟩
      · simp [ops] at hw
      · cases i <;> cases j <;> simp [ok]
    simp only [X,Pi.add_apply,unit,zero_add]
    exact Fintype.card_congr
      ⟨fun t => ⟨t.val, (aux _).mp t.2⟩,fun t => ⟨t.val, (aux _).mpr t.2⟩,
       fun _ => rfl,fun _ => rfl⟩

theorem total_F : total = F R := by
  funext w
  rw [decomp true w,child_card]
  simp [X,F,add_assoc]

abbrev Tail (i : Bool) (w : Word) :=
  {t : Child i (w.drop 1) // i :: t.val.val.ops = w}
def tails (i : Bool) (w : Word) := Fintype.card (Tail i w)

lemma tails_eq (i : Bool) : tails i = (Cut.conv (letter i) (X R (!i))) := by
  funext w
  cases w with
  | nil =>
    rw [conv,show letter i [] = 0 by rfl,zero_mul]
    exact Fintype.card_eq_zero_iff.mpr ⟨fun t => List.cons_ne_nil _ _ t.2⟩
  | cons a w =>
    rw [letter_conv_cons]
    by_cases h : a = i
    · subst a
      rw [ite_eq_left rfl,←child_card]
      exact Fintype.card_congr
        ⟨fun t => t.val,fun t => ⟨t,congrArg (List.cons i) t.val.2.2⟩,
          fun _ => rfl,fun _ => rfl⟩
    · rw [ite_eq_right h]
      exact Fintype.card_eq_zero_iff.mpr ⟨fun t => h (List.cons.inj t.2).1.symm⟩

abbrev Pieces (i : Bool) (w : Word) :=
  Σ k : Fin w.length, Forms (w.take k.val) × Tail i (w.drop k.val)

def glue (i : Bool) (w : Word) (p : Pieces i w) : Root i w := by
  rcases p with ⟨k,l,r⟩
  refine ⟨⟨bin i l.val r.val.val.val,⟨l.2.1,r.val.val.2.1,r.val.2⟩,?_⟩,?_⟩
  · rw [ops,l.2.2,r.2,List.take_append_drop]
  · exact fun h => h rfl

lemma glue_bij (i : Bool) (w : Word) : Function.Bijective (glue i w) := by
  constructor
  · rintro ⟨k,l,r⟩ ⟨j,p,q⟩ h
    have he : bin i l.val r.val.val.val = bin i p.val q.val.val.val :=
      congrArg (fun t : Root i w => t.val.val) h
    obtain ⟨_,el,er⟩ := Tree.bin.inj he
    have ek : k = j := by
      have hw := congrArg List.length (l.2.2.symm.trans ((congrArg ops el).trans p.2.2))
      rw [List.length_take_of_le k.isLt.le,List.length_take_of_le j.isLt.le] at hw
      exact Fin.ext hw
    subst j
    have el' : l = p := Subtype.ext el
    have er' : r = q := Subtype.ext (Subtype.ext (Subtype.ext er))
    rw [el',er']
  · rintro ⟨⟨t,ht,hw⟩,hh⟩
    cases t with
    | tip => exact False.elim (hh trivial)
    | bin a l r =>
      have hi : a = i := by exact not_not.mp hh
      subst a
      rw [ops] at hw
      subst w
      let k : Fin (l.ops ++ i :: r.ops).length := ⟨l.ops.length,by simp⟩
      have hh1 : (l.ops ++ i :: r.ops).take k.val = l.ops := List.take_left
      have hh2 : (l.ops ++ i :: r.ops).drop k.val = i :: r.ops := List.drop_left
      exact ⟨⟨k,⟨l,ht.1,hh1.symm⟩,⟨⟨⟨r,ht.2.1,by exact (congrArg (List.drop 1) hh2).symm⟩,ht.2.2⟩,hh2.symm⟩⟩,rfl⟩

/-- Positive-length final factors suffice when the series on the right vanishes at zero. -/
theorem conv_range (f g : Cut.Series) (hg : g [] = 0) (w : Word) :
    ((Cut.conv f g)) w = ∑ k ∈ Finset.range w.length, f (w.take k) * g (w.drop k) := by
  induction w generalizing f with
  | nil => simp [conv,hg]
  | cons a w ih =>
    rw [List.length_cons, Finset.sum_range_succ', conv, ih]
    simp [add_comm]

theorem last (i : Bool) : R i = (Cut.conv (F R) ((Cut.conv (letter i) (X R (!i))))) := by
  funext w
  rw [←tails_eq,←total_F,conv_range _ _ (by rw [tails_eq,conv,show letter i [] = 0 by rfl,zero_mul]),← Fin.sum_univ_eq_sum_range]
  unfold R total tails
  rw [← Fintype.card_congr (Equiv.ofBijective _ (glue_bij i w))]
  simp only [Pieces,Fintype.card_sigma,Fintype.card_prod]

theorem laws : Laws R H := laws_of_last last rfl
@[simp] theorem Hnil : H [] = 0 := by simp [H,conv,letter]
theorem Hcons (i : Bool) (w : Word) : H (i::w) = X R (!i) w := by
  rw [cyclic laws]
  exact congrFun (d_H laws i) w
@[simp] theorem Hsingle (i : Bool) : H [i] = 1 := by simp [Hcons,X,unit]
@[simp] theorem total_single (i : Bool) : total [i] = 1 := by
  rw [total_F]
  have h := congrFun (d_F laws i) []
  simpa [d,conv,F,X,Rnil,unit] using h
theorem root_single (i j : Bool) : R i [j] = if j=i then 1 else 0 := by
  have e := congrFun (d_R laws j i) []
  cases j <;> cases i <;> simpa [d,conv,X,unit] using e
theorem Hpair (i j : Bool) : H [i,j] = if j=i then 0 else 1 := by
  cases i <;> cases j <;> simp [Hcons,X,unit,root_single]

theorem total_conv (w : Word) (hw : w ≠ []) :
    total w = ∑ k ∈ Finset.range w.length, total (w.take k) * H (w.drop k) := by
  rw [←conv_range _ _ Hnil, total_F,←laws_last laws]
  cases w with
  | nil => contradiction
  | cons i v => simp [F,unit]

def incr (w : Word) :=
  ∑ k ∈ Finset.range (w.length-1), total (w.take k) * H (w.drop k)

theorem split_incr (w : Word) (hw : w ≠ []) :
    total w = incr w + total w.dropLast := by
  have hw' := List.length_pos_iff.mpr hw
  rw [total_conv w hw, show w.length = (w.length-1)+1 by omega, Finset.sum_range_succ,
    List.drop_length_sub_one hw,Hsingle,mul_one,List.dropLast_eq_take]
  rfl
theorem incr_append (w : Word) (a : Bool) :
    total (w ++ [a]) = incr (w ++ [a]) + total w := by
  simpa only [List.dropLast_concat] using split_incr (w ++ [a]) (by simp)
theorem total_pos (w : Word) : 0 < total w := by
  induction w using List.reverseRecOn with
  | nil => simp
  | append_singleton w a ih => rw [incr_append]; omega
end
end Readings
end

section
/-!
Circular step for an arbitrary statistic H satisfying the reflection inequalities.
Positions are zero based. D w i is the edge FROM position i TO i+1.
The analytic information about the two special shapes is kept explicit.
-/
namespace Circle
abbrev Word := List Bool

def star (w : Word) := w.reverse.map Bool.not
def alt (n : ℕ) : Word := (List.range n).map (fun i => decide (i%2=1))
def triple (k : ℕ) : Word := false :: false :: alt (2*k-2)
def doubles (k : ℕ) : Word := false :: false :: true :: true :: alt (2*k-4)
def OrFlip (v w : Word) : Prop := v = w ∨ v = w.map Bool.not
def Orbit (v w : Word) : Prop := ∃ r, OrFlip (v.rotate r) w

structure Conditions (H : Word → ℕ) : Prop where
  rotate : ∀ w i, H (w.rotate i) = H w
  flip : ∀ w, H (w.map Bool.not) = H w
  cs : ∀ u v : Word, 0 < u.length → 0 < v.length →
    H (u ++ v) ^ 2 ≤ H (u ++ star u) * H (star v ++ v)
  strict : ∀ u v : Word, 0 < u.length → u.length = v.length → u ≠ star v →
    H (u ++ v) ^ 2 < H (u ++ star u) * H (star v ++ v)

def bit (w : Word) (i : ℕ) : Bool := w[i % w.length]?.getD false
def D (w : Word) (i : ℕ) : Prop := bit w i = bit w (i+1)
def Dirty (w : Word) : Prop := ∃ i, D w i
def Inside (w : Word) : Prop := ∃ i, i+1 < w.length ∧ D w i

variable {w v u : Word} {i j n k : ℕ} {H : Word → ℕ}

@[simp] lemma len_alt (n : ℕ) : (alt n).length = n := by simp [alt]
@[simp] lemma len_star (w : Word) : (star w).length = w.length := by simp [star]

lemma of_bit {i : ℕ} (hi : i < w.length) : bit w i = w[i] := by
  simp [bit, Nat.mod_eq_of_lt hi, List.getElem?_eq_getElem hi]

lemma bit_rotate (w : Word) (r i : ℕ) : bit (w.rotate r) i = bit w (r+i) := by
  by_cases h : 0 < w.length
  · simp only [bit, List.length_rotate, List.getElem?_rotate (Nat.mod_lt i h),
      Nat.mod_add_mod, Nat.add_comm i r]
  · have : w = [] := List.eq_nil_of_length_eq_zero (by omega)
    simp [this, bit]

@[simp] lemma D_rotate (w : Word) (r i : ℕ) : D (w.rotate r) i ↔ D w (r+i) := by
  simp only [D, bit_rotate, Nat.add_assoc]

@[simp] lemma bit_cycle (w : Word) (i : ℕ) : bit w (w.length+i) = bit w i := by
  simp only [bit, Nat.add_mod_left]

@[simp] lemma D_cycle (w : Word) (i : ℕ) : D w (w.length+i) ↔ D w i := by
  simp only [D, Nat.add_assoc, bit_cycle]

lemma bit_mod (w : Word) (i : ℕ) : bit w (i%w.length) = bit w i := by
  simp only [bit, Nat.mod_mod]

lemma D_mod (w : Word) (i : ℕ) : D w (i%w.length) ↔ D w i := by
  simp only [D, bit, Nat.mod_mod, Nat.mod_add_mod]

lemma D_shift {r s : ℕ} (h : D w r) (e : i+s = r) : D (w.rotate i) s := by
  simpa only [D_rotate, e] using h -- e rewrites the target

lemma D_wrap {r s : ℕ} (h : D w r) (e : i+s = w.length+r) : D (w.rotate i) s := by
  rw [D_rotate, e, D_cycle]
  exact h

lemma bit_run {a m : ℕ} (clean : ∀ i, a ≤ i → i < a+m → ¬D w i) :
    bit w (a+m) = if m%2 = 0 then bit w a else !bit w a := by
  induction m with
  | zero => simp
  | succ m ih =>
    have ne := clean (a+m) (by omega) (by omega)
    have e : bit w (a+m+1) = !bit w (a+m) := Bool.eq_not_of_ne (Ne.symm ne)
    rw [← Nat.add_assoc, e, ih (fun i hi hi' => clean i hi (by omega))]
    split <;> split <;> simp_all <;> omega

lemma bit_alt {i n : ℕ} (h : i < n) : bit (alt n) i = decide (i%2=1) := by
  rw [of_bit (by simpa using h)]
  simp [alt]

lemma bit_flip (h : i < w.length) :
    bit (w.map Bool.not) i = !bit w i := by
  rw [of_bit (by simpa using h), of_bit h, List.getElem_map]

lemma by_bits (h : w.length = v.length)
    (e : ∀ i, i < w.length → bit w i = bit v i) : w = v := by
  apply List.ext_getElem h
  intro i hi hi'
  rw [← of_bit hi, ← of_bit hi', e i hi]

lemma by_flip (h : w.length = v.length)
    (e : ∀ i, i < w.length → bit w i = if bit w 0 then !bit v i else bit v i) :
    OrFlip w v := by
  cases hb : bit w 0 with
  | false =>
    exact Or.inl (by_bits h fun i hi => by simpa [hb] using e i hi)
  | true =>
    right
    apply by_bits (by simp [h])
    intro i hi
    rw [bit_flip (by omega)]
    simpa [hb] using e i hi

lemma linear_alt (hn : w.length = n) (clean : ¬Inside w) : OrFlip w (alt n) := by
  apply by_flip (by simp [hn])
  intro i hi
  have e := bit_run (w:=w) (a:=0) (m:=i) (fun j _ hj hd => clean ⟨j, by omega, hd⟩)
  rw [Nat.zero_add] at e
  rw [e, bit_alt (by omega)]
  by_cases p : i%2=0
  · simp [p]
  · have p' : i%2=1 := by omega
    simp [p']

lemma noInside_even (hn : w.length = 2*k) (hk : 0 < k) (h : ¬Inside w) :
    ¬Dirty w := by
  rintro ⟨i,di⟩
  have dm := (D_mod w i).mpr di
  have hm := Nat.mod_lt i (show 0 < w.length by omega)
  by_cases hi : i%w.length+1 < w.length
  · exact h ⟨_, hi, dm⟩
  · have e := bit_run (w:=w) (a:=0) (m:=i%w.length)
      (fun j _ hj hd => h ⟨j, by omega, hd⟩)
    have p : i%w.length%2 ≠ 0 := by omega
    rw [Nat.zero_add, ite_eq_right p] at e
    unfold D at dm
    rw [e, show i%w.length+1=w.length+0 by omega, bit_cycle] at dm
    simp at dm

lemma Conditions.value (c : Conditions H) (h : OrFlip w v) : H w = H v := by
  rcases h with rfl|rfl
  · rfl
  · exact c.flip _

lemma Conditions.orbit (c : Conditions H) (h : Orbit w v) : H w = H v := by
  obtain ⟨r, hr⟩ := h
  exact (c.rotate w r).symm.trans (c.value hr)


/- Existence of an extremum, using only induction on the word length. -/
lemma bounded (H : Word → ℕ) (n : ℕ) :
    ∃ b, ∀ w : Word, w.length = n → H w ≤ b := by
  induction n generalizing H with
  | zero =>
    refine ⟨H [], fun w hw => ?_⟩
    rw [List.eq_nil_of_length_eq_zero hw]
  | succ n ih =>
    obtain ⟨a, ha⟩ := ih (fun w => H (false :: w))
    obtain ⟨b, hb⟩ := ih (fun w => H (true :: w))
    refine ⟨max a b, ?_⟩
    rintro (_|⟨c,w⟩) hw
    · simp at hw
    · have h : w.length = n := by simpa using hw
      cases c
      · exact le_trans (ha w h) (le_max_left _ _)
      · exact le_trans (hb w h) (le_max_right _ _)

def Top (H : Word → ℕ) (P : Word → Prop) (w : Word) : Prop :=
  ∀ v : Word, v.length = w.length → P v → H v ≤ H w

lemma existsTop (H : Word → ℕ) (P : Word → Prop) (hw : P w) :
    ∃ v : Word, v.length = w.length ∧ P v ∧ Top H P v := by
  classical
  obtain ⟨b, hb⟩ := bounded H w.length
  have upper : ∃ b, ∀ v : Word, v.length = w.length → P v → H v ≤ b :=
    ⟨b, fun v hv _ => hb v hv⟩
  have hu := Nat.find_spec upper
  have attain : ∃ v : Word, v.length = w.length ∧ P v ∧ H v = Nat.find upper := by
    by_contra h
    have hp : 0 < Nat.find upper := by
      have := hu w rfl hw
      by_contra hz
      exact h ⟨w, rfl, hw, by omega⟩
    apply Nat.find_min upper (m:=Nat.find upper - 1) (by omega)
    intro v hv hP
    have : H v ≠ Nat.find upper := fun he => h ⟨v, hv, hP, he⟩
    have := hu v hv hP
    omega
  obtain ⟨v,hv,hP,he⟩ := attain
  refine ⟨v,hv,hP,fun x hx hPx => ?_⟩
  rw [he]
  exact hu x (hx.trans hv) hPx

lemma Top.rotate {P : Word → Prop} (h : Top H P w) (c : Conditions H) (r : ℕ) :
    Top H P (w.rotate r) := by
  intro v hv hp
  rw [c.rotate]
  exact h v (by simpa using hv) hp

/- Turn interior repeats into defects of the reflected words. -/
lemma bit_left (hi : i < u.length) (v : Word) : bit (u ++ v) i = bit u i := by
  rw [of_bit (by simp only [List.length_append]; omega), List.getElem_append_left hi, of_bit hi]

lemma bit_right (hi : i < v.length) (u : Word) :
    bit (u ++ v) (u.length+i) = bit v i := by
  rw [of_bit (by simp only [List.length_append]; omega),
      List.getElem_append_right (by omega), of_bit hi]
  simp

lemma D_left (hi : i+1 < u.length) (v : Word) : D (u ++ v) i ↔ D u i := by
  simp only [D, bit_left (show i < u.length by omega), bit_left hi]

lemma D_right (hi : i+1 < v.length) (u : Word) :
    D (u ++ v) (u.length+i) ↔ D v i := by
  rw [D, Nat.add_assoc, bit_right (show i < v.length by omega), bit_right hi, D]

lemma reflect_left (h : Inside u) : Dirty (u ++ star u) := by
  obtain ⟨i,hi,hd⟩ := h
  exact ⟨i,(D_left hi _).mpr hd⟩

lemma reflect_right (h : Inside v) : Dirty (star v ++ v) := by
  obtain ⟨i,hi,hd⟩ := h
  exact ⟨_,(D_right hi _).mpr hd⟩

lemma split_at {a b : ℕ} (hw : w.length = a+b) :
    ∃ u v : Word, u.length = a ∧ v.length = b ∧ w = u ++ v := by
  refine ⟨w.take a, w.drop a, ?_, ?_, (List.take_append_drop _ _).symm⟩
  · simp [hw]
  · simp [hw]

lemma split_inside {a b i j : ℕ} (hw : w.length = a+b)
    (hi : i+1 < a) (hj : a ≤ j) (hj' : j+1 < a+b)
    (di : D w i) (dj : D w j) :
    ∃ u v : Word, u.length = a ∧ v.length = b ∧ w = u ++ v ∧ Inside u ∧ Inside v := by
  obtain ⟨u,v,hu,hv,rfl⟩ := split_at hw
  refine ⟨u,v,hu,hv,rfl,⟨i, by omega,(D_left (by omega) _).mp di⟩,
    ⟨j-a,by omega,?_⟩⟩
  apply (D_right (by omega) u).mp
  rw [show u.length+(j-a)=j by omega]
  exact dj

lemma force_reflect {P : Word → Prop} (c : Conditions H)
    (hu : 0 < u.length) (he : u.length = v.length)
    (t : Top H P (u ++ v)) (pl : P (u ++ star u)) (pr : P (star v ++ v)) :
    u = star v := by
  by_contra h
  have hl := t _ (by simp [he]) pl
  have hr := t _ (by simp [he]) pr
  have z := lt_of_lt_of_le (c.strict u v hu he h) (Nat.mul_le_mul hl hr)
  rw [pow_two] at z
  exact lt_irrefl _ z

lemma reflected_bit (he : u = star v) (hi : i < u.length) :
    bit (u ++ v) i = !bit (u ++ v) ((u ++ v).length-1-i) := by
  subst u
  rw [bit_left hi]
  have h : i < v.length := by simpa using hi
  rw [show (star v ++ v).length-1-i = (star v).length + (v.length-1-i)
      by simp only [List.length_append]; omega, bit_right (by omega)]
  rw [of_bit hi, of_bit (by omega)]
  simp [star]

lemma reflected_clean (he : u = star v) (hu : 0 < u.length) :
    ¬ D (u ++ v) ((u ++ v).length-1) := by
  intro h
  have hl : 0 < (u ++ v).length := by simp only [List.length_append]; omega
  unfold D at h
  rw [show (u ++ v).length-1+1=(u ++ v).length + 0 by omega,bit_cycle] at h
  have x := reflected_bit he hu
  rw [Nat.sub_zero,h] at x
  exact Bool.not_eq_self _ |>.mp x.symm

lemma reflected_near (he : u = star v) (hu : 1 < u.length)
    (h : D (u ++ v) ((u ++ v).length-2)) : D (u ++ v) 0 := by
  have hl : 1 < (u ++ v).length := by simp only [List.length_append]; omega
  unfold D at *
  rw [show (u ++ v).length-2+1=(u ++ v).length-1 by omega] at h
  rw [reflected_bit he (by omega : 0 < u.length), reflected_bit he hu,
    Nat.sub_zero, show (u ++ v).length-1-1=(u ++ v).length-2 by omega,h]


/- Even maximizers cannot have a dirty seam. -/
lemma even_top (c : Conditions H) (hk : 0 < k) (hn : w.length = 2*k)
    (t : Top H (fun _ => True) w) : ¬Dirty w := by
  rintro ⟨i,di⟩
  let z := w.rotate (i+1)
  have hz : z.length = 2*k := by simpa [z] using hn
  have dz : D z (z.length-1) := by
    apply D_wrap di
    omega
  have tz : Top H (fun _ => True) z := t.rotate c _
  obtain ⟨u,v,hu,hv,hz'⟩ := split_at (w:=z) (a:=k) (b:=k) (by omega)
  rw [hz'] at dz tz
  have e := force_reflect c (by omega) (by omega) tz trivial trivial
  exact reflected_clean e (by omega) dz

theorem even_max (c : Conditions H) (hk : 0 < k) (hn : w.length = 2*k) :
    H w ≤ H (alt (2*k)) ∧ (H w = H (alt (2*k)) ↔ OrFlip w (alt (2*k))) := by
  have maxval : ∀ x : Word, x.length = 2*k → H x ≤ H (alt (2*k)) := by
    intro x hx
    obtain ⟨v,hv,_,tv⟩ := existsTop H (fun _ => True) (w:=x) trivial
    have dv := even_top c hk (hv.trans hx) tv
    have eq := linear_alt (hv.trans hx) (fun ⟨i,_,d⟩ => dv ⟨i,d⟩)
    rw [← c.value eq]
    exact tv _ hv.symm trivial
  refine ⟨maxval w hn, ?_, c.value⟩
  intro he
  have t : Top H (fun _ => True) w := by
    intro v hv _
    rw [he]
    exact maxval v (hv.trans hn)
  have d := even_top c hk hn t
  exact linear_alt hn (fun ⟨i,_,hd⟩ => d ⟨i,hd⟩)

/- A triple of defects cannot have its two consecutive gaps both < k.
   The middle, dirty edge would then be an admissible reflection seam. -/
lemma no_triple {a b d : ℕ} (c : Conditions H) (hn : w.length = 2*k)
    (t : Top H Dirty w) (da : D w a) (db : D w b) (dd : D w d)
    (hab : a < b) (hbd : b < d) (h1 : b-a < k) (h2 : d-b < k) : False := by
  let z := w.rotate (b+1)
  have hz : z.length = 2*k := by simpa [z] using hn
  have dz : D z (z.length-1) := by
    apply D_wrap db
    omega
  have tz : Top H Dirty z := t.rotate c _
  have dl : D z (d-b-1) := by
    apply D_shift dd
    omega
  have dr : D z (w.length+a-b-1) := by
    apply D_wrap da
    omega
  obtain ⟨u,v,hu,hv,he,il,ir⟩ :=
    split_inside (a:=k) (b:=k) (by omega) (by omega) (by omega) (by omega) dl dr
  rw [he] at dz tz
  have eq := force_reflect c (by omega) (by omega) tz (reflect_left il) (reflect_right ir)
  exact reflected_clean eq (by omega) dz

/- If a pair at distance at most k is present, any third defect would
   force such a triple. There is no need to count the defects. -/
lemma only_pair {d : ℕ} (c : Conditions H) (hn : w.length = 2*k)
    (t : Top H Dirty w) (d0 : D w 0) (dd : D w d) (hd : 0 < d) (hk : d ≤ k)
    (hi : i < w.length) (di : D w i) : i = 0 ∨ i = d := by
  by_cases h0 : i = 0
  · exact .inl h0
  by_cases he : i = d
  · exact .inr he
  exfalso
  have dn : D w w.length := by simpa using (D_cycle w 0).mpr d0
  have dp := (D_cycle w d).mpr dd
  by_cases hil : i < d
  · exact no_triple c hn t d0 di dd (by omega) (by omega) (by omega) (by omega)
  by_cases hdk : d = k
  · exact no_triple c hn t dd di dn (by omega) (by omega) (by omega) (by omega)
  by_cases hil : i-d < k
  · exact no_triple c hn t d0 dd di (by omega) (by omega) (by omega) (by omega)
  · exact no_triple c hn t di dn dp (by omega) (by omega) (by omega) (by omega)

/- Cut one step after the first defect. A distance ≥ 3 would force
   another defect at position 2 by the reflection about that cut. -/
lemma pair_close {d : ℕ} (c : Conditions H) (hn : w.length = 2*k)
    (t : Top H Dirty w) (d0 : D w 0) (dd : D w d) (hd : 0 < d) (hk : d ≤ k) :
    d = 1 ∨ d = 2 := by
  by_contra h
  have hd3 : 3 ≤ d := by omega
  let z := w.rotate 2
  have hz : z.length = 2*k := by simpa [z] using hn
  have dz : D z (z.length-2) := by
    apply D_wrap d0
    omega
  have tz : Top H Dirty z := t.rotate c _
  have dl : D z (d-2) := by
    apply D_shift dd
    omega
  obtain ⟨u,v,hu,hv,he,il,ir⟩ :=
    split_inside (a:=k) (b:=k) (by omega) (by omega) (by omega) (by omega) dl dz
  have dz' : D z 0 := by
    rw [he] at dz tz ⊢
    have eq := force_reflect c (by omega) (by omega) tz (reflect_left il) (reflect_right ir)
    exact reflected_near eq (by omega) dz
  have d2 : D w 2 := by simpa [z] using dz'
  have := only_pair c hn t d0 dd hd hk (by omega) d2
  omega


lemma short_pair (hn : w.length ≤ 2*k+1) (all : ∀ r, Inside (w.rotate r)) :
    ∃ r d : ℕ, 0 < d ∧ d ≤ k ∧ D (w.rotate r) 0 ∧ D (w.rotate r) d := by
  obtain ⟨i,hi,di⟩ := all 0
  simp only [List.length_rotate, D_rotate, zero_add] at hi di
  obtain ⟨j,hj,dj⟩ := all (i+1)
  rw [List.length_rotate] at hj
  rw [D_rotate] at dj
  by_cases h : j+1 ≤ k
  · exact ⟨i,j+1,by omega,h,D_shift di (by omega),D_shift dj (by omega)⟩
  · exact ⟨i+1+j,w.length-(j+1),by omega,by omega,
      D_shift dj (by omega),D_wrap di (by omega)⟩

lemma dirty_rotate (dw : Dirty w) (r : ℕ) : Dirty (w.rotate r) := by
  obtain ⟨i,di⟩ := dw
  by_cases h : 0 < w.length
  · rw [← List.rotate_mod]
    exact ⟨w.length + i - r%w.length, D_wrap di
      (by have := Nat.mod_lt r h; omega)⟩
  · have : w = [] := List.eq_nil_of_length_eq_zero (by omega)
    exact ⟨0,by simp [this,D,bit]⟩

lemma parity_bit (b : Bool) (j : ℕ) :
    (if j%2=0 then b else !b) =
    (if b then !decide (j%2=1) else decide (j%2=1)) := by
  by_cases p : j%2=0
  · simp [p]
  · have q : j%2=1 := by omega
    simp [q]

lemma triple_shape (hn : w.length = 2*k) (hk : 2 ≤ k)
    (d0 : D w 0) (d1 : D w 1)
    (clean : ∀ i, i < w.length → D w i → i = 0 ∨ i = 1) :
    OrFlip w (triple k) := by
  have hlen : (triple k).length = w.length := by
    simp only [triple,List.length_cons,len_alt]; omega
  have e1 : bit w 1 = bit w 0 := d0.symm
  have e2 : bit w 2 = bit w 0 := Eq.trans (Eq.symm d1) e1
  apply by_flip hlen.symm
  intro i hi
  rw [of_bit (w:=triple k) (i:=i) (by omega)]
  by_cases h0 : i = 0
  · simp [h0, triple]
  by_cases h1 : i = 1
  · simp [h1, triple, e1]
  obtain ⟨j,rfl⟩ : ∃ j, i=j+2 := ⟨i-2,by omega⟩
  have e := bit_run (w:=w) (a:=2) (m:=j) (by
    intro x hx hx' dx
    have := clean x (by omega) dx
    omega)
  rw [Nat.add_comm 2 j, e2] at e
  rw [e, parity_bit]
  simp [triple,alt]

lemma doubles_shape (hn : w.length = 2*k) (hk : 2 ≤ k)
    (d0 : D w 0) (d2 : D w 2)
    (clean : ∀ i, i < w.length → D w i → i = 0 ∨ i = 2) :
    OrFlip w (doubles k) := by
  have hlen : (doubles k).length = w.length := by
    simp only [doubles,List.length_cons,len_alt]; omega
  have e1 : bit w 1 = bit w 0 := d0.symm
  have e2 : bit w 2 = !bit w 0 := by
    rw [← e1]
    apply Bool.eq_not_of_ne
    intro h
    have := clean 1 (by omega) h.symm
    omega
  have e3 : bit w 3 = !bit w 0 := Eq.trans (Eq.symm d2) e2
  apply by_flip hlen.symm
  intro i hi
  rw [of_bit (w:=doubles k) (i:=i) (by omega)]
  by_cases h0 : i = 0
  · simp [h0,doubles]
  by_cases h1 : i = 1
  · simp [h1,doubles,e1]
  by_cases h2 : i = 2
  · simp [h2,doubles,e2]
  by_cases h3 : i = 3
  · simp [h3,doubles,e3]
  obtain ⟨j,rfl⟩ : ∃ j, i=j+4 := ⟨i-4,by omega⟩
  have e := bit_run (w:=w) (a:=3) (m:=j+1) (by
    intro x hx hx' dx
    have := clean x (by omega) dx
    omega)
  rw [show 3+(j+1)=j+4 by omega, e3] at e
  have pe : (j+1)%2=0 ↔ ¬j%2=0 := by omega
  simp only [pe,Bool.not_not,ite_not] at e
  rw [e,parity_bit]
  simp [doubles,alt]

theorem even_candidates (c : Conditions H) (hk : 2 ≤ k) (hn : w.length = 2*k)
    (dw : Dirty w) (t : Top H Dirty w) :
    Orbit w (triple k) ∨ Orbit w (doubles k) := by
  have all : ∀ r, Inside (w.rotate r) := by
    intro r
    by_contra h
    exact noInside_even ((List.length_rotate w r).trans hn) (by omega) h (dirty_rotate dw r)
  obtain ⟨r,d,hd,hk',d0,dd⟩ := short_pair (w:=w) (k:=k) (by omega) all
  have hz := (List.length_rotate w r).trans hn
  have tz := t.rotate c r
  have clean := fun (i : ℕ) => only_pair (i:=i) c hz tz d0 dd hd hk'
  rcases pair_close c hz tz d0 dd hd hk' with rfl|rfl
  · exact .inl ⟨r,triple_shape hz hk d0 dd clean⟩
  · exact .inr ⟨r,doubles_shape hz hk d0 dd clean⟩


lemma doubles_dirty (k : ℕ) : Dirty (doubles k) := by
  refine ⟨0, ?_⟩
  rw [D, of_bit (by simp [doubles]),of_bit (by simp [doubles])]
  rfl

lemma len_doubles (hk : 2 ≤ k) : (doubles k).length = 2*k := by
  simp only [doubles,List.length_cons,len_alt]; omega

/- The value comparison is the sole input from Section 5 here. -/
theorem second_max (c : Conditions H) (hk : 2 ≤ k) (hn : w.length = 2*k)
    (dw : Dirty w) (compare : H (triple k) < H (doubles k)) :
    H w ≤ H (doubles k) ∧ (H w = H (doubles k) ↔ Orbit w (doubles k)) := by
  have bound : ∀ x : Word, x.length = 2*k → Dirty x → H x ≤ H (doubles k) := by
    intro x hx dx
    obtain ⟨v,hv,dv,tv⟩ := existsTop H Dirty dx
    have le := tv _ hv.symm dx
    rcases even_candidates c hk (hv.trans hx) dv tv with a|b
    · rw [c.orbit a] at le
      exact le_trans le compare.le
    · rw [c.orbit b] at le
      exact le
  refine ⟨bound w hn dw, ?_, c.orbit⟩
  intro he
  have t : Top H Dirty w := by
    intro v hv dp
    rw [he]
    exact bound v (hv.trans hn) dp
  rcases even_candidates c hk hn dw t with a|b
  · have := c.orbit a
    omega
  · exact b

theorem second_attained (c : Conditions H) (hk : 2 ≤ k)
    (compare : H (triple k) < H (doubles k)) :
    Dirty (doubles k) ∧ Top H Dirty (doubles k) ∧ H (doubles k) < H (alt (2*k)) := by
  have hn := len_doubles hk
  have dw := doubles_dirty k
  refine ⟨dw, ?_, ?_⟩
  · intro v hv dv
    exact (second_max c hk (hv.trans hn) dv compare).1
  · have h := even_max c (by omega) hn
    apply lt_of_le_of_ne h.1
    intro e
    have t : Top H (fun _ => True) (doubles k) := by
      intro v hv _
      rw [e]
      exact (even_max c (by omega) (hv.trans hn)).1
    exact even_top c (by omega) hn t dw

/- An odd word with adjacent defects at 0 and 1 must have a third edge.
   Otherwise its remaining odd number of steps would negate its first bit. -/
lemma odd_third (hn : w.length = 2*k+1) (hk : 2 ≤ k)
    (d0 : D w 0) (d1 : D w 1) : ∃ j, 2 ≤ j ∧ j < w.length ∧ D w j := by
  by_contra h
  have e := bit_run (w:=w) (a:=2) (m:=w.length-2)
    (fun i hi hi' di => h ⟨i, hi, by omega, di⟩)
  have p : (w.length-2)%2 ≠ 0 := by omega
  rw [show 2+(w.length-2)=w.length+0 by omega,bit_cycle,ite_eq_right p] at e
  have ex : bit w 0 = bit w 2 := Eq.trans d0 d1
  rw [ex] at e
  exact (Bool.not_eq_self _).mp e.symm

lemma odd_pair (hn : w.length = 2*k+1) (hk : 2 ≤ k)
    (all : ∀ r, Inside (w.rotate r)) :
    ∃ r d : ℕ, 2 ≤ d ∧ d ≤ k ∧ D (w.rotate r) 0 ∧ D (w.rotate r) d := by
  obtain ⟨r,d,hd,hk',d0,dd⟩ := short_pair (w:=w) (k:=k) (by omega) all
  by_cases h : 2 ≤ d
  · exact ⟨r,d,h,hk',d0,dd⟩
  have e : d = 1 := by omega
  subst d
  have hz := (List.length_rotate w r).trans hn
  obtain ⟨j,hj,hj',dj⟩ := odd_third hz hk d0 dd
  by_cases h : j ≤ k
  · exact ⟨r,j,hj,h,d0,dj⟩
  by_cases hjn : j+1 = (w.rotate r).length
  · refine ⟨r+j,2,le_rfl,hk,?_⟩
    rw [← List.rotate_rotate]
    exact ⟨D_shift dj (by omega),D_wrap dd (by omega)⟩
  · refine ⟨r+j,(w.rotate r).length-j,by omega,by omega,?_⟩
    rw [← List.rotate_rotate]
    exact ⟨D_shift dj (by omega),D_wrap d0 (by omega)⟩

/- The paper's odd split, after a harmless cyclic shift: the k+1
   letters following the cut are listed first, the k preceding last. -/
theorem odd_split (hn : w.length = 2*k+1) (hk : 2 ≤ k)
    (h : ¬Orbit w (alt (2*k+1))) :
    ∃ (r : ℕ) (u v : Word), u.length = k+1 ∧ v.length = k ∧
       w.rotate r = u ++ v ∧ Inside u ∧ Inside v := by
  have all : ∀ r, Inside (w.rotate r) := by
    intro r
    by_contra hr
    exact h ⟨r,linear_alt ((List.length_rotate _ _).trans hn) hr⟩
  obtain ⟨r,d,hd,hk',d0,dd⟩ := odd_pair hn hk all
  let z := (w.rotate r).rotate 2
  have hz : z.length = 2*k+1 := by simpa [z] using hn
  have hz' := (List.length_rotate w r).trans hn
  have dl : D z (d-2) := by apply D_shift dd; omega
  have dr : D z (z.length-2) := by apply D_wrap d0; omega
  refine ⟨r+2,?_⟩
  rw [← List.rotate_rotate]
  exact split_inside (w:=z) (a:=k+1) (b:=k) (by omega) (by omega) (by omega) (by omega) dl dr

theorem odd_bound (c : Conditions H) (hk : 2 ≤ k) (hn : w.length = 2*k+1)
    (compare : ∀ j, 2 ≤ j → H (triple j) < H (doubles j))
    (h : ¬Orbit w (alt (2*k+1))) :
    H w ^ 2 ≤ H (doubles k) * H (doubles (k+1)) := by
  obtain ⟨r,u,v,hu,hv,he,il,ir⟩ := odd_split hn hk h
  have l := (second_max c (k:=k+1) (by omega)
    (w:=u ++ star u) (by simp only [List.length_append,len_star]; omega)
    (reflect_left il) (compare _ (by omega))).1
  have r' := (second_max c hk (w:=star v ++ v)
    (by simp only [List.length_append,len_star]; omega)
    (reflect_right ir) (compare _ hk)).1
  rw [← c.rotate w r,he,Nat.mul_comm (H (doubles k))]
  exact le_trans (c.cs u v (by omega) (by omega)) (Nat.mul_le_mul l r')

theorem odd_max (c : Conditions H) (hk : 2 ≤ k) (hn : w.length = 2*k+1)
    (compare : ∀ j, 2 ≤ j → H (triple j) < H (doubles j))
    (product : H (doubles k) * H (doubles (k+1)) < H (alt (2*k+1)) ^ 2) :
    H w ≤ H (alt (2*k+1)) ∧ (H w = H (alt (2*k+1)) ↔ Orbit w (alt (2*k+1))) := by
  by_cases h : Orbit w (alt (2*k+1))
  · exact ⟨(c.orbit h).le, fun _ => h, c.orbit⟩
  · have strict := lt_of_le_of_lt (odd_bound c hk hn compare h) product
    have lt : H w < H (alt (2*k+1)) := by
      by_contra hnlt
      exact (not_le_of_gt strict) (Nat.pow_le_pow_left (by omega) _)
    exact ⟨lt.le,fun he => (lt.ne he).elim,c.orbit⟩


lemma three_cases (hn : w.length = 3) :
    Orbit w (alt 3) ∨ OrFlip w [false,false,false] := by
  match w with
  | [a,b,d] =>
    have h : OrFlip ([a,b,d].rotate 0) (alt 3) ∨
        OrFlip ([a,b,d].rotate 1) (alt 3) ∨ OrFlip ([a,b,d].rotate 2) (alt 3) ∨
        OrFlip [a,b,d] [false,false,false] := by
      cases a <;> cases b <;> cases d <;> unfold OrFlip <;> decide
    rcases h with h|h|h|h
    · exact .inl ⟨0,h⟩
    · exact .inl ⟨1,h⟩
    · exact .inl ⟨2,h⟩
    · exact .inr h
  | [] | [_] | [_,_] | _::_::_::_::_ => simp at hn

theorem all_max (c : Conditions H)
    (small : H [false,false,false] < H (alt 3))
    (compare : ∀ j, 2 ≤ j → H (triple j) < H (doubles j))
    (product : ∀ j, 2 ≤ j →
      H (doubles j) * H (doubles (j+1)) < H (alt (2*j+1)) ^ 2)
    (w : Word) :
    H w ≤ H (alt w.length) ∧ (H w = H (alt w.length) ↔ Orbit w (alt w.length)) := by
  by_cases h : w.length ≤ 1
  · have clean : ¬Inside w := fun ⟨i,hi,_⟩ => by omega
    have t : Orbit w (alt w.length) := ⟨0,by simpa using linear_alt rfl clean⟩
    exact ⟨(c.orbit t).le, fun _ => t, c.orbit⟩
  by_cases h3 : w.length = 3
  · rw [h3]
    rcases three_cases h3 with t|t
    · exact ⟨(c.orbit t).le, fun _ => t, c.orbit⟩
    · have lt := lt_of_eq_of_lt (c.value t) small
      exact ⟨lt.le, fun he => (lt.ne he).elim, c.orbit⟩
  let k := w.length / 2
  by_cases even : w.length = 2*k
  · have e := even_max c (by omega) even
    rw [even]
    exact ⟨e.1, fun he => ⟨0, by simpa using e.2.mp he⟩, c.orbit⟩
  have odd : w.length = 2*k+1 := by omega
  have hk : 2 ≤ k := by omega
  rw [odd]
  exact odd_max c hk odd compare (product _ hk)

end Circle
end

section
/-! Coefficient comparison in §6, over integral ordinary formal power series.
    The main input to coeff_bound is exactly the pair of equations for e,b in (14).
    The equations with denominators are handled by clearing them. -/

noncomputable section
namespace Series
open PowerSeries
set_option maxHeartbeats 800000

def B (u : (PowerSeries ℤ)) : (PowerSeries ℤ) := 1 + 2*u
def phi (u : (PowerSeries ℤ)) : (PowerSeries ℤ) := (1+u) * (B u)^2
def E (u : (PowerSeries ℤ)) : (PowerSeries ℤ) := X * (B u)^2
def C1 (u : (PowerSeries ℤ)) : (PowerSeries ℤ) := (B u)^2 + 2*E u - B u
def CC (u : (PowerSeries ℤ)) : (PowerSeries ℤ) := X * C1 u
def D (u : (PowerSeries ℤ)) : (PowerSeries ℤ) := 1 - 2*u - 4*u^2
def G (u : (PowerSeries ℤ)) : (PowerSeries ℤ) := 3*B u - C1 u

/-- Equation (17) follows from (14) in the integer power series ring. -/
theorem equation17 (b e : (PowerSeries ℤ)) (he : e = X*b^2) (hb : b*(1-e) = 1+e) :
    ∃ u : (PowerSeries ℤ), u = X * phi u ∧ b = B u ∧ e = E u ∧ e*(1+u) = u := by
  have hz : constantCoeff (1-e) = (1 : ℤ) := by simp [he]
  let v : (PowerSeries ℤ) := MvPowerSeries.invOfUnit (1-e) (1 : ℤˣ)
  have hv : (1-e)*v = 1 := MvPowerSeries.mul_invOfUnit (1-e) (1 : ℤˣ) hz
  let u := e*v
  have h₁ : e*(1+u) = u := by
    have h₂ : u*(1-e) = e := by
      calc
        _ = e*((1-e)*v) := by unfold u; ring
        _ = e := by rw [hv, mul_one]
    calc
      _ = u + (e - u*(1-e)) := by ring
      _ = u := by rw [h₂, sub_self, add_zero]
  have h₃ : b = B u := by
    calc
      _ = b*((1-e)*v) := by rw [hv, mul_one]
      _ = (1+e)*v := by rw [← mul_assoc, hb]
      _ = (1-e)*v + 2*u := by unfold u; ring
      _ = B u := by rw [hv]; rfl
  have h₄ : e = E u := by rw [he, h₃]; rfl
  refine ⟨u, ?_, h₃, h₄, h₁⟩
  calc
    _ = e*(1+u) := h₁.symm
    _ = X * phi u := by rw [h₄]; unfold E phi; ring

variable {u : (PowerSeries ℤ)}

theorem const_u (hu : u = X * phi u) : constantCoeff u = 0 := by
  rw [hu, map_mul, constantCoeff_X, zero_mul]

theorem const_B (hu : u = X * phi u) : constantCoeff (B u) = 1 := by
  simp [B, const_u hu]

theorem CC_eq (u : (PowerSeries ℤ)) : CC u = E u + 2*X*E u - X*B u := by
  unfold CC C1 E
  ring

/-- The exact polynomial identity (18). -/
theorem equation18 (hu : u = X * phi u) :
    B u - 3*CC u = 1 + 2*X - 2*X^2 +
      4*X^2*u^2*(9+22*u+20*u^2+8*u^3) := by
  calc
    _ = 1 + 2*X - 2*X^2 + 4*X^2*u^2*(9+22*u+20*u^2+8*u^3)
          + (2 + X*(4 + 4*u + 8*u^2)) * (u - X * phi u) := by
            unfold CC C1 E phi B
            ring
    _ = _ := by rw [sub_eq_zero.mpr hu, mul_zero, add_zero]

private lemma deriv_two : derivative (2 : (PowerSeries ℤ)) = 0 := by
  simpa using (derivative (R := ℤ)).map_natCast 2

private lemma deriv_three : derivative (3 : (PowerSeries ℤ)) = 0 := by
  simpa using (derivative (R := ℤ)).map_natCast 3

/-- Implicit differentiation of (17), with no assumptions about inverses. -/
theorem derivative_u (hu : u = X * phi u) :
    D u * derivative u = (1+u)^2 * (B u)^3 := by
  have hd : derivative u = phi u + X * B u * (5 + 6*u) * derivative u := by
    calc
      _ = derivative (X * phi u) := congrArg derivative hu
      _ = _ := by
        unfold phi B
        simp only [Derivation.leibniz, smul_eq_mul, derivative_X, map_add, derivative_one,
          derivative_pow, deriv_two, Nat.cast_ofNat]
        ring
  calc
    _ = (1+u)*B u * (derivative u - (phi u + X * B u * (5 + 6*u) * derivative u))
        - (u - X * phi u) * (5+6*u) * derivative u + (1+u)^2 * (B u)^3 := by
          unfold D phi B
          ring
    _ = _ := by rw [sub_eq_zero.mpr hd, sub_eq_zero.mpr hu]; ring

/-- Equation (19) after multiplication by D, whose constant coefficient is one. -/
theorem equation19 (hu : u = X * phi u) :
    D u * derivative (G u) = 2 * (B u)^4 * (D u + 2*u^2) := by
  have hg : derivative (G u) =
      (4 - 8*u - 8*X*B u) * derivative u - 2*(B u)^2 := by
    unfold G C1 E B
    simp only [Derivation.leibniz, smul_eq_mul, derivative_X, map_add, map_sub, derivative_one,
      derivative_pow, deriv_two, deriv_three, Nat.cast_ofNat]
    ring
  calc
    _ = (4 - 8*u - 8*X*B u) * (D u * derivative u) - 2*(B u)^2 * D u := by
          rw [hg]; ring
    _ = (4 - 8*u - 8*X*B u) * ((1+u)^2 * (B u)^3) - 2*(B u)^2 * D u := by
          rw [derivative_u hu]
    _ = 2 * (B u)^4 * (D u + 2*u^2)
        + 8*(1+u)*(B u)^2*(u - X * phi u) := by
          unfold D phi B
          ring
    _ = _ := by rw [sub_eq_zero.mpr hu, mul_zero, add_zero]


/-- Coefficientwise nonnegativity through a specified degree. -/
def NN (n : ℕ) (f : (PowerSeries ℤ)) : Prop := ∀ i, i ≤ n → 0 ≤ coeff i f

namespace NN
variable {n : ℕ} {f g : (PowerSeries ℤ)}

theorem one (n : ℕ) : NN n 1 := by
  intro i _
  rw [coeff_one]
  split <;> decide

theorem nat (n a : ℕ) : NN n a := by
  intro i hi
  rw [← mul_one (a : (PowerSeries ℤ)), coeff_natCast_mul]
  exact mul_nonneg (Int.natCast_nonneg a) (one n i hi)

theorem add (hf : NN n f) (hg : NN n g) : NN n (f+g) := by
  intro i hi
  rw [map_add]
  exact add_nonneg (hf i hi) (hg i hi)

private theorem terms (hf : NN n f) (hg : NN n g) {i : ℕ} (hi : i ≤ n)
    (p : ℕ × ℕ) (hp : p ∈ Finset.antidiagonal i) : 0 ≤ coeff p.1 f * coeff p.2 g := by
  have h := Finset.mem_antidiagonal.mp hp
  exact mul_nonneg (hf p.1 (by omega)) (hg p.2 (by omega))

theorem mul (hf : NN n f) (hg : NN n g) : NN n (f*g) := by
  intro i hi
  rw [coeff_mul]
  exact Finset.sum_nonneg (terms hf hg hi)

theorem mul_pos (hf : NN n f) (hg : NN n g) (hf' : 0 < coeff n f)
    (hg' : 0 < coeff 0 g) : 0 < coeff n (f*g) := by
  rw [coeff_mul]
  refine Finset.sum_pos' (terms hf hg (le_refl n)) ⟨(n,0), ?_, _root_.mul_pos hf' hg'⟩
  simp

theorem pow (hf : NN n f) (m : ℕ) : NN n (f^m) := by
  induction m with
  | zero => rw [pow_zero]; exact one n
  | succ m ih => rw [pow_succ]; exact ih.mul hf

theorem shift (hf : NN n f) : NN n (X*f) := by
  intro i hi
  cases i with
  | zero => rw [coeff_zero_X_mul]
  | succ i =>
    rw [coeff_succ_X_mul]
    exact hf i (by omega)

theorem b (hu : NN n u) : NN n (B u) :=
  (one n).add ((nat n 2).mul hu)

theorem ph (hu : NN n u) : NN n (phi u) :=
  ((one n).add hu).mul (hu.b.pow 2)
end NN

theorem u_nn (hu : u = X * phi u) (n : ℕ) : NN n u := by
  induction n with
  | zero =>
    intro i hi
    have h : i = 0 := by omega
    rw [h, coeff_zero_eq_constantCoeff_apply, const_u hu]
  | succ n ih =>
    intro i hi
    cases i with
    | zero => rw [coeff_zero_eq_constantCoeff_apply, const_u hu]
    | succ i =>
      rw [hu, coeff_succ_X_mul]
      exact ih.ph i (by omega)

theorem u_pos_succ (hu : u = X * phi u) (n : ℕ) : 0 < coeff (n+1) u := by
  induction n with
  | zero =>
    rw [hu, coeff_succ_X_mul]
    simp [phi, const_B hu, const_u hu]
  | succ n ih =>
    have h := u_nn hu (n+1)
    rw [hu, coeff_succ_X_mul]
    apply ((NN.one (n+1)).add h).mul_pos (h.b.pow 2)
    · simp [ih]
    · simp [const_B hu]

theorem b_pos (hu : u = X * phi u) (n : ℕ) : 0 < coeff n (B u) := by
  cases n with
  | zero => simp [const_B hu]
  | succ n =>
    rw [B, map_add, coeff_one, coeff_ofNat_mul, ite_eq_right (Nat.succ_ne_zero _)]
    have h := u_pos_succ hu n
    omega

theorem b4_pos (hu : u = X * phi u) (n : ℕ) : 0 < coeff n ((B u)^4) := by
  have h := (u_nn hu n).b
  rw [pow_succ' _ 3]
  exact h.mul_pos (h.pow 3) (b_pos hu n) (by simp [const_B hu])

theorem cc_nn (hu : u = X * phi u) (n : ℕ) : NN n (CC u) := by
  have h := u_nn hu n
  have eq : C1 u = 2*u*B u + 2*E u := by unfold C1 B; ring
  rw [CC, eq]
  exact ((((NN.nat n 2).mul h).mul h.b).add ((NN.nat n 2).mul (h.b.pow 2).shift)).shift

/-- The first inequality is non-strict, and only used starting at degree three. -/
theorem first_bound (hu : u = X * phi u) (k : ℕ) (hk : 3 ≤ k) :
    3 * coeff k (CC u) ≤ coeff k (B u) := by
  have h := u_nn hu k
  have hx : NN k X := by simpa using (NN.one k).shift
  have h₁ : NN k (9+22*u+20*u^2+8*u^3) :=
    (((NN.nat k 9).add ((NN.nat k 22).mul h)).add
      ((NN.nat k 20).mul (h.pow 2))).add ((NN.nat k 8).mul (h.pow 3))
  have h₂ : 0 ≤ coeff k (4*X^2*u^2*(9+22*u+20*u^2+8*u^3)) :=
    ((((NN.nat k 4).mul (hx.pow 2)).mul (h.pow 2)).mul h₁) k le_rfl
  have ht := congrArg (coeff k) (equation18 hu)
  simp only [map_sub, map_add, coeff_ofNat_mul, coeff_one, coeff_X, coeff_X_pow,
    ite_eq_right (show k ≠ 0 by omega), ite_eq_right (show k ≠ 1 by omega),
    ite_eq_right (show k ≠ 2 by omega)] at ht
  omega

/-- A nonnegative source and a delayed nonnegative kernel give a nonnegative solution. -/
theorem nn_recur {f a p : (PowerSeries ℤ)} (eq : f = a + X*(p*f))
    (ha : ∀ n, NN n a) (hp : ∀ n, NN n p) (n : ℕ) : NN n f := by
  have h0 : 0 ≤ coeff 0 f := by
    rw [eq, map_add, coeff_zero_X_mul, add_zero]
    exact ha 0 0 le_rfl
  induction n with
  | zero =>
    intro i hi
    have : i = 0 := by omega
    rw [this]
    exact h0
  | succ n ih =>
    intro i hi
    cases i with
    | zero => exact h0
    | succ i =>
      rw [eq, map_add, coeff_succ_X_mul]
      exact add_nonneg (ha (i+1) (i+1) le_rfl) (((hp n).mul ih) i (by omega))

def R (u : (PowerSeries ℤ)) : (PowerSeries ℤ) := derivative (G u) - 2*(B u)^4

/-- R satisfies D*R = 4*b^4*u^2. Expressing 1-D as X*phi(u)*(2+4*u)
    lets us extract nonnegativity without expanding any infinite geometric sum. -/
theorem R_nn (hu : u = X * phi u) (n : ℕ) : NN n (R u) := by
  have hD : D u * R u = 4*(B u)^4 * u^2 := by
    rw [R, mul_sub, equation19 hu]
    ring
  have eq : R u = 4*(B u)^4*u^2 + X*((phi u * (2+4*u)) * R u) := by
    calc
      _ = D u * R u + u * ((2+4*u) * R u) := by unfold D; ring
      _ = 4*(B u)^4*u^2 + (X*phi u) * ((2+4*u) * R u) := by
        rw [hD]
        exact congrArg (fun z => 4*(B u)^4*u^2 + z * ((2+4*u) * R u)) hu
      _ = _ := by ring
  apply nn_recur eq
  · intro k
    have h := u_nn hu k
    exact ((NN.nat k 4).mul (h.b.pow 4)).mul (h.pow 2)
  · intro k
    have h := u_nn hu k
    exact h.ph.mul ((NN.nat k 2).add ((NN.nat k 4).mul h))

theorem derivative_pos (hu : u = X * phi u) (n : ℕ) :
    0 < coeff n (derivative (G u)) := by
  have h := R_nn hu n n le_rfl
  rw [R, map_sub, coeff_ofNat_mul] at h
  have h₁ := b4_pos hu n
  omega

/-- The strict second inequality uses [X^n]G' = (n+1)*(3*b_(n+1)-c_(n+2)). -/
theorem second_bound (hu : u = X * phi u) (k : ℕ) (hk : 1 ≤ k) :
    coeff (k+1) (CC u) < 3 * coeff k (B u) := by
  cases k with
  | zero => omega
  | succ n =>
    have h := derivative_pos hu n
    rw [coeff_derivative, G, map_sub, coeff_ofNat_mul] at h
    have hp := pos_of_mul_pos_left h (by omega)
    rw [CC, coeff_succ_X_mul]
    omega

/-- Compute the exceptional degree two directly from (17). -/
theorem small_coeffs (hu : u = X * phi u) :
    coeff 2 (B u) = 10 ∧ coeff 2 (CC u) = 4 ∧ coeff 3 (CC u) = 22 := by
  have c2 : constantCoeff (2 : (PowerSeries ℤ)) = (2 : ℤ) := by
    rw [show (2 : (PowerSeries ℤ)) = 1+1 by ring, map_add, constantCoeff_one]; rfl
  have h0 : constantCoeff (phi u) = 1 := by simp [phi, const_u hu, const_B hu]
  have h1 : coeff 1 u = 1 := by
    rw [hu, coeff_succ_X_mul _ _, coeff_zero_eq_constantCoeff_apply, h0]
  have hb : coeff 1 (B u) = 2 := by
    simp [B, h1]
  have hp : coeff 1 (phi u) = 5 := by
    rw [phi, coeff_one_mul, coeff_one_pow]
    simp [hb, h1, const_B hu, const_u hu]
  have h2 : coeff 2 u = 5 := by rw [hu, coeff_succ_X_mul _ _, hp]
  have eq : CC u = X*(X*(2*phi u*B u + 2*(B u)^2)) := by
    calc
      _ = X*(X*(2*phi u*B u + 2*(B u)^2)) + X*2*B u*(u - X * phi u) := by
        unfold CC C1 E B
        ring
      _ = _ := by rw [sub_eq_zero.mpr hu, mul_zero, add_zero]
  refine ⟨?_, ?_, ?_⟩
  · simp [B, h2]
  · rw [eq, coeff_succ_X_mul 1, coeff_succ_X_mul 0, coeff_zero_eq_constantCoeff_apply]
    simp [h0, const_B hu, c2]
  · rw [eq, coeff_succ_X_mul 2, coeff_succ_X_mul 1, map_add, coeff_one_mul,
      coeff_ofNat_mul, coeff_ofNat_mul, coeff_one_pow]
    simp [h0, const_B hu, hp, hb, c2]

theorem product_bound (hu : u = X * phi u) (k : ℕ) (hk : 2 ≤ k) :
    coeff k (CC u) * coeff (k+1) (CC u) < (coeff k (B u))^2 := by
  by_cases h : k = 2
  · subst k
    obtain ⟨hb, hc, hc'⟩ := small_coeffs hu
    rw [hb, hc, show 2+1 = 3 by rfl, hc']
    decide
  have h₁ := mul_le_mul_of_nonneg_right (first_bound hu k (by omega))
    (cc_nn hu (k+1) (k+1) le_rfl)
  have h₂ := mul_lt_mul_of_pos_left (second_bound hu k (by omega)) (b_pos hu k)
  linarith only [h₁, h₂]

/-- Main conclusion of §6. Assuming the two series equations in (14),
    c_k*c_(k+1) < b_k^2 for every k ≥ 2. -/
theorem coeff_bound (b e : (PowerSeries ℤ)) (he : e = X*b^2) (hb : b*(1-e) = 1+e)
    (k : ℕ) (hk : 2 ≤ k) :
    coeff k (e+2*X*e-X*b) * coeff (k+1) (e+2*X*e-X*b) < (coeff k b)^2 := by
  obtain ⟨u, hu, h₁, h₂, _⟩ := equation17 b e he hb
  rw [h₁, h₂, ← CC_eq]
  exact product_bound hu k hk

/-- Equation (16) for the natural counts with the doubling identities in §5. -/
theorem equation16 (b e : (PowerSeries ℤ)) (he : e = X*b^2) (hb : b*(1-e) = 1+e)
    (k : ℕ) (hk : 2 ≤ k) (r s m : ℕ)
    (hr : coeff k (e+2*X*e-X*b) = 2*(r:ℤ))
    (hs : coeff (k+1) (e+2*X*e-X*b) = 2*(s:ℤ))
    (hm : coeff k b = 2*(m:ℤ)) : r*s < m^2 := by
  have h := coeff_bound b e he hb k hk
  rw [hr, hs, hm] at h
  have hp : (r:ℤ)*s < (m:ℤ)^2 := by linarith only [h]
  exact_mod_cast hp

end Series
end
end

section
/-! From the paired recurrences (13) to (14), and from (13), (15) to (16).
    All sequences are indexed by natural numbers, with zero in degree zero.
    The odd series below already have their initial factor of x removed and
    both odd and even parts are expressed in the new variable X = x^2. -/

noncomputable section
namespace Generating
open PowerSeries

def oddPart (a : ℕ → ℕ) : (PowerSeries ℤ) := mk fun k => (a (2*k+1) : ℤ)
def evenPart (a : ℕ → ℕ) : (PowerSeries ℤ) := mk fun k => (a (2*k) : ℤ)

theorem odd_coeff (a : ℕ → ℕ) (k : ℕ) : coeff k (oddPart a) = (a (2*k+1) : ℤ) := by
  rw [oddPart, coeff_mk]

theorem even_coeff (a : ℕ → ℕ) (k : ℕ) : coeff k (evenPart a) = (a (2*k) : ℤ) := by
  rw [evenPart, coeff_mk]

private theorem coeff_prod (a b : (PowerSeries ℤ)) (k : ℕ) :
    coeff k (a*b) = ∑ j ∈ Finset.range (k+1), coeff j a * coeff (k-j) b := by
  rw [coeff_mul]
  exact Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => coeff i a * coeff j b) k

private theorem pairs (f : ℕ → ℕ) (k : ℕ) :
    ∑ i ∈ Finset.range (2*k), f i =
      (∑ j ∈ Finset.range k, f (2*j)) + (∑ j ∈ Finset.range k, f (2*j+1)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    simp only [show 2*(k+1) = 2*k+1+1 by omega, Finset.sum_range_succ, ih]
    omega

private theorem odd_pairs (f : ℕ → ℕ) (k : ℕ) :
    (∑ i ∈ Finset.range (2*k), if i%2=1 then f i else 0) =
      ∑ j ∈ Finset.range k, f (2*j+1) := by
  rw [pairs]
  have ho (i : ℕ) : (2*i+1)%2 = 1 := by omega
  simp [ho]

section Recurrences
variable (A M : ℕ → ℕ)
variable (hA0 : A 0 = 0) (hM0 : M 0 = 0) (hA1 : A 1 = 1) (hM1 : M 1 = 1)
variable (hA : ∀ s : ℕ, 2 ≤ s →
    A s = ∑ i ∈ Finset.range s, M i * A (s-i))
variable (hM : ∀ s : ℕ, 2 ≤ s →
    M s = ∑ i ∈ Finset.range s, if i%2=1 then M i * A (s-i) else 0)
variable (hOdd : ∀ k : ℕ, 1 ≤ k → 2*M (2*k+1) = A (2*k+1))

include hA0 hM in
private theorem oddM (k : ℕ) (hk : 1 ≤ k) :
    M (2*k+1) = ∑ j ∈ Finset.range (k+1), M (2*j+1) * A (2*(k-j)) := by
  rw [hM (2*k+1) (by omega), Finset.sum_range_succ, ite_eq_right (by omega), add_zero,
    odd_pairs (fun i => M i * A (2*k+1-i))]
  conv_rhs =>
    rw [Finset.sum_range_succ, Nat.sub_self, mul_zero, hA0, mul_zero, add_zero]
  refine Finset.sum_congr rfl ?_
  intro j _
  rw [show 2*k+1-(2*j+1) = 2*(k-j) by omega]

include hM in
private theorem evenM (k : ℕ) :
    M (2*(k+1)) = ∑ j ∈ Finset.range (k+1), M (2*j+1)*A (2*(k-j)+1) := by
  rw [hM (2*(k+1)) (by omega), odd_pairs (fun i => M i * A (2*(k+1)-i))]
  refine Finset.sum_congr rfl ?_
  intro j hj
  have := Finset.mem_range.mp hj
  rw [show 2*(k+1)-(2*j+1) = 2*(k-j)+1 by omega]

include hA0 hA hM in
private theorem evenA (k : ℕ) (hk : 1 ≤ k) :
    A (2*k) = M (2*k) + ∑ j ∈ Finset.range (k+1), M (2*j) * A (2*(k-j)) := by
  conv_rhs =>
    rhs
    rw [Finset.sum_range_succ, Nat.sub_self, mul_zero, hA0, mul_zero, add_zero]
  rw [hA (2*k) (by omega), hM (2*k) (by omega), pairs (fun i => M i * A (2*k-i)),
    odd_pairs (fun i => M i * A (2*k-i)), add_comm]
  congr 1
  refine Finset.sum_congr rfl ?_
  intro j _
  rw [show 2*k-2*j = 2*(k-j) by omega]

include hA1 hM1 hOdd in
theorem twice_odd : 2*oddPart M = 1 + oddPart A := by
  apply PowerSeries.ext
  intro k
  rw [coeff_ofNat_mul, map_add, coeff_one, odd_coeff, odd_coeff]
  cases k with
  | zero => simp [hA1, hM1]
  | succ n =>
    rw [ite_eq_right (Nat.succ_ne_zero _), zero_add]
    exact_mod_cast hOdd (n+1) (by omega)

include hA0 hM1 hM in
theorem odd_identity : oddPart M = 1 + oddPart M * evenPart A := by
  apply PowerSeries.ext
  intro k
  rw [odd_coeff, map_add, coeff_one, coeff_prod]
  cases k with
  | zero => simp [hM1, hA0, odd_coeff, even_coeff]
  | succ n =>
    rw [ite_eq_right (Nat.succ_ne_zero _), zero_add, oddM A M hA0 hM (n+1) (by omega)]
    simp only [Nat.cast_sum, Nat.cast_mul, odd_coeff, even_coeff]

include hM0 hM in
theorem even_identity : evenPart M = X * (oddPart M * oddPart A) := by
  apply PowerSeries.ext
  intro k
  rw [even_coeff]
  cases k with
  | zero => simp [hM0]
  | succ n =>
    rw [coeff_succ_X_mul, coeff_prod, evenM A M hM n]
    simp only [Nat.cast_sum, Nat.cast_mul, odd_coeff]

include hA0 hM0 hA hM in
theorem evenA_identity : evenPart A = evenPart M + evenPart M * evenPart A := by
  apply PowerSeries.ext
  intro k
  rw [even_coeff, map_add, even_coeff, coeff_prod]
  cases k with
  | zero => simp [hA0, hM0, even_coeff]
  | succ n =>
    rw [evenA A M hA0 hA hM (n+1) (by omega)]
    simp only [Nat.cast_add, Nat.cast_sum, Nat.cast_mul, even_coeff]


/-- The optional odd relation after (13) is already forced by the two recurrences. -/
private theorem odd_complement (f : ℕ → ℕ) (k : ℕ) :
    (∑ i ∈ Finset.range (2*k+1), f i) =
      (∑ i ∈ Finset.range (2*k+1), if i%2=1 then f i else 0) +
      ∑ j ∈ Finset.range (k+1), f (2*j) := by
  rw [Finset.sum_range_succ f, pairs, Finset.sum_range_succ
    (fun i => if i%2 = 1 then f i else 0), ite_eq_right (by omega), add_zero,
    odd_pairs f k, Finset.sum_range_succ (fun j => f (2*j))]
  omega

include hA hM in
private theorem oddA (k : ℕ) (hk : 1 ≤ k) :
    A (2*k+1) = M (2*k+1) + ∑ j ∈ Finset.range (k+1), M (2*j)*A (2*(k-j)+1) := by
  rw [hA (2*k+1) (by omega), hM (2*k+1) (by omega),
    odd_complement (fun i => M i*A (2*k+1-i))]
  congr 1
  refine Finset.sum_congr rfl ?_
  intro j hj
  have := Finset.mem_range.mp hj
  rw [show 2*k+1-2*j = 2*(k-j)+1 by omega]

include hM0 hA1 hM1 hA hM in
theorem oddA_identity : oddPart A = oddPart M + evenPart M * oddPart A := by
  apply PowerSeries.ext
  intro k
  rw [odd_coeff, map_add, odd_coeff, coeff_prod]
  cases k with
  | zero => simp [hA1, hM1, hM0, odd_coeff, even_coeff]
  | succ n =>
    rw [oddA A M hA hM (n+1) (by omega)]
    simp only [Nat.cast_add, Nat.cast_sum, Nat.cast_mul, odd_coeff, even_coeff]

private theorem derive_odd (b e u v : (PowerSeries ℤ)) (hb : b = u+v*b) (he : e = v+v*e)
    (hu : u = 1+u*e) : 2*u = 1+b := by
  have h₁ : (1-v)*(1+e) = 1 := by
    calc
      _ = 1 + (e - (v+v*e)) := by ring
      _ = 1 := by rw [sub_eq_zero.mpr he, add_zero]
  have h₂ : b*(1-v) = u := by
    calc
      _ = u + (b - (u+v*b)) := by ring
      _ = u := by rw [sub_eq_zero.mpr hb, add_zero]
  calc
    _ = 1 + u*(1+e) + (u-(1+u*e)) := by ring
    _ = 1 + u*(1+e) := by rw [sub_eq_zero.mpr hu, add_zero]
    _ = 1 + b := by rw [← h₂, mul_assoc, h₁, mul_one]

include hA0 hM0 hA1 hM1 hA hM in
theorem odd_from_recurrences :
    ∀ k : ℕ, 1 ≤ k → 2*M (2*k+1) = A (2*k+1) := by
  have h := derive_odd _ _ _ _ (oddA_identity A M hM0 hA1 hM1 hA hM)
    (evenA_identity A M hA0 hM0 hA hM) (odd_identity A M hA0 hM1 hM)
  intro k hk
  have hp := congrArg (coeff k) h
  rw [coeff_ofNat_mul, map_add, coeff_one, odd_coeff, odd_coeff,
      ite_eq_right (show k ≠ 0 by omega), zero_add] at hp
  exact_mod_cast hp

private theorem derive_series (b e u v : (PowerSeries ℤ)) (h2 : 2*u = 1+b)
    (hu : u = 1+u*e) (hv : v = X*(u*b)) (he : e = v+v*e) :
    e = X*b^2 ∧ b*(1-e) = 1+e ∧ 2*v = X*b+e := by
  have h₁ : b = u*(1+e) := by
    calc
      _ = 2*u-1 := by rw [h2]; ring
      _ = u*(1+e) + (u-(1+u*e)) := by ring
      _ = u*(1+e) := by rw [sub_eq_zero.mpr hu, add_zero]
  have h₂ : u*(1-e) = 1 := by
    calc
      _ = 1 + (u-(1+u*e)) := by ring
      _ = 1 := by rw [sub_eq_zero.mpr hu, add_zero]
  have h₃ : e = X*b^2 := by
    calc
      _ = v+v*e := he
      _ = X*b*(u*(1+e)) := by rw [hv]; ring
      _ = X*b^2 := by rw [← h₁]; ring
  refine ⟨h₃, ?_, ?_⟩
  · calc
      _ = (u*(1-e))*(1+e) := by rw [h₁]; ring
      _ = 1+e := by rw [h₂, one_mul]
  · calc
      _ = X*(2*u)*b := by rw [hv]; ring
      _ = X*b+e := by rw [h2,h₃]; ring

include hA0 hM0 hA1 hM1 hA hM hOdd in
/-- The two series and all coefficient statements of (14). -/
theorem equation14 :
    ∃ b e : (PowerSeries ℤ), e = X*b^2 ∧ b*(1-e) = 1+e ∧
      (∀ k : ℕ, coeff k b = (A (2*k+1) : ℤ)) ∧
      (∀ k : ℕ, coeff k e = (A (2*k) : ℤ)) ∧
      (∀ k : ℕ, 1 ≤ k → 2*M (2*k) = A (2*k-1) + A (2*k)) := by
  obtain ⟨he, hb, hv⟩ := derive_series _ _ _ _
    (twice_odd A M hA1 hM1 hOdd)
    (odd_identity A M hA0 hM1 hM)
    (even_identity A M hM0 hM)
    (evenA_identity A M hA0 hM0 hA hM)
  refine ⟨oddPart A, evenPart A, he, hb, odd_coeff A, even_coeff A, ?_⟩
  intro k hk
  cases k with
  | zero => omega
  | succ n =>
    have hp := congrArg (coeff (n+1)) hv
    rw [coeff_ofNat_mul, map_add, coeff_succ_X_mul, even_coeff, odd_coeff, even_coeff] at hp
    rw [show 2*(n+1)-1 = 2*n+1 by omega]
    exact_mod_cast hp

end Recurrences

/-- Direct combination of the recurrences (13), the odd identity and the
    runner-up relation (15), giving the strict product inequality (16). -/
theorem bound (A M B : ℕ → ℕ)
    (hA0 : A 0 = 0) (hM0 : M 0 = 0) (hA1 : A 1 = 1) (hM1 : M 1 = 1)
    (hA : ∀ s : ℕ, 2 ≤ s → A s = ∑ i ∈ Finset.range s, M i * A (s-i))
    (hM : ∀ s : ℕ, 2 ≤ s →
      M s = ∑ i ∈ Finset.range s, if i%2=1 then M i * A (s-i) else 0)
    (hOdd : ∀ k : ℕ, 1 ≤ k → 2*M (2*k+1) = A (2*k+1))
    (hB : ∀ k : ℕ, 2 ≤ k → B k + A (2*k-1) = M (2*k) + A (2*k-2))
    (k : ℕ) (hk : 2 ≤ k) : B k * B (k+1) < (M (2*k+1))^2 := by
  obtain ⟨b, e, he, hb, cb, ce, dm⟩ := equation14 A M hA0 hM0 hA1 hM1 hA hM hOdd
  have cc (j : ℕ) (hj : 2 ≤ j) :
      coeff j (e+2*X*e-X*b) = 2*(B j : ℤ) := by
    cases j with
    | zero => omega
    | succ i =>
      rw [map_sub, map_add, mul_assoc, coeff_ofNat_mul,
        coeff_succ_X_mul, coeff_succ_X_mul, ce, ce, cb]
      have h₁ := dm (i+1) (by omega)
      have h₂ := hB (i+1) hj
      rw [show 2*(i+1)-1 = 2*i+1 by omega] at h₁ h₂
      rw [show 2*(i+1)-2 = 2*i by omega] at h₂
      omega
  refine Series.equation16 b e he hb k hk _ _ _ (cc k hk) (cc (k+1) (by omega)) ?_
  rw [cb]
  exact_mod_cast (hOdd k (by omega)).symm

/-- In fact the odd relation need not be supplied. -/
theorem bound_of_recurrences (A M B : ℕ → ℕ)
    (hA0 : A 0 = 0) (hM0 : M 0 = 0) (hA1 : A 1 = 1) (hM1 : M 1 = 1)
    (hA : ∀ s : ℕ, 2 ≤ s → A s = ∑ i ∈ Finset.range s, M i * A (s-i))
    (hM : ∀ s : ℕ, 2 ≤ s →
      M s = ∑ i ∈ Finset.range s, if i%2=1 then M i * A (s-i) else 0)
    (hB : ∀ k : ℕ, 2 ≤ k → B k + A (2*k-1) = M (2*k) + A (2*k-2))
    (k : ℕ) (hk : 2 ≤ k) : B k * B (k+1) < (M (2*k+1))^2 :=
  bound A M B hA0 hM0 hA1 hM1 hA hM
    (odd_from_recurrences A M hA0 hM0 hA1 hM1 hA hM) hB k hk

end Generating
end
end

section
/-! The geometric hypotheses on the circle and the exact append formula,
    now for the semantic count rather than an unspecified sequence. -/
namespace Readings
open Cut
noncomputable section

theorem conditions : Circle.Conditions H where
  rotate := Cut.rotate laws
  flip := Cut.flip laws
  cs _ _ hu hv := Cut.reflect laws (List.length_pos_iff.mp hu) (List.length_pos_iff.mp hv)
  strict _ _ hu he hn := Cut.reflect_strict laws (List.length_pos_iff.mp hu)
    (List.length_pos_iff.mp (he ▸ hu)) he hn

theorem Hthree (a b c : Bool) : H [a,b,c] = if a=b ∧ b=c then 0 else 1 := by
  have e := congrFun (d_R laws c (!a)) [b]
  rw [Hcons]
  cases a <;> cases b <;> cases c <;>
    simp [d,conv,X,unit,root_single] at e ⊢ <;> exact e

theorem small : H [false,false,false] < H (Circle.alt 3) := by
  change H [false,false,false] < H [false,true,false]
  simp [Hthree]

theorem conv_full (f g : Cut.Series) (w : Word) :
    ((Cut.conv f g)) w = ∑ k ∈ Finset.range (w.length + 1), f (w.take k) * g (w.drop k) := by
  induction w generalizing f with
  | nil => simp [conv]
  | cons a w ih =>
    rw [List.length_cons, Finset.sum_range_succ', conv, ih]
    simp [add_comm]

theorem conv_positive_left (f g : Cut.Series) (hf : f [] = 0) (w : Word) :
    ((Cut.conv f g)) w = ∑ k ∈ Finset.range w.length, f (w.take (k+1)) * g (w.drop (k+1)) := by
  rw [conv_full, Finset.sum_range_succ']
  simp [hf]

/-- Zero-based version of the sum on the left in Conjecture 7.12,
    for one of the two possible appended connectives. -/
def appendSum (w : Word) (y : Bool) :=
  ∑ k ∈ Finset.range w.length, if w[k]? = some (!y) then
    total (w.take (k+1)) * total (w.drop (k+1)) else 0

/-- Re-derive Turaev's Proposition 7.11. In particular truncated subtraction
    never changes the intended arithmetic. -/
theorem append_sum_eq (w : Word) (y : Bool) :
    incr (w ++ [y]) = appendSum w y := by
  have diff : d y (F R) =
      F R + ((Cut.conv ((Cut.conv (d (!y) (F R)) (letter (!y)))) (F R))) := by
    rw [d_F laws, d_F laws]
    simp only [Bool.not_not]
    conv =>
      lhs
      rw [X, conv_radd, conv_unit, laws.first (!y), Bool.not_not, ←conv_assoc, ←conv_assoc]
  have incr_eq := incr_append w y
  rw [total_F] at incr_eq
  have eq : ((Cut.conv (Cut.conv (d (!y) (F R)) (letter (!y))) (F R))) w = incr (w ++ [y]) := by
    have e := congrFun diff w
    rw [Pi.add_apply] at e
    unfold d at *
    omega
  rw [←eq, conv_positive_left _ _ (by simp [conv,letter])]
  unfold appendSum
  apply Finset.sum_congr rfl
  intro i hi
  have h := Finset.mem_range.mp hi
  rw [List.getElem?_eq_getElem h,List.take_succ_eq_append_getElem h, total_F]
  have e := congrFun (d_post w[i] (!y) (d (!y) (F R))) (w.take i)
  simp only [d] at e
  rw [e]
  by_cases hy : w[i] = !y <;> simp [hy, d]

theorem proposition711 (w : Word) (y : Bool) :
    total (w ++ [y]) = total w + appendSum w y := by
  rw [incr_append,append_sum_eq,add_comm]
end
end Readings
end

section
/-! Alternating recurrence and the second even shape

The recurrence uses a zero-based index in the tail w of a :: w, so j corresponds
to the split index i = j + 1. -/
namespace Shapes
open Cut

def alt (n : ℕ) : W := (List.range n).map (fun i => decide (i%2=1))

def A (R : Bool → Cut.Series) (n : ℕ) : ℕ :=
  if n = 0 then 0 else Cut.F R (alt (n-1))

def M (H : Cut.Series) (n : ℕ) : ℕ := H (alt n)

variable {R : Bool → Cut.Series} {H : Cut.Series}

@[simp] theorem A_succ (R : Bool → Cut.Series) (n : ℕ) :
    A R (n+1) = F R (alt n) := by simp [A]

@[simp] theorem alt_length (n : ℕ) : (alt n).length = n := by simp [alt]

theorem alt_add (n m : ℕ) :
    alt (n+m) = alt n ++ (if n%2 = 1 then (alt m).map Bool.not else alt m) := by
  unfold alt
  rw [List.range_add, List.map_append, List.map_map]
  congr 1
  split
  · rw [List.map_map, List.map_inj_left]
    intro a _
    rw [Bool.eq_iff_iff]
    simp
    omega
  · rw [List.map_inj_left]
    intro a _
    rw [Bool.eq_iff_iff]
    simp
    omega

theorem alt_succ (n : ℕ) : alt (n+1) = false :: (alt n).map Bool.not := by
  rw [Nat.add_comm, alt_add]
  rfl

theorem alt_two (n : ℕ) : alt (n+2) = false :: true :: alt n := by
  rw [Nat.add_comm, alt_add]
  rfl

theorem map_alt_succ (n : ℕ) : (alt (n+1)).map Bool.not = true :: alt n := by
  simp [alt_succ, Function.comp_def]

theorem alt_take {n k : ℕ} (hk : k ≤ n) : (alt n).take k = alt k := by
  simp [alt, ← List.map_take, List.take_range, min_eq_left hk]

theorem alt_drop {n k : ℕ} (hk : k ≤ n) :
    (alt n).drop k = if k%2 = 1 then (alt (n-k)).map Bool.not else alt (n-k) := by
  have e := alt_add k (n-k)
  rw [Nat.add_sub_of_le hk] at e
  rw [e]
  have ek := alt_length k
  simpa only [ek] using (List.drop_left (l₁ := alt k)
    (l₂ := if k%2 = 1 then (alt (n-k)).map Bool.not else alt (n-k)))

theorem alt_drop_F (h : Laws R H) {n k : ℕ} (hk : k ≤ n) :
    F R ((alt n).drop k) = F R (alt (n-k)) := by
  rw [alt_drop hk]
  split
  · exact flip_F h _
  · rfl

theorem conv_range (f g : Cut.Series) (hg : g [] = 0) (w : W) :
    ((Cut.conv f g)) w = ∑ k ∈ Finset.range w.length, f (w.take k) * g (w.drop k) := by
  induction w generalizing f with
  | nil => simp [conv,hg]
  | cons a w ih =>
    rw [List.length_cons, Finset.sum_range_succ', conv, ih]
    simp [add_comm]

def term (R : Bool → Cut.Series) (H : Cut.Series) (a : Bool) (w : W) (j : ℕ) : ℕ :=
  if w[j]? = some (!a) then H (w.take (j+1)) * F R (w.drop (j+1)) else 0

/-- Equation (12), with i = j+1. -/
theorem recurrence (h : Laws R H) (a : Bool) (w : W) (hw : w ≠ []) :
    H (a :: w) = ∑ j ∈ Finset.range w.length, term R H a w j := by
  have e : Cut.unit w = 0 := by cases w <;> simp_all [Cut.unit]
  rw [H_cons h, X, Pi.add_apply, e, zero_add, h.first, Bool.not_not, conv_assoc,
    conv_range _ _ (by simp [conv, letter])]
  apply Finset.sum_congr rfl
  intro j hj
  have hj' := Finset.mem_range.mp hj
  unfold term
  rw [List.drop_eq_getElem_cons hj', letter_conv_cons, List.getElem?_eq_getElem hj',
    List.take_succ_eq_append_getElem hj', H_snoc h]
  by_cases eq : w[j] = !a
  · simp [eq]
  · simp [eq]

theorem map_alt_get {j n : ℕ} (hj : j < n) :
    ((alt n).map Bool.not)[j]? = some true ↔ (j+1)%2 = 1 := by
  unfold alt
  rw [List.getElem?_map, List.getElem?_map, List.getElem?_range hj]
  simp
  omega

theorem term_alt (h : Laws R H) {j n : ℕ} (hj : j < n) :
    term R H false ((alt n).map Bool.not) j =
      if (j+1)%2=1 then M H (j+1) * A R (n+1-(j+1)) else 0 := by
  unfold term
  simp only [Bool.not_false, map_alt_get hj]
  rw [← List.map_take, ← List.map_drop,
    flip h, flip_F h, alt_take hj, alt_drop_F h hj]
  have e : n+1-(j+1) = n-(j+1)+1 := by omega
  rw [e, A_succ]
  rfl

/-- The alternating circular recurrence in (13). -/
theorem M_recurrence (h : Laws R H) {s : ℕ} (hs : 2 ≤ s) :
    M H s = ∑ i ∈ Finset.range s, if i%2=1 then M H i * A R (s-i) else 0 := by
  cases s with
  | zero => omega
  | succ n =>
    have hne : (alt n).map Bool.not ≠ [] := by
      apply List.ne_nil_of_length_pos
      simp
      omega
    change H (alt (n+1)) = _
    rw [alt_succ, recurrence h _ _ hne, List.length_map, alt_length, Finset.sum_range_succ']
    simp only [show ¬0%2=1 by decide, ite_false, add_zero]
    apply Finset.sum_congr rfl
    intro j hj
    exact term_alt h (Finset.mem_range.mp hj)

theorem H_single (h : Laws R H) (a : Bool) : H [a] = 1 := by
  simp [H_cons h, X, Cut.unit, h.empty]

theorem H_pair (h : Laws R H) : H [false, true] = 1 := by
  rw [H_cons h, X, Pi.add_apply]
  have e : R true [true] = 1 := by
    rw [h.last true, conv, letter_conv_cons]
    simp [F, X, Cut.unit, h.empty, conv, letter]
  rw [Bool.not_false, e]
  rfl

theorem prefix_turn (h : Laws R H) (t : ℕ) (ht : t%2 = 0) :
    H (false :: true :: true :: alt t) = H (true :: false :: true :: alt t) := by
  have ea : alt t ++ [false, true] = false :: true :: alt t := by
    have e := alt_add t 2
    rw [alt_two, ht] at e
    exact e.symm
  rw [cyclic h false]
  simp only [List.cons_append]
  rw [cyclic h true, List.cons_append, List.append_assoc]
  rw [← ea] -- reduce the right-hand alternating suffix
  rfl

/-- At every remaining index the two terms agree, including the zero terms. -/
theorem tail_term (h : Laws R H) {t n : ℕ} (ht : t < n+1) :
    term R H false (false :: true :: true :: alt n) (2+t) =
    term R H false (true :: false :: true :: alt n) (2+t) := by
  unfold term
  rw [show 2+t=t+1+1 by omega]
  simp only [List.getElem?_cons_succ, List.take_succ_cons, List.drop_succ_cons, Bool.not_false]
  by_cases eq : (true :: alt n)[t]? = some true
  · have he := (map_alt_get ht).mp (by rw [map_alt_succ]; exact eq)
    have hp : t%2=0 := by omega
    simp only [eq, ite_true, alt_take (show t ≤ n by omega), prefix_turn h t hp]
  · simp [eq]

theorem initial_exception (h : Laws R H) (n : ℕ) :
    (∑ j ∈ Finset.range 2, term R H false (false :: true :: true :: alt n) j) = A R (n+2) := by
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  change 0 + H [false,true] * F R (true :: alt n) = _
  rw [H_pair h, zero_add, one_mul, ← map_alt_succ, flip_F h]
  exact (A_succ R (n+1)).symm

theorem initial_alternating (h : Laws R H) (n : ℕ) :
    (∑ j ∈ Finset.range 2, term R H false (true :: false :: true :: alt n) j) = A R (n+3) := by
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  change H [true] * F R (false :: true :: alt n) + 0 = _
  rw [H_single h, add_zero, one_mul, ← alt_two]
  exact (A_succ R (n+2)).symm

/-- The comparison with 0011 followed by an alternating suffix works for every
suffix length, even or odd. -/
theorem shape_general (h : Laws R H) (n : ℕ) :
    H (false :: false :: true :: true :: alt n) + A R (n+3) =
    M H (n+4) + A R (n+2) := by
  have e4 : alt (n+4) = false :: true :: false :: true :: alt n := by
    rw [show n+4=n+2+2 by omega, alt_two, alt_two]
  have tails :
      (∑ t ∈ Finset.range (n+1), term R H false (false :: true :: true :: alt n) (2+t)) =
      (∑ t ∈ Finset.range (n+1), term R H false (true :: false :: true :: alt n) (2+t)) := by
    exact Finset.sum_congr rfl (fun _ ht => tail_term h (Finset.mem_range.mp ht))
  rw [M, e4, recurrence h false (false :: true :: true :: alt n) (by simp),
    recurrence h false (true :: false :: true :: alt n) (by simp)]
  simp only [List.length_cons, alt_length]
  rw [show n+1+1+1=2+(n+1) by omega, Finset.sum_range_add _ 2 (n+1), Finset.sum_range_add _ 2 (n+1),
    initial_exception h, initial_alternating h, tails, show 2+(n+1) = n+3 by omega]
  omega

/-- Section 5, second shape, including k=2. -/
theorem second_shape (h : Laws R H) {k : ℕ} (hk : 2 ≤ k) :
    H (false :: false :: true :: true :: alt (2*k-4)) + A R (2*k-1) =
      M H (2*k) + A R (2*k-2) := by
  have e := shape_general h (2*k-4)
  rw [show 2*k-4+3 = 2*k-1 by omega, show 2*k-4+4=2*k by omega,
    show 2*k-4+2=2*k-2 by omega] at e
  exact e

end Shapes
end

section
/-! Evaluating the two exceptional shapes and closing the geometric argument. -/
namespace Readings
open Cut Shapes
noncomputable section

abbrev aCount := Shapes.A R
abbrev mCount := Shapes.M H
def second (k : ℕ) := H (Circle.doubles k)
theorem ac0 : aCount 0 = 0 := rfl
theorem mc0 : mCount 0 = 0 := Hnil
theorem ac1 : aCount 1 = 1 := by
  change F R [] = 1
  rw [←total_F,tnil]
theorem mc1 : mCount 1 = 1 := Hsingle false
theorem ac_pos (s : ℕ) (h : 0 < s) : 0 < aCount s := by
  rw [aCount,A,ite_eq_right (by omega),← total_F]
  exact total_pos _

theorem first_blocks (w : Word) (hw : w ≠ []) :
    F R w = ((Cut.conv H (F R))) w := by
  rw [←head_tail laws,←laws_first laws]
  cases w with
  | nil => contradiction
  | cons i w => simp [F, unit]

theorem ac_rec (s : ℕ) (hs : 2 ≤ s) :
    aCount s = ∑ i ∈ Finset.range s, mCount i * aCount (s-i) := by
  have nz : alt (s-1) ≠ [] := List.length_pos_iff.mp (by rw [alt_length];omega)
  conv =>
    lhs
    rw [aCount, A, ite_eq_right (by omega), first_blocks _ nz, conv_full, alt_length,
        show s-1+1=s by omega]
  apply Finset.sum_congr rfl
  intro i hi
  have hin := Finset.mem_range.mp hi
  have h : i ≤ s-1 := by omega
  rw [alt_take h, alt_drop_F laws h, show s-1-i = s-i-1 by omega]
  unfold aCount A mCount M
  rw [ite_eq_right (show s-i ≠ 0 by omega)]

theorem mc_rec (s : ℕ) (hs : 2 ≤ s) :
    mCount s = ∑ i ∈ Finset.range s, if i%2=1 then mCount i * aCount (s-i) else 0 :=
  Shapes.M_recurrence laws hs

theorem odd_eq (k : ℕ) (hk : 1 ≤ k) :
    2 * mCount (2*k+1) = aCount (2*k+1) :=
  Generating.odd_from_recurrences aCount mCount ac0 mc0 ac1 mc1 ac_rec mc_rec k hk

theorem even_eq (k : ℕ) (hk : 1 ≤ k) :
    2 * mCount (2*k) = aCount (2*k-1) + aCount (2*k) := by
  obtain ⟨_,_,_,_,_,_,e⟩ := Generating.equation14 aCount mCount ac0 mc0 ac1 mc1 ac_rec mc_rec odd_eq
  exact e k hk

theorem extend (w : Word) (hw : w ≠ []) :
    H (false::w) + H (true::w) = F R w := by
  rw [Hcons,Hcons]
  cases w with
  | nil => contradiction
  | cons i w => simp [F,X,unit,Nat.add_comm]

lemma triple_turn (k : ℕ) (hk : 2 ≤ k) :
    H (Circle.triple k) = H (false :: alt (2*k-1)) := by
  let n := 2*k-2
  have even : n%2 ≠ 1 := by unfold n; omega
  have e := alt_add n 1
  rw [ite_eq_right even] at e
  change alt (n+1) = alt n ++ [false] at e
  change H (false :: false :: alt n) = _
  rw [cyclic laws false, List.cons_append,←e, show n+1 = 2*k-1 by unfold n; omega]

theorem triple_eval (k : ℕ) (hk : 2 ≤ k) :
    H (Circle.triple k) + aCount (2*k-1) = mCount (2*k) := by
  have eq := extend (alt (2*k-1)) (List.length_pos_iff.mp (by rw [alt_length]; omega))
  rw [←triple_turn k hk, ←map_alt_succ, Cut.flip laws, show 2*k-1+1=2*k by omega] at eq
  have core : H (Circle.triple k) + mCount (2*k) = aCount (2*k) := by
    unfold aCount A
    rw [ite_eq_right (by omega)]
    exact eq
  have := even_eq k (by omega)
  omega

theorem doubles_eval (k : ℕ) (hk : 2 ≤ k) :
    second k + aCount (2*k-1) = mCount (2*k) + aCount (2*k-2) :=
  Shapes.second_shape laws hk

theorem comparison (k : ℕ) (hk : 2 ≤ k) :
    H (Circle.triple k) < H (Circle.doubles k) := by
  change H (Circle.triple k) < second k
  have e := triple_eval k hk
  have b := doubles_eval k hk
  have a := ac_pos (2*k-2) (by omega)
  omega

theorem separation (k : ℕ) (hk : 2 ≤ k) :
    H (Circle.doubles k) * H (Circle.doubles (k+1)) < H (Circle.alt (2*k+1)) ^ 2 :=
  Generating.bound aCount mCount second ac0 mc0 ac1 mc1 ac_rec mc_rec odd_eq doubles_eval k hk

/-- Circular maximization at arbitrary length, including its full equality case. -/
theorem circular (w : Word) :
    H w ≤ H (Circle.alt w.length) ∧
      (H w = H (Circle.alt w.length) ↔ Circle.Orbit w (Circle.alt w.length)) :=
  Circle.all_max conditions small comparison separation w

theorem bound (w : Word) : H w ≤ H (Circle.alt w.length) := (circular w).1

/-- Sharp even runner-up, both inequality and equality class. -/
theorem runner_up {w : Word} {k : ℕ} (hk : 2 ≤ k) (hn : w.length = 2*k)
    (dirty : Circle.Dirty w) :
    H w ≤ second k ∧ (H w = second k ↔ Circle.Orbit w (Circle.doubles k)) :=
  Circle.second_max conditions hk hn dirty (comparison k hk)

end
end Readings
end

section
/-!
The component bound implies both linear extremal theorems.
Prefixes are compared in the final-block recurrence from Counting.
No additional hypotheses about circular values are needed.
-/
namespace Readings
open Circle
noncomputable section
variable {w v : Readings.Word} {i j n : ℕ}

private lemma total_map (w : Readings.Word) : total (w.map Bool.not) = total w := by
  rw [total_F, Cut.flip_F laws]

private lemma incr_map (w : Readings.Word) : incr (w.map Bool.not) = incr w := by
  simp only [incr,List.length_map,← List.map_take,← List.map_drop,total_map,Cut.flip laws]

private lemma total_eq_of_orflip (h : OrFlip w v) : total w = total v := by
  rcases h with rfl | rfl
  · rfl
  · exact total_map _

private lemma incr_eq_of_orflip (h : OrFlip w v) : incr w = incr v := by
  rcases h with rfl | rfl
  · rfl
  · exact incr_map _

private lemma alt_take (h : i ≤ n) : (alt n).take i = alt i := by
  simp [alt,← List.map_take,List.take_range,min_eq_left h]

private lemma alt_clean (n : ℕ) : ¬Inside (alt n) := by
  rintro ⟨j,hj,hd⟩
  rw [len_alt] at hj
  rw [D,bit_alt (by omega),bit_alt (by omega)] at hd
  by_cases h : j%2=0
  · have e : (j+1)%2=1 := by omega
    simp [h,e] at hd
  · have e : (j+1)%2=0 := by omega
    have e' : j%2=1 := by omega
    simp [e',e] at hd

private lemma orflip_clean (h : OrFlip w (alt n)) : ¬Inside w := by
  rcases h with rfl|rfl
  · exact alt_clean n
  · rintro ⟨j,hj,hd⟩
    rw [List.length_map] at hj
    rw [D,bit_flip (by omega),bit_flip hj] at hd
    have e : bit (alt n) j = bit (alt n) (j+1) := by simpa using hd
    exact alt_clean n ⟨j,hj,e⟩

private lemma alt_drop (h : i ≤ n) : H ((alt n).drop i) = H (alt (n-i)) := by
  apply conditions.value
  apply linear_alt (by simp)
  rintro ⟨j,hj,hd⟩
  have e := (D_right hj ((alt n).take i)).mpr hd
  rw [List.take_append_drop, List.length_take_of_le (by simpa using h)] at e
  simp only [List.length_drop,len_alt] at hj
  exact alt_clean n ⟨i+j, by simp only [len_alt]; omega, e⟩

private lemma inside_take (hd : D w i) (hi : i+1 < j) (hj : j ≤ w.length) :
    Inside (w.take j) := by
  have h : i+1 < (w.take j).length := by simpa [List.length_take_of_le hj] using hi
  refine ⟨i,h,(D_left h (w.drop j)).mp ?_⟩
  rwa [List.take_append_drop]

private lemma inside_drop (hd : D w i) (hi : i+1 < w.length) (hj : j ≤ i) :
    Inside (w.drop j) := by
  have h : i-j+1 < (w.drop j).length := by rw [List.length_drop]; omega
  refine ⟨i-j,h,(D_right h (w.take j)).mp ?_⟩
  rw [List.take_append_drop,List.length_take_of_le (by omega), show j+(i-j)=i by omega]
  exact hd

private lemma last_small (h : Inside w) (len : w.length = 2 ∨ w.length = 4) :
    H w < H (alt w.length) := by
  obtain ⟨k,hk,hw⟩ : ∃ k, 0 < k ∧ w.length=2*k := by
    rcases len with l|l
    · exact ⟨1,by omega,by omega⟩
    · exact ⟨2,by omega,by omega⟩
  have e := even_max conditions hk hw
  rw [hw]
  exact lt_of_le_of_ne e.1 (fun he => orflip_clean (e.2.mp he) h)

private lemma positive_short (h : n = 1 ∨ n = 2) : 0 < H (alt n) := by
  rcases h with rfl | rfl
  · change 0 < H [false]
    simp
  · change 0 < H [false,true]
    simp [Hpair]

private def term (w : Readings.Word) (i : ℕ) := total (w.take i) * H (w.drop i)

private lemma alt_term (hi : i ≤ n) :
    term (alt n) i = total (alt i) * H (alt (n-i)) := by
  rw [term,alt_take hi,alt_drop hi]

private lemma term_le (bound : ∀ w, H w ≤ H (alt w.length)) (hi : i < w.length)
    (le : total (w.take i) ≤ total (alt (w.take i).length)) :
    term w i ≤ term (alt w.length) i := by
  rw [term,alt_term hi.le]
  have h := bound (w.drop i)
  rw [List.length_take_of_le hi.le] at le
  rw [List.length_drop] at h
  exact Nat.mul_le_mul le h

private lemma term_lt_left (bound : ∀ w, H w ≤ H (alt w.length)) (hi : i < w.length)
    (lt : total (w.take i) < total (alt (w.take i).length))
    (hp : 0 < H (alt (w.length-i))) :
    term w i < term (alt w.length) i := by
  rw [term,alt_term hi.le]
  have h := bound (w.drop i)
  rw [List.length_take_of_le hi.le] at lt
  rw [List.length_drop] at h
  exact lt_of_le_of_lt (Nat.mul_le_mul_left _ h) (Nat.mul_lt_mul_of_pos_right lt hp)

private lemma term_lt_right (hi : i < w.length)
    (le : total (w.take i) ≤ total (alt (w.take i).length))
    (lt : H (w.drop i) < H (alt (w.drop i).length)) :
    term w i < term (alt w.length) i := by
  rw [term,alt_term hi.le]
  rw [List.length_take_of_le hi.le] at le
  rw [List.length_drop] at lt
  exact lt_of_le_of_lt (Nat.mul_le_mul_right _ le)
    (Nat.mul_lt_mul_of_pos_left lt (total_pos _))

private lemma total_sum (h : w ≠ []) :
    total w = ∑ i ∈ Finset.range w.length, term w i := total_conv w h

private lemma total_bound (bound : ∀ w, H w ≤ H (alt w.length)) (w : Readings.Word) :
    total w ≤ total (alt w.length) := by
  by_cases h : w = []
  · subst w
    exact le_rfl
  have hp := List.length_pos_iff.mpr h
  have ha : alt w.length ≠ [] := List.length_pos_iff.mp (by simpa using hp)
  rw [total_sum h, total_sum ha, len_alt]
  refine Finset.sum_le_sum ?_
  intro i hi
  have lt := Finset.mem_range.mp hi
  exact term_le bound lt (total_bound bound (w.take i))
termination_by w.length
decreasing_by rw [List.length_take]; omega


private lemma total_strict (bound : ∀ w, H w ≤ H (alt w.length))
    (w : Readings.Word) (bad : Inside w) : total w < total (alt w.length) := by
  obtain ⟨j,hj,dj⟩ := bad
  have h : w ≠ [] := List.length_pos_iff.mp (by omega)
  have ha : alt w.length ≠ [] := List.length_pos_iff.mp (by rw [len_alt]; omega)
  rw [total_sum h, total_sum ha, len_alt]
  apply Finset.sum_lt_sum
  · intro i hi
    exact term_le bound (Finset.mem_range.mp hi) (total_bound bound _)
  · by_cases last : j+2=w.length
    · refine ⟨j,Finset.mem_range.mpr (by omega),?_⟩
      exact term_lt_right (by omega) (total_bound bound _) (last_small
        (inside_drop dj hj le_rfl) (.inl (by rw [List.length_drop]; omega)))
    · let i := w.length-1
      have hi : i < w.length := by omega
      have b : Inside (w.take i) := inside_take dj (by omega) hi.le
      exact ⟨i,Finset.mem_range.mpr hi,term_lt_left bound hi
        (total_strict bound (w.take i) b) (positive_short (.inl (by omega)))⟩
termination_by w.length
decreasing_by rw [List.length_take]; omega

/-- All words, including the empty word. On nonempty words the two
alternating choices are distinct. -/
theorem maximum (bound : ∀ w, H w ≤ H (Circle.alt w.length)) (w : Readings.Word) :
    total w ≤ total (Circle.alt w.length) ∧
      (total w = total (Circle.alt w.length) ↔ Circle.OrFlip w (Circle.alt w.length)) := by
  refine ⟨total_bound bound w, ?_, total_eq_of_orflip⟩
  intro he
  exact linear_alt rfl (fun bad => (total_strict bound w bad).ne he)

private lemma incr_sum (w : Readings.Word) :
    incr w = ∑ i ∈ Finset.range (w.length-1), term w i := rfl

private lemma incr_term_le (bound : ∀ w, H w ≤ H (alt w.length))
    (i : ℕ) (hi : i ∈ Finset.range (w.length-1)) :
    term w i ≤ term (alt w.length) i := by
  have := Finset.mem_range.mp hi
  exact term_le bound (by omega) (total_bound bound _)

/- The final block can have size two or four. If a repeated pair is
   split between these two-letter suffix and its prefix, four suffice. -/
private lemma incr_strict (bound : ∀ w, H w ≤ H (alt w.length))
    (w : Readings.Word) (bad : Inside w) (h3 : w.length ≠ 3) :
    incr w < incr (alt w.length) := by
  obtain ⟨j,hj,dj⟩ := bad
  rw [incr_sum, incr_sum, len_alt]
  apply Finset.sum_lt_sum (incr_term_le bound)
  by_cases h2 : w.length = 2
  · refine ⟨0,Finset.mem_range.mpr (by omega),?_⟩
    exact term_lt_right (by omega) (total_bound bound _)
      (last_small (inside_drop dj hj (by omega)) (.inl (by simp [h2])))
  by_cases first : j+1 < w.length-2
  · let i := w.length-2
    have hi : i < w.length := by omega
    have b : Inside (w.take i) := inside_take dj first hi.le
    exact ⟨i,Finset.mem_range.mpr (by omega),term_lt_left bound hi
      (total_strict bound _ b) (positive_short (.inr (by omega)))⟩
  · let i := w.length-4
    have hi : i < w.length := by omega
    have b : Inside (w.drop i) := inside_drop dj hj (by omega)
    exact ⟨i,Finset.mem_range.mpr (by omega),term_lt_right hi
      (total_bound bound _) (last_small b (.inr (by rw [List.length_drop]; omega)))⟩

private lemma incr_three (a b d : Bool) :
    incr [a,b,d] = (if a=b ∧ b=d then 0 else 1) + (if d=b then 0 else 1) := by
  simp [incr, Finset.sum_range_succ,Hpair,Hthree]

private lemma three_increments (h3 : w.length = 3) :
    incr w = incr (alt w.length) ↔
      OrFlip w (alt w.length) ∨ w = [false,false,true] ∨ w = [true,true,false] := by
  rw [h3]
  obtain ⟨a,b,d,rfl⟩ := List.length_eq_three.mp h3
  rw [show alt 3 = [false,true,false] by rfl, incr_three, incr_three]
  unfold OrFlip
  cases a <;> cases b <;> cases d <;> decide

/-- The two exceptions concern exactly the words of length three. -/
theorem increments (bound : ∀ w, H w ≤ H (Circle.alt w.length)) (w : Readings.Word) :
    incr w ≤ incr (Circle.alt w.length) ∧
      (incr w = incr (Circle.alt w.length) ↔ Circle.OrFlip w (Circle.alt w.length) ∨
        w = [false,false,true] ∨ w = [true,true,false]) := by
  constructor
  · rw [incr_sum,incr_sum,len_alt]
    exact Finset.sum_le_sum (incr_term_le bound)
  · by_cases h3 : w.length = 3
    · exact three_increments h3
    · constructor
      · intro he
        exact .inl (linear_alt rfl (fun bad => (incr_strict bound w bad h3).ne he))
      · rintro (h|rfl|rfl)
        · exact incr_eq_of_orflip h
        · exact False.elim (h3 rfl)
        · exact False.elim (h3 rfl)
end
end Readings
end

section
/-! All hypotheses discharged. The imported module is the catalogued
    problem extracted from MATH-CO-COMB-0132 in BoundlessResearch/OpenProblems.
    We also prove the stronger increment inequality and the equality criteria. -/
namespace Readings
open Boundless.Problems.Curated.AlternatingSkeletonMaxReadings
noncomputable section

theorem theorem_one (w : Word) :
    total w ≤ total (Circle.alt w.length) ∧
    (total w = total (Circle.alt w.length) ↔ Circle.OrFlip w (Circle.alt w.length)) :=
  maximum bound w

lemma alt_step (n : ℕ) :
    aCount (n+2) = incr (Circle.alt (n+1)) + aCount (n+1) := by
  have h := split_incr (Circle.alt (n+1)) (List.length_pos_iff.mp (by simp))
  rw [List.dropLast_eq_take, Circle.len_alt, Nat.add_sub_cancel] at h
  have ht : (Circle.alt (n+1)).take n = Circle.alt n := Shapes.alt_take (by omega)
  rw [ht] at h
  simpa only [aCount,Shapes.A_succ,←total_F,Shapes.alt,Circle.alt] using h

/-- A per-letter strengthening. The additive form works over the naturals
    without relying on any convention for negative differences. -/
theorem sharp_increment (w : Word) (y : Bool) :
    appendSum w y + aCount (w.length+1) ≤ aCount (w.length+2) ∧
      (appendSum w y + aCount (w.length+1) = aCount (w.length+2) ↔
        Circle.OrFlip (w ++ [y]) (Circle.alt (w.length+1)) ∨
        w ++ [y] = [false,false,true] ∨ w ++ [y] = [true,true,false]) := by
  have e := increments bound (w ++ [y])
  rw [append_sum_eq,List.length_append, List.length_singleton] at e
  rw [alt_step, Nat.add_le_add_iff_right, Nat.add_right_cancel_iff]
  exact e

/-- Turaev, Conjecture 7.12. Both choices of the last letter are included. -/
theorem conjecture712 (w : Word) :
    max (appendSum w false) (appendSum w true) ≤ aCount (w.length+2) - aCount (w.length+1) := by
  have h₀ := (sharp_increment w false).1
  have h₁ := (sharp_increment w true).1
  exact max_le (by omega) (by omega)

theorem alternating_block (d : ℕ) : block alternating 0 d = Circle.alt d := by
  apply List.ext_getElem (by simp)
  intro i hi hi'
  simp [block,alternating,Circle.alt]
  apply Bool.eq_iff_iff.mpr
  simp

/-- The count refers to distinct semantic functions, even in the equality statement. -/
theorem card_classes (n : ℕ) (hn : 0 < n) (w : Assignment) [Fintype (Classes n w)] :
    Fintype.card (Classes n w) = total (block w 0 (n-1)) :=
  Fintype.card_congr (semantics hn w).symm

theorem equality_case (n : ℕ) (hn : 2 ≤ n) (w : Assignment)
    [Fintype (Classes n w)] [Fintype (Classes n alternating)] :
    Fintype.card (Classes n w) = Fintype.card (Classes n alternating) ↔
      Circle.OrFlip (block w 0 (n-1)) (Circle.alt (n-1)) := by
  rw [card_classes n (by omega), card_classes n (by omega), alternating_block]
  simpa only [block_len] using (theorem_one (block w 0 (n-1))).2

/-- The unmodified Boundless target, with no hypotheses and no finite cutoff. -/
theorem solved : Boundless.Problems.Curated.AlternatingSkeletonMaxReadings.Goal := by
  intro n hn w
  have le : Fintype.card (Forms (block w 0 (n-1))) ≤
      Fintype.card (Forms (block alternating 0 (n-1))) := by
    rw [alternating_block]
    simpa only [block_len,total] using (theorem_one (block w 0 (n-1))).1
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le le
  have pos : 0 < n := by omega
  exact ⟨fun f => semantics pos alternating (e ((semantics pos w).symm f)),
    (semantics pos alternating).injective.comp (e.injective.comp (semantics pos w).symm.injective)⟩

end
end Readings
end

theorem BR.solution : Boundless.Problems.Curated.AlternatingSkeletonMaxReadings.Goal := by
  exact Readings.solved
