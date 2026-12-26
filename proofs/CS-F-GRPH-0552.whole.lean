import Boundless.Problems.Curated.HypercubePowerOfTwoCISTs
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Pi

/-!
An oriented routing construction. Split the coordinates into X and Y banks,
indexed by I. From an even vertex use an X edge, from an odd one a Y edge.
Each vertex offers one outgoing edge to each destination color. For each
color all routes coalesce onto a circuit. Hence its undirected edges contain
a spanning tree, and only vertices of that color can have degree above one.

The induction replaces each coordinate by two copies, projecting by XOR.
The copy-1 bits form a fiber. A circuit has two sweeps, each through all
labels, starting with the same marker. In the first sweep each nonmarker
coordinate pair is equalized; the second broadcasts a single bit. The
surviving bit toggles on every lap. On these two laps the chosen copies
supply exactly the two sweeps for the next dimension.
-/

open Relation
open Boundless.Problems.Curated.HypercubePowerOfTwoCISTs

namespace DuplexCube

abbrev Bits (I : Type) := I → Bool
abbrev V (I : Type) := Bits I × Bits I

variable {I : Type} [DecidableEq I]

def flipAt (x : Bits I) (i : I) : Bits I := fun j => if j = i then !x j else x j

def fx (v : V I) (i : I) : V I := (flipAt v.1 i, v.2)
def fy (v : V I) (i : I) : V I := (v.1, flipAt v.2 i)
def pair (v : V I) (i : I) : V I := fy (fx v i) i

structure Parity (I : Type) [DecidableEq I] where
  run : Bits I → Bool
  zero : run (fun _ => false) = false
  toggle : ∀ x i, run (flipAt x i) = !run x

def tone (p : Parity I) (v : V I) : Bool := p.run (fun i => v.1 i ^^ v.2 i)

@[simp] theorem tone_x (p : Parity I) (v : V I) (i : I) : tone p (fx v i) = !tone p v := by
  unfold tone
  rw [← p.toggle _ i]
  congr 1
  funext j
  by_cases e : j = i <;> simp [fx, flipAt, e]

@[simp] theorem tone_y (p : Parity I) (v : V I) (i : I) : tone p (fy v i) = !tone p v := by
  unfold tone
  rw [← p.toggle _ i]
  congr 1
  funext j
  by_cases e : j = i <;> simp [fy, flipAt, e]

/-- The two tables are read at the target, after flipping an X or Y bit.
The auxiliary tags record the sweep and its direction at circuit targets. -/
structure Router (I : Type) [DecidableEq I] where
  p : Parity I
  cx : V I → I
  cy : V I → I
  tx : V I → Bool × I
  ty : V I → Bool × I

def Ready (d : Router I) : Prop :=
  ∀ (v : V I) (c : I), (∃ i, d.cx (fx v i) = c) ∧ ∃ j, d.cy (fy v j) = c

def Jump (d : Router I) (c : I) (v w : V I) : Prop :=
  ∃ i j, d.cx (fx v i) = c ∧ d.cy (fy (fx v i) j) = c ∧ w = fy (fx v i) j

abbrev Goes (d : Router I) (c : I) := ReflTransGen (Jump d c)

def Hit (d : Router I) (c : I) (q : Bool) (i : I) (v : V I) : Prop :=
  d.cx (fx v i) = c ∧ d.cy (pair v i) = c ∧
    d.tx (fx v i) = (q, i) ∧ d.ty (pair v i) = (q, i)

def Track (d : Router I) (c : I) (q : Bool) : List I → V I → V I → Prop
  | [], v, w => v = w
  | i :: L, v, w => Hit d c q i v ∧ Track d c q L (pair v i) w

theorem track_append {d : Router I} {c : I} {q : Bool} {L R : List I} {v w z : V I}
    (a : Track d c q L v w) (b : Track d c q R w z) : Track d c q (L ++ R) v z := by
  induction L generalizing v with
  | nil => rw [Track] at a; subst v; exact b
  | cons i L ih =>
    rw [Track] at a
    exact ⟨a.1, ih a.2⟩

theorem track_goes {d : Router I} {c : I} {q : Bool} {L : List I} {v w : V I}
    (a : Track d c q L v w) : Goes d c v w := by
  induction L generalizing v with
  | nil => rw [Track] at a; subst v; exact .refl
  | cons i L ih =>
    rw [Track] at a
    exact .head ⟨i, i, a.1.1, a.1.2.1, rfl⟩ (ih a.2)

/-- The list excludes its initial marker. -/
def Sweep (s : I) (L : List I) : Prop := L.Nodup ∧ ∀ i, i ∈ L ↔ i ≠ s

def Works (d : Router I) (s : I) (P Q : List I) : Prop :=
  Ready d ∧ Sweep s P ∧ Sweep s Q ∧
    ∀ c, ∃ r u, tone d.p r = false ∧ Track d c false (s :: P) r u ∧
      Track d c true (s :: Q) u r ∧ ∀ v, tone d.p v = false → Goes d c v r

/-- In phase a, nonmarker labels use copy a during P and its opposite
during Q. The marker always uses copy zero on P and copy one on Q. -/
def layer (a : Bool) (P : List I) : List (I × Bool) := P.map (fun i => (i, a))

def longer (s : I) (P Q : List I) (a : Bool) : List (I × Bool) :=
  layer a P ++ (s, true) :: layer (!a) Q

omit [DecidableEq I] in
@[simp] theorem mem_layer {i : I} {a b : Bool} {P : List I} :
    (i, b) ∈ layer a P ↔ i ∈ P ∧ b = a := by simp [layer, eq_comm]

omit [DecidableEq I] in
theorem longer_sweep {s : I} {P Q : List I} (hp : Sweep s P) (hq : Sweep s Q) (a : Bool) :
    Sweep (s, false) (longer s P Q a) := by
  have nd (b : Bool) (L : List I) (h : L.Nodup) : (layer b L).Nodup :=
    h.map fun _ _ e => congrArg Prod.fst e
  refine ⟨List.nodup_append.mpr ⟨nd a P hp.1, List.nodup_cons.mpr
    ⟨by simp [hq.2], nd _ Q hq.1⟩, ?_⟩, ?_⟩
  · rintro ⟨i,b⟩ hi _ hj rfl
    rcases mem_layer.mp hi with ⟨hip,rfl⟩
    simp [(hp.2 i).mp hip] at hj
  · rintro ⟨i,b⟩
    by_cases e : i = s <;> cases b <;> cases a <;> simp [longer, hp.2, hq.2, e]

end DuplexCube

open Relation
namespace DuplexCube

variable {I : Type}

/-- XOR of the two copies and value of the second copy are independent coordinates. -/
def low (x : Bits (I × Bool)) : Bits I := fun i => x (i, false) ^^ x (i, true)
def high (x : Bits (I × Bool)) : Bits I := fun i => x (i, true)
def joinBits (x u : Bits I) : Bits (I × Bool) := fun p => if p.2 then u p.1 else x p.1 ^^ u p.1

def base (v : V (I × Bool)) : V I := (low v.1, low v.2)
def extra (v : V (I × Bool)) : V I := (high v.1, high v.2)
def pack (v w : V I) : V (I × Bool) := (joinBits v.1 w.1, joinBits v.2 w.2)

@[simp] theorem low_join (x u : Bits I) : low (joinBits x u) = x := by
  funext i
  simp [low, joinBits]

@[simp] theorem high_join (x u : Bits I) : high (joinBits x u) = u := rfl

@[simp] theorem recover (x : Bits (I × Bool)) : joinBits (low x) (high x) = x := by
  funext ⟨i,b⟩
  cases b <;> simp [joinBits, low, high]

@[simp] theorem base_pack (v w : V I) : base (pack v w) = v := by simp [base, pack]
@[simp] theorem extra_pack (v w : V I) : extra (pack v w) = w := rfl
@[simp] theorem pack_parts (v : V (I × Bool)) : pack (base v) (extra v) = v := by
  simp [pack, base, extra]

variable [DecidableEq I]

@[simp] theorem low_flip (x : Bits (I × Bool)) (i : I) (b : Bool) :
    low (flipAt x (i,b)) = flipAt (low x) i := by
  funext j
  by_cases e : j = i <;> cases b <;> simp [flipAt, low, e]

@[simp] theorem high_flip (x : Bits (I × Bool)) (i : I) (b : Bool) :
    high (flipAt x (i,b)) = if b then flipAt (high x) i else high x := by
  funext j
  cases b <;> simp [flipAt, high]

@[simp] theorem base_x (v : V (I × Bool)) (i : I) (b : Bool) :
    base (fx v (i,b)) = fx (base v) i := by simp [base, fx]
@[simp] theorem base_y (v : V (I × Bool)) (i : I) (b : Bool) :
    base (fy v (i,b)) = fy (base v) i := by simp [base, fy]
@[simp] theorem extra_x (v : V (I × Bool)) (i : I) (b : Bool) :
    extra (fx v (i,b)) = if b then fx (extra v) i else extra v := by
  cases b <;> simp [extra, fx]
@[simp] theorem extra_y (v : V (I × Bool)) (i : I) (b : Bool) :
    extra (fy v (i,b)) = if b then fy (extra v) i else extra v := by
  cases b <;> simp [extra, fy]

def doubleParity (p : Parity I) : Parity (I × Bool) where
  run x := p.run (low x)
  zero := p.zero
  toggle x := by rintro ⟨i,b⟩; rw [low_flip, p.toggle]

@[simp] theorem tone_base (p : Parity I) (v : V (I × Bool)) :
    tone (doubleParity p) v = tone p (base v) := by
  change p.run _ = p.run _
  congr 1
  funext i
  simp only [base, low, Bool.xor_assoc]
  rw [Bool.xor_left_comm (v.2 (i, false))]

/-- Additional control at each type of target. It reads the opposite bank
only, so the two choices of copy always have opposite color bits. -/
def readX (s t : I) (tag : Bool × I) (y : Bits I) : Bool :=
  if tag.2 = s then (if tag.1 then !y s else y t) else (if tag.1 then y s else false)

def readY (s : I) (tag : Bool × I) (x : Bits I) : Bool :=
  if tag.2 = s ∨ tag.1 = true then x tag.2 else false

def bitX (p : Parity I) (s t : I) (tag : Bool × I) (w : V I) : Bool :=
  tone p w ^^ w.2 tag.2 ^^ readX s t tag w.2

def bitY (p : Parity I) (s : I) (tag : Bool × I) (w : V I) : Bool :=
  tone p w ^^ w.1 tag.2 ^^ readY s tag w.1

def markX (s : I) (tag : Bool × I) (w : V I) : Bool × (I × Bool) :=
  ((if tag.1 = true ∧ tag.2 ≠ s then !w.2 s else w.2 s), tag.2,
    if tag.2 = s then tag.1 else w.2 s)

def markY (s : I) (tag : Bool × I) (w : V I) : Bool × (I × Bool) :=
  ((if tag.1 then !w.2 s else w.2 s), tag.2, if tag.2 = s then tag.1 else w.2 s)

def double (d : Router I) (s t : I) : Router (I × Bool) where
  p := doubleParity d.p
  cx v := (d.cx (base v), bitX d.p s t (d.tx (base v)) (extra v))
  cy v := (d.cy (base v), bitY d.p s (d.ty (base v)) (extra v))
  tx v := markX s (d.tx (base v)) (extra v)
  ty v := markY s (d.ty (base v)) (extra v)

@[simp] theorem fx_second (v : V I) (i : I) : (fx v i).2 = v.2 := rfl
@[simp] theorem fy_first (v : V I) (i : I) : (fy v i).1 = v.1 := rfl

theorem choose_x (d : Router I) (s t : I) (v : V (I × Bool)) (i : I) (b : Bool) :
    ∃ a : Bool, (double d s t).cx (fx v (i,a)) = (d.cx (fx (base v) i), b) := by
  have e : ∀ z b : Bool, ∃ a : Bool, (if a then !z else z) = b := by decide
  obtain ⟨a, ha⟩ := e (bitX d.p s t (d.tx (fx (base v) i)) (extra v)) b
  refine ⟨a, ?_⟩
  cases a <;> simpa [double, bitX] using ha

theorem choose_y (d : Router I) (s t : I) (v : V (I × Bool)) (j : I) (b : Bool) :
    ∃ a : Bool, (double d s t).cy (fy v (j,a)) = (d.cy (fy (base v) j), b) := by
  have e : ∀ z b : Bool, ∃ a : Bool, (if a then !z else z) = b := by decide
  obtain ⟨a, ha⟩ := e (bitY d.p s (d.ty (fy (base v) j)) (extra v)) b
  refine ⟨a, ?_⟩
  cases a <;> simpa [double, bitY] using ha

theorem double_ready {d : Router I} (h : Ready d) (s t : I) : Ready (double d s t) := by
  rintro v ⟨c,b⟩
  obtain ⟨⟨i,hi⟩,⟨j,hj⟩⟩ := h (base v) c
  obtain ⟨a,ha⟩ := choose_x d s t v i b
  obtain ⟨a',ha'⟩ := choose_y d s t v j b
  exact ⟨⟨(i,a), by rw [ha, hi]⟩, ⟨(j,a'), by rw [ha', hj]⟩⟩

theorem lift_jump {d : Router I} {c : I} {u u' : V I} (s t : I) (b : Bool)
    (h : Jump d c u u') (v : V (I × Bool)) (hv : base v = u) :
    ∃ v', Jump (double d s t) (c,b) v v' ∧ base v' = u' := by
  obtain ⟨i,j,hi,hj,rfl⟩ := h
  obtain ⟨a,ha⟩ := choose_x d s t v i b
  obtain ⟨a',ha'⟩ := choose_y d s t (fx v (i,a)) j b
  refine ⟨fy (fx v (i,a)) (j,a'), ⟨(i,a), (j,a'), ?_, ?_, rfl⟩, ?_⟩
  · rw [ha, hv, hi]
  · rw [ha', base_x, hv, hj]
  · rw [base_y, base_x, hv]

theorem lift_goes {d : Router I} {c : I} {u u' : V I} (s t : I) (b : Bool)
    (h : Goes d c u u') (v : V (I × Bool)) (hv : base v = u) :
    ∃ v', Goes (double d s t) (c,b) v v' ∧ base v' = u' := by
  induction h with
  | refl => exact ⟨v, .refl, hv⟩
  | tail _ h ih =>
    obtain ⟨w,hw,he⟩ := ih
    obtain ⟨z,hz,he'⟩ := lift_jump s t b h w he
    exact ⟨z, hw.tail hz, he'⟩

end DuplexCube

open Relation Function
namespace DuplexCube

variable {I : Type} [DecidableEq I]

def write (w : V I) (i : I) (a b : Bool) : V I := (update w.1 i a, update w.2 i b)

@[simp] theorem write_first (w : V I) (i : I) (a b : Bool) : (write w i a b).1 i = a := by
  simp [write]
@[simp] theorem write_second (w : V I) (i : I) (a b : Bool) : (write w i a b).2 i = b := by
  simp [write]

theorem flip_assign (x : Bits I) (i : I) (a l : Bool) (e : (x i ^^ a) = l) :
    (if l then flipAt x i else x) = update x i a := by
  subst l
  funext j
  by_cases hj : j = i
  · subst j; cases h : x i <;> cases a <;> simp [flipAt, h]
  · cases h : x i <;> cases a <;> simp [flipAt, hj]

theorem pack_fx (v w : V I) (i : I) (l a : Bool) (e : (w.1 i ^^ a) = l) :
    fx (pack v w) (i,l) = pack (fx v i) (write w i a (w.2 i)) := by
  rw [← pack_parts (fx _ _), base_x, base_pack, extra_x, extra_pack]
  congr 1
  apply Prod.ext
  · rw [apply_ite Prod.fst]
    exact flip_assign w.1 i a l e
  · simp [apply_ite Prod.snd, write]

theorem pack_fy (v w : V I) (i : I) (l a z : Bool) (e : (w.2 i ^^ z) = l) :
    fy (pack v (write w i a (w.2 i))) (i,l) = pack (fy v i) (write w i a z) := by
  rw [← pack_parts (fy _ _), base_y, base_pack, extra_y, extra_pack]
  congr 1
  apply Prod.ext
  · simp [apply_ite Prod.fst, write]
  · rw [apply_ite Prod.snd]
    simpa only [write, update_eq_self, fy] using flip_assign w.2 i z l e

/-- Parity of the discrepancies away from i. -/
def rest (p : Parity I) (w : V I) (i : I) : Bool :=
  p.run (fun j => if j = i then false else w.1 j ^^ w.2 j)

theorem tone_write (p : Parity I) (w : V I) (i : I) (a z : Bool) :
    tone p (write w i a z) = (rest p w i ^^ (a ^^ z)) := by
  let f := fun j => if j = i then false else w.1 j ^^ w.2 j
  have ht : (fun j => (write w i a z).1 j ^^ (write w i a z).2 j) =
      (if a ^^ z then flipAt f i else f) := by
    funext j
    by_cases e : j = i
    · subst j; cases a <;> cases z <;> simp [flipAt, f]
    · cases h : a ^^ z <;> simp [f, flipAt, write, e, update_of_ne]
  unfold tone
  rw [ht]
  change _ = (p.run f ^^ (a ^^ z))
  cases h : a ^^ z <;> simp [p.toggle]

theorem rest_clear (p : Parity I) (w : V I) (i : I) (h : ∀ j, j ≠ i → w.1 j = w.2 j) :
    rest p w i = false := by
  unfold rest
  refine Eq.trans ?_ p.zero
  congr 1
  funext j
  by_cases hj : j = i <;> simp [hj, h j]

def Aligned (s : I) (b : Bool) (w : V I) : Prop :=
  w.1 s = (b ^^ w.2 s) ∧ ∀ j, j ≠ s → w.1 j = w.2 j

theorem rest_aligned (p : Parity I) {s i : I} (hi : i ≠ s) {w : V I} {b : Bool}
    (h : Aligned s b w) : rest p w i = b := by
  cases b with
  | false =>
    refine rest_clear p w i fun j _ => ?_
    by_cases e : j = s
    · subst j; simpa using h.1
    · exact h.2 _ e
  | true =>
    have he : (fun j => if j = i then false else w.1 j ^^ w.2 j) =
        flipAt (fun _ => false) s := by
      funext j
      by_cases e : j = s
      · subst j; simp [flipAt, hi.symm, h.1]
      · simp [flipAt, e, h.2 _ e]
    unfold rest
    rw [he, p.toggle, p.zero]
    rfl

/-- The fiber update for a paired step whose old target tags are (q,i).
At the marker the Y bit is copied (P) or complemented (Q); off the marker
the first sweep equalizes the pair, and the second writes the marker bit. -/
def pulse (p : Parity I) (s t : I) (b q : Bool) (i : I) (w : V I) : V I :=
  let a := rest p w i ^^ b ^^ readX s t (q,i) w.2
  let z := rest p w i ^^ b ^^ readY s (q,i) (update w.1 i a)
  write w i a z

theorem pulse_marker (p : Parity I) (s t : I) (b q : Bool) (w : V I) :
    pulse p s t b q s w =
      let z := if q then !w.2 s else w.2 t
      write w s (rest p w s ^^ b ^^ z) z := by
  simp only [pulse, readX, readY, ite_true, true_or, update_self]
  have cancel : ∀ r b z : Bool, (r ^^ b ^^ (r ^^ b ^^ z)) = z := by decide
  rw [cancel]

theorem pulse_first (p : Parity I) (s t : I) (b : Bool) (i : I) (hi : i ≠ s) (w : V I) :
    pulse p s t b false i w = write w i (rest p w i ^^ b) (rest p w i ^^ b) := by
  simp [pulse, readX, readY, hi]

theorem pulse_second (p : Parity I) (s t : I) (b : Bool) (i : I) (hi : i ≠ s) (w : V I)
    (h : Aligned s b w) : pulse p s t b true i w = write w i (w.2 s) (w.2 s) := by
  simp only [pulse, readX, readY, rest_aligned p hi h, ite_eq_right hi, ite_true, or_true,
    Bool.xor_self, Bool.false_xor, update_self]

/-- With independently chosen copies for X and Y, any tagged pair of
steps over the old cube implements its prescribed pulse. -/
theorem pulse_code (p : Parity I) (s t : I) (b q : Bool) (i : I) (w : V I) :
    let z := pulse p s t b q i w
    bitX p s t (q,i) (z.1, w.2) = b ∧ bitY p s (q,i) z = b := by
  let a := rest p w i ^^ b ^^ readX s t (q,i) w.2
  let y := rest p w i ^^ b ^^ readY s (q,i) (update w.1 i a)
  have eq : ((write w i a y).1, w.2) = write w i a (w.2 i) := by simp [write]
  change bitX p s t (q,i) ((write w i a y).1, w.2) = b ∧ bitY p s (q,i) (write w i a y) = b
  rw [eq]
  constructor
  · unfold bitX
    rw [tone_write]
    simp only [write, update_eq_self]
    have e : ∀ d b r t : Bool, (d ^^ (d ^^ b ^^ r ^^ t) ^^ t ^^ r) = b := by decide
    exact e _ _ _ _
  · unfold bitY
    rw [tone_write]
    simp only [write, update_self]
    have e : ∀ d b r a : Bool, (d ^^ (a ^^ (d ^^ b ^^ r)) ^^ a ^^ r) = b := by decide
    exact e _ _ _ _

theorem pulse_x {d : Router I} {c : I} {q : Bool} {i : I} {v : V I}
    (h : Hit d c q i v) (s t : I) (b : Bool) (w : V I) :
    let z := pulse d.p s t b q i w
    (double d s t).cx (pack (fx v i) (z.1,w.2)) = (c,b) := by
  dsimp only [double]
  rw [base_pack, extra_pack, h.1, h.2.2.1, (pulse_code d.p s t b q i w).1]

theorem pulse_y {d : Router I} {c : I} {q : Bool} {i : I} {v : V I}
    (h : Hit d c q i v) (s t : I) (b : Bool) (w : V I) :
    (double d s t).cy (pack (pair v i) (pulse d.p s t b q i w)) = (c,b) := by
  dsimp only [double]
  rw [base_pack, extra_pack, h.2.1, h.2.2.2, (pulse_code d.p s t b q i w).2]

theorem pulse_motion (p : Parity I) (s t : I) (b q : Bool) (i : I) (v w : V I)
    (l r : Bool) (hl : (w.1 i ^^ (pulse p s t b q i w).1 i) = l)
    (hr : (w.2 i ^^ (pulse p s t b q i w).2 i) = r) :
    let z := pulse p s t b q i w
    fx (pack v w) (i,l) = pack (fx v i) (z.1, w.2) ∧
    fy (fx (pack v w) (i,l)) (i,r) = pack (pair v i) z := by
  dsimp only [pulse] at *
  rw [write_first] at hl
  rw [write_second] at hr
  rw [pack_fx v w i _ _ hl, pack_fy (fx v i) w i _ _ _ hr]
  exact ⟨by simp [write], rfl⟩

theorem pulse_jump {d : Router I} {c : I} {q : Bool} {i : I} {v : V I}
    (h : Hit d c q i v) (s t : I) (b : Bool) (w : V I) :
    Jump (double d s t) (c,b) (pack v w) (pack (pair v i) (pulse d.p s t b q i w)) := by
  obtain ⟨h1,h2⟩ := pulse_motion d.p s t b q i v w _ _ rfl rfl
  exact ⟨_, _, h1.symm ▸ pulse_x h s t b w, h2.symm ▸ pulse_y h s t b w, h2.symm⟩

/-- When both banks choose the same copy, also check the new circuit tags. -/
theorem pulse_hit {d : Router I} {c : I} {q : Bool} {i : I} {v : V I}
    (h : Hit d c q i v) (s t : I) (b : Bool) (w z : V I) (a l : Bool)
    (hz : pulse d.p s t b q i w = z)
    (hx : (w.1 i ^^ z.1 i) = l) (hy : (w.2 i ^^ z.2 i) = l)
    (htx : markX s (q,i) (z.1,w.2) = (a,i,l)) (hty : markY s (q,i) z = (a,i,l)) :
    Hit (double d s t) (c,b) a (i,l) (pack v w) ∧
    pair (pack v w) (i,l) = pack (pair v i) z := by
  subst z
  obtain ⟨h1,h2⟩ := pulse_motion d.p s t b q i v w l l hx hy
  refine ⟨?_, h2⟩
  unfold Hit
  rw [show pair (pack v w) (i,l) = _ from h2, h1]
  refine ⟨pulse_x h s t b w, pulse_y h s t b w, ?_, ?_⟩
  · dsimp only [double]; rw [base_pack, h.2.2.1, extra_pack]; exact htx
  · dsimp only [double]; rw [base_pack, h.2.2.2, extra_pack]; exact hty

end DuplexCube

open Relation Function
namespace DuplexCube

variable {I : Type} [DecidableEq I]

def bank (s : I) (b a z : Bool) : V I :=
  (fun i => if i = s then b ^^ a else z, fun i => if i = s then a else z)

theorem bank_aligned (s : I) (b a z : Bool) : Aligned s b (bank s b a z) := by
  exact ⟨by simp [bank], fun j hj => by simp [bank, hj]⟩

theorem bank_ext {w : V I} {s : I} {b a z : Bool} (h : Aligned s b w)
    (hs : w.2 s = a) (hz : ∀ j, j ≠ s → w.2 j = z) : w = bank s b a z := by
  apply Prod.ext
  · funext j
    by_cases e : j = s
    · subst j; simp [bank, h.1, hs]
    · simp [bank, e, h.2 _ e, hz _ e]
  · funext j
    by_cases e : j = s
    · subst j; simp [bank, hs]
    · simp [bank, e, hz _ e]

theorem write_aligned {s i : I} {b : Bool} {w : V I} (h : Aligned s b w) (hi : i ≠ s)
    (z : Bool) : Aligned s b (write w i z z) := by
  refine ⟨by simpa [write, hi.symm] using h.1, fun j hj => ?_⟩
  by_cases e : j = i
  · subst j; simp
  · simp [write, e, h.2 _ hj]

/-- On an arbitrary fiber the first sweep equalizes every visited nonmarker pair. -/
theorem equalize {d : Router I} {c s : I} {L : List I} {v u : V I}
    (t : I) (b : Bool) (hs : s ∉ L) (hit : Track d c false L v u) (w : V I) :
    ∃ z, Goes (double d s t) (c,b) (pack v w) (pack u z) ∧ z.2 s = w.2 s ∧
      ∀ j, w.1 j = w.2 j ∨ j ∈ L → z.1 j = z.2 j := by
  induction L generalizing v w with
  | nil =>
    rw [Track] at hit; subst u
    exact ⟨w, .refl, rfl, fun j hj => by simpa using hj⟩
  | cons i L ih =>
    rw [Track] at hit
    simp only [List.mem_cons, not_or] at hs
    have hsi : s ≠ i := hs.1
    have G := pulse_jump hit.1 s t b w
    rw [pulse_first _ _ _ _ _ hsi.symm] at G
    obtain ⟨z,hz,he,hj⟩ := ih hs.2 hit.2
      (write w i (rest d.p w i ^^ b) (rest d.p w i ^^ b))
    refine ⟨z, .head G hz, by simpa [write, hsi] using he, fun j H => hj j ?_⟩
    by_cases e : j = i
    · subst j; exact Or.inl (by simp)
    · simpa [write, e] using H

/-- The second sweep starts aligned and propagates the marker value. -/
theorem broadcast {d : Router I} {c s : I} {L : List I} {v u : V I}
    (t : I) (b a : Bool) (hs : s ∉ L) (hit : Track d c true L v u) (w : V I)
    (h : Aligned s b w) (ha : w.2 s = a) :
    ∃ z, Goes (double d s t) (c,b) (pack v w) (pack u z) ∧ Aligned s b z ∧
      ∀ j, w.2 j = a ∨ j ∈ L → z.2 j = a := by
  induction L generalizing v w with
  | nil =>
    rw [Track] at hit; subst u
    exact ⟨w, .refl, h, fun j hj => by simpa using hj⟩
  | cons i L ih =>
    rw [Track] at hit
    simp only [List.mem_cons, not_or] at hs
    have hsi : s ≠ i := hs.1
    have G := pulse_jump hit.1 s t b w
    rw [pulse_second _ _ _ _ _ hsi.symm _ h, ha] at G
    obtain ⟨z,hz,he,hj⟩ := ih hs.2 hit.2 (write w i a a)
      (write_aligned h hsi.symm a) (by simpa [write, hsi] using ha)
    refine ⟨z, .head G hz, he, fun j H => hj j ?_⟩
    by_cases e : j = i
    · subst j; exact Or.inl (by simp)
    · simpa [write, e] using H

/-- A single old lap resets every fiber to one of two states. -/
theorem reset {d : Router I} {c s : I} {P Q : List I} {r u : V I}
    (t : I) (b : Bool) (hp : Sweep s P) (hq : Sweep s Q)
    (tp : Track d c false (s :: P) r u) (tq : Track d c true (s :: Q) u r)
    (w : V I) : Goes (double d s t) (c,b) (pack r w) (pack r (bank s b (!w.2 t) (!w.2 t))) := by
  rw [Track] at tp tq
  have g := pulse_jump tp.1 s t b w
  rw [pulse_marker] at g
  simp only [Bool.false_eq_true, ite_false] at g
  obtain ⟨z,gz,he,hz⟩ := equalize t b (show s ∉ P by simp [hp.2]) tp.2
    (write w s (rest d.p w s ^^ b ^^ w.2 t) (w.2 t))
  rw [write_second] at he
  have e : rest d.p z s = false := rest_clear _ _ _ fun j hj => hz j (.inr ((hp.2 j).mpr hj))
  have g' := pulse_jump tq.1 s t b z
  rw [pulse_marker, e] at g'
  simp only [ite_true, Bool.false_xor] at g'
  rw [he] at g'
  let a := !w.2 t
  let v := write z s (b ^^ a) a
  have hv : Aligned s b v := by
    refine ⟨by simp [v], fun j hj => ?_⟩
    simpa [v, write, hj] using hz j (.inr ((hp.2 j).mpr hj))
  obtain ⟨f,gf,hf,H⟩ := broadcast t b a (show s ∉ Q by simp [hq.2]) tq.2 v hv (by simp [v])
  have ef := bank_ext hf (H s (.inl (by simp [v])))
    (fun j hj => H j (.inr ((hq.2 j).mpr hj)))
  rw [ef] at gf
  exact .head g (gz.trans (.head g' gf))

end DuplexCube

open Relation Function
namespace DuplexCube

variable {I : Type} [DecidableEq I]

/-- Phase a of the doubled circuit: values before and after a nonmarker
write, and the copy used by both banks. -/
def before (q a : Bool) : Bool := if q then false else a
def after (q a : Bool) : Bool := if q then !a else false
def which (q a : Bool) : Bool := if q then !a else a

theorem ordinary {d : Router I} {c s i : I} {v : V I} {q : Bool}
    (t : I) (b a : Bool) (hit : Hit d c q i v) (hi : i ≠ s) (w : V I)
    (h : Aligned s b w) (hs : w.2 s = which q a) (hw : w.2 i = before q a) :
    Hit (double d s t) (c,b) a (i,which q a) (pack v w) ∧
      pair (pack v w) (i,which q a) = pack (pair v i) (write w i (after q a) (after q a)) := by
  apply pulse_hit hit
  · cases q
    · rw [pulse_first _ _ _ _ _ hi, rest_aligned _ hi h, Bool.xor_self]; rfl
    · rw [pulse_second _ _ _ _ _ hi _ h, hs]; rfl
  · rw [h.2 _ hi, hw, write_first]; cases q <;> cases a <;> rfl
  · rw [hw, write_second]; cases q <;> cases a <;> rfl
  · cases q <;> simp [markX, hs, which, hi]
  · cases q <;> simp [markY, hs, which, write, hi.symm, hi]

theorem layer_track {d : Router I} {c s : I} {v u : V I} {q : Bool} {L : List I}
    (t : I) (b a : Bool) (hit : Track d c q L v u) (hn : L.Nodup) (hs : s ∉ L)
    (w : V I) (h : Aligned s b w) (he : w.2 s = which q a)
    (hu : ∀ j ∈ L, w.2 j = before q a)
    (hd : ∀ j, j ≠ s → j ∉ L → w.2 j = after q a) :
    Track (double d s t) (c,b) a (layer (which q a) L) (pack v w)
      (pack u (bank s b (which q a) (after q a))) := by
  induction L generalizing v w with
  | nil =>
    rw [Track] at hit
    have e := bank_ext h he (fun j hj => hd j hj (by simp))
    rw [hit, e]
    exact Eq.refl _
  | cons i L ih =>
    rw [Track] at hit
    simp only [List.mem_cons, not_or] at hs
    have hsi : s ≠ i := hs.1
    obtain ⟨hnot,hn⟩ := List.nodup_cons.mp hn
    obtain ⟨hh,hw⟩ := ordinary t b a hit.1 hsi.symm w h he (hu i (by simp))
    change Hit _ _ _ _ _ ∧ Track _ _ _ (layer (which q a) L) (pair _ (i,which q a)) _
    refine ⟨hh, ?_⟩
    rw [hw]
    refine ih hit.2 hn hs.2 _ (write_aligned h hsi.symm _) ?_ ?_ ?_
    · simpa [write, hsi] using he
    · intro j hj
      have ne : j ≠ i := by rintro rfl; exact hnot hj
      simpa [write, ne] using hu j (List.mem_cons_of_mem _ hj)
    · intro j hj hj'
      by_cases e : j = i
      · subst j; simp
      · simpa [write, e] using hd j hj (by simp [e,hj'])

theorem marker {d : Router I} {c s : I} {v : V I} {q : Bool}
    (t : I) (b a : Bool) (hit : Hit d c q s v) :
    let w := bank s b a (before q a)
    Hit (double d s t) (c,b) a (s,q) (pack v w) ∧
      pair (pack v w) (s,q) = pack (pair v s) (bank s b (which q a) (before q a)) := by
  let w := bank s b a (before q a)
  have hzero := rest_clear d.p w s (bank_aligned s b a (before q a)).2
  apply pulse_hit hit
  · rw [pulse_marker, hzero]
    have hz : (if q then !w.2 s else w.2 t) = which q a := by
      cases q <;> simp [w, bank, which, before]
    change write w s (false ^^ b ^^ (if q then !w.2 s else w.2 t))
      (if q then !w.2 s else w.2 t) = _
    rw [hz, Bool.false_xor]
    apply Prod.ext <;> funext j <;> by_cases e : j = s <;> simp [write, bank, w, e]
  · cases q <;> cases b <;> cases a <;> simp [bank, which]
  · cases q <;> cases a <;> simp [bank, which]
  · simp [markX, bank]
  · cases q <;> simp [markY, bank, which]

theorem half_lap {d : Router I} {c s : I} {v u : V I} {q : Bool} {L : List I}
    (t : I) (b a : Bool) (hs : Sweep s L) (hit : Track d c q (s :: L) v u) :
    Track (double d s t) (c,b) a ((s,q) :: layer (which q a) L)
      (pack v (bank s b a (before q a))) (pack u (bank s b (which q a) (after q a))) := by
  rw [Track] at hit ⊢
  obtain ⟨hh, hw⟩ := marker t b a hit.1
  refine ⟨hh, ?_⟩
  rw [hw]
  refine layer_track t b a hit.2 hs.1 (by simp [hs.2]) _ (bank_aligned _ _ _ _) ?_ ?_ ?_
  · simp [bank]
  · intro j hj; simp [bank, (hs.2 j).mp hj]
  · exact fun j hj hnot => (hnot ((hs.2 j).mpr hj)).elim

theorem lap {d : Router I} {c s : I} {P Q : List I} {r u : V I}
    (t : I) (b a : Bool) (hp : Sweep s P) (hq : Sweep s Q)
    (tp : Track d c false (s :: P) r u) (tq : Track d c true (s :: Q) u r) :
    Track (double d s t) (c,b) a ((s,false) :: longer s P Q a)
      (pack r (bank s b a a)) (pack r (bank s b (!a) (!a))) := by
  exact track_append (half_lap t b a hp tp) (half_lap t b a hq tq)

theorem double_works {d : Router I} {s : I} {P Q : List I} (h : Works d s P Q)
    (t : I) :
    Works (double d s t) (s,false) (longer s P Q false) (longer s P Q true) := by
  obtain ⟨ready,hp,hq,routes⟩ := h
  refine ⟨double_ready ready s t, longer_sweep hp hq _, longer_sweep hp hq _, ?_⟩
  rintro ⟨c,b⟩
  obtain ⟨r,u,he,tp,tq,hr⟩ := routes c
  have lap0 := lap t b false hp hq tp tq
  have lap1 := lap t b true hp hq tp tq
  refine ⟨pack r (bank s b false false), pack r (bank s b true true), ?_, lap0, lap1, ?_⟩
  · change tone (doubleParity d.p) _ = false
    rw [tone_base, base_pack, he]
  · intro v hv
    change tone (doubleParity d.p) v = false at hv
    rw [tone_base] at hv
    obtain ⟨y,hy,ey⟩ := lift_goes s t b (hr _ hv) v rfl
    have eq : y = pack r (extra y) := by rw [← ey, pack_parts]
    let w := extra y
    apply hy.trans
    rw [eq]
    apply (reset t b hp hq tp tq w).trans
    cases e : !w.2 t
    · exact .refl
    · exact track_goes lap1

end DuplexCube

open Relation
namespace DuplexCube

/-- On the square the only color routes around its four edges. -/
def square : Router Unit where
  p := ⟨fun x => x (), rfl, fun x i => by cases i; rfl⟩
  cx _ := ()
  cy _ := ()
  tx v := (v.2 (), ())
  ty v := (!v.2 (), ())

def corner (a : Bool) : V Unit := (fun _ => a, fun _ => a)

theorem corner_next (a : Bool) : pair (corner a) () = corner (!a) := by
  apply Prod.ext <;> funext j <;> cases j <;> rfl

theorem square_works : Works square () [] [] := by
  have hs : Sweep () [] := ⟨List.nodup_nil, fun i => by cases i; simp⟩
  refine ⟨fun v c => ⟨⟨(), rfl⟩, ⟨(), rfl⟩⟩, hs, hs, ?_⟩
  rintro ⟨⟩
  have tr (a : Bool) : Track square () a [()] (corner a) (corner (!a)) := by
    exact ⟨⟨rfl, rfl, rfl, by cases a <;> rfl⟩, corner_next a⟩
  refine ⟨corner false, corner true, rfl, tr false, tr true, ?_⟩
  rintro ⟨x,y⟩ e
  change (x () ^^ y ()) = false at e
  have eq : x () = y () := by
    cases ex : x () <;> cases ey : y () <;> simp_all
  have he : (x,y) = corner (y ()) := by
    apply Prod.ext <;> funext i <;> cases i
    · exact eq
    · rfl
  rw [he]
  cases y ()
  · exact .refl
  · exact track_goes (tr true)

/-- We use a type of labels, rather than arithmetic on their binary encodings. -/
theorem build (k : ℕ) : ∃ (I : Type) (_ : Fintype I) (_ : DecidableEq I),
    Fintype.card I = 2 ^ k ∧ ∃ (d : Router I) (s : I) (P Q : List I), Works d s P Q := by
  induction k with
  | zero => exact ⟨Unit, inferInstance, inferInstance, by simp, square, (), [], [], square_works⟩
  | succ k ih =>
    obtain ⟨I, fi, de, hc, d, s, P, Q, h⟩ := ih
    exact ⟨I × Bool, inferInstance, inferInstance, by simp [hc, pow_succ],
      double d s s, (s,false), _, _, double_works h s⟩

end DuplexCube

open Relation SimpleGraph Finset
open Boundless.Problems.Curated.HypercubePowerOfTwoCISTs

namespace DuplexCube

variable {I : Type} [DecidableEq I]

/-- Only the bit indicating the bank of the incoming edge is needed to
read the destination color of a vertex. -/
def color (d : Router I) (v : V I) : I := if tone d.p v then d.cx v else d.cy v

def Arc (d : Router I) (c : I) (v w : V I) : Prop :=
  (tone d.p v = false ∧ ∃ i, w = fx v i ∧ d.cx (fx v i) = c) ∨
  (tone d.p v = true ∧ ∃ i, w = fy v i ∧ d.cy (fy v i) = c)

theorem destination {d : Router I} {c : I} {v w : V I} (h : Arc d c v w) : color d w = c := by
  rcases h with ⟨e,i,rfl,h⟩ | ⟨e,i,rfl,h⟩ <;> simp [color, e, h]

theorem one_way {d : Router I} {c a : I} {v w : V I} (h : Arc d c v w) (g : Arc d a w v) :
    False := by
  rcases h with ⟨e,i,rfl,-⟩ | ⟨e,i,rfl,-⟩
  · rcases g with ⟨f,-⟩ | ⟨-,j,hj,-⟩
    · simp [e] at f
    · have eq := congrArg (fun z : V I => z.1 i) hj
      simp [fx, fy, flipAt] at eq
  · rcases g with ⟨-,j,hj,-⟩ | ⟨f,-⟩
    · have eq := congrArg (fun z : V I => z.2 i) hj
      simp [fx, fy, flipAt] at eq
    · simp [e] at f

theorem deterministic [Fintype I] {d : Router I} (h : Ready d) {c : I} {v w z : V I}
    (hw : Arc d c v w) (hz : Arc d c v z) : w = z := by
  have hx : Function.Injective (fun i => d.cx (fx v i)) :=
    Finite.injective_iff_surjective.mpr fun j => (h v j).1
  have hy : Function.Injective (fun i => d.cy (fy v i)) :=
    Finite.injective_iff_surjective.mpr fun j => (h v j).2
  rcases hw with ⟨e,i,rfl,hi⟩ | ⟨e,i,rfl,hi⟩ <;>
    rcases hz with ⟨f,j,rfl,hj⟩ | ⟨f,j,rfl,hj⟩
  · exact congrArg (fx v) (hx (hi.trans hj.symm))
  · simp [e] at f
  · simp [e] at f
  · exact congrArg (fy v) (hy (hi.trans hj.symm))

/-- The undirected routing graph on any equivalent representation of the vertices. -/
def roads {W : Type} (e : W ≃ V I) (d : Router I) (c : I) : SimpleGraph W :=
  SimpleGraph.fromRel fun x y => Arc d c (e x) (e y)

variable {W : Type}

theorem arc_path (e : W ≃ V I) {d : Router I} {c : I} {v w : V I} (h : Arc d c v w) :
    (roads e d c).Reachable (e.symm v) (e.symm w) := by
  apply SimpleGraph.Adj.reachable
  rw [roads, SimpleGraph.fromRel_adj, e.apply_symm_apply, e.apply_symm_apply]
  refine ⟨fun he => ?_, Or.inl h⟩
  have := e.symm.injective he
  subst w
  exact one_way h h

theorem route_path (e : W ≃ V I) {d : Router I} {c : I} {v w : V I}
    (he : tone d.p v = false) (h : Goes d c v w) :
    (roads e d c).Reachable (e.symm v) (e.symm w) := by
  induction h using ReflTransGen.head_induction_on with
  | refl => exact Reachable.refl _
  | @head a z hj _ ih =>
    obtain ⟨i,j,hx,hy,rfl⟩ := hj
    have g1 : Arc d c a (fx a i) := .inl ⟨he, i, rfl, hx⟩
    have g2 : Arc d c (fx a i) (fy (fx a i) j) := .inr ⟨by simp [he], j, rfl, hy⟩
    exact (arc_path e g1).trans ((arc_path e g2).trans (ih (by simp [he])))

theorem roads_connected (e : W ≃ V I) {d : Router I} {s : I} {P Q : List I}
    (h : Works d s P Q) (c : I) : (roads e d c).Connected := by
  obtain ⟨r, -, -, -, -, hr⟩ := h.2.2.2 c
  have all (v : V I) : (roads e d c).Reachable (e.symm v) (e.symm r) := by
    cases hv : tone d.p v with
    | false => exact route_path e hv (hr v hv)
    | true =>
      obtain ⟨j,hj⟩ := (h.1 v c).2
      have f : Arc d c v (fy v j) := .inr ⟨hv,j,rfl,hj⟩
      have he : tone d.p (fy v j) = false := by simp [hv]
      exact (arc_path e f).trans (route_path e he (hr _ he))
  let _ : Nonempty W := ⟨e.symm r⟩
  refine ⟨fun x y => ?_⟩
  simpa using (all (e x)).trans (all (e y)).symm

theorem roads_separate (e : W ≃ V I) {d : Router I} {c a : I} {x y : W}
    (h : (roads e d c).Adj x y) (g : (roads e d a).Adj x y) : c = a := by
  rcases ((SimpleGraph.fromRel_adj _ _ _).mp h).2 with f | f <;>
    rcases ((SimpleGraph.fromRel_adj _ _ _).mp g).2 with k | k
  · exact (destination f).symm.trans (destination k)
  · exact (one_way f k).elim
  · exact (one_way f k).elim
  · exact (destination f).symm.trans (destination k)

theorem internal_color [Fintype W] [Fintype I] (e : W ≃ V I) {d : Router I} (hd : Ready d)
    {c : I} {T : SimpleGraph W} (hle : T ≤ roads e d c) (x : W) (hx : 2 ≤ deg T x) :
    color d (e x) = c := by
  classical
  by_contra ne
  have arc (y : W) (hy : T.Adj x y) : Arc d c (e x) (e y) := by
    rcases ((SimpleGraph.fromRel_adj _ _ _).mp (hle hy)).2 with f | f
    · exact f
    · exact (ne (destination f)).elim
  have small : deg T x ≤ 1 := by
    unfold deg
    apply Finset.card_le_one.mpr
    intro u hu v hv
    exact e.injective (deterministic hd (arc u (mem_filter.mp hu).2) (arc v (mem_filter.mp hv).2))
  omega

variable {n : ℕ}

omit [DecidableEq I] in
def chart (e : Fin n ≃ I ⊕ I) : Bits (Fin n) ≃ V I :=
  (e.arrowCongr (Equiv.refl Bool)).trans (Equiv.sumArrowEquivProdArrow I I Bool)

theorem flat_x (e : Fin n ≃ I ⊕ I) (v : V I) (i : I) :
    (chart e).symm (fx v i) = flipAt ((chart e).symm v) (e.symm (.inl i)) := by
  funext j
  change Sum.elim (flipAt v.1 i) v.2 (e j) =
    if j = e.symm (.inl i) then !(Sum.elim v.1 v.2 (e j)) else Sum.elim v.1 v.2 (e j)
  simp only [show j = e.symm (.inl i) ↔ e j = .inl i from e.eq_symm_apply]
  cases e j <;> simp [flipAt]

theorem flat_y (e : Fin n ≃ I ⊕ I) (v : V I) (i : I) :
    (chart e).symm (fy v i) = flipAt ((chart e).symm v) (e.symm (.inr i)) := by
  funext j
  change Sum.elim v.1 (flipAt v.2 i) (e j) =
    if j = e.symm (.inr i) then !(Sum.elim v.1 v.2 (e j)) else Sum.elim v.1 v.2 (e j)
  simp only [show j = e.symm (.inr i) ↔ e j = .inr i from e.eq_symm_apply]
  cases e j <;> simp [flipAt]

theorem flip_adj (v : Bits (Fin n)) (i : Fin n) : (hypercube n).Adj v (flipAt v i) := by
  change hammingDist v (flipAt v i) = 1
  rw [hammingDist, Finset.card_eq_one]
  refine ⟨i, ?_⟩
  ext j
  by_cases e : j = i <;> simp [flipAt, e]

theorem roads_sub (e : Fin n ≃ I ⊕ I) (d : Router I) (c : I) :
    roads (chart e) d c ≤ hypercube n := by
  have forward (x y) (a : Arc d c (chart e x) (chart e y)) : (hypercube n).Adj x y := by
    rcases a with ⟨-,i,h,-⟩ | ⟨-,i,h,-⟩
    · have f := congrArg (chart e).symm h
      rw [Equiv.symm_apply_apply, flat_x, Equiv.symm_apply_apply] at f
      rw [f]; exact flip_adj _ _
    · have f := congrArg (chart e).symm h
      rw [Equiv.symm_apply_apply, flat_y, Equiv.symm_apply_apply] at f
      rw [f]; exact flip_adj _ _
  intro x y h
  rcases ((SimpleGraph.fromRel_adj _ _ _).mp h).2 with a | a
  · exact forward _ _ a
  · exact (forward _ _ a).symm

theorem spanning [Fintype I] {k : ℕ} (e : Fin n ≃ I ⊕ I) (f : Fin k ≃ I)
    {d : Router I} {s : I} {P Q : List I} (h : Works d s P Q) :
    ∃ T, AreCISTs (hypercube n) k T := by
  have trees (i : Fin k) := (roads_connected (chart e) h (f i)).exists_isTree_le
  choose T hle ht using trees
  refine ⟨T, fun i => ⟨le_trans (hle i) (roads_sub e _ _), ht i⟩, ?_, ?_⟩
  · intro i j hij x y hh
    exact hij (f.injective (roads_separate _ (hle i hh.1) (hle j hh.2)))
  · intro x i j hi hj
    apply f.injective
    exact (internal_color _ h.1 (hle i) x hi).symm.trans (internal_color _ h.1 (hle j) x hj)

end DuplexCube

open DuplexCube

theorem BR.solution : Boundless.Problems.Curated.HypercubePowerOfTwoCISTs.Goal := by
  intro r hr
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show r ≠ 0 by omega)
  obtain ⟨I, fi, de, hc, d, s, P, Q, h⟩ := build m
  have hn : Fintype.card (Fin (2 ^ (m + 1))) = Fintype.card (I ⊕ I) := by
    simp [hc, pow_succ, mul_two]
  have hk : Fintype.card (Fin (2 ^ (m + 1) / 2)) = Fintype.card I := by
    simp [hc, pow_succ]
  exact spanning (Fintype.equivOfCardEq hn) (Fintype.equivOfCardEq hk) h
