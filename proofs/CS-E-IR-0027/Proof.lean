import Boundless.Problems.Curated.DistinctSquaresSqrtDeficit
import Mathlib.Data.List.Infix
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Nat.Find
import Mathlib.Data.Nat.ModEq
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Data.Int.GCD
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace DSq

/-- The window of length `m` of `f` starting at `x`. -/
def win (f : ℕ → Bool) (x m : ℕ) : List Bool := (List.range m).map (fun k => f (x + k))

/-- `f` has period `q` on `[x, y)`. -/
def Per (f : ℕ → Bool) (q x y : ℕ) : Prop := ∀ t, x ≤ t → t + q < y → f t = f (t + q)

@[simp] theorem length_win (f : ℕ → Bool) (x m : ℕ) : (win f x m).length = m := by
  simp [win]

@[simp] theorem getElem_win (f : ℕ → Bool) (x m k : ℕ) (h : k < (win f x m).length) :
    (win f x m)[k] = f (x + k) := by
  simp [win]

theorem win_eq_iff {f g : ℕ → Bool} {x y m : ℕ} :
    win f x m = win g y m ↔ ∀ k < m, f (x + k) = g (y + k) := by
  constructor
  · intro h k hk
    have h1 := getElem_win f x m k (by simpa using hk)
    have h2 := getElem_win g y m k (by simpa using hk)
    rw [← h1, ← h2]
    exact List.getElem_of_eq h _
  · intro h
    apply List.ext_getElem (by simp)
    intro k h1 h2
    simp only [getElem_win]
    exact h k (by simpa using h1)

theorem win_add (f : ℕ → Bool) (x m₁ m₂ : ℕ) :
    win f x (m₁ + m₂) = win f x m₁ ++ win f (x + m₁) m₂ := by
  apply List.ext_getElem (by simp)
  intro k h1 h2
  simp only [getElem_win, List.getElem_append]
  split_ifs with h
  · simp
  · congr 1
    simp only [length_win] at *
    omega

theorem take_win (f : ℕ → Bool) (x m k : ℕ) (hk : k ≤ m) :
    (win f x m).take k = win f x k := by
  apply List.ext_getElem (by simp; omega)
  intro i h1 h2
  simp

theorem drop_win (f : ℕ → Bool) (x m k : ℕ) :
    (win f x m).drop k = win f (x + k) (m - k) := by
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp only [List.getElem_drop, getElem_win]
  congr 1
  omega

/-- A window inside a window. -/
theorem win_infix (f : ℕ → Bool) (x m o k : ℕ) (h : o + k ≤ m) :
    win f (x + o) k <:+: win f x m := by
  have e : m = o + (k + (m - o - k)) := by omega
  rw [e, win_add, win_add]
  exact ⟨win f x o, win f (x + o + k) (m - o - k), by simp [Nat.add_assoc]⟩

/-! ### Periods -/

theorem Per.mono {f : ℕ → Bool} {q x y x' y' : ℕ} (h : Per f q x y) (hx : x ≤ x') (hy : y' ≤ y) :
    Per f q x' y' := fun t ht1 ht2 => h t (by omega) (by omega)

/-- Gluing two periodic intervals overlapping in at least `q` positions. -/
theorem Per.glue {f : ℕ → Bool} {q x y x' y' : ℕ} (h1 : Per f q x y) (h2 : Per f q x' y')
    (_hxx : x ≤ x') (_hyy : y ≤ y') (hov : x' + q ≤ y) : Per f q x y' := by
  intro t ht1 ht2
  by_cases h : t + q < y
  · exact h1 t ht1 h
  · exact h2 t (by omega) ht2

/-- Period `q` on `[x,y)` gives `f t = f (t + k q)`. -/
theorem Per.iter {f : ℕ → Bool} {q x y : ℕ} (h : Per f q x y) :
    ∀ k t, x ≤ t → t + k * q < y → f t = f (t + k * q)
  | 0, t, _, _ => by simp
  | k + 1, t, h1, h2 => by
    have hkq : k * q ≤ (k + 1) * q := Nat.mul_le_mul_right _ (by omega)
    rw [Per.iter h k t h1 (by omega)]
    have := h (t + k * q) (by omega) (by rw [Nat.succ_mul] at h2; omega)
    rw [this, Nat.succ_mul, Nat.add_assoc]

theorem Per.mul {f : ℕ → Bool} {q x y : ℕ} (h : Per f q x y) (k : ℕ) : Per f (k * q) x y :=
  fun t h1 h2 => h.iter k t h1 h2

theorem Per.of_dvd {f : ℕ → Bool} {q q' x y : ℕ} (h : Per f q x y) (hd : q ∣ q') :
    Per f q' x y := by
  obtain ⟨k, rfl⟩ := hd
  rw [Nat.mul_comm]
  exact h.mul k

/-- Shifting: period `q` lets us move backwards as well. -/
theorem Per.back {f : ℕ → Bool} {q x y : ℕ} (h : Per f q x y) (t : ℕ) (h1 : x + q ≤ t)
    (h2 : t < y) : f t = f (t - q) := by
  have := h (t - q) (by omega) (by omega)
  rw [this]
  congr 1
  omega

/-- Weak Fine–Wilf: periods `a, b` on an interval of length `≥ a + b` give period `gcd a b`. -/
theorem fine_wilf (f : ℕ → Bool) (x L : ℕ) :
    ∀ n a b, a + b ≤ n → 0 < a → 0 < b → a + b ≤ L → Per f a x (x + L) → Per f b x (x + L) →
      Per f (Nat.gcd a b) x (x + L) := by
  intro n
  induction n with
  | zero => intro a b h ha; omega
  | succ n ih =>
    intro a b hn ha hb hL pa pb
    rcases lt_trichotomy a b with hab | hab | hab
    · -- period b - a
      have pba : Per f (b - a) x (x + L) := by
        intro t h1 h2
        by_cases h3 : t + b < x + L
        · rw [pb t h1 h3]
          have := pa (t + (b - a)) (by omega) (by omega)
          rw [this]; congr 1; omega
        · have e1 := pa.back t (by omega) (by omega)
          have e2 := pb (t - a) (by omega) (by omega)
          rw [e1, e2]; congr 1; omega
      have := ih a (b - a) (by omega) ha (by omega) (by omega) pa pba
      rwa [Nat.gcd_sub_self_right hab.le] at this
    · subst hab; simpa using pa
    · have pab : Per f (a - b) x (x + L) := by
        intro t h1 h2
        by_cases h3 : t + a < x + L
        · rw [pa t h1 h3]
          have := pb (t + (a - b)) (by omega) (by omega)
          rw [this]; congr 1; omega
        · have e1 := pb.back t (by omega) (by omega)
          have e2 := pa (t - b) (by omega) (by omega)
          rw [e1, e2]; congr 1; omega
      have := ih (a - b) b (by omega) (by omega) hb (by omega) pab pb
      rwa [Nat.gcd_comm, Nat.gcd_sub_self_right hab.le, Nat.gcd_comm] at this

/-! ### Lists as functions, periodic extensions -/

/-- Letters of a list as a function (default `false`). -/
def wf (x : List Bool) (i : ℕ) : Bool := x.getD i false

theorem wf_of_lt (x : List Bool) (i : ℕ) (h : i < x.length) : wf x i = x[i] := by
  simp [wf, List.getD_eq_getElem?_getD, h]

theorem wf_win (f : ℕ → Bool) (x m i : ℕ) (h : i < m) : wf (win f x m) i = f (x + i) := by
  rw [wf_of_lt _ _ (by simpa using h), getElem_win]

theorem list_ext_wf {x y : List Bool} (hl : x.length = y.length)
    (h : ∀ i < x.length, wf x i = wf y i) : x = y := by
  apply List.ext_getElem hl
  intro i h1 h2
  rw [← wf_of_lt _ _ h1, ← wf_of_lt _ _ h2]
  exact h i h1

theorem eq_win_wf (x : List Bool) : win (wf x) 0 x.length = x := by
  apply list_ext_wf (by simp)
  intro i hi
  simp only [length_win] at hi
  rw [wf_win _ _ _ _ hi, Nat.zero_add]

theorem win_ext {f g : ℕ → Bool} {x y m : ℕ} (h : ∀ k < m, f (x + k) = g (y + k)) :
    win f x m = win g y m := win_eq_iff.2 h

/-- The periodic extension `p^ω`. -/
def pw (p : List Bool) (t : ℕ) : Bool := wf p (t % p.length)

theorem pw_mod (p : List Bool) (t : ℕ) : pw p (t % p.length) = pw p t := by
  simp [pw]

theorem pw_add_mul (p : List Bool) (t k : ℕ) : pw p (t + k * p.length) = pw p t := by
  simp [pw]

theorem pw_add_len (p : List Bool) (t : ℕ) : pw p (t + p.length) = pw p t := by
  simpa using pw_add_mul p t 1

theorem pw_of_lt (p : List Bool) (t : ℕ) (h : t < p.length) : pw p t = wf p t := by
  simp [pw, Nat.mod_eq_of_lt h]

theorem win_pw_mod (p : List Bool) (x m : ℕ) : win (pw p) (x % p.length) m = win (pw p) x m := by
  apply win_ext
  intro k _
  rw [← pw_mod p (x % p.length + k), ← pw_mod p (x + k), Nat.add_mod, Nat.mod_mod,
    ← Nat.add_mod]

theorem win_pw_zero (p : List Bool) : win (pw p) 0 p.length = p := by
  conv_rhs => rw [← eq_win_wf p]
  apply win_ext
  intro k hk
  simp [pw_of_lt p _ (by omega)]

theorem per_pw (p : List Bool) (x y : ℕ) : Per (pw p) p.length x y :=
  fun t _ _ => (pw_add_len p t).symm

end DSq

namespace DSq

/-! Lexicographic order on binary words, phrased through letter functions. -/

/-- `x` is a proper prefix of `y`. -/
def PPre (x y : List Bool) : Prop := x.length < y.length ∧ ∀ i < x.length, wf x i = wf y i

/-- First difference of `x` and `y` at position `k`, with `x` smaller there. -/
def Mis (x y : List Bool) : Prop :=
  ∃ k, k < x.length ∧ k < y.length ∧ (∀ i < k, wf x i = wf y i) ∧ wf x k = false ∧ wf y k = true

/-- Strict lexicographic order. -/
def llt (x y : List Bool) : Prop := PPre x y ∨ Mis x y

theorem wf_drop (x : List Bool) (k i : ℕ) : wf (x.drop k) i = wf x (k + i) := by
  simp [wf, List.getD_eq_getElem?_getD]

theorem wf_take (x : List Bool) (k i : ℕ) (h : i < k) : wf (x.take k) i = wf x i := by
  simp [wf, List.getD_eq_getElem?_getD, h]

theorem mis_irrefl (x : List Bool) : ¬ Mis x x := by
  rintro ⟨k, -, -, -, h1, h2⟩
  rw [h1] at h2
  exact Bool.false_ne_true h2

theorem ppre_irrefl (x : List Bool) : ¬ PPre x x := fun h => lt_irrefl _ h.1

theorem llt_irrefl (x : List Bool) : ¬ llt x x := by
  rintro (h | h)
  · exact ppre_irrefl x h
  · exact mis_irrefl x h

theorem llt_trans {x y z : List Bool} (h1 : llt x y) (h2 : llt y z) : llt x z := by
  rcases h1 with ⟨l1, e1⟩ | ⟨k, hk1, hk2, e1, f1, t1⟩ <;>
    rcases h2 with ⟨l2, e2⟩ | ⟨k', hk1', hk2', e2, f2, t2⟩
  · exact Or.inl ⟨by omega, fun i hi => (e1 i hi).trans (e2 i (by omega))⟩
  · by_cases hk : k' < x.length
    · refine Or.inr ⟨k', hk, hk2', fun i hi => (e1 i (by omega)).trans (e2 i hi), ?_, t2⟩
      rw [e1 k' hk]; exact f2
    · exact Or.inl ⟨by omega, fun i hi => (e1 i hi).trans (e2 i (by omega))⟩
  · refine Or.inr ⟨k, hk1, by omega, fun i hi => (e1 i hi).trans (e2 i (by omega)), f1, ?_⟩
    rw [← e2 k hk2]; exact t1
  · rcases lt_trichotomy k k' with h | rfl | h
    · refine Or.inr ⟨k, hk1, by omega, fun i hi => (e1 i hi).trans (e2 i (by omega)), f1, ?_⟩
      rw [← e2 k h]; exact t1
    · rw [f2] at t1; exact absurd t1 Bool.false_ne_true
    · refine Or.inr ⟨k', by omega, hk2', fun i hi => (e1 i (by omega)).trans (e2 i hi), ?_, t2⟩
      rw [e1 k' h]; exact f2

theorem llt_asymm {x y : List Bool} (h1 : llt x y) (h2 : llt y x) : False :=
  llt_irrefl x (llt_trans h1 h2)

theorem llt_ne {x y : List Bool} (h : llt x y) : x ≠ y := by
  rintro rfl; exact llt_irrefl x h

open Classical in
theorem llt_trichotomy (x y : List Bool) : llt x y ∨ x = y ∨ llt y x := by
  by_cases hex : ∃ i, i < x.length ∧ i < y.length ∧ wf x i ≠ wf y i
  · have hk := Nat.find_spec hex
    have hmin : ∀ i < Nat.find hex, wf x i = wf y i := by
      intro i hi
      have := Nat.find_min hex hi
      by_contra hne
      exact this ⟨by omega, by omega, hne⟩
    obtain ⟨h1, h2, h3⟩ := hk
    cases hx : wf x (Nat.find hex) <;> cases hy : wf y (Nat.find hex) <;> rw [hx, hy] at h3
    · exact absurd rfl h3
    · exact Or.inl (Or.inr ⟨_, h1, h2, hmin, hx, hy⟩)
    · exact Or.inr (Or.inr (Or.inr ⟨_, h2, h1, fun i hi => (hmin i hi).symm, hy, hx⟩))
    · exact absurd rfl h3
  · simp only [not_exists, not_and, ne_eq, not_not] at hex
    rcases lt_trichotomy x.length y.length with h | h | h
    · exact Or.inl (Or.inl ⟨h, fun i hi => hex i hi (by omega)⟩)
    · exact Or.inr (Or.inl (list_ext_wf h fun i hi => hex i hi (by omega)))
    · exact Or.inr (Or.inr (Or.inl ⟨h, fun i hi => (hex i (by omega) hi).symm⟩))

/-- If `x < y` and `y` is not longer, the comparison is a mismatch. -/
theorem mis_of_llt {x y : List Bool} (h : llt x y) (hl : y.length ≤ x.length) : Mis x y := by
  rcases h with h | h
  · exact absurd h.1 (by omega)
  · exact h

/-- A mismatch survives changing the words beyond the mismatch position. -/
theorem mis_congr {x y x' y' : List Bool} (h : Mis x y) (hx : x.length ≤ x'.length)
    (hy : y.length ≤ y'.length) (ex : ∀ i < x.length, wf x' i = wf x i)
    (ey : ∀ i < y.length, wf y' i = wf y i) : Mis x' y' := by
  obtain ⟨k, h1, h2, e, f, t⟩ := h
  refine ⟨k, by omega, by omega, fun i hi => ?_, by rw [ex k h1]; exact f, by rw [ey k h2]; exact t⟩
  rw [ex i (by omega), ey i (by omega)]; exact e i hi

/-- Truncating both sides to a common length. -/
theorem llt_take {x y : List Bool} (h : llt x y ∨ x = y) (t : ℕ) (hx : t ≤ x.length)
    (hy : t ≤ y.length) : llt (x.take t) (y.take t) ∨ x.take t = y.take t := by
  rcases h with (⟨l, e⟩ | ⟨k, h1, h2, e, f, tt⟩) | rfl
  · right
    apply list_ext_wf (by simp; omega)
    intro i hi
    simp at hi
    rw [wf_take _ _ _ hi.1, wf_take _ _ _ hi.1]
    exact e i hi.2
  · by_cases hk : k < t
    · left; right
      refine ⟨k, by simp; omega, by simp; omega, fun i hi => ?_, ?_, ?_⟩
      · rw [wf_take _ _ _ (by omega), wf_take _ _ _ (by omega)]; exact e i hi
      · rw [wf_take _ _ _ hk]; exact f
      · rw [wf_take _ _ _ hk]; exact tt
    · right
      apply list_ext_wf (by simp; omega)
      intro i hi
      simp at hi
      rw [wf_take _ _ _ hi.1, wf_take _ _ _ hi.1]
      exact e i (by omega)
  · exact Or.inr rfl

end DSq

namespace DSq

/-- Rotation by `k`, as a window of the periodic extension. -/
def rot (x : List Bool) (k : ℕ) : List Bool := win (pw x) k x.length

/-- Lyndon word: nonempty and strictly smaller than each nonempty proper suffix. -/
def Lyn (x : List Bool) : Prop := x ≠ [] ∧ ∀ k, 0 < k → k < x.length → llt x (x.drop k)

/-- Primitive: no nontrivial rotation fixes the word. -/
def Prim (x : List Bool) : Prop := x ≠ [] ∧ ∀ k, 0 < k → k < x.length → rot x k ≠ x

@[simp] theorem length_rot (x : List Bool) (k : ℕ) : (rot x k).length = x.length := by
  simp [rot]

theorem wf_rot (x : List Bool) (k i : ℕ) (h : i < x.length) : wf (rot x k) i = pw x (k + i) :=
  wf_win _ _ _ _ h

theorem pw_congr (p : List Bool) {a b : ℕ} (h : a % p.length = b % p.length) : pw p a = pw p b := by
  rw [← pw_mod p a, h, pw_mod]

theorem length_pos_of_ne {x : List Bool} (h : x ≠ []) : 0 < x.length :=
  List.length_pos_iff.2 h

theorem pw_rot (x : List Bool) (hx : x ≠ []) (k t : ℕ) : pw (rot x k) t = pw x (k + t) := by
  have hl := length_pos_of_ne hx
  show wf (rot x k) (t % (rot x k).length) = _
  rw [length_rot, wf_rot _ _ _ (Nat.mod_lt _ hl)]
  apply pw_congr
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]

theorem rot_rot (x : List Bool) (hx : x ≠ []) (k j : ℕ) : rot (rot x k) j = rot x (k + j) := by
  show win (pw (rot x k)) j (rot x k).length = win (pw x) (k + j) x.length
  rw [length_rot]
  apply win_ext
  intro i _
  rw [pw_rot x hx, Nat.add_assoc]

theorem rot_zero (x : List Bool) : rot x 0 = x := win_pw_zero x

theorem rot_mod (x : List Bool) (k : ℕ) : rot x (k % x.length) = rot x k := win_pw_mod x k _

theorem rot_len (x : List Bool) : rot x x.length = x := by
  rw [← rot_mod, Nat.mod_self, rot_zero]

theorem Lyn.ne_nil {x : List Bool} (h : Lyn x) : x ≠ [] := h.1

theorem Lyn.mis_drop {x : List Bool} (h : Lyn x) {k : ℕ} (hk0 : 0 < k) (hk : k < x.length) :
    Mis x (x.drop k) :=
  mis_of_llt (h.2 k hk0 hk) (by simp)

theorem Lyn.mis_rot {x : List Bool} (h : Lyn x) {k : ℕ} (hk0 : 0 < k) (hk : k < x.length) :
    Mis x (rot x k) := by
  refine mis_congr (h.mis_drop hk0 hk) le_rfl (by simp) (fun i _ => rfl) (fun i hi => ?_)
  simp at hi
  rw [wf_rot _ _ _ (by omega), wf_drop, pw_of_lt _ _ (by omega)]

theorem Lyn.llt_rot {x : List Bool} (h : Lyn x) (k : ℕ) :
    llt x (rot x k) ∨ x = rot x k := by
  have hl := length_pos_of_ne h.ne_nil
  rw [← rot_mod]
  by_cases h0 : k % x.length = 0
  · rw [h0, rot_zero]; exact Or.inr rfl
  · exact Or.inl (Or.inr (h.mis_rot (by omega) (Nat.mod_lt _ hl)))

theorem Lyn.prim {x : List Bool} (h : Lyn x) : Prim x := by
  refine ⟨h.ne_nil, fun k hk0 hk he => ?_⟩
  have := h.mis_rot hk0 hk
  rw [he] at this
  exact mis_irrefl x this

/-- A Lyndon word has no period smaller than its length (it is unbordered). -/
theorem Lyn.no_period {x : List Bool} (h : Lyn x) {q : ℕ} (hq0 : 0 < q) (hq : q < x.length)
    (hp : Per (wf x) q 0 x.length) : False := by
  obtain ⟨j, hj1, hj2, -, f, t⟩ := h.mis_drop hq0 hq
  simp at hj2
  rw [wf_drop] at t
  have := hp j (Nat.zero_le _) (by omega)
  rw [f, Nat.add_comm, t] at this
  exact Bool.false_ne_true this

/-- Two Lyndon words that are rotations of each other are equal. -/
theorem Lyn.eq_of_rot {x y : List Bool} (hx : Lyn x) (hy : Lyn y) (k : ℕ) (h : y = rot x k) :
    x = y := by
  have hl := length_pos_of_ne hx.ne_nil
  rw [← rot_mod] at h
  set k' := k % x.length with hk'
  have hk'l : k' < x.length := Nat.mod_lt _ hl
  by_cases h0 : k' = 0
  · rw [h, h0, rot_zero]
  · exfalso
    have h1 : llt x y := by rw [h]; exact Or.inr (hx.mis_rot (by omega) hk'l)
    have hyl : y.length = x.length := by rw [h, length_rot]
    have h2 : x = rot y (x.length - k') := by
      rw [h, rot_rot x hx.ne_nil, show k' + (x.length - k') = x.length by omega, rot_len]
    have h3 : llt y x := by
      rw [h2]; exact Or.inr (hy.mis_rot (by omega) (by omega))
    exact llt_asymm h1 h3

/-! ### Lemma 5 of Li–Song: short Lyndon factors of `s^ω` are factors of `s`. -/

theorem lyn_factor {r s : List Bool} (hr : Lyn r) (hs : Lyn s) (hl : r.length < s.length)
    (x : ℕ) (hx : r = win (pw s) x r.length) :
    ∃ y, y + r.length ≤ s.length ∧ r = win (wf s) y r.length := by
  have hsl := length_pos_of_ne hs.ne_nil
  have hrl := length_pos_of_ne hr.ne_nil
  rw [← win_pw_mod] at hx
  set x' := x % s.length with hx'
  have hx's : x' < s.length := Nat.mod_lt _ hsl
  by_cases hc : x' + r.length ≤ s.length
  · refine ⟨x', hc, ?_⟩
    conv_lhs => rw [hx]
    conv_rhs => rw [hx, length_win]
    apply win_ext
    intro k hk
    rw [pw_of_lt _ _ (by omega)]
  · exfalso
    have hr' : ∀ i < r.length, wf r i = pw s (x' + i) := by
      intro i hi
      conv_lhs => rw [hx]
      rw [wf_win _ _ _ _ hi]
    have h1 : llt s (s.drop x') := Or.inr (hs.mis_drop (by omega) hx's)
    have h2 : llt (s.drop x') r := by
      refine Or.inl ⟨by simp; omega, fun i hi => ?_⟩
      simp at hi
      rw [wf_drop, hr' i (by omega), pw_of_lt _ _ (by omega)]
    have h3 : llt r (r.drop (s.length - x')) := Or.inr (hr.mis_drop (by omega) (by omega))
    have h4 : llt (r.drop (s.length - x')) s := by
      refine Or.inl ⟨by simp; omega, fun i hi => ?_⟩
      simp at hi
      rw [wf_drop, hr' _ (by omega), ← pw_of_lt _ _ (by omega)]
      apply pw_congr
      rw [show x' + (s.length - x' + i) = i + 1 * s.length by omega, Nat.add_mul_mod_self_right]
    exact llt_irrefl s (llt_trans h1 (llt_trans h2 (llt_trans h3 h4)))

/-! ### Lemma 4 of Li–Song: least edges. -/

/-- If the window of length `m` of `r^ω` at `0` is a window of `s^ω`, then `|r| ≤ |s|`, with
equality only if `r = s`. -/
theorem least_edge {r s : List Bool} (hr : Lyn r) (hs : Lyn s) {m : ℕ} (hrm : r.length ≤ m)
    (hsm : s.length ≤ m) (x : ℕ) (h : win (pw r) 0 m = win (pw s) x m) :
    r.length ≤ s.length ∧ (r.length = s.length → r = s) := by
  have hsl := length_pos_of_ne hs.ne_nil
  have e : ∀ k < m, pw r k = pw s (x + k) := by
    intro k hk; have := (win_eq_iff.1 h) k hk; simpa using this
  refine ⟨?_, fun hl => ?_⟩
  · by_contra hlt
    push Not at hlt
    apply hr.no_period hsl hlt
    intro t _ ht
    rw [← pw_of_lt _ _ (by omega), ← pw_of_lt _ _ ht, e t (by omega), e _ (by omega),
      ← Nat.add_assoc, pw_add_len]
  · have : r = rot s x := by
      unfold rot
      rw [← hl]
      conv_lhs => rw [← win_pw_zero r]
      apply win_ext
      intro k hk
      rw [Nat.zero_add]
      exact e k (by omega)
    exact (hs.eq_of_rot hr x this).symm

theorem least_edge_inj {r s : List Bool} (hr : Lyn r) (hs : Lyn s) {m : ℕ} (hrm : r.length ≤ m)
    (hsm : s.length ≤ m) (h : win (pw r) 0 m = win (pw s) 0 m) : r = s :=
  (least_edge hr hs hrm hsm 0 h).2
    (le_antisymm (least_edge hr hs hrm hsm 0 h).1 (least_edge hs hr hsm hrm 0 h.symm).1)

/-- Windows of length `m ≥ |r|` at distinct phases are distinct. -/
theorem win_phase_inj {r : List Bool} (hr : Prim r) {m x : ℕ} (hrm : r.length ≤ m)
    (hx : x < r.length) (h : win (pw r) x m = win (pw r) 0 m) : x = 0 := by
  by_contra h0
  apply hr.2 x (by omega) hx
  unfold rot
  conv_rhs => rw [← win_pw_zero r]
  apply win_ext
  intro k hk
  exact (win_eq_iff.1 h) k (by omega)

end DSq

namespace DSq

theorem pw_modeq (p : List Bool) {a b : ℕ} (h : a ≡ b [MOD p.length]) : pw p a = pw p b :=
  pw_congr p h

/-- Lemma 7 of Li–Song.  `P = v[0,H)` occurs in `v` only at `0`, `S = v[|v|-K,|v|)` only at
`|v|-K`; then `SP` is not a factor of `R^ω` for any shorter Lyndon factor `R` of `v`. -/
theorem lemma7 {v R : List Bool} (hv : Lyn v) (hR : Lyn R) {H K : ℕ} (_hH : 0 < H) (_hK : 0 < K)
    (hHv : H ≤ v.length) (hKv : K ≤ v.length)
    (hP : ∀ z, z + H ≤ v.length → (∀ k < H, wf v (z + k) = wf v k) → z = 0)
    (hS : ∀ z, z + K ≤ v.length →
      (∀ k < K, wf v (z + k) = wf v (v.length - K + k)) → z = v.length - K)
    (hRl : R.length < v.length) (z : ℕ) (hz : z + R.length ≤ v.length)
    (hRz : ∀ k < R.length, wf R k = wf v (z + k))
    (x : ℕ) (hxS : ∀ k < K, pw R (x + k) = wf v (v.length - K + k))
    (hxP : ∀ k < H, pw R (x + K + k) = wf v k) : False := by
  set r := R.length with hr
  have hr0 : 0 < r := length_pos_of_ne hR.ne_nil
  set y := x + K with hy
  set t := min H r with ht
  -- Step 1: `v` and `R` agree on their first `t` letters.
  have step1 : ∀ k < t, wf v k = wf R k := by
    have A : llt (v.take t) (R.take t) ∨ v.take t = R.take t := by
      have h0 : llt v (v.drop z) ∨ v = v.drop z := by
        by_cases hz0 : z = 0
        · right; rw [hz0, List.drop_zero]
        · left; exact hv.2 z (by omega) (by omega)
      have := llt_take h0 t (by omega) (by simp; omega)
      have e : (v.drop z).take t = R.take t := by
        apply list_ext_wf (by simp; omega)
        intro k hk
        simp at hk
        rw [wf_take _ _ _ hk.1, wf_take _ _ _ hk.1, wf_drop, hRz k (by omega)]
      rwa [e] at this
    have B : llt (R.take t) (v.take t) ∨ R.take t = v.take t := by
      have := llt_take (hR.llt_rot y) t (by omega) (by simp; omega)
      have e : (rot R y).take t = v.take t := by
        apply list_ext_wf (by simp; omega)
        intro k hk
        simp at hk
        rw [wf_take _ _ _ hk.1, wf_take _ _ _ hk.1, wf_rot _ _ _ (by omega), hxP k (by omega)]
      rwa [e] at this
    have e : v.take t = R.take t := by
      rcases A with A | A
      · rcases B with B | B
        · exact (llt_asymm A B).elim
        · exact B.symm
      · exact A
    intro k hk
    rw [← wf_take v t k hk, e, wf_take R t k hk]
  -- Step 2: `R` is a prefix of `v`.
  have step2 : ∀ k < r, wf R k = wf v k := by
    by_cases hrH : r ≤ H
    · intro k hk; exact (step1 k (by omega)).symm
    · have hz0 : z = 0 := by
        apply hP z (by omega)
        intro k hk
        rw [← hRz k (by omega), ← step1 k (by omega)]
      intro k hk
      rw [hRz k hk, hz0, Nat.zero_add]
  -- Step 3: the occurrence of `P` starts at a multiple of `r`.
  have step3 : y % r = 0 := by
    by_contra ha
    set a := y % r with ha'
    have hayr : a < r := Nat.mod_lt _ hr0
    have hyk : ∀ k < H, pw R (a + k) = wf v k := by
      intro k hk
      rw [← hxP k hk]
      apply pw_modeq
      show (a + k) % r = (x + K + k) % r
      rw [Nat.add_mod, ha', Nat.mod_mod, ← Nat.add_mod]
    by_cases hrH : r ≤ H
    · apply hR.prim.2 a (by omega) hayr
      apply list_ext_wf (by simp)
      intro k hk
      simp at hk
      rw [wf_rot _ _ _ hk, hyk k (by omega), step2 k hk]
    · by_cases haH : a + H ≤ r
      · have := hP a (by omega) (fun k hk => by
          rw [← step2 _ (by omega), ← pw_of_lt _ _ (by omega), hyk k hk])
        omega
      · apply hR.no_period (q := a) (by omega) hayr
        intro t' _ ht'
        rw [step2 t' (by omega), ← pw_of_lt _ _ ht', Nat.add_comm, hyk t' (by omega)]
  have hy0 : y ≡ 0 [MOD r] := step3
  -- Step 4: the occurrence of `S` ends at the end of a copy of `R`.
  by_cases hKr : K ≤ r
  · have := hS (r - K) (by omega) (fun k hk => by
      rw [← step2 _ (by omega), ← pw_of_lt _ _ (by omega), ← hxS k hk]
      apply pw_modeq
      apply Nat.ModEq.add_right_cancel' K
      show (r - K + k + K) % r = (x + k + K) % r
      rw [show r - K + k + K = k + 1 * r by omega, show x + k + K = y + k by omega,
        Nat.add_mul_mod_self_right, Nat.add_mod, step3, Nat.zero_add, Nat.mod_mod])
    omega
  · apply hv.no_period (q := v.length - r) (by omega) (by omega)
    intro t' _ ht'
    rw [← step2 t' (by omega), show t' + (v.length - r) = v.length - K + (K - r + t') by omega,
      ← hxS _ (by omega), ← pw_of_lt _ _ (by omega)]
    apply pw_modeq
    apply Nat.ModEq.add_right_cancel' r
    show (t' + r) % r = (x + (K - r + t') + r) % r
    rw [show x + (K - r + t') + r = y + t' by omega, Nat.add_mod y, step3, Nat.zero_add,
      Nat.mod_mod, Nat.add_mod_right]

end DSq

namespace DSq

open SimpleGraph

/-- Rauzy-type graph on all words: each word `f ∈ S` links `f.dropLast` and `f.tail`. -/
def Gr (S : Finset (List Bool)) : SimpleGraph (List Bool) :=
  SimpleGraph.fromRel (fun a b => ∃ f ∈ S, f.dropLast = a ∧ f.tail = b)

/-- The same graph restricted to a vertex set `V`. -/
def GrV (V S : Finset (List Bool)) : SimpleGraph {u // u ∈ V} :=
  SimpleGraph.fromRel (fun a b => ∃ f ∈ S, f.dropLast = a.1 ∧ f.tail = b.1)

theorem Gr_reach_edge {S : Finset (List Bool)} {f : List Bool} (hf : f ∈ S) :
    (Gr S).Reachable f.dropLast f.tail := by
  by_cases h : f.dropLast = f.tail
  · rw [h]
  · exact Adj.reachable ((fromRel_adj _ _ _).2 ⟨h, Or.inl ⟨f, hf, rfl, rfl⟩⟩)

theorem Gr_mono {S S' : Finset (List Bool)} (h : S ⊆ S') : Gr S ≤ Gr S' := by
  intro a b hab
  rw [Gr, fromRel_adj] at hab ⊢
  obtain ⟨hne, (⟨f, hf, h1, h2⟩ | ⟨f, hf, h1, h2⟩)⟩ := hab
  · exact ⟨hne, Or.inl ⟨f, h hf, h1, h2⟩⟩
  · exact ⟨hne, Or.inr ⟨f, h hf, h1, h2⟩⟩

theorem Gr_reach_mono {S S' : Finset (List Bool)} (h : S ⊆ S') {a b : List Bool}
    (hr : (Gr S).Reachable a b) : (Gr S').Reachable a b :=
  hr.mono (Gr_mono h)

/-- If every edge of `S` is bridged in `Gr S'`, reachability transfers. -/
theorem Gr_reach_lift {S S' : Finset (List Bool)}
    (h : ∀ f ∈ S, (Gr S').Reachable f.dropLast f.tail) {a b : List Bool}
    (p : (Gr S).Walk a b) : (Gr S').Reachable a b := by
  induction p with
  | nil => exact Reachable.refl _
  | cons hadj _ ih =>
    rw [Gr, fromRel_adj] at hadj
    obtain ⟨-, (⟨f, hf, h1, h2⟩ | ⟨f, hf, h1, h2⟩)⟩ := hadj
    · have := h f hf; rw [h1, h2] at this; exact this.trans ih
    · have := h f hf; rw [h1, h2] at this; exact this.symm.trans ih

theorem Gr_reach_lift' {S S' : Finset (List Bool)}
    (h : ∀ f ∈ S, (Gr S').Reachable f.dropLast f.tail) {a b : List Bool}
    (hr : (Gr S).Reachable a b) : (Gr S').Reachable a b := by
  obtain ⟨p⟩ := hr
  exact Gr_reach_lift h p

/-- Transfer to the restricted graph, when all endpoints lie in `V`. -/
theorem GrV_of_walk {V S : Finset (List Bool)}
    (hS : ∀ f ∈ S, f.dropLast ∈ V ∧ f.tail ∈ V) {a b : List Bool} (p : (Gr S).Walk a b) :
    ∀ (ha : a ∈ V) (hb : b ∈ V), (GrV V S).Reachable ⟨a, ha⟩ ⟨b, hb⟩ := by
  induction p with
  | nil => intro _ _; exact Reachable.refl _
  | @cons a c b hadj _ ih =>
    intro ha hb
    rw [Gr, fromRel_adj] at hadj
    obtain ⟨hne, hr⟩ := hadj
    have hc : c ∈ V := by
      rcases hr with ⟨f, hf, h1, h2⟩ | ⟨f, hf, h1, h2⟩
      · rw [← h2]; exact (hS f hf).2
      · rw [← h1]; exact (hS f hf).1
    have hadj' : (GrV V S).Adj ⟨a, ha⟩ ⟨c, hc⟩ := by
      rw [GrV, fromRel_adj]
      refine ⟨fun h => hne (congrArg Subtype.val h), ?_⟩
      rcases hr with ⟨f, hf, h1, h2⟩ | ⟨f, hf, h1, h2⟩
      · exact Or.inl ⟨f, hf, h1, h2⟩
      · exact Or.inr ⟨f, hf, h1, h2⟩
    exact hadj'.reachable.trans (ih hc hb)

/-- Edge count of the restricted graph is at most `|S|`. -/
theorem GrV_edge_card (V S : Finset (List Bool)) :
    Nat.card (GrV V S).edgeSet ≤ S.card := by
  classical
  let T := {f : S // ∃ (h1 : f.1.dropLast ∈ V) (h2 : f.1.tail ∈ V),
    (⟨_, h1⟩ : {u // u ∈ V}) ≠ ⟨_, h2⟩}
  let φ : T → (GrV V S).edgeSet := fun f =>
    ⟨s(⟨_, f.2.1⟩, ⟨_, f.2.2.1⟩), by
      rw [mem_edgeSet, GrV, fromRel_adj]
      exact ⟨f.2.2.2, Or.inl ⟨f.1.1, f.1.2, rfl, rfl⟩⟩⟩
  have hsurj : Function.Surjective φ := by
    rintro ⟨e, he⟩
    induction e using Sym2.ind with
    | h a b =>
      rw [mem_edgeSet, GrV, fromRel_adj] at he
      obtain ⟨hne, (⟨f, hf, h1, h2⟩ | ⟨f, hf, h1, h2⟩)⟩ := he
      · refine ⟨⟨⟨f, hf⟩, by rw [h1]; exact a.2, by rw [h2]; exact b.2, ?_⟩, ?_⟩
        · intro h; apply hne; apply Subtype.ext; rw [← h1, ← h2]; exact congrArg Subtype.val h
        · apply Subtype.ext; simp only [φ]; congr 1 <;> apply Subtype.ext <;> simp [h1, h2]
      · refine ⟨⟨⟨f, hf⟩, by rw [h1]; exact b.2, by rw [h2]; exact a.2, ?_⟩, ?_⟩
        · intro h; apply hne; apply Subtype.ext; rw [← h1, ← h2]
          exact (congrArg Subtype.val h).symm
        · apply Subtype.ext; simp only [φ]; rw [Sym2.eq_swap]
          congr 1 <;> apply Subtype.ext <;> simp [h1, h2]
  calc Nat.card (GrV V S).edgeSet ≤ Nat.card T := Nat.card_le_card_of_surjective φ hsurj
    _ ≤ Nat.card S := Finite.card_subtype_le _
    _ = S.card := by simp

/-- A connected restricted graph has at least `|V| - 1` edges. -/
theorem card_le_of_reach (V S : Finset (List Bool))
    (hS : ∀ f ∈ S, f.dropLast ∈ V ∧ f.tail ∈ V) (b : List Bool) (hb : b ∈ V)
    (hreach : ∀ u ∈ V, (Gr S).Reachable b u) : V.card ≤ S.card + 1 := by
  have hconn : (GrV V S).Connected := by
    have : Nonempty {u // u ∈ V} := ⟨⟨b, hb⟩⟩
    refine Connected.mk (fun u v => ?_)
    obtain ⟨p⟩ := hreach u.1 u.2
    obtain ⟨q⟩ := hreach v.1 v.2
    exact (GrV_of_walk hS p hb u.2).symm.trans (GrV_of_walk hS q hb v.2)
  have h1 := hconn.card_vert_le_card_edgeSet_add_one
  have h2 := GrV_edge_card V S
  have h3 : Nat.card {u // u ∈ V} = V.card := by simp
  omega

end DSq

namespace DSq

open SimpleGraph

/-! ### Factor sets and Rauzy levels -/

/-- Factors of `w` of length `m`. -/
def fac (w : List Bool) (m : ℕ) : Finset (List Bool) :=
  (Finset.range (w.length + 1 - m)).image (fun x => win (wf w) x m)

theorem mem_fac {w u : List Bool} {m : ℕ} :
    u ∈ fac w m ↔ ∃ x, x + m ≤ w.length ∧ u = win (wf w) x m := by
  simp only [fac, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨x, hx, rfl⟩; exact ⟨x, by omega, rfl⟩
  · rintro ⟨x, hx, rfl⟩; exact ⟨x, by omega, rfl⟩

theorem win_mem_fac {w : List Bool} {x m : ℕ} (h : x + m ≤ w.length) : win (wf w) x m ∈ fac w m :=
  mem_fac.2 ⟨x, h, rfl⟩

theorem dropLast_win (f : ℕ → Bool) (x m : ℕ) : (win f x m).dropLast = win f x (m - 1) := by
  rw [List.dropLast_eq_take, length_win, take_win _ _ _ _ (by omega)]

theorem tail_win (f : ℕ → Bool) (x m : ℕ) : (win f x m).tail = win f (x + 1) (m - 1) := by
  rw [← List.drop_one, drop_win]

theorem fac_ends {w f : List Bool} {m : ℕ} (hm : 1 ≤ m) (hf : f ∈ fac w m) :
    f.dropLast ∈ fac w (m - 1) ∧ f.tail ∈ fac w (m - 1) := by
  obtain ⟨x, hx, rfl⟩ := mem_fac.1 hf
  rw [dropLast_win, tail_win]
  exact ⟨win_mem_fac (by omega), win_mem_fac (by omega)⟩

theorem fac_take {w u : List Bool} {m k : ℕ} (hu : u ∈ fac w m) (hk : k ≤ m) :
    u.take k ∈ fac w k := by
  obtain ⟨x, hx, rfl⟩ := mem_fac.1 hu
  rw [take_win _ _ _ _ hk]
  exact win_mem_fac (by omega)

/-- Every word of the class of `r` of length `m` is a factor of `w`. -/
def ClassIn (w r : List Bool) (m : ℕ) : Prop := ∀ x, win (pw r) x m ∈ fac w m

/-- `s` is a factor of `r`. -/
def FacOf (s r : List Bool) : Prop := ∃ y, y + s.length ≤ r.length ∧ s = win (wf r) y s.length

theorem FacOf.refl (r : List Bool) : FacOf r r := ⟨0, by simp, (eq_win_wf r).symm⟩

theorem FacOf.trans {s r u : List Bool} (h1 : FacOf s r) (h2 : FacOf r u) : FacOf s u := by
  obtain ⟨y, hy, e1⟩ := h1
  obtain ⟨y', hy', e2⟩ := h2
  refine ⟨y' + y, by omega, ?_⟩
  conv_lhs => rw [e1]
  apply win_ext
  intro k hk
  rw [e2, wf_win _ _ _ _ (by omega), Nat.add_assoc]

/-- Candidate words: all factors of `w`. -/
def cand (w : List Bool) : Finset (List Bool) := (Finset.range (w.length + 1)).biUnion (fac w)

/-- Lyndon roots of the quasi-small circuits of level `m`. -/
noncomputable def Qs (w : List Bool) (m : ℕ) : Finset (List Bool) := by
  classical exact (cand w).filter (fun r => Lyn r ∧ r.length ≤ m ∧ ClassIn w r m)

theorem mem_Qs {w r : List Bool} {m : ℕ} :
    r ∈ Qs w m ↔ Lyn r ∧ r.length ≤ m ∧ ClassIn w r m := by
  classical
  unfold Qs
  rw [Finset.mem_filter]
  constructor
  · exact fun h => h.2
  · rintro ⟨h1, h2, h3⟩
    refine ⟨?_, h1, h2, h3⟩
    have hm := h3 0
    obtain ⟨x, hx, -⟩ := mem_fac.1 hm
    have := fac_take hm h2
    rw [take_win _ _ _ _ h2, win_pw_zero] at this
    exact Finset.mem_biUnion.2 ⟨r.length, Finset.mem_range.2 (by omega), this⟩

/-- The distinguished least edge of the circuit of `r`. -/
def eL (r : List Bool) (m : ℕ) : List Bool := win (pw r) 0 m

noncomputable def Ls (w : List Bool) (m : ℕ) : Finset (List Bool) :=
  (Qs w m).image (fun r => eL r m)

noncomputable def Tset (w : List Bool) (m : ℕ) (r : List Bool) : Finset (List Bool) := by
  classical exact (fac w m).filter (fun f => f ∉ Ls w m ∧ ∃ s ∈ Qs w m, FacOf s r ∧ ∃ x, f = win (pw s) x m)

theorem Tset_sub {w : List Bool} {m : ℕ} (r : List Bool) : Tset w m r ⊆ fac w m \ Ls w m := by
  classical
  intro f hf
  unfold Tset at hf
  rw [Finset.mem_filter] at hf
  exact Finset.mem_sdiff.2 ⟨hf.1, hf.2.1⟩

theorem Tset_mono {w : List Bool} {m : ℕ} {s r : List Bool} (h : FacOf s r) :
    Tset w m s ⊆ Tset w m r := by
  classical
  intro f hf
  unfold Tset at hf ⊢
  rw [Finset.mem_filter] at hf ⊢
  obtain ⟨h1, h2, s', hs', hf', hx⟩ := hf
  exact ⟨h1, h2, s', hs', hf'.trans h, hx⟩

theorem Ls_sub {w : List Bool} {m : ℕ} : Ls w m ⊆ fac w m := by
  intro f hf
  obtain ⟨r, hr, rfl⟩ := Finset.mem_image.1 hf
  exact (mem_Qs.1 hr).2.2 0

theorem card_Ls {w : List Bool} {m : ℕ} : (Ls w m).card = (Qs w m).card := by
  apply Finset.card_image_of_injOn
  intro r hr s hs h
  have hr' := mem_Qs.1 hr
  have hs' := mem_Qs.1 hs
  exact least_edge_inj hr'.1 hs'.1 hr'.2.1 hs'.2.1 h

/-- Generic chain along consecutive windows. -/
theorem chain_reach (G : SimpleGraph (List Bool)) (g : ℕ → List Bool)
    (hcons : ∀ y, (g y).tail = (g (y + 1)).dropLast) (a : ℕ) :
    ∀ d, (∀ y, a ≤ y → y < a + d → G.Reachable (g y).dropLast (g y).tail) →
      G.Reachable (g a).dropLast (g (a + d)).dropLast
  | 0, _ => Reachable.refl _
  | d + 1, h => by
    have ih := chain_reach G g hcons a d (fun y h1 h2 => h y h1 (by omega))
    have := h (a + d) (by omega) (by omega)
    rw [hcons] at this
    exact ih.trans this

theorem win_cons (f : ℕ → Bool) (m : ℕ) (y : ℕ) :
    (win f y m).tail = (win f (y + 1) m).dropLast := by
  rw [tail_win, dropLast_win]

/-- If `s ∈ Qs` has its least edge on the circuit of a Lyndon `r` at phase `x`, and `s ≠ r`
(when `|r| ≤ m`) then `s` is a proper factor of `r`. -/
theorem claimA (w : List Bool) (m : ℕ) : ∀ N r, r ∈ Qs w m → r.length ≤ N →
    (Gr (Tset w m r)).Reachable (eL r m).dropLast (eL r m).tail := by
  classical
  intro N
  induction N with
  | zero =>
    intro r hr hN
    exact absurd (length_pos_of_ne (mem_Qs.1 hr).1.ne_nil) (by omega)
  | succ N ih =>
    intro r hr hN
    obtain ⟨hrL, hrm, hrc⟩ := mem_Qs.1 hr
    have hr0 := length_pos_of_ne hrL.ne_nil
    let g : ℕ → List Bool := fun y => win (pw r) y m
    have hedge : ∀ y, 1 ≤ y → y < 1 + (r.length - 1) →
        (Gr (Tset w m r)).Reachable (g y).dropLast (g y).tail := by
      intro y hy1 hy2
      by_cases hL : g y ∈ Ls w m
      · obtain ⟨s, hs, hse⟩ := Finset.mem_image.1 hL
        obtain ⟨hsL, hsm, -⟩ := mem_Qs.1 hs
        have hle := least_edge hsL hrL hsm hrm y hse
        have hlt : s.length < r.length := by
          rcases Nat.lt_or_ge s.length r.length with h | h
          · exact h
          · exfalso
            have := hle.2 (by omega)
            subst this
            have := win_phase_inj hsL.prim hrm (show y < s.length by omega) hse.symm
            omega
        have hfac : FacOf s r := by
          apply lyn_factor hsL hrL hlt y
          have := congrArg (List.take s.length) hse
          simp only [eL, g] at this
          rwa [take_win _ _ _ _ hsm, take_win _ _ _ _ hsm, win_pw_zero] at this
        have := ih s hs (by omega)
        rw [← hse]
        exact Gr_reach_mono (Tset_mono hfac) this
      · apply Gr_reach_edge
        unfold Tset
        rw [Finset.mem_filter]
        exact ⟨hrc y, hL, r, hr, FacOf.refl r, y, rfl⟩
    have hc := chain_reach _ g (fun y => win_cons _ _ y) 1 (r.length - 1) hedge
    have e1 : (g 1).dropLast = (eL r m).tail := by
      simp only [g, eL]; rw [win_cons]
    have e2 : (g (1 + (r.length - 1))).dropLast = (eL r m).dropLast := by
      simp only [g, eL]
      rw [show 1 + (r.length - 1) = r.length by omega, ← win_pw_mod, Nat.mod_self]
    rw [e1, e2] at hc
    exact hc.symm

/-- All edges of level `m` are bridged in the graph without least edges. -/
theorem edges_reach_main (w : List Bool) (m : ℕ) :
    ∀ f ∈ fac w m, (Gr (fac w m \ Ls w m)).Reachable f.dropLast f.tail := by
  intro f hf
  by_cases hL : f ∈ Ls w m
  · obtain ⟨r, hr, rfl⟩ := Finset.mem_image.1 hL
    exact Gr_reach_mono (Tset_sub r) (claimA w m _ r hr le_rfl)
  · exact Gr_reach_edge (Finset.mem_sdiff.2 ⟨hf, hL⟩)

/-- Counting from connectivity at level `m`. -/
theorem count_from_edges (w : List Bool) (m : ℕ) (hm1 : 1 ≤ m) (hmn : m ≤ w.length)
    (S : Finset (List Bool)) (hS : S ⊆ fac w m)
    (h : ∀ f ∈ fac w m, (Gr S).Reachable f.dropLast f.tail) :
    (fac w (m - 1)).card ≤ S.card + 1 := by
  let g : ℕ → List Bool := fun y => win (wf w) y m
  have hc := chain_reach (Gr S) g (fun y => win_cons _ _ y) 0 (w.length + 1 - m)
    (fun y _ hy => h _ (win_mem_fac (by omega)))
  apply card_le_of_reach (fac w (m - 1)) S (fun f hf => fac_ends hm1 (hS hf)) (g 0).dropLast
  · simp only [g]; rw [dropLast_win]; exact win_mem_fac (by omega)
  · intro u hu
    obtain ⟨y, hy, rfl⟩ := mem_fac.1 hu
    have := chain_reach (Gr S) g (fun y => win_cons _ _ y) 0 y
      (fun y' _ hy' => h _ (win_mem_fac (by omega)))
    simp only [g, Nat.zero_add, dropLast_win] at this ⊢
    exact this

/-- Brlek–Li level inequality. -/
theorem level_ineq (w : List Bool) (m : ℕ) (hm1 : 1 ≤ m) (hmn : m ≤ w.length) :
    (Qs w m).card + (fac w (m - 1)).card ≤ (fac w m).card + 1 := by
  have := count_from_edges w m hm1 hmn _ Finset.sdiff_subset (edges_reach_main w m)
  have h2 := Finset.card_sdiff_add_card_eq_card (Ls_sub (w := w) (m := m))
  rw [card_Ls] at h2
  omega

/-- The level inequality with one extra independent circuit. -/
theorem level_extra (w : List Bool) (m : ℕ) (hm1 : 1 ≤ m) (hmn : m ≤ w.length)
    (v : List Bool) (hv : Lyn v) (hvm : m < v.length) (hcls : ClassIn w v m) (xe : ℕ)
    (he : ∀ s ∈ Qs w m, FacOf s v → ∀ x, win (pw v) xe m ≠ win (pw s) x m) :
    (Qs w m).card + 1 + (fac w (m - 1)).card ≤ (fac w m).card + 1 := by
  classical
  set e := win (pw v) xe m with he_def
  have hv0 := length_pos_of_ne hv.ne_nil
  -- factors of `v^ω` of length `≤ m` that are Lyndon are factors of `v`
  have hfacv : ∀ s ∈ Qs w m, ∀ y, eL s m = win (pw v) y m → FacOf s v := by
    intro s hs y hse
    obtain ⟨hsL, hsm, -⟩ := mem_Qs.1 hs
    apply lyn_factor hsL hv (by omega) y
    have := congrArg (List.take s.length) hse
    simp only [eL] at this
    rwa [take_win _ _ _ _ hsm, take_win _ _ _ _ hsm, win_pw_zero] at this
  have heL : e ∉ Ls w m := by
    intro h
    obtain ⟨s, hs, hse⟩ := Finset.mem_image.1 h
    exact he s hs (hfacv s hs xe hse) 0 hse.symm
  have heE : e ∈ fac w m := hcls xe
  set S' := (fac w m \ Ls w m).erase e with hS'
  have hS'sub : S' ⊆ fac w m := fun f hf =>
    (Finset.mem_sdiff.1 (Finset.mem_of_mem_erase hf)).1
  -- Tset of a factor of `v` avoids `e`
  have hTsub : ∀ s ∈ Qs w m, FacOf s v → Tset w m s ⊆ S' := by
    intro s hs hsv f hf
    have hf' := hf
    unfold Tset at hf'
    rw [Finset.mem_filter] at hf'
    obtain ⟨hfE, hfL, s', hs', hs's, x, rfl⟩ := hf'
    refine Finset.mem_erase.2 ⟨fun h => ?_, Finset.mem_sdiff.2 ⟨hfE, hfL⟩⟩
    exact he s' hs' (hs's.trans hsv) x h.symm
  -- walk around the circuit of `v` to the next occurrence of `e`
  have hex : ∃ y, xe < y ∧ win (pw v) y m = e :=
    ⟨xe + v.length, by omega, by rw [he_def, ← win_pw_mod, Nat.add_mod_right, win_pw_mod]⟩
  let y0 := Nat.find hex
  have hy0 := Nat.find_spec hex
  have hmin : ∀ y, xe < y → y < y0 → win (pw v) y m ≠ e := fun y h1 h2 h3 =>
    Nat.find_min hex h2 ⟨h1, h3⟩
  let g : ℕ → List Bool := fun y => win (pw v) y m
  have hedge : ∀ y, xe + 1 ≤ y → y < xe + 1 + (y0 - (xe + 1)) →
      (Gr S').Reachable (g y).dropLast (g y).tail := by
    intro y h1 h2
    have hne : g y ≠ e := hmin y (by omega) (by omega)
    by_cases hL : g y ∈ Ls w m
    · obtain ⟨s, hs, hse⟩ := Finset.mem_image.1 hL
      have hsv := hfacv s hs y hse
      rw [← hse]
      exact Gr_reach_mono (hTsub s hs hsv) (claimA w m _ s hs le_rfl)
    · exact Gr_reach_edge (Finset.mem_erase.2 ⟨hne, Finset.mem_sdiff.2 ⟨hcls y, hL⟩⟩)
  have hc := chain_reach _ g (fun y => win_cons _ _ y) (xe + 1) (y0 - (xe + 1)) hedge
  rw [show xe + 1 + (y0 - (xe + 1)) = y0 by omega] at hc
  have e1 : (g (xe + 1)).dropLast = e.tail := by simp only [g]; rw [he_def, win_cons]
  have e2 : (g y0).dropLast = e.dropLast := by simp only [g]; rw [hy0.2]
  rw [e1, e2] at hc
  have hall' : ∀ f ∈ fac w m \ Ls w m, (Gr S').Reachable f.dropLast f.tail := by
    intro f hf
    by_cases hfe : f = e
    · rw [hfe]; exact hc.symm
    · exact Gr_reach_edge (Finset.mem_erase.2 ⟨hfe, hf⟩)
  have hall : ∀ f ∈ fac w m, (Gr S').Reachable f.dropLast f.tail :=
    fun f hf => Gr_reach_lift' hall' (edges_reach_main w m f hf)
  have := count_from_edges w m hm1 hmn S' hS'sub hall
  have h1 : S'.card = (fac w m \ Ls w m).card - 1 :=
    Finset.card_erase_of_mem (Finset.mem_sdiff.2 ⟨heE, heL⟩)
  have h2 := Finset.card_sdiff_add_card_eq_card (Ls_sub (w := w) (m := m))
  have h3 : 0 < (fac w m \ Ls w m).card :=
    Finset.card_pos.2 ⟨e, Finset.mem_sdiff.2 ⟨heE, heL⟩⟩
  rw [card_Ls] at h2
  omega

end DSq

namespace DSq

theorem fac_infix_win {w : List Bool} {f : ℕ → Bool} {x m o k : ℕ} (h : win f x m ∈ fac w m)
    (hok : o + k ≤ m) : win f (x + o) k ∈ fac w k := by
  obtain ⟨y, hy, he⟩ := mem_fac.1 h
  have e := win_eq_iff.1 he
  refine mem_fac.2 ⟨y + o, by omega, win_ext (fun t ht => ?_)⟩
  rw [Nat.add_assoc x, Nat.add_assoc y]
  exact e _ (by omega)

theorem ClassIn.mono {w p : List Bool} {m M : ℕ} (h : ClassIn w p M) (hm : m ≤ M) :
    ClassIn w p m := fun x => by
  have := fac_take (h x) hm
  rwa [take_win _ _ _ _ hm] at this

/-- `a` phases of a power of exponent `h` force all class words of length `(h-1)|p| + a`. -/
theorem class_of_powers (w p : List Bool) (hp : p ≠ []) (h : ℕ) (h1 : 1 ≤ h) (A : Finset ℕ)
    (hA : A ⊆ Finset.range p.length) (ha : 1 ≤ A.card)
    (hpow : ∀ i ∈ A, win (pw p) i (h * p.length) ∈ fac w (h * p.length)) :
    ClassIn w p ((h - 1) * p.length + A.card) := by
  intro x
  set d := p.length with hd
  set a := A.card with ha'
  have hd0 : 0 < d := length_pos_of_ne hp
  have had : a ≤ d := by
    have := Finset.card_le_card hA; simpa using this
  set o : ℕ → ℕ := fun i => (x % d + d - i) % d with ho
  have hxd : x % d < d := Nat.mod_lt _ hd0
  have hinj : Set.InjOn o A := by
    intro i hi i' hi' he
    have hi1 : i < d := Finset.mem_range.1 (hA hi)
    have hi2 : i' < d := Finset.mem_range.1 (hA hi')
    have h2 : (x % d + d - i) ≡ (x % d + d - i') [MOD d] := he
    have h3 := Nat.ModEq.add_right (i + i') h2
    rw [show x % d + d - i + (i + i') = (x % d + d) + i' by omega,
      show x % d + d - i' + (i + i') = (x % d + d) + i by omega] at h3
    have h4 := Nat.ModEq.add_left_cancel' _ h3
    have : i' % d = i % d := h4
    rw [Nat.mod_eq_of_lt hi1, Nat.mod_eq_of_lt hi2] at this
    exact this.symm
  have hex : ∃ i ∈ A, o i ≤ d - a := by
    by_contra hne
    push Not at hne
    have hsub : A.image o ⊆ Finset.Ico (d - a + 1) d := by
      intro y hy
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hy
      exact Finset.mem_Ico.2 ⟨hne i hi, Nat.mod_lt _ hd0⟩
    have := Finset.card_le_card hsub
    rw [Finset.card_image_of_injOn hinj, Nat.card_Ico] at this
    omega
  obtain ⟨i, hiA, hoi⟩ := hex
  have hid : i < d := Finset.mem_range.1 (hA hiA)
  have hmod : (i + o i) % d = x % d := by
    simp only [ho]
    rw [Nat.add_mod_mod, show i + (x % d + d - i) = x % d + d by omega, Nat.add_mod_right,
      Nat.mod_mod]
  have key : win (pw p) x ((h - 1) * d + a) = win (pw p) (i + o i) ((h - 1) * d + a) := by
    apply win_ext
    intro k _
    apply pw_congr
    rw [Nat.add_mod, ← hmod, ← Nat.add_mod]
  rw [key]
  apply fac_infix_win (hpow i hiA)
  have e : (h - 1) * d + d = h * d := by
    rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel h1]
  generalize (h - 1) * d = X at e ⊢
  omega

/-! ### Powers of a Lyndon class, indexed by (phase, exponent) -/

noncomputable def Epairs (w p : List Bool) : Finset (ℕ × ℕ) := by
  classical exact (Finset.filter
    (fun ik => 1 ≤ ik.2 ∧ win (pw p) ik.1 (2 * ik.2 * p.length) ∈ fac w (2 * ik.2 * p.length))
    ((Finset.range p.length) ×ˢ (Finset.range (w.length + 1))))

noncomputable def Opairs (w p : List Bool) : Finset (ℕ × ℕ) := by
  classical exact (Finset.filter (fun ik => 1 ≤ ik.2 ∧
      win (pw p) ik.1 ((2 * ik.2 + 1) * p.length) ∈ fac w ((2 * ik.2 + 1) * p.length))
    ((Finset.range p.length) ×ˢ (Finset.range (w.length + 1))))

noncomputable def Ppairs (w p : List Bool) : Finset (ℕ × ℕ) := by
  classical exact (Finset.filter
    (fun ik => 2 ≤ ik.2 ∧ win (pw p) ik.1 (ik.2 * p.length) ∈ fac w (ik.2 * p.length))
    ((Finset.range p.length) ×ˢ (Finset.range (w.length + 1))))

noncomputable def lev (w p : List Bool) : ℕ := by
  classical exact (Finset.filter (fun i => p ∈ Qs w (i + 1)) (Finset.range w.length)).card

theorem mem_Epairs {w p : List Bool} {i k : ℕ} (hp : p ≠ []) :
    (i, k) ∈ Epairs w p ↔ i < p.length ∧ 1 ≤ k ∧
      win (pw p) i (2 * k * p.length) ∈ fac w (2 * k * p.length) := by
  classical
  unfold Epairs
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  constructor
  · rintro ⟨⟨h1, -⟩, h2, h3⟩; exact ⟨h1, h2, h3⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨⟨h1, ?_⟩, h2, h3⟩
    obtain ⟨y, hy, -⟩ := mem_fac.1 h3
    have : k ≤ 2 * k * p.length := by
      have := Nat.le_mul_of_pos_right (2 * k) (length_pos_of_ne hp); omega
    omega

theorem mem_Opairs {w p : List Bool} {i k : ℕ} (hp : p ≠ []) :
    (i, k) ∈ Opairs w p ↔ i < p.length ∧ 1 ≤ k ∧
      win (pw p) i ((2 * k + 1) * p.length) ∈ fac w ((2 * k + 1) * p.length) := by
  classical
  unfold Opairs
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  constructor
  · rintro ⟨⟨h1, -⟩, h2, h3⟩; exact ⟨h1, h2, h3⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨⟨h1, ?_⟩, h2, h3⟩
    obtain ⟨y, hy, -⟩ := mem_fac.1 h3
    have : k ≤ (2 * k + 1) * p.length := by
      have := Nat.le_mul_of_pos_right (2 * k + 1) (length_pos_of_ne hp); omega
    omega

theorem mem_Ppairs {w p : List Bool} {i k : ℕ} (hp : p ≠ []) :
    (i, k) ∈ Ppairs w p ↔ i < p.length ∧ 2 ≤ k ∧
      win (pw p) i (k * p.length) ∈ fac w (k * p.length) := by
  classical
  unfold Ppairs
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  constructor
  · rintro ⟨⟨h1, -⟩, h2, h3⟩; exact ⟨h1, h2, h3⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨⟨h1, ?_⟩, h2, h3⟩
    obtain ⟨y, hy, -⟩ := mem_fac.1 h3
    have : k ≤ k * p.length := Nat.le_mul_of_pos_right k (length_pos_of_ne hp)
    omega

theorem mem_lev_iff {w p : List Bool} (S : Finset ℕ)
    (h : ∀ i ∈ S, i < w.length ∧ p ∈ Qs w (i + 1)) : S.card ≤ lev w p := by
  classical
  unfold lev
  apply Finset.card_le_card
  intro i hi
  obtain ⟨h1, h2⟩ := h i hi
  simp only [Finset.mem_filter, Finset.mem_range]
  exact ⟨h1, h2⟩

theorem E_nonempty_of_O {w p : List Bool} (hp : p ≠ []) (h : (Opairs w p).Nonempty) :
    (Epairs w p).Nonempty := by
  obtain ⟨⟨i, k⟩, hik⟩ := h
  obtain ⟨h1, h2, h3⟩ := (mem_Opairs hp).1 hik
  refine ⟨(i, 1), (mem_Epairs hp).2 ⟨h1, le_rfl, ?_⟩⟩
  have hle : 2 * 1 * p.length ≤ (2 * k + 1) * p.length := Nat.mul_le_mul_right _ (by omega)
  have := fac_take h3 hle
  rwa [take_win _ _ _ _ hle] at this

/-- Paper Lemma 6, per class: the powers of a class with a square, plus one, are at most the
number of quasi-small levels of the class. -/
theorem lemma6 (w p : List Bool) (hp : Lyn p) (hE : (Epairs w p).Nonempty) :
    (Epairs w p).card + (Opairs w p).card + 1 ≤ lev w p := by
  classical
  have hp0 := hp.ne_nil
  set d := p.length with hd
  have hd0 : 0 < d := length_pos_of_ne hp0
  set P := Ppairs w p with hP
  -- S1: even and odd powers inject into `P`
  have hS1 : (Epairs w p).card + (Opairs w p).card ≤ P.card := by
    let f1 : ℕ × ℕ → ℕ × ℕ := fun ik => (ik.1, 2 * ik.2)
    let f2 : ℕ × ℕ → ℕ × ℕ := fun ik => (ik.1, 2 * ik.2 + 1)
    have i1 : Set.InjOn f1 (Epairs w p) := by
      intro a _ b _ h
      simp only [f1, Prod.mk.injEq] at h
      exact Prod.ext h.1 (by omega)
    have i2 : Set.InjOn f2 (Opairs w p) := by
      intro a _ b _ h
      simp only [f2, Prod.mk.injEq] at h
      exact Prod.ext h.1 (by omega)
    have hdisj : Disjoint ((Epairs w p).image f1) ((Opairs w p).image f2) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      obtain ⟨a, _, rfl⟩ := Finset.mem_image.1 hx1
      obtain ⟨b, _, hb⟩ := Finset.mem_image.1 hx2
      simp only [f1, f2, Prod.mk.injEq] at hb
      omega
    have hsub : (Epairs w p).image f1 ∪ (Opairs w p).image f2 ⊆ P := by
      intro x hx
      rcases Finset.mem_union.1 hx with hx | hx
      · obtain ⟨⟨i, k⟩, hik, rfl⟩ := Finset.mem_image.1 hx
        obtain ⟨h1, h2, h3⟩ := (mem_Epairs hp0).1 hik
        exact (mem_Ppairs hp0).2 ⟨h1, by omega, h3⟩
      · obtain ⟨⟨i, k⟩, hik, rfl⟩ := Finset.mem_image.1 hx
        obtain ⟨h1, h2, h3⟩ := (mem_Opairs hp0).1 hik
        exact (mem_Ppairs hp0).2 ⟨h1, by omega, h3⟩
    have := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injOn i1,
      Finset.card_image_of_injOn i2] at this
    exact this
  -- S2: the maximal exponent
  obtain ⟨⟨i0, k0⟩, hik0⟩ := hE
  have hP0 : (i0, 2 * k0) ∈ P := by
    obtain ⟨h1, h2, h3⟩ := (mem_Epairs hp0).1 hik0
    exact (mem_Ppairs hp0).2 ⟨h1, by omega, h3⟩
  set Ks := P.image Prod.snd with hKs
  have hKsne : Ks.Nonempty := ⟨2 * k0, Finset.mem_image.2 ⟨_, hP0, rfl⟩⟩
  set h := Ks.max' hKsne with hh
  have hhmem : h ∈ Ks := Finset.max'_mem _ _
  obtain ⟨⟨ih, kh⟩, hihP, hkh⟩ := Finset.mem_image.1 hhmem
  simp only at hkh
  subst hkh
  obtain ⟨hih1, hh2, hih3⟩ := (mem_Ppairs hp0).1 hihP
  set A := (P.filter (fun ik => ik.2 = h)).image Prod.fst with hA
  have hAsub : A ⊆ Finset.range d := by
    intro i hi
    obtain ⟨⟨i', k'⟩, hik, rfl⟩ := Finset.mem_image.1 hi
    exact Finset.mem_range.2 ((mem_Ppairs hp0).1 (Finset.mem_filter.1 hik).1).1
  have hApow : ∀ i ∈ A, win (pw p) i (h * d) ∈ fac w (h * d) := by
    intro i hi
    obtain ⟨⟨i', k'⟩, hik, rfl⟩ := Finset.mem_image.1 hi
    obtain ⟨hik1, hik2⟩ := Finset.mem_filter.1 hik
    simp only at hik2
    subst hik2
    exact ((mem_Ppairs hp0).1 hik1).2.2
  have hA1 : 1 ≤ A.card := Finset.card_pos.2
    ⟨ih, Finset.mem_image.2 ⟨(ih, h), Finset.mem_filter.2 ⟨hihP, rfl⟩, rfl⟩⟩
  have had : A.card ≤ d := by have := Finset.card_le_card hAsub; simpa using this
  -- S3: `|P| ≤ (h-2) d + a`
  have hS3 : P.card ≤ d * (h - 2) + A.card := by
    have hsub : P ⊆ (Finset.range d ×ˢ Finset.Ico 2 h) ∪ (A ×ˢ {h}) := by
      intro x hx
      obtain ⟨i, k⟩ := x
      obtain ⟨h1, h2, _⟩ := (mem_Ppairs hp0).1 hx
      have hk : k ≤ h := by
        rw [hh]
        exact Finset.le_max' Ks k (Finset.mem_image.2 ⟨(i, k), hx, rfl⟩)
      rcases Nat.lt_or_ge k h with hlt | hge
      · exact Finset.mem_union.2 (Or.inl (Finset.mem_product.2
          ⟨Finset.mem_range.2 h1, Finset.mem_Ico.2 ⟨h2, hlt⟩⟩))
      · have : k = h := le_antisymm hk hge
        subst this
        exact Finset.mem_union.2 (Or.inr (Finset.mem_product.2
          ⟨Finset.mem_image.2 ⟨(i, h), Finset.mem_filter.2 ⟨hx, rfl⟩, rfl⟩,
            Finset.mem_singleton.2 rfl⟩))
    calc P.card ≤ _ := Finset.card_le_card hsub
      _ ≤ _ := Finset.card_union_le _ _
      _ = d * (h - 2) + A.card := by
        rw [Finset.card_product, Finset.card_product, Finset.card_range, Nat.card_Ico,
          Finset.card_singleton, Nat.mul_one]
  -- S4: quasi-small levels
  have hcls := class_of_powers w p hp0 h (by omega) A hAsub hA1 hApow
  have hMn : (h - 1) * d + A.card ≤ w.length := by
    obtain ⟨y, hy, -⟩ := mem_fac.1 hih3
    have e : (h - 1) * d + d = h * d := by
      rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega)]
    generalize (h - 1) * d = X at e ⊢
    generalize h * d = Y at e hy
    omega
  have hlev : (Finset.Ico (d - 1) ((h - 1) * d + A.card)).card ≤ lev w p := by
    apply mem_lev_iff
    intro m hm
    obtain ⟨hm1, hm2⟩ := Finset.mem_Ico.1 hm
    exact ⟨by omega, mem_Qs.2 ⟨hp, by omega, hcls.mono (by rw [← hd]; omega)⟩⟩
  rw [Nat.card_Ico] at hlev
  have e2 : (h - 1) * d = d * (h - 2) + d := by
    rw [show h - 1 = (h - 2) + 1 by omega, Nat.succ_mul, Nat.mul_comm]
  generalize (h - 1) * d = X at e2 hlev
  generalize d * (h - 2) = Y at e2 hS3
  omega

end DSq

namespace DSq

theorem fac_zero (w : List Bool) : fac w 0 = {[]} := by
  ext u
  rw [mem_fac, Finset.mem_singleton]
  constructor
  · rintro ⟨x, -, rfl⟩; rfl
  · rintro rfl; exact ⟨0, by omega, rfl⟩

theorem fac_len (w : List Bool) : fac w w.length = {win (wf w) 0 w.length} := by
  ext u
  rw [mem_fac, Finset.mem_singleton]
  constructor
  · rintro ⟨x, hx, rfl⟩
    have : x = 0 := by omega
    rw [this]
  · rintro rfl; exact ⟨0, by omega, rfl⟩

theorem Qs_sub_cand (w : List Bool) (m : ℕ) : Qs w m ⊆ cand w := by
  classical
  unfold Qs
  exact Finset.filter_subset _ _

/-- Telescoping the level inequalities. -/
theorem telescope (w : List Bool) (Pr : ℕ → Prop) [DecidablePred Pr]
    (hPr : ∀ m, Pr m → 1 ≤ m → m ≤ w.length →
      (Qs w m).card + 1 + (fac w (m - 1)).card ≤ (fac w m).card + 1) :
    (Finset.range w.length).sum (fun i => (Qs w (i + 1)).card) +
      ((Finset.range w.length).filter (fun i => Pr (i + 1))).card ≤ w.length := by
  have key : ∀ k ≤ w.length, (Finset.range k).sum (fun i => (Qs w (i + 1)).card +
      (if Pr (i + 1) then 1 else 0)) + 1 ≤ (fac w k).card + k := by
    intro k
    induction k with
    | zero => intro _; simp [fac_zero]
    | succ k ih =>
      intro hk
      rw [Finset.sum_range_succ]
      have h1 := ih (by omega)
      have h2 : (Qs w (k + 1)).card + (if Pr (k + 1) then 1 else 0) + (fac w k).card ≤
          (fac w (k + 1)).card + 1 := by
        split_ifs with hp
        · exact hPr (k + 1) hp (by omega) hk
        · have := level_ineq w (k + 1) (by omega) hk
          simpa using this
      omega
  have := key w.length le_rfl
  rw [Finset.sum_add_distrib, fac_len, Finset.card_singleton, ← Finset.card_filter] at this
  omega

/-- Double counting of quasi-small circuits. -/
theorem sum_lev (w : List Bool) :
    (cand w).sum (lev w) = (Finset.range w.length).sum (fun i => (Qs w (i + 1)).card) := by
  classical
  have : ∀ p, lev w p = (Finset.range w.length).sum (fun i => if p ∈ Qs w (i + 1) then 1 else 0) := by
    intro p
    unfold lev
    rw [Finset.card_filter]
  simp_rw [this]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.card_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.2 (Qs_sub_cand w _)]

/-! ### Unique prefix / suffix lengths -/

def PreUniq (v : List Bool) (h : ℕ) : Prop :=
  ∀ z, z + h ≤ v.length → (∀ k < h, wf v (z + k) = wf v k) → z = 0

def SufUniq (v : List Bool) (h : ℕ) : Prop :=
  ∀ z, z + h ≤ v.length → (∀ k < h, wf v (z + k) = wf v (v.length - h + k)) → z = v.length - h

theorem exists_PreUniq (v : List Bool) : ∃ h, PreUniq v h := ⟨v.length, fun z hz _ => by omega⟩

theorem exists_SufUniq (v : List Bool) : ∃ h, SufUniq v h := ⟨v.length, fun z hz _ => by omega⟩

open Classical in
noncomputable def Hv (v : List Bool) : ℕ := Nat.find (exists_PreUniq v)

open Classical in
noncomputable def Kv (v : List Bool) : ℕ := Nat.find (exists_SufUniq v)

theorem Hv_spec (v : List Bool) : PreUniq v (Hv v) := by
  classical
  unfold Hv
  exact Nat.find_spec (exists_PreUniq v)

theorem Kv_spec (v : List Bool) : SufUniq v (Kv v) := by
  classical
  unfold Kv
  exact Nat.find_spec (exists_SufUniq v)

theorem Hv_le (v : List Bool) : Hv v ≤ v.length := by
  classical
  unfold Hv
  exact Nat.find_min' _ (fun z hz _ => by omega)

theorem Kv_le (v : List Bool) : Kv v ≤ v.length := by
  classical
  unfold Kv
  exact Nat.find_min' _ (fun z hz _ => by omega)

theorem Hv_pos {v : List Bool} (hv : v ≠ []) : 1 ≤ Hv v := by
  have h := Hv_spec v
  have hl := length_pos_of_ne hv
  by_contra h0
  have : Hv v = 0 := by omega
  rw [this] at h
  have := h 1 (by omega) (fun k hk => by omega)
  omega

theorem Kv_pos {v : List Bool} (hv : v ≠ []) : 1 ≤ Kv v := by
  have h := Kv_spec v
  have hl := length_pos_of_ne hv
  by_contra h0
  have : Kv v = 0 := by omega
  rw [this] at h
  by_cases h1 : v.length = 1
  · have := h 0 (by omega) (fun k hk => by omega); omega
  · have := h 1 (by omega) (fun k hk => by omega); omega

/-- A square of a rotation of `p` gives every class word of length `≤ |p| + 1`. -/
theorem class_of_square (w p : List Bool) (hp : p ≠ []) (i : ℕ)
    (h : win (pw p) i (2 * p.length) ∈ fac w (2 * p.length)) : ClassIn w p (p.length + 1) := by
  have hl := length_pos_of_ne hp
  have := class_of_powers w p hp 2 (by omega) {i % p.length}
    (by intro x hx; rw [Finset.mem_singleton] at hx; rw [hx]; exact Finset.mem_range.2 (Nat.mod_lt _ hl))
    (by simp) (by
      intro x hx
      rw [Finset.mem_singleton] at hx
      rw [hx, win_pw_mod]
      exact h)
  simpa using this

/-- Paper Proposition 3: each level `m` with `H + K ≤ m < |v|` carries an extra circuit. -/
theorem prop3 (w v : List Bool) (hv : Lyn v) (i : ℕ)
    (hsq : win (pw v) i (2 * v.length) ∈ fac w (2 * v.length)) :
    (Finset.range w.length).sum (fun i => (Qs w (i + 1)).card) + (v.length - Hv v - Kv v) ≤
      w.length := by
  classical
  have hv0 := hv.ne_nil
  have hl := length_pos_of_ne hv0
  set H := Hv v with hH
  set K := Kv v with hK
  have hH1 := Hv_pos hv0
  have hK1 := Kv_pos hv0
  have hHl := Hv_le v
  have hKl := Kv_le v
  have hn : 2 * v.length ≤ w.length := by
    obtain ⟨y, hy, -⟩ := mem_fac.1 hsq; omega
  have hcls := class_of_square w v hv0 i hsq
  have hT := telescope w (fun m => H + K ≤ m ∧ m < v.length) (by
    rintro m ⟨hm1, hm2⟩ _ hmn
    apply level_extra w m (by omega) hmn v hv hm2 (hcls.mono (by omega)) (v.length - K)
    intro s hs hsv x hx
    obtain ⟨hsL, hsm, -⟩ := mem_Qs.1 hs
    obtain ⟨z, hz, hsz⟩ := hsv
    have e := win_eq_iff.1 hx
    apply lemma7 hv hsL (H := H) (K := K) (by omega) (by omega) hHl hKl (Hv_spec v) (Kv_spec v)
      (by omega) z hz (fun k hk => by rw [hsz, wf_win _ _ _ _ hk]) x
    · intro k hk
      rw [← e k (by omega), pw_of_lt _ _ (by omega)]
    · intro k hk
      rw [Nat.add_assoc, ← e (K + k) (by omega), show v.length - K + (K + k) = k + v.length by omega,
        pw_add_len, pw_of_lt _ _ (by omega)])
  have hsub : Finset.Ico (H + K - 1) (v.length - 1) ⊆
      (Finset.range w.length).filter (fun i => H + K ≤ i + 1 ∧ i + 1 < v.length) := by
    intro j hj
    rw [Finset.mem_Ico] at hj
    rw [Finset.mem_filter, Finset.mem_range]
    exact ⟨by omega, by omega, by omega⟩
  have := Finset.card_le_card hsub
  rw [Nat.card_Ico] at this
  omega

end DSq

namespace DSq

/-- Every nonempty word is a power of a primitive word. -/
theorem exists_prim_power (u : List Bool) (hu : u ≠ []) :
    ∃ q : List Bool, Prim q ∧ q.length ∣ u.length ∧ u = win (pw q) 0 u.length := by
  classical
  have hul := length_pos_of_ne hu
  have hex : ∃ d, 0 < d ∧ d ∣ u.length ∧ Per (wf u) d 0 u.length :=
    ⟨u.length, hul, dvd_rfl, fun t _ ht => by omega⟩
  set d := Nat.find hex with hd
  obtain ⟨hd0, hdu, hper⟩ := Nat.find_spec hex
  have hdl : d ≤ u.length := Nat.le_of_dvd hul hdu
  set q := u.take d with hq
  have hql : q.length = d := by simp [hq]; omega
  have hwq : ∀ t < u.length, wf u t = pw q t := by
    intro t ht
    have hm : t % d < d := Nat.mod_lt _ hd0
    have e1 : wf u t = wf u (t % d) := by
      have := hper.iter (t / d) (t % d) (Nat.zero_le _) (by rw [Nat.mod_add_div' t d]; exact ht)
      rw [this, Nat.mod_add_div']
    rw [e1]
    show wf u (t % d) = wf q (t % q.length)
    rw [hql, wf_take _ _ _ hm]
  refine ⟨q, ⟨?_, ?_⟩, by rw [hql]; exact hdu, ?_⟩
  · intro h; rw [h] at hql; simp at hql; omega
  · intro j hj0 hj he
    rw [hql] at hj
    -- cyclic period `j`
    have cyc : ∀ t, pw q (t + j) = pw q t := by
      intro t
      have hm : t % d < d := Nat.mod_lt _ hd0
      have e1 : pw q (t + j) = pw q (j + t % d) := by
        apply pw_congr
        rw [hql, Nat.add_comm j, Nat.add_mod t j, Nat.add_mod (t % d) j, Nat.mod_mod]
      rw [e1, ← wf_rot q j (t % d) (by rw [hql]; exact hm), he,
        ← pw_of_lt q _ (by rw [hql]; exact hm), ← hql, pw_mod]
    have cycm : ∀ c t, pw q (t + c * j) = pw q t := by
      intro c
      induction c with
      | zero => simp
      | succ c ih => intro t; rw [Nat.succ_mul, ← Nat.add_assoc, cyc, ih]
    have hg : Nat.gcd j d < d := lt_of_le_of_lt (Nat.gcd_le_left d hj0) hj
    obtain ⟨c, -, hc⟩ := Nat.exists_mul_mod_eq_gcd hg
    have cycg : ∀ t, pw q (t + Nat.gcd j d) = pw q t := by
      intro t
      rw [← cycm c t]
      apply pw_congr
      rw [hql, Nat.add_mod t (c * j), Nat.mul_comm c j, hc, Nat.add_mod t (Nat.gcd j d),
        Nat.mod_eq_of_lt hg]
    have hg0 : 0 < Nat.gcd j d := Nat.gcd_pos_of_pos_left _ hj0
    have := Nat.find_min hex (m := Nat.gcd j d) hg
    apply this
    refine ⟨hg0, (Nat.gcd_dvd_right j d).trans hdu, fun t _ ht => ?_⟩
    rw [hwq t (by omega), hwq _ ht, cycg]
  · apply list_ext_wf (by simp)
    intro t ht
    rw [wf_win _ _ _ _ ht, Nat.zero_add, hwq t ht]

/-- Minimum of a nonempty finite set of words for the lexicographic order. -/
theorem exists_llt_min (S : Finset (List Bool)) (hS : S.Nonempty) :
    ∃ m ∈ S, ∀ x ∈ S, m = x ∨ llt m x := by
  classical
  induction S using Finset.induction_on with
  | empty => exact absurd hS (by simp)
  | insert a s ha ih =>
    by_cases hs : s.Nonempty
    · obtain ⟨m, hm, hmin⟩ := ih hs
      rcases llt_trichotomy a m with h | h | h
      · refine ⟨a, Finset.mem_insert_self _ _, fun x hx => ?_⟩
        rcases Finset.mem_insert.1 hx with rfl | hx
        · exact Or.inl rfl
        · rcases hmin x hx with rfl | h'
          · exact Or.inr h
          · exact Or.inr (llt_trans h h')
      · subst h
        exact ⟨a, Finset.mem_insert_self _ _, fun x hx => by
          rcases Finset.mem_insert.1 hx with rfl | hx
          · exact Or.inl rfl
          · exact hmin x hx⟩
      · refine ⟨m, Finset.mem_insert_of_mem hm, fun x hx => ?_⟩
        rcases Finset.mem_insert.1 hx with rfl | hx
        · exact Or.inr h
        · exact hmin x hx
    · have : s = ∅ := Finset.not_nonempty_iff_eq_empty.1 hs
      subst this
      exact ⟨a, by simp, fun x hx => by simp at hx; exact Or.inl hx.symm⟩

theorem Prim.rot {q : List Bool} (hq : Prim q) (j : ℕ) : Prim (DSq.rot q j) := by
  have hq0 := hq.1
  have hl := length_pos_of_ne hq0
  refine ⟨fun h => ?_, fun k hk0 hk he => ?_⟩
  · have := congrArg List.length h; rw [length_rot, List.length_nil] at this; omega
  · rw [length_rot] at hk
    rw [rot_rot _ hq0] at he
    have e := congrArg (fun l => DSq.rot l (q.length - j % q.length)) he
    rw [rot_rot _ hq0, rot_rot _ hq0] at e
    have hjm := Nat.mod_lt j hl
    have h1 : (j + k + (q.length - j % q.length)) % q.length = k % q.length := by
      have : j + k + (q.length - j % q.length) ≡ j % q.length + k + (q.length - j % q.length)
          [MOD q.length] := ((Nat.mod_modEq j _).symm.add_right k).add_right _
      rw [show j % q.length + k + (q.length - j % q.length) = k + 1 * q.length by omega] at this
      exact this.trans (Nat.add_mul_mod_self_right k 1 _)
    have h2 : (j + (q.length - j % q.length)) % q.length = 0 := by
      have : j + (q.length - j % q.length) ≡ j % q.length + (q.length - j % q.length)
          [MOD q.length] := (Nat.mod_modEq j _).symm.add_right _
      rw [show j % q.length + (q.length - j % q.length) = q.length by omega] at this
      unfold Nat.ModEq at this
      rw [Nat.mod_self] at this
      exact this
    have e1 : DSq.rot q (j + k + (q.length - j % q.length)) = DSq.rot q k := by
      rw [← rot_mod, h1, rot_mod]
    have e2 : DSq.rot q (j + (q.length - j % q.length)) = q := by
      rw [← rot_mod, h2, rot_zero]
    rw [e1, e2] at e
    exact hq.2 k hk0 hk e

/-- The least rotation of a primitive word is Lyndon. -/
theorem exists_lyndon_rot (q : List Bool) (hq : Prim q) : ∃ j, Lyn (rot q j) := by
  classical
  have hq0 := hq.1
  have hl := length_pos_of_ne hq0
  obtain ⟨p, hpR, hmin⟩ := exists_llt_min ((Finset.range q.length).image (rot q))
    ⟨rot q 0, Finset.mem_image.2 ⟨0, Finset.mem_range.2 hl, rfl⟩⟩
  obtain ⟨j0, -, rfl⟩ := Finset.mem_image.1 hpR
  refine ⟨j0, ?_⟩
  set p := rot q j0 with hp
  have hpP : Prim p := hq.rot j0
  have hpl : p.length = q.length := length_rot _ _
  have hmin' : ∀ k, p = rot p k ∨ llt p (rot p k) := by
    intro k
    apply hmin
    rw [hp, rot_rot _ hq0, ← rot_mod]
    exact Finset.mem_image.2 ⟨_, Finset.mem_range.2 (Nat.mod_lt _ hl), rfl⟩
  have hmis : ∀ k, 0 < k → k < p.length → Mis p (rot p k) := by
    intro k hk0 hk
    rcases hmin' k with h | h
    · exact absurd h.symm (hpP.2 k hk0 hk)
    · exact mis_of_llt h (by simp)
  refine ⟨hpP.1, fun k hk0 hk => ?_⟩
  set d := p.length with hd
  rcases llt_trichotomy p (p.drop k) with h | h | h
  · exact h
  · have := congrArg List.length h; simp at this; omega
  · exfalso
    rcases h with ⟨hlen, hpre⟩ | hm
    · -- `p.drop k` is a prefix of `p`: `p` has period `k`
      simp at hlen hpre
      have per : ∀ t < d - k, wf p (k + t) = wf p t := by
        intro t ht; rw [← wf_drop]; exact hpre t ht
      obtain ⟨j1, hj1a, -, e1, f1, t1⟩ := hmis k hk0 hk
      obtain ⟨j2, hj2a, -, e2, f2, t2⟩ := hmis (d - k) (by omega) (by omega)
      have r1a : ∀ t < d - k, wf (rot p k) t = wf p t := by
        intro t ht
        rw [wf_rot _ _ _ (by omega), pw_of_lt _ _ (by omega), per t ht]
      have r1b : ∀ t, d - k ≤ t → t < d → wf (rot p k) t = wf p (t - (d - k)) := by
        intro t h1 h2
        rw [wf_rot _ _ _ h2, show k + t = (t - (d - k)) + 1 * d by omega, pw_add_mul,
          pw_of_lt _ _ (by omega)]
      have r2a : ∀ t < k, wf (rot p (d - k)) t = wf p (d - k + t) := by
        intro t ht
        rw [wf_rot _ _ _ (by omega), pw_of_lt _ _ (by omega)]
      have r2b : ∀ t, k ≤ t → t < d → wf (rot p (d - k)) t = wf p t := by
        intro t h1 h2
        rw [wf_rot _ _ _ h2, show d - k + t = (t - k) + 1 * d by omega, pw_add_mul,
          pw_of_lt _ _ (by omega), ← per (t - k) (by omega), show k + (t - k) = t by omega]
      have hj1 : d - k ≤ j1 := by
        by_contra hc
        rw [r1a j1 (by omega), f1] at t1; exact Bool.false_ne_true t1
      have hj2 : j2 < k := by
        by_contra hc
        rw [r2b j2 (by omega) hj2a, f2] at t2; exact Bool.false_ne_true t2
      set a1 := j1 - (d - k) with ha1
      have A1 : wf p (d - k + a1) = false := by rw [show d - k + a1 = j1 by omega]; exact f1
      have A2 : wf p a1 = true := by
        rw [← r1b j1 hj1 hj1a]; exact t1
      have A3 : ∀ i < a1, wf p (d - k + i) = wf p i := by
        intro i hi
        rw [e1 (d - k + i) (by omega), r1b _ (by omega) (by omega),
          show d - k + i - (d - k) = i by omega]
      have B2 : wf p (d - k + j2) = true := by
        rw [← r2a j2 hj2]; exact t2
      have B3 : ∀ i < j2, wf p i = wf p (d - k + i) := by
        intro i hi
        rw [e2 i hi, r2a _ (by omega)]
      rcases lt_trichotomy a1 j2 with hc | hc | hc
      · have := B3 a1 hc; rw [A2, A1] at this; exact absurd this (by decide)
      · subst hc; rw [A1] at B2; exact Bool.false_ne_true B2
      · have := A3 j2 hc; rw [B2, f2] at this; exact absurd this (by decide)
    · -- a mismatch: then the rotation by `k` is smaller than `p`
      have : Mis (rot p k) p := by
        refine mis_congr hm (by simp) le_rfl (fun i hi => ?_) (fun i _ => rfl)
        simp at hi
        rw [wf_rot _ _ _ (by omega), wf_drop, pw_of_lt _ _ (by omega)]
      rcases hmin' k with h | h
      · rw [← h] at this; exact mis_irrefl _ this
      · exact llt_asymm h (Or.inr this)

/-- Every nonempty word is a window of `p^ω` of length a multiple of `|p|`, `p` Lyndon. -/
theorem exists_lyndon_repr (u : List Bool) (hu : u ≠ []) :
    ∃ p i k, Lyn p ∧ i < p.length ∧ 1 ≤ k ∧ u.length = k * p.length ∧
      u = win (pw p) i u.length := by
  obtain ⟨q, hq, hdvd, hu'⟩ := exists_prim_power u hu
  obtain ⟨j, hj⟩ := exists_lyndon_rot q hq
  have hq0 := hq.1
  have hl := length_pos_of_ne hq0
  have hul := length_pos_of_ne hu
  set p := rot q j with hp
  have hpl : p.length = q.length := length_rot _ _
  obtain ⟨k, hk⟩ := hdvd
  refine ⟨p, (q.length - j % q.length) % q.length, k, hj, by rw [hpl]; exact Nat.mod_lt _ hl,
    ?_, by rw [hpl, hk, Nat.mul_comm], ?_⟩
  · rcases Nat.eq_zero_or_pos k with h | h
    · rw [h] at hk; omega
    · exact h
  · conv_lhs => rw [hu']
    apply win_ext
    intro t _
    rw [Nat.zero_add, hp, pw_rot _ hq0]
    apply pw_congr
    have hm := Nat.mod_lt j hl
    have h1 : j + ((q.length - j % q.length) % q.length + t) ≡
        j % q.length + ((q.length - j % q.length) + t) [MOD q.length] :=
      Nat.ModEq.add (Nat.mod_modEq j _).symm (Nat.ModEq.add_right t (Nat.mod_modEq _ _))
    rw [show j % q.length + ((q.length - j % q.length) + t) = t + 1 * q.length by omega] at h1
    exact (h1.trans (Nat.add_mul_mod_self_right t 1 _)).symm

end DSq

namespace DSq

theorem Per.eq_of_modEq {f : ℕ → Bool} {q x y t1 t2 : ℕ} (h : Per f q x y) (h1 : x ≤ t1)
    (h2 : x ≤ t2) (h1' : t1 < y) (h2' : t2 < y) (hm : t1 ≡ t2 [MOD q]) : f t1 = f t2 := by
  rcases le_total t1 t2 with hle | hle
  · obtain ⟨c, hc⟩ := (Nat.modEq_iff_dvd' hle).1 hm
    rw [Nat.mul_comm] at hc
    have := h.iter c t1 h1 (by omega)
    rw [this, show t1 + c * q = t2 by omega]
  · obtain ⟨c, hc⟩ := (Nat.modEq_iff_dvd' hle).1 hm.symm
    rw [Nat.mul_comm] at hc
    have := h.iter c t2 h2 (by omega)
    rw [this, show t2 + c * q = t1 by omega]

theorem exists_rep (t x q : ℕ) (hq : 0 < q) : ∃ t', x ≤ t' ∧ t' < x + q ∧ t' ≡ t [MOD q] := by
  refine ⟨x + (t + (q - x % q)) % q, by omega, by have := Nat.mod_lt (t + (q - x % q)) hq; omega, ?_⟩
  have h1 : x + (t + (q - x % q)) % q ≡ x + (t + (q - x % q)) [MOD q] :=
    Nat.ModEq.add_left x (Nat.mod_modEq _ _)
  have hx := Nat.mod_add_div x q
  have hxq := Nat.mod_lt x hq
  have e : x + (t + (q - x % q)) = t + (x / q + 1) * q := by
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (x / q) q]
    generalize q * (x / q) = Z at hx ⊢
    omega
  rw [e] at h1
  exact h1.trans (Nat.add_mul_mod_self_right t _ _)

/-- Chosen Lyndon class of the primitive root of a word. -/
noncomputable def cls (u : List Bool) : List Bool :=
  if h : u = [] then [] else Classical.choose (exists_lyndon_repr u h)

theorem cls_spec (u : List Bool) (h : u ≠ []) : ∃ i k, Lyn (cls u) ∧ i < (cls u).length ∧ 1 ≤ k ∧
    u.length = k * (cls u).length ∧ u = win (pw (cls u)) i u.length := by
  have := Classical.choose_spec (exists_lyndon_repr u h)
  unfold cls
  split_ifs with h'
  · exact absurd h' h
  · exact this

/-- A `q`-periodic factor is a factor of `p^ω`, `p` the class of any of its `q`-blocks. -/
theorem factor_as_class (v : List Bool) (x L q y : ℕ) (hq : 1 ≤ q) (hxy : x ≤ y)
    (hyq : y + q ≤ x + L) (hper : Per (wf v) q x (x + L)) :
    Lyn (cls (win (wf v) y q)) ∧ (cls (win (wf v) y q)).length ∣ q ∧
      ∃ c, ∀ t, x ≤ t → t < x + L → wf v t = pw (cls (win (wf v) y q)) (c + t) := by
  set u := win (wf v) y q with hu
  have hu0 : u ≠ [] := by
    intro h; have := congrArg List.length h; simp [hu] at this; omega
  obtain ⟨i, k, hpL, hi, hk, hlen, hrep⟩ := cls_spec u hu0
  set p := cls u with hp
  have hul : u.length = q := by simp [hu]
  have hdq : p.length ∣ q := ⟨k, by rw [← hul, hlen, Nat.mul_comm]⟩
  refine ⟨hpL, hdq, i + (q - y % q), fun t ht1 ht2 => ?_⟩
  obtain ⟨t', h1, h2, h3⟩ := exists_rep t y q (by omega)
  rw [← hper.eq_of_modEq (t1 := t') (by omega) ht1 (by omega) ht2 h3]
  have e1 : wf v t' = pw p (i + (t' - y)) := by
    have : wf u (t' - y) = wf v (y + (t' - y)) := by rw [hu, wf_win _ _ _ _ (by omega)]
    rw [show y + (t' - y) = t' by omega] at this
    rw [← this, hrep, hul, wf_win _ _ _ _ (by omega)]
  rw [e1]
  apply pw_modeq
  apply Nat.ModEq.of_dvd hdq
  apply Nat.ModEq.add_right_cancel' y
  have hy := Nat.mod_add_div y q
  have hyq' := Nat.mod_lt y (show 0 < q by omega)
  have e2 : i + (t' - y) + y = i + t' := by omega
  have e3 : i + (q - y % q) + t + y = (i + t) + (y / q + 1) * q := by
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (y / q) q]
    generalize q * (y / q) = Z at hy ⊢
    omega
  rw [e2, e3]
  have : i + t' ≡ i + t [MOD q] := Nat.ModEq.add_left i h3
  exact this.trans (Nat.add_mul_mod_self_right (i + t) _ _).symm

/-- Offsets and exponents of odd powers inside a factor of length `L` of `p^ω`, `|p| = d`. -/
def Np (L d : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.range d) ×ˢ (Finset.Icc 1 L)).filter (fun oj => oj.1 + (2 * oj.2 + 1) * d ≤ L)

theorem Opairs_mono {v w p : List Bool} (hvw : ∀ m, fac v m ⊆ fac w m) (hp : p ≠ []) : Opairs v p ⊆ Opairs w p := by
  intro ik hik
  obtain ⟨i, k⟩ := ik
  obtain ⟨h1, h2, h3⟩ := (mem_Opairs hp).1 hik
  exact (mem_Opairs hp).2 ⟨h1, h2, hvw _ h3⟩

theorem Np_le_Opairs (v p : List Bool) (hp : p ≠ []) (x L c : ℕ) (hxL : x + L ≤ v.length)
    (hcls : ∀ t, x ≤ t → t < x + L → wf v t = pw p (c + t)) :
    (Np L p.length).card ≤ (Opairs v p).card := by
  have hd := length_pos_of_ne hp
  let φ : ℕ × ℕ → ℕ × ℕ := fun oj => ((c + x + oj.1) % p.length, oj.2)
  have hinj : Set.InjOn φ (Np L p.length) := by
    intro a ha b hb hab
    simp only [Finset.mem_coe, Np, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
      at ha hb
    simp only [φ, Prod.mk.injEq] at hab
    have h1 : a.1 ≡ b.1 [MOD p.length] := by
      have : c + x + a.1 ≡ c + x + b.1 [MOD p.length] := hab.1
      exact Nat.ModEq.add_left_cancel' _ this
    have h2 : a.1 % p.length = b.1 % p.length := h1
    rw [Nat.mod_eq_of_lt ha.1.1, Nat.mod_eq_of_lt hb.1.1] at h2
    exact Prod.ext h2 hab.2
  have hsub : (Np L p.length).image φ ⊆ Opairs v p := by
    intro z hz
    obtain ⟨⟨o, j⟩, hoj, rfl⟩ := Finset.mem_image.1 hz
    simp only [Np, Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_Icc]
      at hoj
    dsimp only [φ]
    refine (mem_Opairs hp).2 ⟨Nat.mod_lt _ hd, hoj.1.2.1, ?_⟩
    rw [win_pw_mod]
    have : win (pw p) (c + x + o) ((2 * j + 1) * p.length) =
        win (wf v) (x + o) ((2 * j + 1) * p.length) := by
      apply win_ext
      intro k hk
      rw [hcls (x + o + k) (by omega) (by omega)]
      congr 1
      omega
    rw [this]
    exact win_mem_fac (by omega)
  have := Finset.card_le_card hsub
  rwa [Finset.card_image_of_injOn hinj] at this

theorem Np_bound1 (L d : ℕ) (hd : 0 < d) : L ≤ 3 * d + 2 * (Np L d).card := by
  classical
  by_cases hL : L < 3 * d
  · omega
  push Not at hL
  let ψ : ℕ → ℕ × ℕ := fun s => (s % d, (s / d - 1) / 2)
  have himg : (Finset.Icc (3 * d) L).image ψ ⊆ Np L d := by
    intro z hz
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 hz
    rw [Finset.mem_Icc] at hs
    have hsd : 3 ≤ s / d := by
      rw [Nat.le_div_iff_mul_le hd]; omega
    have hds := Nat.div_add_mod s d
    have hmul : (2 * ((s / d - 1) / 2) + 1) * d ≤ (s / d) * d :=
      Nat.mul_le_mul_right d (by omega)
    have hj : (s / d - 1) / 2 ≤ s / d := by omega
    have hsdle : s / d ≤ s := Nat.div_le_self s d
    simp only [Np, Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_Icc, ψ]
    refine ⟨⟨Nat.mod_lt _ hd, by omega, by omega⟩, ?_⟩
    rw [Nat.mul_comm] at hds
    generalize (2 * ((s / d - 1) / 2) + 1) * d = A at hmul ⊢
    generalize s / d * d = B at hmul hds
    omega
  have hfib : ∀ b ∈ (Finset.Icc (3 * d) L).image ψ,
      ((Finset.Icc (3 * d) L).filter (fun s => ψ s = b)).card ≤ 2 := by
    intro b _
    obtain ⟨o, j⟩ := b
    have hsub : (Finset.Icc (3 * d) L).filter (fun s => ψ s = (o, j)) ⊆
        {(2 * j + 1) * d + o, (2 * j + 2) * d + o} := by
      intro s hs
      rw [Finset.mem_filter, Finset.mem_Icc] at hs
      simp only [ψ, Prod.mk.injEq] at hs
      obtain ⟨⟨hs1, _⟩, ho, hj⟩ := hs
      have hsd : 3 ≤ s / d := by
        rw [Nat.le_div_iff_mul_le hd]; omega
      have hds := Nat.div_add_mod s d
      rw [ho] at hds
      have hq : s / d = 2 * j + 1 ∨ s / d = 2 * j + 2 := by omega
      rw [Finset.mem_insert, Finset.mem_singleton]
      rcases hq with hq | hq
      · left; rw [hq, Nat.mul_comm] at hds; omega
      · right; rw [hq, Nat.mul_comm] at hds; omega
    exact (Finset.card_le_card hsub).trans (Finset.card_le_two)
  have h1 := Finset.card_le_mul_card_image _ 2 hfib
  have h2 := Finset.card_le_card himg
  rw [Nat.card_Icc] at h1
  omega

theorem Np_bound2 (L d q M : ℕ) (hd : 0 < d) (hdq : d ∣ q) (hM : (Np L d).card ≤ M)
    (hMq : M < q) : L ≤ 3 * q + M := by
  classical
  by_contra hc
  push Not at hc
  obtain ⟨e, rfl⟩ := hdq
  rcases Nat.lt_or_ge e 2 with he | he
  · have he1 : e = 1 := by
      rcases Nat.lt_or_ge e 1 with h | h
      · have : e = 0 := by omega
        subst this; simp at hMq
      · omega
    subst he1
    rw [Nat.mul_one] at hc hMq
    have hsub : (Finset.range (min d (M + 2))).image (fun o => (o, 1)) ⊆ Np L d := by
      intro z hz
      obtain ⟨o, ho, rfl⟩ := Finset.mem_image.1 hz
      rw [Finset.mem_range] at ho
      simp only [Np, Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_Icc]
      refine ⟨⟨by omega, le_rfl, by omega⟩, by omega⟩
    have := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ (fun a b h => by simpa using h), Finset.card_range]
      at this
    omega
  · have hsub : (Finset.range d) ×ˢ (Finset.Icc 1 e) ⊆ Np L d := by
      intro z hz
      obtain ⟨o, j⟩ := z
      rw [Finset.mem_product, Finset.mem_range, Finset.mem_Icc] at hz
      dsimp only at hz
      simp only [Np, Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_Icc]
      have h1 : (2 * j + 1) * d ≤ (2 * e + 1) * d := Nat.mul_le_mul_right d (by omega)
      have h2 : (2 * e + 2) * d ≤ (3 * e) * d := Nat.mul_le_mul_right d (by omega)
      have e1 : (2 * e + 2) * d = (2 * e + 1) * d + d := by ring
      have e2 : (3 * e) * d = 3 * (d * e) := by ring
      have h3 : e ≤ d * e := Nat.le_mul_of_pos_left e hd
      rw [e1, e2] at h2
      generalize (2 * j + 1) * d = A at h1 ⊢
      generalize (2 * e + 1) * d = B at h1 h2
      generalize d * e = C at h2 h3 hc
      omega
    have := Finset.card_le_card hsub
    rw [Finset.card_product, Finset.card_range, Nat.card_Icc] at this
    have e3 : e + 1 - 1 = e := by omega
    rw [e3] at this
    omega

/-- Paper Corollary 1, with the odd powers counted in a superword `w`. -/
theorem cor1 (w v : List Bool) (hvw : ∀ m, fac v m ⊆ fac w m) (x L q y : ℕ) (hq : 1 ≤ q) (hxL : x + L ≤ v.length) (hper : Per (wf v) q x (x + L))
    (hxy : x ≤ y) (hyq : y + q ≤ x + L) :
    L ≤ 3 * q + 2 * (Opairs w (cls (win (wf v) y q))).card ∧
      ((Opairs w (cls (win (wf v) y q))).card < q →
        L ≤ 3 * q + (Opairs w (cls (win (wf v) y q))).card) := by
  obtain ⟨hpL, hdq, c, hc⟩ := factor_as_class v x L q y hq hxy hyq hper
  set p := cls (win (wf v) y q)
  have hp0 := hpL.ne_nil
  have hd := length_pos_of_ne hp0
  have hdle : p.length ≤ q := Nat.le_of_dvd (by omega) hdq
  have h1 := Np_le_Opairs v p hp0 x L c hxL hc
  have h2 := Finset.card_le_card (Opairs_mono hvw hp0)
  have h3 := Np_bound1 L p.length hd
  refine ⟨by omega, fun hlt => ?_⟩
  exact Np_bound2 L p.length q _ hd hdq (h1.trans h2) hlt

end DSq

namespace DSq

/-- A period `g` holding on a window of length `≥ p + g` of a `p`-periodic interval extends. -/
theorem Per.extend {f : ℕ → Bool} {p g x1 y1 x2 y2 : ℕ} (hp : Per f p x1 y1) (hg : Per f g x2 y2)
    (h0 : 0 < p) (hx : x1 ≤ x2) (hy : y2 ≤ y1) (hlen : x2 + p + g ≤ y2) : Per f g x1 y1 := by
  intro t ht1 ht2
  obtain ⟨t', h1, h2, h3⟩ := exists_rep t x2 p h0
  rw [hp.eq_of_modEq (t1 := t) (t2 := t') ht1 (by omega) (by omega) (by omega) h3.symm,
    hp.eq_of_modEq (t1 := t + g) (t2 := t' + g) (by omega) (by omega) ht2 (by omega)
      (Nat.ModEq.add_right g h3.symm)]
  exact hg t' h1 (by omega)

theorem arith_case1 (n a b i j g O p : ℕ) (hp : i = p + j) (hpj : p < j) (hij : j < i)
    (hg : n = a + b + g) (_hab : a + b < n) (hic : i + b < n) (hai : a + i ≤ n) (_hbj : b + j ≤ n)
    (hjh : g + O < j) :
    1 ≤ p ∧ 1 ≤ j - p ∧ i = 2 * p + (j - p) ∧ j ≤ p + (j - p) ∧
      a + p - (n - b - i) + g = 3 * p + (j - p) ∧
      a + j - (n - b - (j - p)) + g = p + 2 * (j - p) ∧
      n - b - i + (a + p - (n - b - i)) ≤ n ∧
      n - b - (j - p) + (a + j - (n - b - (j - p))) ≤ n := by
  omega

theorem arith_case2 (n a b i j g O p : ℕ) (hp : i = p + j) (hpj : j < p) (hij : j < i)
    (hg : n = a + b + g) (_hab : a + b < n) (hic : i + b < n) (hai : a + i ≤ n) (_hbj : b + j ≤ n)
    (hjh : g + O < j) :
    1 ≤ j ∧ 1 ≤ p - j ∧ i = 2 * j + (p - j) ∧ j ≤ j + (p - j) ∧
      a + i - (n - b - j) + g = 3 * j + (p - j) ∧
      a + (p - j) - (n - b - p) + g = j + 2 * (p - j) ∧
      n - b - j + (a + i - (n - b - j)) ≤ n ∧
      n - b - p + (a + (p - j) - (n - b - p)) ≤ n := by
  omega

/-- Paper Proposition 4, abstract form (`i ≥ j` case), with an oracle `Mb` for Corollary 1. -/
theorem prop4_core (f : ℕ → Bool) (n a b i j O : ℕ) (Mb : ℕ → ℕ → ℕ)
    (unb : ∀ q, 0 < q → q < n → ¬ Per f q 0 n)
    (hi1 : 1 ≤ i) (hin : i < n) (hai : a + i ≤ n) (hPi : ∀ t < a, f t = f (t + i))
    (himin : ∀ i', 0 < i' → i' < i → i' + a ≤ n → ¬ ∀ t < a, f t = f (t + i'))
    (hj1 : 1 ≤ j) (hbj : b + j ≤ n) (hQj : ∀ t, n - b ≤ t → t < n → f (t - j) = f t)
    (hij : j ≤ i)
    (C1 : ∀ x L q y, 1 ≤ q → q ≤ L → x + L ≤ n → Per f q x (x + L) → x ≤ y → y + q ≤ x + L →
      L ≤ 3 * q + 2 * Mb y q)
    (C2 : ∀ x L q y, 1 ≤ q → q ≤ L → x + L ≤ n → Per f q x (x + L) → x ≤ y → y + q ≤ x + L →
      Mb y q < q → L ≤ 3 * q + Mb y q)
    (C3 : ∀ y q, Mb y q ≤ O)
    (C4 : ∀ x1 L1 r y1 x2 L2 s y2, 1 ≤ r → r ≤ L1 → x1 + L1 ≤ n → Per f r x1 (x1 + L1) →
      x1 ≤ y1 → y1 + r ≤ x1 + L1 →
      1 ≤ s → s ≤ L2 → x2 + L2 ≤ n → Per f s x2 (x2 + L2) → x2 ≤ y2 → y2 + s ≤ x2 + L2 →
      Mb y1 r + Mb y2 s ≤ O ∨ ∃ e, 1 ≤ e ∧ e ∣ r ∧ e ∣ s ∧ Per f e x1 (x1 + L1)) :
    a + b < n ∧ n ≤ 16 * (n - a - b) + 16 * O := by
  have PP : Per f i 0 (a + i) := fun t _ ht => hPi t (by omega)
  have PQ : Per f j (n - b - j) n := fun t ht1 ht2 => by
    have := hQj (t + j) (by omega) ht2
    rwa [Nat.add_sub_cancel] at this
  -- Step 0: `a + b < n`
  have hab : a + b < n := by
    by_contra hc
    push Not at hc
    have hX : n - b - j + (i + j) ≤ a + i := by omega
    have F := fine_wilf f (n - b - j) (a + i - (n - b - j)) (i + j) i j le_rfl hi1 hj1
      (by omega) (PP.mono (by omega) (by omega)) (PQ.mono le_rfl (by omega))
    have hg0 : 0 < Nat.gcd i j := Nat.gcd_pos_of_pos_left _ hi1
    have hgi : Nat.gcd i j ≤ i := Nat.gcd_le_left _ hi1
    have hgj : Nat.gcd i j ≤ j := Nat.gcd_le_right _ hj1
    have E1 := PP.extend F (by omega) (Nat.zero_le _) (by omega) (by omega)
    have E2 := PQ.extend F (by omega) le_rfl (by omega) (by omega)
    exact unb _ hg0 (by omega) (E1.glue E2 (Nat.zero_le _) (by omega) (by omega))
  refine ⟨hab, ?_⟩
  by_contra hcon
  push Not at hcon
  obtain ⟨g, hg⟩ : ∃ g, n = a + b + g := ⟨n - a - b, by omega⟩
  rw [show n - a - b = g by omega] at hcon
  have C3' := C3
  -- (1)
  have hPP : Per f i 0 (0 + (a + i)) := by rw [Nat.zero_add]; exact PP
  have hQQ : Per f j (n - b - j) (n - b - j + (b + j)) := by
    rw [show n - b - j + (b + j) = n by omega]; exact PQ
  have h1a := C1 0 (a + i) i 0 hi1 (by omega) (by omega) hPP le_rfl (by omega)
  have h1b := C1 (n - b - j) (b + j) j (n - b - j) hj1 (by omega) (by omega) hQQ le_rfl
    (by omega)
  have M0 := C3 0 i
  have M1 := C3 (n - b - j) j
  have h1c : i ≤ 2 * j + g + 2 * O := by
    by_cases hig : g ≤ i
    · have hA : Per f j (n - b - j) (n - b - j + (i + j - g)) :=
        PQ.mono le_rfl (by omega)
      have := C1 (n - b - j) (i + j - g) j (n - b - j) hj1 (by omega) (by omega) hA le_rfl
        (by omega)
      omega
    · omega
  have hjh : g + O < j := by
    by_contra hc; push Not at hc; omega
  -- (2)
  have h2a := C2 0 (a + i) i 0 hi1 (by omega) (by omega) hPP le_rfl (by omega) (by omega)
  have h2b := C2 (n - b - j) (b + j) j (n - b - j) hj1 (by omega) (by omega) hQQ le_rfl
    (by omega) (by omega)
  -- (3) `j ∤ i`
  have hndvd : ¬ j ∣ i := by
    intro hd
    have Qi : Per f i (n - b - j) n := PQ.of_dvd hd
    exact unb i (by omega) hin (PP.glue Qi (Nat.zero_le _) (by omega) (by omega))
  have hij' : j < i := by
    rcases Nat.lt_or_ge j i with h | h
    · exact h
    · exact absurd (show i = j by omega ▸ dvd_rfl) hndvd
  have hi2j : i ≠ 2 * j := by
    intro h; exact hndvd ⟨2, by rw [h, Nat.mul_comm]⟩
  obtain ⟨p, hp⟩ : ∃ p, i = p + j := ⟨i - j, by omega⟩
  -- (4)
  have hic : i + b < n := by
    by_contra hc
    push Not at hc
    apply himin p (by omega) (by omega) (by omega)
    intro t ht
    rw [hPi t ht, ← hQj (t + i) (by omega) (by omega)]
    congr 1; omega
  have PX : Per f p (n - b - i) (a + p) := by
    intro t ht1 ht2
    rw [hPi t (by omega), ← hQj (t + i) (by omega) (by omega)]
    congr 1; omega
  -- (5) the factors `A` (period `r`) and `B` (period `s`)
  obtain ⟨r, s, xA, LA, xB, LB, hr1, hs1, hirs, hjrs, hLA, hLB, hxA, hxB, PA, PB⟩ :
      ∃ r s xA LA xB LB, 1 ≤ r ∧ 1 ≤ s ∧ i = 2 * r + s ∧ j ≤ r + s ∧ LA + g = 3 * r + s ∧
        LB + g = r + 2 * s ∧ xA + LA ≤ n ∧ xB + LB ≤ n ∧ Per f r xA (xA + LA) ∧
        Per f s xB (xB + LB) := by
    rcases Nat.lt_or_ge p j with hpj | hpj
    · obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8⟩ :=
        arith_case1 n a b i j g O p hp hpj hij' hg hab hic hai hbj hjh
      refine ⟨p, j - p, n - b - i, a + p - (n - b - i), n - b - (j - p), a + j - (n - b - (j - p)),
        c1, c2, c3, c4, c5, c6, c7, c8, ?_, ?_⟩ <;> clear c1 c2 c3 c4 c5 c6 c7 c8
      · rw [show n - b - i + (a + p - (n - b - i)) = a + p by omega]; exact PX
      · intro t ht1 ht2
        have e1 := PX.back t (by omega) (by omega)
        have e2 := PQ (t - p) (by omega) (by omega)
        rw [e1, e2]; congr 1; omega
    · have hpj' : j < p := by
        rcases Nat.lt_or_ge j p with h | h
        · exact h
        · exfalso; apply hi2j; omega
      obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8⟩ :=
        arith_case2 n a b i j g O p hp hpj' hij' hg hab hic hai hbj hjh
      refine ⟨j, p - j, n - b - j, a + i - (n - b - j), n - b - p, a + (p - j) - (n - b - p),
        c1, c2, c3, c4, c5, c6, c7, c8, ?_, ?_⟩ <;> clear c1 c2 c3 c4 c5 c6 c7 c8
      · exact PQ.mono le_rfl (by omega)
      · intro t ht1 ht2
        have e1 := PX t (by omega) (by omega)
        have e2 := hQj (t + p) (by omega) (by omega)
        rw [e1, ← e2]; congr 1; omega
  -- (6)
  have hs6 : s ≤ g + 2 * O := by
    by_cases hrA : r ≤ LA
    · have := C1 xA LA r xA hr1 hrA hxA PA le_rfl (by omega)
      have := C3 xA r
      omega
    · omega
  have hrh : g + O < r := by
    by_contra hc; push Not at hc; omega
  have hsA : s ≤ g + Mb xA r := by
    have := C2 xA LA r xA hr1 (by omega) hxA PA le_rfl (by omega) (by have := C3 xA r; omega)
    omega
  have hrB : r ≤ s + g + 2 * Mb xB s := by
    have := C1 xB LB s xB hs1 (by omega) hxB PB le_rfl (by omega)
    omega
  -- (7)
  have hab7 : Mb xA r + Mb xB s ≤ O := by
    rcases C4 xA LA r xA xB LB s xB hr1 (by omega) hxA PA le_rfl (by omega) hs1 (by omega) hxB PB
      le_rfl (by omega) with h | ⟨e, he1, her, hes, hPe⟩
    · exact h
    · exfalso
      have hes' : e ≤ s := Nat.le_of_dvd (by omega) hes
      have hMA := C3 xA r
      have h2e : 2 * e ≤ r := by
        have : e ∣ r - e := Nat.dvd_sub her dvd_rfl
        have := Nat.le_of_dvd (by omega) this
        omega
      have := C1 xA LA e xA he1 (by omega) hxA hPe le_rfl (by omega)
      have := C3 xA e
      omega
  have hrs : r + s ≤ 3 * g + 2 * O := by omega
  -- (8)
  have h8 : n ≤ 2 * i + j := by
    by_contra hc
    push Not at hc
    apply unb (2 * i + j) (by omega) hc
    intro t _ ht
    rw [hPi t (by omega), hPi (t + i) (by omega), ← hQj (t + (2 * i + j)) (by omega) ht]
    congr 1; omega
  omega

end DSq

namespace DSq

/-- Number of distinct odd powers (exponent `≥ 3`) in `w`, counted by Lyndon classes. -/
noncomputable def Osum (w : List Bool) : ℕ := by
  classical exact ((cand w).filter Lyn).sum (fun p => (Opairs w p).card)

theorem cls_cases (u : List Bool) : cls u = [] ∨ Lyn (cls u) := by
  by_cases h : u = []
  · left; unfold cls; simp [h]
  · right; obtain ⟨_, _, h1, _⟩ := cls_spec u h; exact h1

theorem Opairs_nil (w : List Bool) : Opairs w [] = ∅ := by
  classical
  unfold Opairs
  simp

theorem cand_of_Opairs (w p : List Bool) (h : (Opairs w p).card ≠ 0) : p ∈ cand w := by
  by_cases hp : p = []
  · rw [hp, Opairs_nil] at h; simp at h
  obtain ⟨⟨i, k⟩, hik⟩ := Finset.card_ne_zero.1 h
  obtain ⟨h1, h2, h3⟩ := (mem_Opairs hp).1 hik
  have hd := length_pos_of_ne hp
  set d := p.length with hdd
  set o := (d - i % d) % d with ho
  have hod : o < d := Nat.mod_lt _ hd
  have hle : o + d ≤ (2 * k + 1) * d := by
    have : 3 * d ≤ (2 * k + 1) * d := Nat.mul_le_mul_right d (by omega)
    omega
  have := fac_infix_win h3 hle
  have hm : (i + o) % d = 0 := by
    have hi := Nat.mod_lt i hd
    have e1 : i + o ≡ i % d + (d - i % d) [MOD d] :=
      Nat.ModEq.add (Nat.mod_modEq i d).symm (Nat.mod_modEq _ d)
    rw [show i % d + (d - i % d) = d by omega] at e1
    unfold Nat.ModEq at e1
    rw [Nat.mod_self] at e1
    exact e1
  rw [← win_pw_mod, ← hdd, hm, hdd, win_pw_zero] at this
  obtain ⟨y, hy, -⟩ := mem_fac.1 this
  exact Finset.mem_biUnion.2 ⟨p.length, Finset.mem_range.2 (by omega), this⟩

theorem sum_le_Osum (w : List Bool) (U : Finset (List Bool)) (hU : ∀ p ∈ U, p = [] ∨ Lyn p) :
    U.sum (fun p => (Opairs w p).card) ≤ Osum w := by
  classical
  unfold Osum
  apply Finset.sum_le_sum_of_ne_zero
  intro p hp hne
  rw [Finset.mem_filter]
  refine ⟨cand_of_Opairs w p hne, ?_⟩
  rcases hU p hp with h | h
  · rw [h, Opairs_nil] at hne; simp at hne
  · exact h

theorem per_rev (f : ℕ → Bool) (n q x L : ℕ) (hxL : x + L ≤ n)
    (h : Per (fun t => f (n - 1 - t)) q x (x + L)) : Per f q (n - x - L) (n - x) := by
  intro u hu1 hu2
  have := h (n - 1 - (u + q)) (by omega) (by omega)
  simp only at this
  rw [show n - 1 - (n - 1 - (u + q)) = u + q by omega,
    show n - 1 - (n - 1 - (u + q) + q) = u by omega] at this
  exact this.symm

theorem per_rev' (f : ℕ → Bool) (n q x L : ℕ) (hxL : x + L ≤ n)
    (h : Per f q (n - x - L) (n - x)) : Per (fun t => f (n - 1 - t)) q x (x + L) := by
  intro t ht1 ht2
  have := h (n - 1 - (t + q)) (by omega) (by omega)
  show f (n - 1 - t) = f (n - 1 - (t + q))
  rw [show n - 1 - t = n - 1 - (t + q) + q by omega]
  exact this.symm

theorem Hv_min (v : List Bool) : ∀ h < Hv v, ¬ PreUniq v h := by
  classical
  intro h hh
  unfold Hv at hh
  exact Nat.find_min _ hh

theorem Kv_min (v : List Bool) : ∀ h < Kv v, ¬ SufUniq v h := by
  classical
  intro h hh
  unfold Kv at hh
  exact Nat.find_min _ hh

/-- Paper Proposition 4 for a Lyndon factor `v` of `w`, odd powers counted in `w`. -/
theorem prop4 (w v : List Bool) (hv : Lyn v) (hv2 : 2 ≤ v.length)
    (hvw : ∀ m, fac v m ⊆ fac w m) :
    v.length ≤ 16 * (v.length + 2 - Hv v - Kv v) + 16 * Osum w := by
  classical
  set n := v.length with hn
  set f := wf v with hf
  have hH1 := Hv_pos hv.ne_nil
  have hK1 := Kv_pos hv.ne_nil
  have hHl := Hv_le v
  have hKl := Kv_le v
  set a := Hv v - 1 with ha
  set b := Kv v - 1 with hb
  have unb : ∀ q, 0 < q → q < n → ¬ Per f q 0 n := fun q h1 h2 hp => hv.no_period h1 h2 hp
  have exi : ∃ i, 0 < i ∧ i + a ≤ n ∧ ∀ t < a, f t = f (t + i) := by
    by_cases ha0 : a = 0
    · exact ⟨1, by omega, by omega, fun t ht => by omega⟩
    · have hnot := Hv_min v a (by omega)
      unfold PreUniq at hnot
      push Not at hnot
      obtain ⟨z, hz1, hz2, hz3⟩ := hnot
      exact ⟨z, by omega, by omega, fun t ht => by rw [Nat.add_comm t z]; exact (hz2 t ht).symm⟩
  have exj : ∃ j, 0 < j ∧ j + b ≤ n ∧ ∀ t, n - b ≤ t → t < n → f (t - j) = f t := by
    by_cases hb0 : b = 0
    · exact ⟨1, by omega, by omega, fun t h1 h2 => by omega⟩
    · have hnot := Kv_min v b (by omega)
      unfold SufUniq at hnot
      push Not at hnot
      obtain ⟨z, hz1, hz2, hz3⟩ := hnot
      refine ⟨n - b - z, by omega, by omega, fun t h1 h2 => ?_⟩
      have := hz2 (t - (n - b)) (by omega)
      rw [show z + (t - (n - b)) = t - (n - b - z) by omega,
        show n - b + (t - (n - b)) = t by omega] at this
      exact this
  set i := Nat.find exi with hi
  set j := Nat.find exj with hj
  obtain ⟨hi1, hai, hPi⟩ := Nat.find_spec exi
  obtain ⟨hj1, hbj, hQj⟩ := Nat.find_spec exj
  have himin : ∀ i', 0 < i' → i' < i → i' + a ≤ n → ¬ ∀ t < a, f t = f (t + i') :=
    fun i' h1 h2 h3 h4 => Nat.find_min exi h2 ⟨h1, h3, h4⟩
  have hjmin : ∀ j', 0 < j' → j' < j → j' + b ≤ n →
      ¬ ∀ t, n - b ≤ t → t < n → f (t - j') = f t :=
    fun j' h1 h2 h3 h4 => Nat.find_min exj h2 ⟨h1, h3, h4⟩
  have hin : i < n := by
    by_cases ha0 : a = 0
    · have : i ≤ 1 := Nat.find_min' exi ⟨by omega, by omega, fun t ht => by omega⟩
      omega
    · omega
  have hjn : j < n := by
    by_cases hb0 : b = 0
    · have : j ≤ 1 := Nat.find_min' exj ⟨by omega, by omega, fun t h1 h2 => by omega⟩
      omega
    · omega
  -- the oracle
  set Mb : ℕ → ℕ → ℕ := fun y q => (Opairs w (cls (win f y q))).card with hMb
  have C1 : ∀ x L q y, 1 ≤ q → q ≤ L → x + L ≤ n → Per f q x (x + L) → x ≤ y →
      y + q ≤ x + L → L ≤ 3 * q + 2 * Mb y q :=
    fun x L q y hq _ hxL hper hxy hyq => (cor1 w v hvw x L q y hq hxL hper hxy hyq).1
  have C2 : ∀ x L q y, 1 ≤ q → q ≤ L → x + L ≤ n → Per f q x (x + L) → x ≤ y →
      y + q ≤ x + L → Mb y q < q → L ≤ 3 * q + Mb y q :=
    fun x L q y hq _ hxL hper hxy hyq => (cor1 w v hvw x L q y hq hxL hper hxy hyq).2
  have C3 : ∀ y q, Mb y q ≤ Osum w := by
    intro y q
    have := sum_le_Osum w {cls (win f y q)} (by
      intro p hp; rw [Finset.mem_singleton] at hp; rw [hp]; exact cls_cases _)
    rwa [Finset.sum_singleton] at this
  have C4 : ∀ x1 L1 r y1 x2 L2 s y2, 1 ≤ r → r ≤ L1 → x1 + L1 ≤ n → Per f r x1 (x1 + L1) →
      x1 ≤ y1 → y1 + r ≤ x1 + L1 →
      1 ≤ s → s ≤ L2 → x2 + L2 ≤ n → Per f s x2 (x2 + L2) → x2 ≤ y2 → y2 + s ≤ x2 + L2 →
      Mb y1 r + Mb y2 s ≤ Osum w ∨ ∃ e, 1 ≤ e ∧ e ∣ r ∧ e ∣ s ∧ Per f e x1 (x1 + L1) := by
    intro x1 L1 r y1 x2 L2 s y2 hr _ _ hP1 hxy1 hyr1 hs _ _ hP2 hxy2 hys2
    obtain ⟨hL1, hd1, c1, hc1⟩ := factor_as_class v x1 L1 r y1 hr hxy1 hyr1 hP1
    obtain ⟨hL2, hd2, c2, hc2⟩ := factor_as_class v x2 L2 s y2 hs hxy2 hys2 hP2
    by_cases heq : cls (win f y1 r) = cls (win f y2 s)
    · right
      refine ⟨(cls (win f y1 r)).length, length_pos_of_ne hL1.ne_nil, hd1,
        by rw [heq]; exact hd2, fun t h1 h2 => ?_⟩
      rw [hf, hc1 t h1 (by omega), hc1 _ (by omega) h2, ← Nat.add_assoc, pw_add_len]
    · left
      have := sum_le_Osum w {cls (win f y1 r), cls (win f y2 s)} (by
        intro p hp
        rcases Finset.mem_insert.1 hp with h | h
        · rw [h]; exact cls_cases _
        · rw [Finset.mem_singleton.1 h]; exact cls_cases _)
      rwa [Finset.sum_pair heq] at this
  rcases le_total j i with hji | hij
  · obtain ⟨hab, hbd⟩ := prop4_core f n a b i j (Osum w) Mb unb hi1 hin (by omega) hPi himin hj1 (by omega) hQj
      hji C1 C2 C3 C4
    omega
  · -- reversed word
    set f' : ℕ → Bool := fun t => f (n - 1 - t) with hf'
    set Mb' : ℕ → ℕ → ℕ := fun y q => Mb (n - y - q) q with hMb'
    have unb' : ∀ q, 0 < q → q < n → ¬ Per f' q 0 n := by
      intro q h1 h2 hp
      have := per_rev f n q 0 n (by omega) (by rw [Nat.zero_add]; exact hp)
      rw [Nat.sub_zero, Nat.sub_self] at this
      exact unb q h1 h2 this
    have hPi' : ∀ t < b, f' t = f' (t + j) := by
      intro t ht
      have := hQj (n - 1 - t) (by omega) (by omega)
      show f (n - 1 - t) = f (n - 1 - (t + j))
      rw [← this]; congr 1; omega
    have himin' : ∀ j', 0 < j' → j' < j → j' + b ≤ n → ¬ ∀ t < b, f' t = f' (t + j') := by
      intro j' h1 h2 h3 hall
      apply hjmin j' h1 h2 h3
      intro t ht1 ht2
      have := hall (n - 1 - t) (by omega)
      simp only [hf'] at this
      rw [show n - 1 - (n - 1 - t) = t by omega, show n - 1 - (n - 1 - t + j') = t - j' by omega]
        at this
      exact this.symm
    have hQj' : ∀ t, n - a ≤ t → t < n → f' (t - i) = f' t := by
      intro t h1 h2
      have := hPi (n - 1 - t) (by omega)
      show f (n - 1 - (t - i)) = f (n - 1 - t)
      rw [this]; congr 1; omega
    have C1' : ∀ x L q y, 1 ≤ q → q ≤ L → x + L ≤ n → Per f' q x (x + L) → x ≤ y →
        y + q ≤ x + L → L ≤ 3 * q + 2 * Mb' y q := by
      intro x L q y hq hqL hxL hper hxy hyq
      exact C1 (n - x - L) L q (n - y - q) hq hqL (by omega)
        (by rw [show n - x - L + L = n - x by omega]; exact per_rev f n q x L hxL hper)
        (by omega) (by omega)
    have C2' : ∀ x L q y, 1 ≤ q → q ≤ L → x + L ≤ n → Per f' q x (x + L) → x ≤ y →
        y + q ≤ x + L → Mb' y q < q → L ≤ 3 * q + Mb' y q := by
      intro x L q y hq hqL hxL hper hxy hyq hlt
      exact C2 (n - x - L) L q (n - y - q) hq hqL (by omega)
        (by rw [show n - x - L + L = n - x by omega]; exact per_rev f n q x L hxL hper)
        (by omega) (by omega) hlt
    have C3' : ∀ y q, Mb' y q ≤ Osum w := fun y q => C3 _ _
    have C4' : ∀ x1 L1 r y1 x2 L2 s y2, 1 ≤ r → r ≤ L1 → x1 + L1 ≤ n →
        Per f' r x1 (x1 + L1) → x1 ≤ y1 → y1 + r ≤ x1 + L1 →
        1 ≤ s → s ≤ L2 → x2 + L2 ≤ n → Per f' s x2 (x2 + L2) → x2 ≤ y2 → y2 + s ≤ x2 + L2 →
        Mb' y1 r + Mb' y2 s ≤ Osum w ∨ ∃ e, 1 ≤ e ∧ e ∣ r ∧ e ∣ s ∧ Per f' e x1 (x1 + L1) := by
      intro x1 L1 r y1 x2 L2 s y2 hr hrL hx1 hP1 hxy1 hyr1 hs hsL hx2 hP2 hxy2 hys2
      rcases C4 (n - x1 - L1) L1 r (n - y1 - r) (n - x2 - L2) L2 s (n - y2 - s) hr hrL (by omega)
        (by rw [show n - x1 - L1 + L1 = n - x1 by omega]; exact per_rev f n r x1 L1 hx1 hP1)
        (by omega) (by omega) hs hsL (by omega)
        (by rw [show n - x2 - L2 + L2 = n - x2 by omega]; exact per_rev f n s x2 L2 hx2 hP2)
        (by omega) (by omega) with h | ⟨e, he1, her, hes, hPe⟩
      · exact Or.inl h
      · refine Or.inr ⟨e, he1, her, hes, per_rev' f n e x1 L1 hx1 ?_⟩
        rwa [show n - x1 - L1 + L1 = n - x1 by omega] at hPe
    obtain ⟨hab, hbd⟩ := prop4_core f' n b a j i (Osum w) Mb' unb' hj1 hjn (by omega) hPi' himin' hi1
      (by omega) hQj' hij C1' C2' C3' C4'
    omega

end DSq

namespace DSq

open Boundless.Problems.Curated.DistinctSquaresSqrtDeficit

theorem infix_win {l w : List Bool} (h : l <:+: w) :
    ∃ x, x + l.length ≤ w.length ∧ l = win (wf w) x l.length := by
  obtain ⟨s, t, rfl⟩ := h
  refine ⟨s.length, by simp, ?_⟩
  apply list_ext_wf (by simp)
  intro k hk
  rw [wf_win _ _ _ _ hk]
  simp only [wf, List.getD_eq_getElem?_getD]
  rw [List.append_assoc, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
    List.getElem?_append_left hk]

theorem cand_of_win (w p : List Bool) (hp : p ≠ []) (i L : ℕ) (hL : 2 * p.length ≤ L)
    (h : win (pw p) i L ∈ fac w L) : p ∈ cand w := by
  have hd := length_pos_of_ne hp
  set d := p.length with hdd
  set o := (d - i % d) % d with ho
  have hod : o < d := Nat.mod_lt _ hd
  have := fac_infix_win h (show o + d ≤ L by omega)
  have hm : (i + o) % d = 0 := by
    have hi := Nat.mod_lt i hd
    have e1 : i + o ≡ i % d + (d - i % d) [MOD d] :=
      Nat.ModEq.add (Nat.mod_modEq i d).symm (Nat.mod_modEq _ d)
    rw [show i % d + (d - i % d) = d by omega] at e1
    unfold Nat.ModEq at e1
    rw [Nat.mod_self] at e1
    exact e1
  rw [← win_pw_mod, ← hdd, hm, hdd, win_pw_zero] at this
  obtain ⟨y, hy, -⟩ := mem_fac.1 this
  exact Finset.mem_biUnion.2 ⟨p.length, Finset.mem_range.2 (by omega), this⟩

theorem fac_sub_of_mem {w p : List Bool} (h : p ∈ fac w p.length) (m : ℕ) :
    fac p m ⊆ fac w m := by
  obtain ⟨y, hy, hpy⟩ := mem_fac.1 h
  intro u hu
  obtain ⟨x, hx, rfl⟩ := mem_fac.1 hu
  refine mem_fac.2 ⟨y + x, by omega, win_ext (fun k hk => ?_)⟩
  conv_lhs => rw [hpy]
  rw [wf_win _ _ _ _ (by omega), Nat.add_assoc]

theorem mem_cand {w p : List Bool} (h : p ∈ cand w) : p ∈ fac w p.length := by
  obtain ⟨m, -, hm⟩ := Finset.mem_biUnion.1 h
  obtain ⟨x, hx, rfl⟩ := mem_fac.1 hm
  rw [length_win]
  exact win_mem_fac hx

open Classical in
/-- The squares of `w` are counted by Lyndon classes. -/
theorem numSquares_le (w : List Bool) :
    numSquares w ≤ ((cand w).filter Lyn).sum (fun p => (Epairs w p).card) := by
  classical
  set S := (cand w).filter Lyn
  set T : Finset (List Bool × (ℕ × ℕ)) := S.biUnion (fun p => (Epairs w p).image (fun ik => (p, ik)))
  let G : List Bool × (ℕ × ℕ) → List Bool := fun z => win (pw z.1) z.2.1 (z.2.2 * z.1.length)
  have hsub : squareRoots w ⊆ ↑(T.image G) := by
    rintro u ⟨hu, huu⟩
    obtain ⟨p, i, k, hpL, hi, hk, hlen, hrep⟩ := exists_lyndon_repr u hu
    have hp0 := hpL.ne_nil
    have huu' : u ++ u = win (pw p) i (2 * k * p.length) := by
      rw [show 2 * k * p.length = u.length + u.length by rw [hlen]; ring, win_add]
      conv_lhs => rw [hrep]
      congr 1
      apply win_ext
      intro t _
      rw [hlen, Nat.add_assoc, Nat.add_comm (k * p.length) t, ← Nat.add_assoc, pw_add_mul]
    obtain ⟨x, hx, hxe⟩ := infix_win huu
    have hlen2 : (u ++ u).length = 2 * k * p.length := by
      rw [List.length_append, hlen]; ring
    have hmem : win (pw p) i (2 * k * p.length) ∈ fac w (2 * k * p.length) := by
      rw [← huu', hxe, hlen2]
      rw [hlen2] at hx
      exact win_mem_fac hx
    have hE : (i, k) ∈ Epairs w p := (mem_Epairs hp0).2 ⟨hi, hk, hmem⟩
    have hpc : p ∈ cand w := cand_of_win w p hp0 i _ (by
      have : 2 * 1 * p.length ≤ 2 * k * p.length := Nat.mul_le_mul_right _ (by omega)
      omega) hmem
    refine Finset.mem_coe.2 (Finset.mem_image.2 ⟨(p, (i, k)), ?_, ?_⟩)
    · exact Finset.mem_biUnion.2 ⟨p, Finset.mem_filter.2 ⟨hpc, hpL⟩,
        Finset.mem_image.2 ⟨(i, k), hE, rfl⟩⟩
    · simp only [G]; rw [← hlen]; exact hrep.symm
  unfold numSquares
  calc (squareRoots w).ncard ≤ (↑(T.image G) : Set (List Bool)).ncard :=
        Set.ncard_le_ncard hsub (Finset.finite_toSet _)
    _ = (T.image G).card := Set.ncard_coe_finset _
    _ ≤ T.card := Finset.card_image_le
    _ ≤ S.sum (fun p => ((Epairs w p).image (fun ik => (p, ik))).card) := Finset.card_biUnion_le
    _ ≤ S.sum (fun p => (Epairs w p).card) :=
        Finset.sum_le_sum (fun p _ => Finset.card_image_le)

theorem E_le (w p : List Bool) (hp : p ≠ []) :
    (Epairs w p).card ≤ p.length + (Opairs w p).card := by
  classical
  have hsub : Epairs w p ⊆ ((Finset.range p.length) ×ˢ {1}) ∪
      (Opairs w p).image (fun ik => (ik.1, ik.2 + 1)) := by
    intro z hz
    obtain ⟨i, k⟩ := z
    obtain ⟨h1, h2, h3⟩ := (mem_Epairs hp).1 hz
    rcases Nat.lt_or_ge k 2 with hk | hk
    · exact Finset.mem_union.2 (Or.inl (Finset.mem_product.2
        ⟨Finset.mem_range.2 h1, Finset.mem_singleton.2 (by simp; omega)⟩))
    · refine Finset.mem_union.2 (Or.inr (Finset.mem_image.2 ⟨(i, k - 1), ?_, ?_⟩))
      · have hle : (2 * (k - 1) + 1) * p.length ≤ 2 * k * p.length :=
          Nat.mul_le_mul_right _ (by omega)
        have := fac_take h3 hle
        rw [take_win _ _ _ _ hle] at this
        exact (mem_Opairs hp).2 ⟨h1, by omega, this⟩
      · exact Prod.ext rfl (show k - 1 + 1 = k by omega)
  calc (Epairs w p).card ≤ _ := Finset.card_le_card hsub
    _ ≤ _ := Finset.card_union_le _ _
    _ ≤ p.length + (Opairs w p).card := by
        rw [Finset.card_product, Finset.card_range, Finset.card_singleton, Nat.mul_one]
        have := Finset.card_image_le (s := Opairs w p) (f := fun ik => (ik.1, ik.2 + 1))
        omega

open Classical in
/-- The main counting statement: with `Q` the number of quasi-small circuits. -/
theorem main_nat (w : List Bool) (_hn : 1 ≤ w.length) :
    ∃ O t κ : ℕ, numSquares w + O + t + κ ≤ w.length ∧
      numSquares w ≤ 16 * t * (κ + O + 2) + O := by
  classical
  set n := w.length
  set S := (cand w).filter Lyn with hS
  set Q := (Finset.range n).sum (fun i => (Qs w (i + 1)).card) with hQ
  have hQn : Q ≤ n := by
    have := telescope w (fun _ => False) (fun m h => h.elim)
    simpa using this
  set S' := S.filter (fun p => (Epairs w p).Nonempty) with hS'
  refine ⟨Osum w, S'.card, n - Q, ?_, ?_⟩
  · -- Lemma 6 summed
    have hB : S.sum (fun p => (Epairs w p).card + (Opairs w p).card +
        (if (Epairs w p).Nonempty then 1 else 0)) ≤ Q := by
      rw [hQ, ← sum_lev]
      calc _ ≤ S.sum (lev w) := by
            apply Finset.sum_le_sum
            intro p hp
            have hpL := (Finset.mem_filter.1 hp).2
            split_ifs with hE
            · exact lemma6 w p hpL hE
            · have hE' : Epairs w p = ∅ := Finset.not_nonempty_iff_eq_empty.1 hE
              have hO' : Opairs w p = ∅ := by
                by_contra hO
                exact hE (E_nonempty_of_O hpL.ne_nil (Finset.nonempty_of_ne_empty hO))
              rw [hE', hO']; simp
        _ ≤ (cand w).sum (lev w) :=
            Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_boole] at hB
    have h1 : numSquares w ≤ S.sum (fun p => (Epairs w p).card) := numSquares_le w
    have hO : S.sum (fun p => (Opairs w p).card) = Osum w := by
      unfold Osum; rfl
    have : (S.filter (fun p => (Epairs w p).Nonempty)).card = S'.card := rfl
    simp only [Nat.cast_id] at hB
    omega
  · -- squares bounded by class lengths
    have h1 := numSquares_le w
    have hsplit : S.sum (fun p => (Epairs w p).card) = S'.sum (fun p => (Epairs w p).card) :=
      (Finset.sum_filter_of_ne (fun p _ h => Finset.card_ne_zero.1 h)).symm
    have hlen : ∀ p ∈ S', p.length ≤ 16 * (n - Q + 2) + 16 * Osum w := by
      intro p hp
      obtain ⟨hpS, hE⟩ := Finset.mem_filter.1 hp
      obtain ⟨hpc, hpL⟩ := Finset.mem_filter.1 hpS
      by_cases hp2 : p.length < 2
      · omega
      push Not at hp2
      obtain ⟨⟨i, k⟩, hik⟩ := hE
      obtain ⟨hi, hk, hmem⟩ := (mem_Epairs hpL.ne_nil).1 hik
      have hsq : win (pw p) i (2 * p.length) ∈ fac w (2 * p.length) := by
        have hle : 2 * p.length ≤ 2 * k * p.length := by
          have := Nat.mul_le_mul_right p.length (show 2 * 1 ≤ 2 * k by omega); simpa using this
        have := fac_take hmem hle
        rwa [take_win _ _ _ _ hle] at this
      have h3 := prop3 w p hpL i hsq
      have h4 := prop4 w p hpL hp2 (fac_sub_of_mem (mem_cand hpc))
      rw [← hQ] at h3
      have := Hv_pos hpL.ne_nil
      have := Kv_pos hpL.ne_nil
      omega
    calc numSquares w ≤ S.sum (fun p => (Epairs w p).card) := h1
      _ = S'.sum (fun p => (Epairs w p).card) := hsplit
      _ ≤ S'.sum (fun p => p.length + (Opairs w p).card) :=
          Finset.sum_le_sum (fun p hp => E_le w p
            (Finset.mem_filter.1 (Finset.mem_filter.1 hp).1).2.ne_nil)
      _ = S'.sum (fun p => p.length) + S'.sum (fun p => (Opairs w p).card) :=
          Finset.sum_add_distrib
      _ ≤ S'.card * (16 * (n - Q + 2) + 16 * Osum w) + Osum w := by
          apply Nat.add_le_add
          · have := Finset.sum_le_sum hlen
            rwa [Finset.sum_const, smul_eq_mul] at this
          · have : S'.sum (fun p => (Opairs w p).card) ≤ S.sum (fun p => (Opairs w p).card) :=
              Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
            unfold Osum
            exact this
      _ = 16 * S'.card * (n - Q + Osum w + 2) + Osum w := by ring

end DSq

theorem BR.solution : Boundless.Problems.Curated.DistinctSquaresSqrtDeficit.Goal := by
  refine ⟨1 / 4, by norm_num, 400, fun w hw => ?_⟩
  obtain ⟨O, t, κ, h1, h2⟩ := DSq.main_nat w (by omega)
  set S := Boundless.Problems.Curated.DistinctSquaresSqrtDeficit.numSquares w
  set n := w.length
  have hD : S ≤ n := by omega
  set D := n - S with hDdef
  have hnD : (n : ℝ) = S + D := by rw [hDdef]; push_cast [hD]; ring
  have r1 : (S : ℝ) + O + t + κ ≤ n := by exact_mod_cast h1
  have r2 : (S : ℝ) ≤ 16 * t * (κ + O + 2) + O := by exact_mod_cast h2
  have hO : (0 : ℝ) ≤ O := Nat.cast_nonneg _
  have ht : (0 : ℝ) ≤ t := Nat.cast_nonneg _
  have hk : (0 : ℝ) ≤ κ := Nat.cast_nonneg _
  have hD0 : (0 : ℝ) ≤ D := Nat.cast_nonneg _
  have key : (n : ℝ) ≤ (2 * ((D : ℝ) + 5)) ^ 2 := by
    nlinarith [mul_nonneg ht (show (0 : ℝ) ≤ D - t - κ - O by linarith), sq_nonneg ((D : ℝ) - 2 * t)]
  have hsq : Real.sqrt n ≤ 2 * ((D : ℝ) + 5) := by
    exact Real.sqrt_le_iff.2 ⟨by positivity, key⟩
  have h400 : (400 : ℝ) ≤ n := by exact_mod_cast hw
  have hs20 : (20 : ℝ) ≤ Real.sqrt n := by
    rw [show (20 : ℝ) = Real.sqrt 400 by
      rw [show (400 : ℝ) = 20 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt h400
  linarith
