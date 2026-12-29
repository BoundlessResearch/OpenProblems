import Boundless.Problems.FC.Erdos573
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.NumberTheory.PrimesCongruentOne

open SimpleGraph

namespace BR.E573

abbrev Idx (h : ℕ) := Fin 5 × Fin 7 × Fin h

abbrev LCol := {c : Fin 5 × Fin 7 // c.2 ≠ 0 ∨ c.1 = 1 ∨ c.1 = 3}

abbrev LIdx (h : ℕ) := LCol × Fin h

def ex {h : ℕ} (β : Idx h) : ℕ := β.2.1.val + 7 * β.1.val + 35 * β.2.2.val
def lex {h : ℕ} (α : LIdx h) : ℕ := α.1.1.2.val + 7 * α.1.1.1.val + 35 * α.2.val

abbrev Pt (K : Type*) (h : ℕ) := Idx h × K
abbrev Ln (K : Type*) (h : ℕ) := LIdx h × K
abbrev V (K : Type*) (h : ℕ) := Pt K h ⊕ Ln K h

section
variable {K : Type*} [Field K] (g : K) (h : ℕ)

def onLine (P : Pt K h) (L : Ln K h) : Prop := P.2 = g ^ lex L.1 * g ^ ex P.1 + L.2

def inc (P : Pt K h) (L : Ln K h) : Prop :=
  onLine g h P L ∧ ¬ (L.1.1.1 = (1, 0) ∧ P.1.1 = 1) ∧ ¬ (L.1.1.1 = (3, 0) ∧ P.1.1 = 0)

def intl (P Q : Pt K h) : Prop :=
  P.1.2.1 = Q.1.2.1 ∧ P.1.1.val < 2 ∧ 2 ≤ Q.1.1.val ∧
    (Q.2 - P.2) * g ^ ex P.1 = g ^ P.1.2.1.val * (g ^ ex Q.1 - g ^ ex P.1)

def R : V K h → V K h → Prop
  | Sum.inl P, Sum.inr L => inc g h P L
  | Sum.inl P, Sum.inl Q => intl g h P Q
  | _, _ => False

def G : SimpleGraph (V K h) := SimpleGraph.fromRel (R g h)

variable {g h}

lemma adj_pl {P : Pt K h} {L : Ln K h} : (G g h).Adj (Sum.inl P) (Sum.inr L) ↔ inc g h P L := by
  simp [G, R]

lemma adj_ll {L L' : Ln K h} : ¬ (G g h).Adj (Sum.inr L) (Sum.inr L') := by
  simp [G, R]

lemma adj_pp {P Q : Pt K h} :
    (G g h).Adj (Sum.inl P) (Sum.inl Q) ↔ P ≠ Q ∧ (intl g h P Q ∨ intl g h Q P) := by
  simp [G, R]

lemma ex_lt (β : Idx h) : ex β < 35 * h := by
  unfold ex; have := β.2.2.2; have := β.2.1.2; have := β.1.2; omega

lemma lex_lt (α : LIdx h) : lex α < 35 * h := by
  unfold lex; have := α.2.2; have := α.1.1.2.2; have := α.1.1.1.2; omega

lemma g_ne (hg : orderOf g = 35 * h) (hh : 0 < h) : g ≠ 0 := by
  rintro rfl
  have h0 : orderOf (0 : K) = 0 :=
    orderOf_eq_zero_iff'.2 (fun n hn => by simp [zero_pow hn.ne'])
  omega

lemma col_val (c : LCol) : c.1.2.val ≠ 0 ∨ c.1.1.val = 1 ∨ c.1.1.val = 3 := by
  rcases c.2 with h | h | h
  · left; exact fun e => h (Fin.ext e)
  · right; left; rw [h]; rfl
  · right; right; rw [h]; rfl

/-! Algebra of the generator. -/

variable (hg : orderOf g = 35 * h) (hg0 : g ≠ 0)
include hg hg0

lemma modEq {a b : ℕ} (e : g ^ a = g ^ b) : a ≡ b [MOD 35 * h] := by
  have := (pow_eq_pow_iff_modEq (x := Units.mk0 g hg0) (n := a) (m := b)).1
    (by ext; simp [e])
  rw [← orderOf_units] at this
  simpa [hg] using this

lemma cong {a b : ℕ} (e : g ^ a = g ^ b) : a % 35 = b % 35 :=
  Nat.ModEq.of_mul_right h (modEq hg hg0 e)

lemma pow_inj {a b : ℕ} (ha : a < 35 * h) (hb : b < 35 * h) (e : g ^ a = g ^ b) : a = b :=
  Nat.ModEq.eq_of_lt_of_lt (modEq hg hg0 e) ha hb

lemma X_inj {β β' : Idx h} (e : g ^ ex β = g ^ ex β') : β = β' := by
  have := pow_inj hg hg0 (ex_lt β) (ex_lt β') e
  obtain ⟨i, j, u⟩ := β
  obtain ⟨i', j', u'⟩ := β'
  unfold ex at this
  simp only at this
  have := i.2; have := i'.2; have := j.2; have := j'.2
  have e1 : u = u' := Fin.ext (by omega)
  have e2 : i = i' := Fin.ext (by omega)
  have e3 : j = j' := Fin.ext (by omega)
  subst e1 e2 e3; rfl

lemma S_inj {α α' : LIdx h} (e : g ^ lex α = g ^ lex α') : α = α' := by
  have := pow_inj hg hg0 (lex_lt α) (lex_lt α') e
  obtain ⟨⟨⟨i, j⟩, hc⟩, u⟩ := α
  obtain ⟨⟨⟨i', j'⟩, hc'⟩, u'⟩ := α'
  unfold lex at this
  simp only at this
  have := i.2; have := i'.2; have := j.2; have := j'.2
  have e1 : u = u' := Fin.ext (by omega)
  have e2 : i = i' := Fin.ext (by omega)
  have e3 : j = j' := Fin.ext (by omega)
  subst e1 e2 e3; rfl

end
section free
variable {K : Type*} [Field K] {g : K} {h : ℕ}

lemma inc_val {P : Pt K h} {L : Ln K h} (hi : inc g h P L) :
    ¬ (L.1.1.1.1.val = 1 ∧ L.1.1.1.2.val = 0 ∧ P.1.1.val = 1) ∧
    ¬ (L.1.1.1.1.val = 3 ∧ L.1.1.1.2.val = 0 ∧ P.1.1.val = 0) := by
  obtain ⟨-, h1, h2⟩ := hi
  refine ⟨fun ⟨a, b, c⟩ => h1 ⟨Prod.ext (Fin.ext a) (Fin.ext b), Fin.ext c⟩,
    fun ⟨a, b, c⟩ => h2 ⟨Prod.ext (Fin.ext a) (Fin.ext b), Fin.ext c⟩⟩

variable (hg : orderOf g = 35 * h) (hg0 : g ≠ 0)
include hg hg0

/-- L0: a left point's private line is not a line of the graph. -/
lemma L0 (M : Pt K h) (hM : M.1.1.val < 2) (α : LIdx h)
    (e : g ^ lex α * g ^ ex M.1 = g ^ M.1.2.1.val) : False := by
  rw [← pow_add] at e
  have hc := cong hg hg0 e
  have hcol := col_val α.1
  unfold lex ex at hc
  have := α.1.1.1.2; have := α.1.1.2.2; have := M.1.2.1.2
  omega

lemma xne {P Q : Pt K h} (hP : P.1.1.val < 2) (hQ : 2 ≤ Q.1.1.val) :
    g ^ ex Q.1 ≠ g ^ ex P.1 := by
  intro e
  have := X_inj hg hg0 e
  rw [this] at hQ; omega

/-- L1: no triangle consisting of an internal edge and a line. -/
lemma L1 (P Q : Pt K h) (L : Ln K h) (hi : intl g h P Q) (hP : onLine g h P L)
    (hQ : onLine g h Q L) : False := by
  obtain ⟨-, hl, hr, e⟩ := hi
  unfold onLine at hP hQ
  have key : (g ^ ex Q.1 - g ^ ex P.1) * (g ^ lex L.1 * g ^ ex P.1 - g ^ P.1.2.1.val) = 0 := by
    linear_combination e - (g ^ ex P.1) * (hQ - hP)
  rcases mul_eq_zero.1 key with k | k
  · exact xne hg hg0 hl hr (sub_eq_zero.1 k)
  · exact L0 hg hg0 P hl L.1 (sub_eq_zero.1 k)

omit hg hg0 in
lemma key2 {P1 P2 M : Pt K h} (h1 : intl g h P1 M) (h2 : intl g h P2 M) :
    (P2.2 - P1.2) * g ^ ex P1.1 * g ^ ex P2.1 =
      g ^ P1.1.2.1.val * g ^ ex M.1 * (g ^ ex P2.1 - g ^ ex P1.1) := by
  obtain ⟨b1, -, -, e1⟩ := h1
  obtain ⟨b2, -, -, e2⟩ := h2
  rw [show P2.1.2.1 = P1.1.2.1 by rw [b1, b2]] at e2
  linear_combination (g ^ ex P2.1) * e1 - (g ^ ex P1.1) * e2

lemma sameX {P1 P2 M : Pt K h} (h1 : intl g h P1 M) (h2 : intl g h P2 M)
    (e : g ^ ex P1.1 = g ^ ex P2.1) : P1 = P2 := by
  have k := key2 h1 h2
  rw [e, sub_self, mul_zero] at k
  have hx : g ^ ex P2.1 ≠ 0 := pow_ne_zero _ hg0
  have hy : P2.2 - P1.2 = 0 := by
    rcases mul_eq_zero.1 k with k | k
    · rcases mul_eq_zero.1 k with k | k
      · exact k
      · exact absurd k hx
    · exact absurd k hx
  exact Prod.ext (X_inj hg hg0 e) (sub_eq_zero.1 hy).symm

/-- L2: two distinct left points have at most one common internal neighbour. -/
lemma L2 {P1 P2 M M' : Pt K h} (h1 : intl g h P1 M) (h2 : intl g h P2 M)
    (h1' : intl g h P1 M') (h2' : intl g h P2 M') (hne : P1 ≠ P2) : M = M' := by
  have hx : g ^ ex P1.1 ≠ g ^ ex P2.1 := fun e => hne (sameX hg hg0 h1 h2 e)
  have k := key2 h1 h2
  have k' := key2 h1' h2'
  have hd : g ^ ex P2.1 - g ^ ex P1.1 ≠ 0 := sub_ne_zero.2 (Ne.symm hx)
  have hG : g ^ P1.1.2.1.val ≠ 0 := pow_ne_zero _ hg0
  have hxM : g ^ ex M.1 = g ^ ex M'.1 := by
    have : g ^ P1.1.2.1.val * g ^ ex M.1 * (g ^ ex P2.1 - g ^ ex P1.1) =
        g ^ P1.1.2.1.val * g ^ ex M'.1 * (g ^ ex P2.1 - g ^ ex P1.1) := by rw [← k, ← k']
    have := mul_right_cancel₀ hd this
    exact mul_left_cancel₀ hG this
  have hM := X_inj hg hg0 hxM
  obtain ⟨-, -, -, e1⟩ := h1
  obtain ⟨-, -, -, e1'⟩ := h1'
  rw [← hxM] at e1'
  have hx1 : g ^ ex P1.1 ≠ 0 := pow_ne_zero _ hg0
  have : (M.2 - P1.2) * g ^ ex P1.1 = (M'.2 - P1.2) * g ^ ex P1.1 := by rw [e1, e1']
  have := mul_right_cancel₀ hx1 this
  exact Prod.ext hM (by linear_combination this)

/-- L3: one line, opposite vertex right. -/
lemma L3 {P1 P2 M : Pt K h} {L : Ln K h} (h1 : intl g h P1 M) (h2 : intl g h P2 M)
    (hne : P1 ≠ P2) (i1 : inc g h P1 L) (i2 : inc g h P2 L) : False := by
  have hx : g ^ ex P1.1 ≠ g ^ ex P2.1 := fun e => hne (sameX hg hg0 h1 h2 e)
  have k := key2 h1 h2
  have v1 := inc_val i1
  have v2 := inc_val i2
  have o1 := i1.1
  have o2 := i2.1
  unfold onLine at o1 o2
  have hd : g ^ ex P2.1 - g ^ ex P1.1 ≠ 0 := sub_ne_zero.2 (Ne.symm hx)
  have k2 : (g ^ ex P2.1 - g ^ ex P1.1) * (g ^ lex L.1 * g ^ ex P1.1 * g ^ ex P2.1) =
      (g ^ ex P2.1 - g ^ ex P1.1) * (g ^ P1.1.2.1.val * g ^ ex M.1) := by
    linear_combination k - (g ^ ex P1.1 * g ^ ex P2.1) * (o2 - o1)
  have k3 := mul_left_cancel₀ hd k2
  simp only [← pow_add] at k3
  have hc := cong hg hg0 k3
  have hcol := col_val L.1.1
  obtain ⟨b1, l1, r1, -⟩ := h1
  obtain ⟨b2, l2, r2, -⟩ := h2
  have b1' := congrArg Fin.val b1
  have b2' := congrArg Fin.val b2
  unfold lex ex at hc
  have := L.1.1.1.1.2; have := L.1.1.1.2.2; have := M.1.1.2; have := P1.1.2.1.2
  omega

/-- L4: one line, opposite vertex left. -/
lemma L4 {M P1 P2 : Pt K h} {L : Ln K h} (h1 : intl g h M P1) (h2 : intl g h M P2)
    (hne : P1 ≠ P2) (o1 : onLine g h P1 L) (o2 : onLine g h P2 L) : False := by
  obtain ⟨-, hl, r1, e1⟩ := h1
  obtain ⟨-, -, r2, e2⟩ := h2
  unfold onLine at o1 o2
  have hxM : g ^ ex M.1 ≠ 0 := pow_ne_zero _ hg0
  by_cases hx : g ^ ex P1.1 = g ^ ex P2.1
  · apply hne
    refine Prod.ext (X_inj hg hg0 hx) ?_
    have : (P1.2 - P2.2) * g ^ ex M.1 = 0 := by linear_combination e1 - e2 + (g ^ M.1.2.1.val) * hx
    rcases mul_eq_zero.1 this with k | k
    · exact sub_eq_zero.1 k
    · exact absurd k hxM
  · have key : (g ^ ex P2.1 - g ^ ex P1.1) * (g ^ lex L.1 * g ^ ex M.1 - g ^ M.1.2.1.val) = 0 := by
      linear_combination e2 - e1 - (g ^ ex M.1) * (o2 - o1)
    rcases mul_eq_zero.1 key with k | k
    · exact hx (sub_eq_zero.1 k).symm
    · exact L0 hg hg0 M hl L.1 (sub_eq_zero.1 k)

/-- L5: two distinct points lie on at most one common line. -/
lemma L5 {P Q : Pt K h} {L L' : Ln K h} (hne : P ≠ Q) (hL : L ≠ L')
    (a : onLine g h P L) (b : onLine g h Q L) (c : onLine g h P L') (d : onLine g h Q L') :
    False := by
  unfold onLine at a b c d
  by_cases hx : g ^ ex P.1 = g ^ ex Q.1
  · apply hne
    refine Prod.ext (X_inj hg hg0 hx) ?_
    rw [a, b, hx]
  · have key : (g ^ ex Q.1 - g ^ ex P.1) * (g ^ lex L.1 - g ^ lex L'.1) = 0 := by
      linear_combination (d - c) - (b - a)
    rcases mul_eq_zero.1 key with k | k
    · exact hx (sub_eq_zero.1 k).symm
    · have hs := sub_eq_zero.1 k
      have h1 := S_inj hg hg0 hs
      apply hL
      refine Prod.ext h1 ?_
      rw [hs] at a
      linear_combination c - a

omit hg hg0 in
lemma orient {P Q : Pt K h} (hor : intl g h P Q ∨ intl g h Q P) (hP : P.1.1.val < 2) :
    intl g h P Q := by
  rcases hor with h | h
  · exact h
  · exact absurd h.2.2.1 (by omega)

omit hg hg0 in
lemma orient' {P Q : Pt K h} (hor : intl g h P Q ∨ intl g h Q P) (hP : 2 ≤ P.1.1.val) :
    intl g h Q P := by
  rcases hor with h | h
  · exact absurd h.2.1 (by omega)
  · exact h

lemma oneLine {P1 P2 M : Pt K h} {L : Ln K h} (hne : P1 ≠ P2)
    (a1 : (G g h).Adj (Sum.inl P1) (Sum.inr L)) (a2 : (G g h).Adj (Sum.inl P2) (Sum.inr L))
    (b1 : (G g h).Adj (Sum.inl P1) (Sum.inl M)) (b2 : (G g h).Adj (Sum.inl P2) (Sum.inl M)) :
    False := by
  rw [adj_pl] at a1 a2
  rw [adj_pp] at b1 b2
  by_cases hM : M.1.1.val < 2
  · exact L4 hg hg0 (orient (Or.symm b1.2) hM) (orient (Or.symm b2.2) hM) hne a1.1 a2.1
  · replace hM := not_lt.1 hM
    exact L3 hg hg0 (orient' (Or.symm b1.2) hM) (orient' (Or.symm b2.2) hM) hne a1 a2

lemma twoLines {P Q : Pt K h} {L L' : Ln K h} (hne : P ≠ Q) (hL : L ≠ L')
    (a : (G g h).Adj (Sum.inl P) (Sum.inr L)) (b : (G g h).Adj (Sum.inl Q) (Sum.inr L))
    (c : (G g h).Adj (Sum.inl P) (Sum.inr L')) (d : (G g h).Adj (Sum.inl Q) (Sum.inr L')) :
    False := by
  rw [adj_pl] at a b c d
  exact L5 hg hg0 hne hL a.1 b.1 c.1 d.1

lemma triLine {P Q : Pt K h} {L : Ln K h} (hPQ : (G g h).Adj (Sum.inl P) (Sum.inl Q))
    (a : (G g h).Adj (Sum.inl P) (Sum.inr L)) (b : (G g h).Adj (Sum.inl Q) (Sum.inr L)) :
    False := by
  rw [adj_pl] at a b
  rw [adj_pp] at hPQ
  rcases hPQ.2 with k | k
  · exact L1 hg hg0 P Q L k a.1 b.1
  · exact L1 hg hg0 Q P L k b.1 a.1

omit hg hg0 in
lemma lev_alt {P Q : Pt K h} (hPQ : (G g h).Adj (Sum.inl P) (Sum.inl Q)) :
    (P.1.1.val < 2 ∧ 2 ≤ Q.1.1.val) ∨ (Q.1.1.val < 2 ∧ 2 ≤ P.1.1.val) := by
  rw [adj_pp] at hPQ
  rcases hPQ.2 with k | k
  · exact Or.inl ⟨k.2.1, k.2.2.1⟩
  · exact Or.inr ⟨k.2.1, k.2.2.1⟩

lemma no_tri (a b c : V K h) (hab : (G g h).Adj a b) (hbc : (G g h).Adj b c)
    (hca : (G g h).Adj c a) : False := by
  rcases a with a | a <;> rcases b with b | b <;> rcases c with c | c
  · have := lev_alt hab; have := lev_alt hbc; have := lev_alt hca; omega
  · exact triLine hg hg0 hab hca.symm hbc
  · exact triLine hg hg0 hca.symm hab hbc.symm
  · exact adj_ll hbc
  · exact triLine hg hg0 hbc hab.symm hca
  · exact adj_ll hca
  · exact adj_ll hab
  · exact adj_ll hab

lemma no_c4 (a b c d : V K h) (hab : (G g h).Adj a b) (hbc : (G g h).Adj b c)
    (hcd : (G g h).Adj c d) (hda : (G g h).Adj d a) (hac : a ≠ c) (hbd : b ≠ d) : False := by
  rcases a with a | a <;> rcases b with b | b <;> rcases c with c | c <;> rcases d with d | d
  all_goals try (first
    | exact adj_ll hab | exact adj_ll hbc | exact adj_ll hcd | exact adj_ll hda)
  · -- all points
    have hac' : a ≠ c := fun e => hac (by rw [e])
    have hbd' : b ≠ d := fun e => hbd (by rw [e])
    rw [adj_pp] at hab hbc hcd hda
    by_cases ha : a.1.1.val < 2
    · have i1 := orient hab.2 ha
      have i2 := orient hda.2.symm ha
      have hc : c.1.1.val < 2 := by
        rcases hbc.2 with k | k
        · exact absurd k.2.1 (by have := i1.2.2.1; omega)
        · exact k.2.1
      have i3 := orient hbc.2.symm hc
      have i4 := orient hcd.2 hc
      exact hbd' (L2 hg hg0 i1 i3 i2 i4 hac')
    · replace ha := not_lt.1 ha
      have i1 := orient' hab.2 ha
      have i2 := orient' hda.2.symm ha
      have hc : 2 ≤ c.1.1.val := by
        rcases hbc.2 with k | k
        · exact k.2.2.1
        · exact absurd k.2.2.1 (by have := i1.2.1; omega)
      have i3 := orient' hbc.2.symm hc
      have i4 := orient' hcd.2 hc
      exact hac' (L2 hg hg0 i1 i2 i3 i4 hbd')
  · exact oneLine hg hg0 (fun e => hac (by rw [e])) hda.symm hcd hab hbc.symm
  · exact oneLine hg hg0 (fun e => hbd (by rw [e])) hbc hcd.symm hab.symm hda
  · exact oneLine hg hg0 (fun e => hac (by rw [e])) hab hbc.symm hda.symm hcd
  · exact twoLines hg hg0 (fun e => hac (by rw [e])) (fun e => hbd (by rw [e])) hab hbc.symm hda.symm hcd
  · exact oneLine hg hg0 (fun e => hbd (by rw [e])) hab.symm hda hbc hcd.symm
  · exact twoLines hg hg0 (fun e => hbd (by rw [e])) (fun e => hac (by rw [e])) hab.symm hda hbc hcd.symm

end free

lemma free3_of {W : Type*} (H : SimpleGraph W)
    (hH : ∀ a b c, H.Adj a b → H.Adj b c → H.Adj c a → False) : (cycleGraph 3).Free H := by
  rintro ⟨f⟩
  exact hH (f 0) (f 1) (f 2) (f.toHom.map_adj (by decide)) (f.toHom.map_adj (by decide))
    (f.toHom.map_adj (by decide))

lemma free4_of {W : Type*} (H : SimpleGraph W)
    (hH : ∀ a b c d, H.Adj a b → H.Adj b c → H.Adj c d → H.Adj d a → a ≠ c → b ≠ d → False) :
    (cycleGraph 4).Free H := by
  rintro ⟨f⟩
  exact hH (f 0) (f 1) (f 2) (f 3) (f.toHom.map_adj (by decide)) (f.toHom.map_adj (by decide))
    (f.toHom.map_adj (by decide)) (f.toHom.map_adj (by decide))
    (f.injective.ne (by decide)) (f.injective.ne (by decide))

section count
variable {K : Type*} [Field K] {g : K} {h : ℕ}

abbrev ICol := {c : (Fin 5 × Fin 7) × LCol //
  ¬ (c.2.1 = (1, 0) ∧ c.1.1 = 1) ∧ ¬ (c.2.1 = (3, 0) ∧ c.1.1 = 0)}

set_option maxRecDepth 100000 in
lemma card_ICol : Fintype.card ICol = 1106 := by decide

lemma card_LCol : Fintype.card LCol = 32 := by decide

abbrev D1 (K : Type*) (h : ℕ) := ICol × Fin h × Fin h × K
abbrev D2 (K : Type*) (h : ℕ) := Fin 7 × Fin 2 × Fin 3 × Fin h × Fin h × K

def f1 (g : K) (h : ℕ) (d : D1 K h) : Sym2 (V K h) :=
  s(Sum.inl ((d.1.1.1.1, d.1.1.1.2, d.2.1), d.2.2.2),
    Sum.inr ((d.1.1.2, d.2.2.1), d.2.2.2 - g ^ lex (d.1.1.2, d.2.2.1) *
      g ^ ex ((d.1.1.1.1, d.1.1.1.2, d.2.1) : Idx h)))

def lft {h : ℕ} (d : D2 K h) : Idx h := (⟨d.2.1.val, by omega⟩, d.1, d.2.2.2.1)
def rgt {h : ℕ} (d : D2 K h) : Idx h := (⟨d.2.2.1.val + 2, by omega⟩, d.1, d.2.2.2.2.1)

def f2 (g : K) (h : ℕ) (d : D2 K h) : Sym2 (V K h) :=
  s(Sum.inl (lft d, d.2.2.2.2.2),
    Sum.inl (rgt d, d.2.2.2.2.2 + g ^ d.1.val * (g ^ ex (rgt d) - g ^ ex (lft d)) / g ^ ex (lft d)))

lemma f1_mem (d : D1 K h) : f1 g h d ∈ (G g h).edgeSet := by
  rw [f1, mem_edgeSet, adj_pl]
  refine ⟨?_, d.1.2.1, d.1.2.2⟩
  unfold onLine
  simp

lemma f2_mem (hg0 : g ≠ 0) (d : D2 K h) : f2 g h d ∈ (G g h).edgeSet := by
  rw [f2, mem_edgeSet, adj_pp]
  refine ⟨?_, Or.inl ⟨rfl, ?_, ?_, ?_⟩⟩
  · intro e
    have := congrArg (fun P : Pt K h => P.1.1.val) e
    simp [lft, rgt] at this
    omega
  · have := d.2.1.2; simp [lft]; omega
  · simp [rgt]
  · have : g ^ ex (lft d) ≠ 0 := pow_ne_zero _ hg0
    simp only [lft] at this ⊢
    field_simp
    ring

lemma f1_inj : Function.Injective (f1 g h) := by
  rintro ⟨⟨⟨⟨i, j⟩, c⟩, hc⟩, u, u', y⟩ ⟨⟨⟨⟨i', j'⟩, c'⟩, hc'⟩, v, v', z⟩ e
  simp only [f1, Sym2.eq_iff, Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq, reduceCtorEq,
    false_and, or_false] at e
  obtain ⟨⟨⟨rfl, rfl, rfl⟩, rfl⟩, ⟨rfl, rfl⟩, -⟩ := e
  rfl

lemma f2_inj : Function.Injective (f2 g h) := by
  rintro ⟨j, i, k, u, u', y⟩ ⟨j', i', k', v, v', z⟩ e
  simp only [f2, lft, rgt, Sym2.eq_iff, Sum.inl.injEq, Prod.mk.injEq] at e
  rcases e with ⟨⟨⟨h1, rfl, rfl⟩, rfl⟩, ⟨h2, -, rfl⟩, -⟩ | ⟨⟨⟨h1, -⟩, -⟩, -⟩
  · have e1 : i = i' := Fin.ext (by simpa using congrArg Fin.val h1)
    have e2 : k = k' := Fin.ext (by simpa using congrArg Fin.val h2)
    subst e1 e2; rfl
  · have := congrArg Fin.val h1
    simp at this
    omega

open scoped Classical in
lemma card_edge [Fintype K] (hg0 : g ≠ 0) : 1148 * h * h * Fintype.card K ≤ (G g h).edgeFinset.card := by
  let F : D1 K h ⊕ D2 K h → (G g h).edgeSet := fun d => match d with
    | Sum.inl d => ⟨f1 g h d, f1_mem d⟩
    | Sum.inr d => ⟨f2 g h d, f2_mem hg0 d⟩
  have hF : Function.Injective F := by
    rintro (d | d) (d' | d') e
    · exact congrArg Sum.inl (f1_inj (congrArg Subtype.val e))
    · exfalso
      have e' := congrArg Subtype.val e
      simp [F, f1, f2] at e'
    · exfalso
      have e' := congrArg Subtype.val e
      simp [F, f1, f2] at e'
    · exact congrArg Sum.inr (f2_inj (congrArg Subtype.val e))
  have := Fintype.card_le_of_injective F hF
  rw [edgeFinset_card]
  refine le_trans (le_of_eq ?_) this
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, card_ICol]
  ring

end count

lemma card_V {K : Type*} [Fintype K] (h : ℕ) : Fintype.card (V K h) = 67 * h * Fintype.card K := by
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, card_LCol]
  ring

open Boundless.Problems.FC.Erdos573 Filter Asymptotics

open scoped Classical in
lemma le_cycleExtremalNumber {n : ℕ} (H : SimpleGraph (Fin n))
    (h3 : (cycleGraph 3).Free H) (h4 : (cycleGraph 4).Free H) :
    H.edgeFinset.card ≤ cycleExtremalNumber {3, 4} n := by
  unfold cycleExtremalNumber
  refine Finset.le_sup (f := fun H : SimpleGraph (Fin n) => H.edgeFinset.card)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ H, ?_⟩)
  intro k hk
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hk
  rcases hk with rfl | rfl
  · exact h3
  · exact h4

lemma not_goal_of_frequently (ε : ℝ) (hε : 0 < ε)
    (h : ∃ᶠ n : ℕ in atTop,
      (1 + ε) * ((n : ℝ) / 2) ^ (3 / 2 : ℝ) ≤ (cycleExtremalNumber {3, 4} n : ℝ)) : ¬ Goal := by
  intro hG
  unfold Goal at hG
  have hpos : ∀ᶠ n : ℕ in atTop, (0 : ℝ) < ((n : ℝ) / 2) ^ (3 / 2 : ℝ) := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact Real.rpow_pos_of_pos (by positivity) _
  have ht := (isEquivalent_iff_tendsto_one (hpos.mono fun n hn => hn.ne')).mp hG
  have hev : ∀ᶠ n : ℕ in atTop,
      (cycleExtremalNumber {3, 4} n : ℝ) / ((n : ℝ) / 2) ^ (3 / 2 : ℝ) < 1 + ε :=
    ht (Iio_mem_nhds (by linarith : (1 : ℝ) < 1 + ε))
  obtain ⟨n, hn1, hn2, hn3⟩ := (h.and_eventually (hev.and hpos)).exists
  rw [div_lt_iff₀ hn3] at hn2
  linarith

lemma exists_gen (p : ℕ) [Fact p.Prime] : ∃ g : ZMod p, orderOf g = p - 1 := by
  obtain ⟨u, hu⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := (ZMod p)ˣ)
  refine ⟨u, ?_⟩
  rw [orderOf_units, hu, Nat.card_eq_fintype_card, ZMod.card_units]

lemma ex_bound (p h : ℕ) [Fact p.Prime] (hp : p = 35 * h + 1) (hh : 0 < h) :
    1148 * h * h * p ≤ cycleExtremalNumber {3, 4} (67 * h * p) := by
  classical
  obtain ⟨g, hg⟩ := exists_gen p
  have hp1 : p - 1 = 35 * h := by omega
  rw [hp1] at hg
  have hg0 := g_ne hg hh
  have hcard : Fintype.card (V (ZMod p) h) = 67 * h * p := by rw [card_V, ZMod.card]
  let e : V (ZMod p) h ≃ Fin (67 * h * p) := (Fintype.equivFin _).trans (finCongr hcard)
  let iso := SimpleGraph.Iso.map e (G g h)
  have h3 : (cycleGraph 3).Free ((G g h).map e) :=
    (free_congr_right iso).1 (free3_of _ (no_tri hg hg0))
  have h4 : (cycleGraph 4).Free ((G g h).map e) :=
    (free_congr_right iso).1 (free4_of _ (no_c4 hg hg0))
  have hle := le_cycleExtremalNumber _ h3 h4
  have hE := card_edge (K := ZMod p) (h := h) hg0
  rw [ZMod.card] at hE
  refine le_trans hE (le_trans (le_of_eq ?_) hle)
  convert iso.card_edgeFinset_eq

lemma real_ineq (h p E : ℕ) (hp : p = 35 * h + 1) (hh : 100 ≤ h) (hE : 1148 * h * h * p ≤ E) :
    (1 + 1 / 10000 : ℝ) * (((67 * h * p : ℕ) : ℝ) / 2) ^ (3 / 2 : ℝ) ≤ (E : ℝ) := by
  have hh' : (100 : ℝ) ≤ h := by exact_mod_cast hh
  have hp' : (p : ℝ) = 35 * h + 1 := by exact_mod_cast hp
  have hE' : (1148 * h * h * p : ℝ) ≤ E := by exact_mod_cast hE
  set A : ℝ := ((67 * h * p : ℕ) : ℝ) / 2 with hA
  have hA' : A = 67 * h * p / 2 := by rw [hA]; push_cast; ring
  have hApos : 0 < A := by
    have : (0 : ℝ) < h := by linarith
    have : (0 : ℝ) < p := by rw [hp']; linarith
    rw [hA']; positivity
  have hpow : A ^ (3 / 2 : ℝ) = A * Real.sqrt A := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hApos, Real.rpow_one,
      ← Real.sqrt_eq_rpow]
  rw [hpow]
  set s := Real.sqrt A with hs
  have hs0 : 0 ≤ s := Real.sqrt_nonneg A
  have hss : s * s = A := Real.mul_self_sqrt hApos.le
  have key : (1 + 1 / 10000 : ℝ) ^ 2 * 300763 * p ≤ 10543232 * h := by
    rw [hp']; nlinarith
  have hpos : (0 : ℝ) ≤ (h : ℝ) ^ 3 * (p : ℝ) ^ 2 / 8 := by positivity
  have hsq : ((1 + 1 / 10000 : ℝ) * (A * s)) ^ 2 ≤ (1148 * h * h * p : ℝ) ^ 2 := by
    have e1 : ((1 + 1 / 10000 : ℝ) * (A * s)) ^ 2 =
        ((1 + 1 / 10000 : ℝ) ^ 2 * 300763 * p) * ((h : ℝ) ^ 3 * (p : ℝ) ^ 2 / 8) := by
      have : (A * s) ^ 2 = A ^ 3 := by rw [mul_pow, sq s, hss]; ring
      rw [mul_pow, this, hA']; ring
    have e2 : (1148 * h * h * p : ℝ) ^ 2 = (10543232 * h) * ((h : ℝ) ^ 3 * (p : ℝ) ^ 2 / 8) := by
      ring
    rw [e1, e2]
    exact mul_le_mul_of_nonneg_right key hpos
  have hX : 0 ≤ (1 + 1 / 10000 : ℝ) * (A * s) := by positivity
  have hY : (0 : ℝ) ≤ 1148 * h * h * p := by positivity
  have : (1 + 1 / 10000 : ℝ) * (A * s) ≤ 1148 * h * h * p := by
    by_contra H
    push Not at H
    nlinarith
  linarith

end BR.E573

theorem BR.solution : ¬ Boundless.Problems.FC.Erdos573.Goal := by
  apply BR.E573.not_goal_of_frequently (1 / 10000) (by norm_num)
  refine Filter.frequently_atTop.2 fun N => ?_
  obtain ⟨p, hpp, hpN, hpmod⟩ := Nat.exists_prime_gt_modEq_one (N + 3501) (by norm_num : 35 ≠ 0)
  have := Fact.mk hpp
  have hp1 : p % 35 = 1 := hpmod
  have hp : p = 35 * (p / 35) + 1 := by omega
  have hh : 100 ≤ p / 35 := by omega
  refine ⟨67 * (p / 35) * p, ?_, ?_⟩
  · nlinarith
  · exact BR.E573.real_ineq (p / 35) p _ hp hh (BR.E573.ex_bound p (p / 35) hp (by omega))
