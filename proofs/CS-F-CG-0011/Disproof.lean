import Boundless.Problems.FC.Green85
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.FieldTheory.Finite.Basic


/-!
A tower of quadratic extensions of `𝔽₃` with explicit base-3 digits.
`Tower L` bundles a finite field `F` of size `3 ^ (2 ^ L)` together with an additive bijection
`dig : F → (Fin (2^L) → ZMod 3)` such that for every `ℓ ≤ L` the set `K ℓ` of elements whose
digits at positions `≥ 2^ℓ` vanish is closed under multiplication, and the complementary set
`V ℓ` (digits at positions `< 2^ℓ` vanish) is stable under multiplication by `K ℓ`.
-/

namespace CG11

structure Tower (L : ℕ) where
  F : Type
  [fld : Field F]
  [fin : Fintype F]
  [dec : DecidableEq F]
  two_ne : (2 : F) ≠ 0
  dig : F → Fin (2 ^ L) → ZMod 3
  dig_add : ∀ x y, dig (x + y) = dig x + dig y
  dig_inj : Function.Injective dig
  card_eq : Fintype.card F = 3 ^ (2 ^ L)
  mul_K : ∀ ℓ ≤ L, ∀ x y : F, (∀ i : Fin (2 ^ L), 2 ^ ℓ ≤ i.val → dig x i = 0) →
    (∀ i : Fin (2 ^ L), 2 ^ ℓ ≤ i.val → dig y i = 0) →
    ∀ i : Fin (2 ^ L), 2 ^ ℓ ≤ i.val → dig (x * y) i = 0
  mul_V : ∀ ℓ ≤ L, ∀ x y : F, (∀ i : Fin (2 ^ L), 2 ^ ℓ ≤ i.val → dig x i = 0) →
    (∀ i : Fin (2 ^ L), i.val < 2 ^ ℓ → dig y i = 0) →
    ∀ i : Fin (2 ^ L), i.val < 2 ^ ℓ → dig (x * y) i = 0

instance instFieldTower {L : ℕ} (T : Tower L) : Field T.F := T.fld
instance instFintypeTower {L : ℕ} (T : Tower L) : Fintype T.F := T.fin
instance instDecEqTower {L : ℕ} (T : Tower L) : DecidableEq T.F := T.dec

namespace Tower

variable {L : ℕ} (T : Tower L)

lemma dig_zero : T.dig 0 = 0 := by
  have h := T.dig_add 0 0
  simp only [add_zero] at h
  have : T.dig 0 + T.dig 0 - T.dig 0 = T.dig 0 - T.dig 0 := by rw [← h]
  simpa using this

lemma eq_zero_of_dig {x : T.F} (h : ∀ i, T.dig x i = 0) : x = 0 :=
  T.dig_inj (by funext i; rw [h i, T.dig_zero]; rfl)

lemma ringChar_ne_two : ringChar T.F ≠ 2 := by
  intro h
  apply T.two_ne
  have := ringChar.Nat.cast_ringChar (R := T.F)
  rw [h] at this
  exact_mod_cast this

/-- digits of an element of the quadratic extension -/
def digQ (γ : T.F) (z : QuadraticAlgebra T.F γ 0) (i : Fin (2 ^ (L + 1))) : ZMod 3 :=
  if h : i.val < 2 ^ L then T.dig z.re ⟨i.val, h⟩
  else T.dig z.im ⟨i.val - 2 ^ L, by
    have h1 := i.isLt; have h2 : 2 ^ (L + 1) = 2 ^ L * 2 := pow_succ 2 L; omega⟩

variable {T}

lemma lo_lt {j : ℕ} (h : j < 2 ^ L) : j < 2 ^ (L + 1) := by rw [pow_succ]; omega
lemma hi_lt {j : ℕ} (h : j < 2 ^ L) : j + 2 ^ L < 2 ^ (L + 1) := by rw [pow_succ]; omega

lemma digQ_lo (γ : T.F) (z : QuadraticAlgebra T.F γ 0) (j : Fin (2 ^ L)) :
    T.digQ γ z ⟨j.val, lo_lt j.isLt⟩ = T.dig z.re j := by
  simp [digQ, j.isLt]

lemma digQ_hi (γ : T.F) (z : QuadraticAlgebra T.F γ 0) (j : Fin (2 ^ L)) :
    T.digQ γ z ⟨j.val + 2 ^ L, hi_lt j.isLt⟩ = T.dig z.im j := by
  simp only [digQ]
  split_ifs with hh
  · simp at hh
  · congr 1
    ext; simp

lemma digQ_add (γ : T.F) (z w : QuadraticAlgebra T.F γ 0) :
    T.digQ γ (z + w) = T.digQ γ z + T.digQ γ w := by
  funext i
  simp only [digQ, Pi.add_apply]
  split_ifs <;> simp [T.dig_add]

lemma digQ_inj (γ : T.F) : Function.Injective (T.digQ γ) := by
  intro z w h
  have hre : z.re = w.re := T.dig_inj (by
    funext j
    have := congrFun h ⟨j.val, lo_lt j.isLt⟩
    rwa [digQ_lo, digQ_lo] at this)
  have him : z.im = w.im := T.dig_inj (by
    funext j
    have := congrFun h ⟨j.val + 2 ^ L, hi_lt j.isLt⟩
    rwa [digQ_hi, digQ_hi] at this)
  exact QuadraticAlgebra.ext hre him

/-- characterization of the `K ℓ` condition, `ℓ ≤ L` -/
lemma digQ_K {γ : T.F} {ℓ : ℕ} (hℓ : ℓ ≤ L) (z : QuadraticAlgebra T.F γ 0) :
    (∀ i : Fin (2 ^ (L + 1)), 2 ^ ℓ ≤ i.val → T.digQ γ z i = 0) ↔
      (z.im = 0 ∧ ∀ j : Fin (2 ^ L), 2 ^ ℓ ≤ j.val → T.dig z.re j = 0) := by
  have hp : 2 ^ ℓ ≤ 2 ^ L := Nat.pow_le_pow_right (by norm_num) hℓ
  constructor
  · intro h
    refine ⟨T.eq_zero_of_dig (fun j => ?_), fun j hj => ?_⟩
    · have := h ⟨j.val + 2 ^ L, hi_lt j.isLt⟩ (by simp; omega)
      rwa [digQ_hi] at this
    · have := h ⟨j.val, lo_lt j.isLt⟩ hj
      rwa [digQ_lo] at this
  · rintro ⟨him, hre⟩ i hi
    simp only [digQ]
    split_ifs with h1
    · exact hre _ hi
    · rw [him, T.dig_zero]; rfl

lemma digQ_V {γ : T.F} {ℓ : ℕ} (hℓ : ℓ ≤ L) (z : QuadraticAlgebra T.F γ 0) :
    (∀ i : Fin (2 ^ (L + 1)), i.val < 2 ^ ℓ → T.digQ γ z i = 0) ↔
      (∀ j : Fin (2 ^ L), j.val < 2 ^ ℓ → T.dig z.re j = 0) := by
  have hp : 2 ^ ℓ ≤ 2 ^ L := Nat.pow_le_pow_right (by norm_num) hℓ
  constructor
  · intro h j hj
    have := h ⟨j.val, lo_lt j.isLt⟩ hj
    rwa [digQ_lo] at this
  · intro h i hi
    simp only [digQ]
    split_ifs with hh
    · exact h _ hi
    · omega

variable (T)

noncomputable def succ : Tower (L + 1) := by
  let γ : T.F := Classical.choose (FiniteField.exists_nonsquare T.ringChar_ne_two)
  have hγ : ¬ IsSquare γ := Classical.choose_spec (FiniteField.exists_nonsquare T.ringChar_ne_two)
  haveI : Fact (¬ IsSquare γ) := ⟨hγ⟩
  letI : Fintype (QuadraticAlgebra T.F γ 0) :=
    Fintype.ofEquiv (T.F × T.F) (QuadraticAlgebra.equivProd γ 0).symm
  exact
  { F := QuadraticAlgebra T.F γ 0
    two_ne := by
      intro h
      apply T.two_ne
      have := congrArg QuadraticAlgebra.re h
      simpa [QuadraticAlgebra.re_ofNat] using this
    dig := T.digQ γ
    dig_add := digQ_add γ
    dig_inj := digQ_inj γ
    card_eq := by
      rw [Fintype.card_congr (QuadraticAlgebra.equivProd γ 0), Fintype.card_prod, T.card_eq,
        ← pow_two, ← pow_mul, pow_succ]
    mul_K := by
      intro ℓ hℓ x y hx hy
      rcases Nat.lt_or_ge ℓ (L + 1) with hl | hl
      · have hl' : ℓ ≤ L := by omega
        rw [digQ_K hl'] at hx hy ⊢
        obtain ⟨hxi, hxr⟩ := hx
        obtain ⟨hyi, hyr⟩ := hy
        refine ⟨by simp [hxi, hyi], ?_⟩
        have : (x * y).re = x.re * y.re := by simp [hxi, hyi]
        rw [this]
        exact T.mul_K ℓ hl' _ _ hxr hyr
      · intro i hi
        have := i.isLt
        have : 2 ^ (L + 1) ≤ 2 ^ ℓ := Nat.pow_le_pow_right (by norm_num) hl
        omega
    mul_V := by
      intro ℓ hℓ x y hx hy
      rcases Nat.lt_or_ge ℓ (L + 1) with hl | hl
      · have hl' : ℓ ≤ L := by omega
        rw [digQ_K hl'] at hx
        rw [digQ_V hl'] at hy ⊢
        obtain ⟨hxi, hxr⟩ := hx
        have : (x * y).re = x.re * y.re := by simp [hxi]
        rw [this]
        exact T.mul_V ℓ hl' _ _ hxr hy
      · have hy0 : y = 0 := by
          apply digQ_inj γ
          funext i
          have : i.val < 2 ^ ℓ := by
            have := i.isLt
            have : 2 ^ (L + 1) ≤ 2 ^ ℓ := Nat.pow_le_pow_right (by norm_num) hl
            omega
          rw [hy i this]
          have h0 := digQ_add (T := T) γ 0 0
          simp only [add_zero] at h0
          have h1 : T.digQ γ 0 = 0 := by
            have : T.digQ γ 0 + T.digQ γ 0 - T.digQ γ 0 = T.digQ γ 0 - T.digQ γ 0 := by
              rw [← h0]
            simpa using this
          rw [h1]; rfl
        intro i hi
        subst hy0
        rw [mul_zero]
        have h0 := digQ_add (T := T) γ 0 0
        simp only [add_zero] at h0
        have h1 : T.digQ γ 0 = 0 := by
          have : T.digQ γ 0 + T.digQ γ 0 - T.digQ γ 0 = T.digQ γ 0 - T.digQ γ 0 := by
            rw [← h0]
          simpa using this
        rw [h1]; rfl }

end Tower

def tower0 : Tower 0 where
  F := ZMod 3
  two_ne := by decide
  dig x _ := x
  dig_add _ _ := rfl
  dig_inj x y h := congrFun h ⟨0, by norm_num⟩
  card_eq := by simp
  mul_K := by
    intro ℓ hℓ x y _ _ i hi
    have h0 : ℓ = 0 := by omega
    subst h0
    have h1 := i.isLt
    have h2 : (2:ℕ) ^ 0 = 1 := rfl
    omega
  mul_V := by
    intro ℓ hℓ x y _ hy i hi
    have h0 : ℓ = 0 := by omega
    subst h0
    have hy0 : y = 0 := hy i hi
    show x * y = 0
    rw [hy0, mul_zero]

noncomputable def tower : (L : ℕ) → Tower L
  | 0 => tower0
  | L + 1 => (tower L).succ

end CG11


namespace CG11

namespace Tower

variable {L : ℕ} (T : Tower L)

/-- digits indexed by naturals (zero beyond `2^L`). -/
def D (x : T.F) (p : ℕ) : ZMod 3 := if h : p < 2 ^ L then T.dig x ⟨p, h⟩ else 0

lemma D_add (x y : T.F) (p : ℕ) : T.D (x + y) p = T.D x p + T.D y p := by
  unfold D; split_ifs <;> simp [T.dig_add]

lemma D_zero (p : ℕ) : T.D 0 p = 0 := by
  unfold D; split_ifs <;> simp [T.dig_zero]

lemma D_sub (x y : T.F) (p : ℕ) : T.D (x - y) p = T.D x p - T.D y p := by
  have := T.D_add (x - y) y p
  rw [sub_add_cancel] at this
  rw [this]; ring

lemma D_neg (x : T.F) (p : ℕ) : T.D (-x) p = - T.D x p := by
  have := T.D_sub 0 x p
  rw [zero_sub, T.D_zero] at this
  rw [this]; ring

lemma D_ge (x : T.F) {p : ℕ} (hp : 2 ^ L ≤ p) : T.D x p = 0 := by
  unfold D; split_ifs with h
  · omega
  · rfl

lemma eq_of_D {x y : T.F} (h : ∀ p, T.D x p = T.D y p) : x = y := by
  apply T.dig_inj
  funext i
  have := h i.val
  simpa [D, i.isLt] using this

lemma dig_bij : Function.Bijective T.dig := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨T.dig_inj, ?_⟩
  rw [T.card_eq]; simp

lemma exists_D (f : ℕ → ZMod 3) : ∃ x : T.F, ∀ p, p < 2 ^ L → T.D x p = f p := by
  obtain ⟨x, hx⟩ := T.dig_bij.2 (fun i => f i.val)
  refine ⟨x, fun p hp => ?_⟩
  simp [D, hp, hx]

lemma mulK' {ℓ : ℕ} (hℓ : ℓ ≤ L) (x y : T.F) (hx : ∀ p, 2 ^ ℓ ≤ p → T.D x p = 0)
    (hy : ∀ p, 2 ^ ℓ ≤ p → T.D y p = 0) : ∀ p, 2 ^ ℓ ≤ p → T.D (x * y) p = 0 := by
  intro p hp
  unfold D
  split_ifs with h
  · exact T.mul_K ℓ hℓ x y (fun i hi => by have := hx i hi; simpa [D, i.isLt] using this)
      (fun i hi => by have := hy i hi; simpa [D, i.isLt] using this) ⟨p, h⟩ hp
  · rfl

lemma mulV' {ℓ : ℕ} (hℓ : ℓ ≤ L) (x y : T.F) (hx : ∀ p, 2 ^ ℓ ≤ p → T.D x p = 0)
    (hy : ∀ p, p < 2 ^ ℓ → T.D y p = 0) : ∀ p, p < 2 ^ ℓ → T.D (x * y) p = 0 := by
  intro p hp
  unfold D
  split_ifs with h
  · exact T.mul_V ℓ hℓ x y (fun i hi => by have := hx i hi; simpa [D, i.isLt] using this)
      (fun i hi => by have := hy i hi; simpa [D, i.isLt] using this) ⟨p, h⟩ hp
  · rfl

/-- the key cancellation: `y * h ∈ V` with `0 ≠ h ∈ K` forces `y ∈ V`. -/
lemma key {ℓ : ℕ} (hℓ : ℓ ≤ L) (y h : T.F) (hK : ∀ p, 2 ^ ℓ ≤ p → T.D h p = 0) (h0 : h ≠ 0)
    (hyh : ∀ p, p < 2 ^ ℓ → T.D (y * h) p = 0) : ∀ p, p < 2 ^ ℓ → T.D y p = 0 := by
  have hpl : 2 ^ ℓ ≤ 2 ^ L := Nat.pow_le_pow_right (by norm_num) hℓ
  obtain ⟨π, hπ⟩ := T.exists_D (fun p => if p < 2 ^ ℓ then T.D y p else 0)
  have hπK : ∀ p, 2 ^ ℓ ≤ p → T.D π p = 0 := by
    intro p hp
    by_cases hpL : p < 2 ^ L
    · rw [hπ p hpL]; simp; omega
    · exact T.D_ge π (by omega)
  have hvV : ∀ p, p < 2 ^ ℓ → T.D (y - π) p = 0 := by
    intro p hp
    rw [T.D_sub, hπ p (by omega)]; simp [hp]
  have h1 : ∀ p, 2 ^ ℓ ≤ p → T.D (π * h) p = 0 := T.mulK' hℓ π h hπK hK
  have h2 : ∀ p, p < 2 ^ ℓ → T.D (h * (y - π)) p = 0 := T.mulV' hℓ h (y - π) hK hvV
  have h3 : π * h = y * h - h * (y - π) := by ring
  have h4 : π * h = 0 := by
    apply T.eq_of_D
    intro p
    rw [T.D_zero]
    by_cases hp : p < 2 ^ ℓ
    · rw [h3, T.D_sub, hyh p hp, h2 p hp]; simp
    · exact h1 p (by omega)
  have h5 : π = 0 := by
    rcases mul_eq_zero.1 h4 with h | h
    · exact h
    · exact absurd h h0
  intro p hp
  have := hπ p (by omega)
  rw [h5, T.D_zero] at this
  simp [hp] at this
  exact this.symm

end Tower

/-- abstract configuration of selected fields -/
structure Cfg (L : ℕ) where
  T : Tower L
  ι : Type
  [fι : Fintype ι]
  [dι : DecidableEq ι]
  s : ℕ
  lev : ι → ℕ
  r : ι → ℕ
  W : ι → ℕ → ZMod 3
  t : ℕ → ℕ
  hs : 1 ≤ s
  lev_le : ∀ K, lev K ≤ L
  lev_inj : ∀ J K, lev J = lev K → J = K
  gap : ∀ J K, lev J < lev K → 2 ^ lev J + s ≤ 2 ^ lev K
  s_le : ∀ K, s ≤ 2 ^ lev K
  W_inj : ∀ J K, W J = W K → J = K
  W_zero : ∀ K i, r K < i → W K i = 0
  r_mono : ∀ J K, lev J ≤ lev K → r J ≤ r K
  t_lo : ∀ K i, i ≤ r K → t i < 2 ^ lev K
  t_hi : ∀ K i, r K < i → 2 ^ lev K ≤ t i

instance instFintypeCfg {L : ℕ} (C : Cfg L) : Fintype C.ι := C.fι
instance instDecEqCfg {L : ℕ} (C : Cfg L) : DecidableEq C.ι := C.dι

namespace Cfg

variable {L : ℕ} (C : Cfg L)

def n (K : C.ι) : ℕ := 2 ^ C.lev K

def topv (J : C.ι) (x : C.T.F) : Prop :=
  C.T.D x (C.n J - C.s) = 1 ∧ ∀ p, C.n J - C.s < p → p < C.n J → C.T.D x p = 0

def inX (K : C.ι) (x : C.T.F) : Prop :=
  (∀ p, C.n K ≤ p → C.T.D x p = 0) ∧ (∀ i, i ≤ C.r K → C.T.D x (C.t i) = C.W K i) ∧
    C.topv K x ∧ ∀ J, C.lev J < C.lev K → (∀ i, i ≤ C.r J → C.W J i = C.W K i) → ¬ C.topv J x

def inV (K : C.ι) (y : C.T.F) : Prop := ∀ p, p < C.n K → C.T.D y p = 0

def mark (a b c d : C.T.F) : Prop := ∃ K, C.inX K (a + c) ∧ C.inV K (b + d - a * c)

def closeA (K : C.ι) (a a' : C.T.F) : Prop := ∀ p, C.n K - C.s + 1 ≤ p → C.T.D a p = C.T.D a' p

def closeB (K : C.ι) (c d c' d' : C.T.F) : Prop := c = c' ∧ ∀ p, p < C.n K → C.T.D d p = C.T.D d' p

def concl (K : C.ι) (a0 b0 a1 b1 c0 d0 c1 d1 : C.T.F) : Prop :=
  (C.closeA K a0 a1 ∧ C.closeB K c0 d0 c1 d1) ∨ (C.closeB K a0 b0 a1 b1 ∧ C.closeA K c0 c1)

variable {C}

lemma n_lt_iff {J K : C.ι} : C.n J < C.n K ↔ C.lev J < C.lev K := by
  unfold n; exact Nat.pow_lt_pow_iff_right (by norm_num)

lemma n_le_iff {J K : C.ι} : C.n J ≤ C.n K ↔ C.lev J ≤ C.lev K := by
  unfold n; exact Nat.pow_le_pow_iff_right (by norm_num)

lemma inX_W {K : C.ι} {x : C.T.F} (h : C.inX K x) (i : ℕ) : C.T.D x (C.t i) = C.W K i := by
  by_cases hi : i ≤ C.r K
  · exact h.2.1 i hi
  · rw [C.W_zero K i (by omega)]
    exact h.1 _ (C.t_hi K i (by omega))

/-- zero digits from position `n K - s + 1` on, for any selected element of a field `≤ K` -/
lemma inX_high {J K : C.ι} {x : C.T.F} (h : C.inX J x) (hJK : C.lev J ≤ C.lev K) :
    ∀ p, C.n K - C.s + 1 ≤ p → C.T.D x p = 0 := by
  intro p hp
  rcases lt_or_eq_of_le hJK with hlt | heq
  · have := C.gap J K hlt
    unfold n at hp
    exact h.1 p (by unfold n; omega)
  · have := C.lev_inj J K heq
    subst this
    by_cases hp2 : p < C.n J
    · exact h.2.2.1.2 p (by omega) hp2
    · exact h.1 p (by omega)

/-- digit at the marker position `n K - s` -/
lemma inX_marker {J K : C.ι} {x : C.T.F} (h : C.inX J x) (hJK : C.lev J ≤ C.lev K) :
    C.T.D x (C.n K - C.s) = if J = K then 1 else 0 := by
  split_ifs with hJ
  · subst hJ; exact h.2.2.1.1
  · have hlt : C.lev J < C.lev K := lt_of_le_of_ne hJK (fun e => hJ (C.lev_inj J K e))
    have := C.gap J K hlt
    exact h.1 _ (by unfold n at *; omega)

/-- the projection-disjointness lemma -/
lemma inX_unique {J K : C.ι} {x y : C.T.F} (hx : C.inX K x) (hy : C.inX J y)
    (hJK : C.lev J ≤ C.lev K) (hag : ∀ p, p < C.n J → C.T.D x p = C.T.D y p) : J = K := by
  by_contra hne
  have hlt : C.lev J < C.lev K := lt_of_le_of_ne hJK (fun e => hne (C.lev_inj J K e))
  apply hx.2.2.2 J hlt
  · intro i hi
    rw [← hy.2.1 i hi, ← hag _ (C.t_lo J i hi), hx.2.1 i (le_trans hi (C.r_mono J K hJK))]
  · have hs := C.s_le J
    have h1 := C.hs
    refine ⟨?_, fun p hp1 hp2 => ?_⟩
    · rw [hag _ (by unfold n at *; omega)]; exact hy.2.2.1.1
    · rw [hag _ hp2]; exact hy.2.2.1.2 p hp1 hp2

lemma code_unique {J J' K : C.ι} {y y' : C.T.F} (hy : C.inX J y) (hy' : C.inX J' y')
    (hJ : C.lev J ≤ C.lev K) (hJ' : C.lev J' ≤ C.lev K)
    (hag : ∀ i, i ≤ C.r K → C.T.D y (C.t i) = C.T.D y' (C.t i)) : J = J' := by
  apply C.W_inj
  funext i
  by_cases hi : i ≤ C.r K
  · rw [← inX_W hy, ← inX_W hy', hag i hi]
  · have := C.r_mono J K hJ
    have := C.r_mono J' K hJ'
    rw [C.W_zero J i (by omega), C.W_zero J' i (by omega)]

lemma closeA_symm {K : C.ι} {a a' : C.T.F} (h : C.closeA K a a') : C.closeA K a' a :=
  fun p hp => (h p hp).symm

lemma closeB_symm {K : C.ι} {c d c' d' : C.T.F} (h : C.closeB K c d c' d') :
    C.closeB K c' d' c d :=
  ⟨h.1.symm, fun p hp => (h.2 p hp).symm⟩

/-- Lemma A: `x00, x01 ∈ X K`, the other two corners in fields `≤ K`. -/
lemma lemA {K J1 J2 : C.ι} {a0 b0 a1 b1 c0 d0 c1 d1 : C.T.F}
    (h00 : C.inX K (a0 + c0)) (v00 : C.inV K (b0 + d0 - a0 * c0))
    (h01 : C.inX K (a0 + c1)) (v01 : C.inV K (b0 + d1 - a0 * c1))
    (h10 : C.inX J1 (a1 + c0)) (v10 : C.inV J1 (b1 + d0 - a1 * c0)) (hJ1 : C.lev J1 ≤ C.lev K)
    (h11 : C.inX J2 (a1 + c1)) (v11 : C.inV J2 (b1 + d1 - a1 * c1)) (hJ2 : C.lev J2 ≤ C.lev K) :
    C.concl K a0 b0 a1 b1 c0 d0 c1 d1 := by
  have Dsub := C.T.D_sub
  have Dadd := C.T.D_add
  by_cases hc : c0 = c1
  · subst hc
    left
    refine ⟨fun p hp => ?_, rfl, fun p hp => ?_⟩
    · have e1 := inX_high h00 le_rfl p hp
      have e2 := inX_high h10 hJ1 p hp
      rw [Dadd] at e1 e2
      have : C.T.D a0 p = - C.T.D c0 p := by rw [← sub_eq_zero, sub_neg_eq_add, e1]
      have : C.T.D a1 p = - C.T.D c0 p := by rw [← sub_eq_zero, sub_neg_eq_add, e2]
      simp_all
    · have e := v00 p hp
      have e' := v01 p hp
      have : b0 + d0 - a0 * c0 - (b0 + d1 - a0 * c0) = d0 - d1 := by ring
      have e2 : C.T.D (d0 - d1) p = 0 := by rw [← this, Dsub, e, e']; simp
      rw [Dsub, sub_eq_zero] at e2
      exact e2
  · right
    have hJJ : J1 = J2 := by
      apply code_unique h10 h11 hJ1 hJ2
      intro i hi
      have q1 := h00.2.1 i hi
      have q2 := h01.2.1 i hi
      have : a1 + c1 = (a1 + c0) + ((a0 + c1) - (a0 + c0)) := by ring
      rw [this, Dadd (a1 + c0), Dsub, q1, q2]; simp
    subst hJJ
    set J := J1 with hJdef
    have hJl : C.lev J ≤ L := C.lev_le J
    -- `h = c1 - c0` lies in the field `J`
    have hK : ∀ p, 2 ^ C.lev J ≤ p → C.T.D (c1 - c0) p = 0 := by
      intro p hp
      have : c1 - c0 = (a1 + c1) - (a1 + c0) := by ring
      rw [this, Dsub, h11.1 p hp, h10.1 p hp]; simp
    have h0 : c1 - c0 ≠ 0 := sub_ne_zero.2 (Ne.symm hc)
    have hprod : ∀ p, p < 2 ^ C.lev J → C.T.D ((a1 - a0) * (c1 - c0)) p = 0 := by
      intro p hp
      have hpK : p < C.n K := lt_of_lt_of_le hp (n_le_iff.2 hJ1)
      have : (a1 - a0) * (c1 - c0) = -((b0 + d0 - a0 * c0) - (b0 + d1 - a0 * c1)
          - (b1 + d0 - a1 * c0) + (b1 + d1 - a1 * c1)) := by ring
      rw [this, C.T.D_neg, Dadd, Dsub, Dsub, v00 p hpK, v01 p hpK, v10 p hp, v11 p hp]; simp
    have hV := C.T.key hJl (a1 - a0) (c1 - c0) hK h0 hprod
    have hJK : J = K := by
      apply inX_unique h00 h10 hJ1
      intro p hp
      have := hV p hp
      have e : a1 + c0 = (a0 + c0) + (a1 - a0) := by ring
      rw [e, Dadd (a0 + c0) (a1 - a0), this, add_zero]
    subst hJK
    have ha : a0 = a1 := by
      apply C.T.eq_of_D
      intro p
      rw [← sub_eq_zero, ← Dsub]
      by_cases hp : p < 2 ^ C.lev J
      · have := hV p hp
        rw [Dsub] at this ⊢
        rw [← neg_sub, this, neg_zero]
      · have e : a0 - a1 = (a0 + c0) - (a1 + c0) := by ring
        rw [e, Dsub, h00.1 p (by unfold n; omega), h10.1 p (by unfold n; omega)]; simp
    subst ha
    refine ⟨⟨rfl, fun p hp => ?_⟩, fun p hp => ?_⟩
    · have e := v00 p hp
      have e' := v10 p hp
      have : b0 + d0 - a0 * c0 - (b1 + d0 - a0 * c0) = b0 - b1 := by ring
      have e2 : C.T.D (b0 - b1) p = 0 := by rw [← this, Dsub, e, e']; simp
      rw [Dsub, sub_eq_zero] at e2
      exact e2
    · have e1 := inX_high h00 le_rfl p hp
      have e2 := inX_high h01 le_rfl p hp
      rw [Dadd] at e1 e2
      have : C.T.D c0 p = - C.T.D a0 p := by rw [← sub_eq_zero, sub_neg_eq_add, add_comm, e1]
      have : C.T.D c1 p = - C.T.D a0 p := by rw [← sub_eq_zero, sub_neg_eq_add, add_comm, e2]
      simp_all

def markLe (K : C.ι) (a b c d : C.T.F) : Prop :=
  ∃ J, C.lev J ≤ C.lev K ∧ C.inX J (a + c) ∧ C.inV J (b + d - a * c)

/-- Lemma B: `x00 ∈ X K` with `K` maximal. -/
lemma lemB {K : C.ι} {a0 b0 a1 b1 c0 d0 c1 d1 : C.T.F}
    (h00 : C.inX K (a0 + c0)) (v00 : C.inV K (b0 + d0 - a0 * c0))
    (m01 : C.markLe K a0 b0 c1 d1) (m10 : C.markLe K a1 b1 c0 d0)
    (m11 : C.markLe K a1 b1 c1 d1) : C.concl K a0 b0 a1 b1 c0 d0 c1 d1 := by
  obtain ⟨J01, l01, h01, v01⟩ := m01
  obtain ⟨J10, l10, h10, v10⟩ := m10
  obtain ⟨J11, l11, h11, v11⟩ := m11
  have e00 := inX_marker h00 (le_refl _)
  have e01 := inX_marker h01 l01
  have e10 := inX_marker h10 l10
  have e11 := inX_marker h11 l11
  have hid : (a0 + c0) + (a1 + c1) = (a0 + c1) + (a1 + c0) := by ring
  have hd : C.T.D ((a0 + c0) + (a1 + c1)) (C.n K - C.s) =
      C.T.D ((a0 + c1) + (a1 + c0)) (C.n K - C.s) := by rw [hid]
  rw [C.T.D_add (a0 + c0) (a1 + c1), C.T.D_add (a0 + c1) (a1 + c0), e00, e01, e10, e11] at hd
  by_cases q01 : J01 = K
  · subst q01
    exact lemA h00 v00 h01 v01 h10 v10 l10 h11 v11 l11
  by_cases q10 : J10 = K
  · subst q10
    -- transpose
    have t := lemA (K := J10) (a0 := c0) (b0 := d0) (a1 := c1) (b1 := d1) (c0 := a0) (d0 := b0)
      (c1 := a1) (d1 := b1) (J1 := J01) (J2 := J11)
      (by rwa [add_comm]) (by rw [show d0 + b0 - c0 * a0 = b0 + d0 - a0 * c0 by ring]; exact v00)
      (by rwa [add_comm]) (by rw [show d0 + b1 - c0 * a1 = b1 + d0 - a1 * c0 by ring]; exact v10)
      (by rwa [add_comm]) (by rw [show d1 + b0 - c1 * a0 = b0 + d1 - a0 * c1 by ring]; exact v01) l01
      (by rwa [add_comm]) (by rw [show d1 + b1 - c1 * a1 = b1 + d1 - a1 * c1 by ring]; exact v11) l11
    rcases t with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inr ⟨h2, h1⟩
    · exact Or.inl ⟨h2, h1⟩
  exfalso
  simp only [q01, q10, ↓reduceIte] at hd
  split_ifs at hd <;> revert hd <;> decide

/-- Lemma C: four marked corners give a close pair for some selected field. -/
lemma lemC {a0 b0 a1 b1 c0 d0 c1 d1 : C.T.F}
    (m00 : C.mark a0 b0 c0 d0) (m01 : C.mark a0 b0 c1 d1) (m10 : C.mark a1 b1 c0 d0)
    (m11 : C.mark a1 b1 c1 d1) : ∃ K, C.concl K a0 b0 a1 b1 c0 d0 c1 d1 := by
  obtain ⟨K00, h00, v00⟩ := m00
  obtain ⟨K01, h01, v01⟩ := m01
  obtain ⟨K10, h10, v10⟩ := m10
  obtain ⟨K11, h11, v11⟩ := m11
  obtain ⟨K, hKmem, hKmax⟩ := Finset.exists_max_image ({K00, K01, K10, K11} : Finset C.ι)
    C.lev (by simp)
  have l00 := hKmax K00 (by simp)
  have l01 := hKmax K01 (by simp)
  have l10 := hKmax K10 (by simp)
  have l11 := hKmax K11 (by simp)
  refine ⟨K, ?_⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hKmem
  rcases hKmem with rfl | rfl | rfl | rfl
  · exact lemB h00 v00 ⟨_, l01, h01, v01⟩ ⟨_, l10, h10, v10⟩ ⟨_, l11, h11, v11⟩
  · -- swap columns
    have t := lemB (a0 := a0) (b0 := b0) (a1 := a1) (b1 := b1) (c0 := c1) (d0 := d1)
      (c1 := c0) (d1 := d0) h01 v01 ⟨_, l00, h00, v00⟩ ⟨_, l11, h11, v11⟩ ⟨_, l10, h10, v10⟩
    rcases t with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨h1, closeB_symm h2⟩
    · exact Or.inr ⟨h1, closeA_symm h2⟩
  · -- swap rows
    have t := lemB (a0 := a1) (b0 := b1) (a1 := a0) (b1 := b0) (c0 := c0) (d0 := d0)
      (c1 := c1) (d1 := d1) h10 v10 ⟨_, l11, h11, v11⟩ ⟨_, l00, h00, v00⟩ ⟨_, l01, h01, v01⟩
    rcases t with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨closeA_symm h1, h2⟩
    · exact Or.inr ⟨closeB_symm h1, h2⟩
  · -- swap both
    have t := lemB (a0 := a1) (b0 := b1) (a1 := a0) (b1 := b0) (c0 := c1) (d0 := d1)
      (c1 := c0) (d1 := d0) h11 v11 ⟨_, l10, h10, v10⟩ ⟨_, l01, h01, v01⟩ ⟨_, l00, h00, v00⟩
    rcases t with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨closeA_symm h1, closeB_symm h2⟩
    · exact Or.inr ⟨closeB_symm h1, closeA_symm h2⟩

end Cfg

end CG11


open Finset

namespace CG11

namespace Tower

variable {L : ℕ} (T : Tower L)

lemma card_fin_filter (A : Finset ℕ) (hA : ∀ p ∈ A, p < 2 ^ L) :
    (univ.filter (fun i : Fin (2 ^ L) => i.val ∈ A)).card = A.card := by
  apply Finset.card_bij (fun i _ => i.val)
  · intro i hi; simpa using hi
  · intro i _ j _ h; exact Fin.ext h
  · intro p hp; exact ⟨⟨p, hA p hp⟩, by simpa using hp, rfl⟩

lemma card_fixed (A : Finset ℕ) (hA : ∀ p ∈ A, p < 2 ^ L) (g : ℕ → ZMod 3) :
    (univ.filter (fun x : T.F => ∀ p ∈ A, T.D x p = g p)).card = 3 ^ (2 ^ L - A.card) := by
  classical
  let t : Fin (2 ^ L) → Finset (ZMod 3) := fun i => if i.val ∈ A then {g i.val} else univ
  have h1 : (univ.filter (fun x : T.F => ∀ p ∈ A, T.D x p = g p)).card =
      (Fintype.piFinset t).card := by
    apply Finset.card_bij (fun x _ => T.dig x)
    · intro x hx
      simp only [mem_filter, mem_univ, true_and] at hx
      rw [Fintype.mem_piFinset]
      intro i
      simp only [t]
      split_ifs with h
      · have := hx i.val h
        simp only [D, i.isLt, dite_true] at this
        simpa using this
      · exact mem_univ _
    · intro x _ y _ h; exact T.dig_inj h
    · intro f hf
      obtain ⟨x, hx⟩ := T.dig_bij.2 f
      refine ⟨x, ?_, hx⟩
      simp only [mem_filter, mem_univ, true_and]
      intro p hp
      rw [Fintype.mem_piFinset] at hf
      have := hf ⟨p, hA p hp⟩
      simp only [t, hp, ite_true, mem_singleton] at this
      simp [D, hA p hp, hx, this]
  rw [h1, Fintype.card_piFinset]
  have h2 : ∀ i : Fin (2 ^ L), (t i).card = if i.val ∈ A then 1 else 3 := by
    intro i; simp only [t]; split_ifs <;> simp [ZMod.card]
  simp_rw [h2]
  rw [Finset.prod_ite, prod_const_one, one_mul, prod_const]
  congr 1
  have := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin (2 ^ L))))
    (fun i => i.val ∈ A)
  rw [card_fin_filter A hA, card_univ, Fintype.card_fin] at this
  omega

lemma card_F : Fintype.card T.F = 3 ^ (2 ^ L) := T.card_eq

end Tower

namespace Cfg

variable {L : ℕ} (C : Cfg L)

open Classical in
noncomputable def Wt (K : C.ι) (p : ℕ) : ZMod 3 :=
  if h : ∃ i, i ≤ C.r K ∧ C.t i = p then C.W K (Nat.find h) else 0

def S (K : C.ι) : Finset ℕ :=
  Ico (C.n K) (2 ^ L) ∪ (range (C.r K + 1)).image C.t ∪ Ico (C.n K - C.s) (C.n K)

noncomputable def g (K : C.ι) (p : ℕ) : ZMod 3 :=
  if p ∈ Ico (C.n K - C.s) (C.n K) then (if p = C.n K - C.s then 1 else 0)
  else if p < C.n K then C.Wt K p else 0

def TB (J : C.ι) : Finset ℕ := Ico (C.n J - C.s) (C.n J)

def vJ (J : C.ι) (p : ℕ) : ZMod 3 := if p = C.n J - C.s then 1 else 0

/-- extra hypotheses used for counting -/
structure CountHyp (R : ℕ) : Prop where
  t_inj : Function.Injective C.t
  t_top : ∀ J i, ¬ (C.n J - C.s ≤ C.t i ∧ C.t i < C.n J)
  room : ∀ K, C.r K + 1 + 2 * C.s ≤ C.n K
  r_lt : ∀ K, C.r K < R
  hR : 2 * R ≤ 3 ^ C.s

variable {C} {R : ℕ}

lemma n_le_top (K : C.ι) : C.n K ≤ 2 ^ L :=
  Nat.pow_le_pow_right (by norm_num) (C.lev_le K)

lemma s_le_n (K : C.ι) : C.s ≤ C.n K := C.s_le K

lemma t_lo_n {K : C.ι} {i : ℕ} (h : i ≤ C.r K) : C.t i < C.n K := C.t_lo K i h

lemma gap_n {J K : C.ι} (h : C.lev J < C.lev K) : C.n J + C.s ≤ C.n K := C.gap J K h

lemma Wt_t (H : C.CountHyp R) {K : C.ι} {i : ℕ} (hi : i ≤ C.r K) : C.Wt K (C.t i) = C.W K i := by
  classical
  unfold Wt
  have h : ∃ j, j ≤ C.r K ∧ C.t j = C.t i := ⟨i, hi, rfl⟩
  split_ifs
  congr 1
  exact H.t_inj (Nat.find_spec h).2

lemma S_sub (K : C.ι) : ∀ p ∈ C.S K, p < 2 ^ L := by
  have := n_le_top K
  intro p hp
  simp only [S, mem_union, mem_Ico, mem_image, mem_range] at hp
  rcases hp with (h | ⟨i, hi, rfl⟩) | h
  · exact h.2
  · exact lt_of_lt_of_le (t_lo_n (by omega)) this
  · omega

lemma S_card (K : C.ι) : (C.S K).card ≤ (2 ^ L - C.n K) + (C.r K + 1) + C.s := by
  unfold S
  refine le_trans (card_union_le _ _) ?_
  refine add_le_add (le_trans (card_union_le _ _) (add_le_add ?_ ?_)) ?_
  · simp
  · exact le_trans card_image_le (by simp)
  · have := s_le_n K
    simp; omega

lemma mem_S_hi {K : C.ι} {p : ℕ} (h1 : C.n K ≤ p) (h2 : p < 2 ^ L) : p ∈ C.S K := by
  simp only [S, mem_union, mem_Ico]; exact Or.inl (Or.inl ⟨h1, h2⟩)

lemma mem_S_top {K : C.ι} {p : ℕ} (h1 : C.n K - C.s ≤ p) (h2 : p < C.n K) : p ∈ C.S K := by
  simp only [S, mem_union, mem_Ico]; exact Or.inr ⟨h1, h2⟩

lemma mem_S_t {K : C.ι} {i : ℕ} (hi : i ≤ C.r K) : C.t i ∈ C.S K := by
  simp only [S, mem_union, mem_image, mem_range]; exact Or.inl (Or.inr ⟨i, by omega, rfl⟩)

lemma g_hi {K : C.ι} {p : ℕ} (hp : C.n K ≤ p) : C.g K p = 0 := by
  unfold g
  simp only [mem_Ico]
  split_ifs <;> first | rfl | omega

lemma g_top0 {K : C.ι} {p : ℕ} (hp1 : C.n K - C.s < p) (hp2 : p < C.n K) : C.g K p = 0 := by
  unfold g
  simp only [mem_Ico]
  split_ifs <;> first | rfl | omega

lemma g_marker (K : C.ι) : C.g K (C.n K - C.s) = 1 := by
  have := s_le_n K
  have := C.hs
  unfold g
  simp only [mem_Ico]
  split_ifs <;> first | rfl | omega

lemma g_t (H : C.CountHyp R) {K : C.ι} {i : ℕ} (hi : i ≤ C.r K) : C.g K (C.t i) = C.W K i := by
  have ht := t_lo_n hi
  have htop := H.t_top K i
  unfold g
  simp only [mem_Ico]
  split_ifs with h1 <;> first | exact absurd h1 htop | exact Wt_t H hi

lemma pos_iff (H : C.CountHyp R) (K : C.ι) (x : C.T.F) :
    (∀ p ∈ C.S K, C.T.D x p = C.g K p) ↔
      ((∀ p, C.n K ≤ p → C.T.D x p = 0) ∧ (∀ i, i ≤ C.r K → C.T.D x (C.t i) = C.W K i) ∧
        C.topv K x) := by
  have hs := C.hs
  have hsK := s_le_n K
  have hnK := n_le_top K
  constructor
  · intro h
    refine ⟨fun p hp => ?_, fun i hi => ?_, ?_, fun p hp1 hp2 => ?_⟩
    · by_cases hpL : p < 2 ^ L
      · rw [h p (mem_S_hi hp hpL), g_hi hp]
      · exact C.T.D_ge x (by omega)
    · rw [h (C.t i) (mem_S_t hi), g_t H hi]
    · rw [h _ (mem_S_top le_rfl (by omega)), g_marker]
    · rw [h p (mem_S_top (by omega) hp2), g_top0 hp1 hp2]
  · rintro ⟨h1, h2, h3, h4⟩ p hp
    simp only [S, mem_union, mem_Ico, mem_image, mem_range] at hp
    rcases hp with (hp | ⟨i, hi, rfl⟩) | hp
    · rw [h1 p hp.1, g_hi hp.1]
    · rw [g_t H (by omega), h2 i (by omega)]
    · by_cases he : p = C.n K - C.s
      · rw [he, g_marker]; exact h3
      · rw [g_top0 (by omega) hp.2]; exact h4 p (by omega) hp.2

lemma topv_iff (J : C.ι) (x : C.T.F) :
    C.topv J x ↔ ∀ p ∈ C.TB J, C.T.D x p = C.vJ J p := by
  have hs := C.hs
  have hsJ := s_le_n J
  constructor
  · rintro ⟨h1, h2⟩ p hp
    simp only [TB, mem_Ico] at hp
    simp only [vJ]
    split_ifs with he
    · rw [he]; exact h1
    · exact h2 p (by omega) hp.2
  · intro h
    refine ⟨?_, fun p hp1 hp2 => ?_⟩
    · rw [h _ (by simp [TB]; omega)]; simp [vJ]
    · rw [h p (by simp [TB]; omega)]; simp [vJ]; omega

lemma TB_card (J : C.ι) : (C.TB J).card = C.s := by
  have := s_le_n J
  simp [TB]; omega

lemma disj (H : C.CountHyp R) {J K : C.ι} (hJK : C.lev J < C.lev K) : Disjoint (C.S K) (C.TB J) := by
  have hg := gap_n hJK
  have hsJ := s_le_n J
  rw [Finset.disjoint_left]
  intro p hp hq
  simp only [TB, mem_Ico] at hq
  simp only [S, mem_union, mem_Ico, mem_image, mem_range] at hp
  rcases hp with (hp | ⟨i, hi, rfl⟩) | hp
  · omega
  · exact H.t_top J i (by omega)
  · omega

def anc (K : C.ι) : Finset C.ι :=
  univ.filter (fun J => C.lev J < C.lev K ∧ ∀ i, i ≤ C.r J → C.W J i = C.W K i)

lemma anc_card (K : C.ι) : (anc K).card ≤ C.r K := by
  have hlt : ∀ J ∈ anc K, C.r J < C.r K := by
    intro J hJ
    simp only [anc, mem_filter, mem_univ, true_and] at hJ
    have hle := C.r_mono J K hJ.1.le
    rcases lt_or_eq_of_le hle with h | h
    · exact h
    · exfalso
      have : J = K := C.W_inj J K (by
        funext i
        by_cases hi : i ≤ C.r J
        · exact hJ.2 i hi
        · rw [C.W_zero J i (by omega), C.W_zero K i (by omega)])
      subst this; exact lt_irrefl _ hJ.1
  have : (anc K).card ≤ (range (C.r K)).card := by
    apply Finset.card_le_card_of_injOn C.r
    · intro J hJ; simpa using hlt J hJ
    · intro J hJ J' hJ' he
      simp only [anc, coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hJ hJ'
      apply C.W_inj
      funext i
      by_cases hi : i ≤ C.r J
      · rw [hJ.2 i hi, hJ'.2 i (by rw [← he]; exact hi)]
      · rw [C.W_zero J i (by omega), C.W_zero J' i (by rw [← he]; omega)]
  simpa using this

open Classical in
noncomputable def Xset (K : C.ι) : Finset C.T.F := univ.filter (fun x => C.inX K x)

open Classical in
noncomputable def Vset (K : C.ι) : Finset C.T.F := univ.filter (fun y => C.inV K y)

lemma X_card (H : C.CountHyp R) (K : C.ι) :
    3 ^ (C.n K - (C.r K + 1 + C.s)) ≤ 2 * (Xset K).card := by
  classical
  have hs := C.hs
  have hroom := H.room K
  have hnK := n_le_top K
  have hS := S_card K
  set Pos := univ.filter (fun x : C.T.F => ∀ p ∈ C.S K, C.T.D x p = C.g K p) with hPos
  let g' : C.ι → ℕ → ZMod 3 := fun J p => if p ∈ C.TB J then C.vJ J p else C.g K p
  let Bad : C.ι → Finset C.T.F := fun J =>
    univ.filter (fun x : C.T.F => ∀ p ∈ C.S K ∪ C.TB J, C.T.D x p = g' J p)
  have hPc : Pos.card = 3 ^ (2 ^ L - (C.S K).card) := C.T.card_fixed _ (S_sub K) _
  have hBc : ∀ J ∈ anc K, (Bad J).card = 3 ^ (2 ^ L - ((C.S K).card + C.s)) := by
    intro J hJ
    simp only [anc, mem_filter, mem_univ, true_and] at hJ
    have := C.T.card_fixed (C.S K ∪ C.TB J) (by
      intro p hp
      rcases mem_union.1 hp with h | h
      · exact S_sub K p h
      · simp only [TB, mem_Ico] at h
        have := n_le_top J
        omega) (g' J)
    rw [card_union_of_disjoint (disj H hJ.1), TB_card] at this
    exact this
  have hsub : Pos \ (anc K).biUnion Bad ⊆ Xset K := by
    intro x hx
    simp only [mem_sdiff, mem_biUnion, not_exists, not_and, hPos, mem_filter, mem_univ,
      true_and] at hx
    obtain ⟨hx1, hx2⟩ := hx
    simp only [Xset, mem_filter, mem_univ, true_and]
    obtain ⟨a1, a2, a3⟩ := (pos_iff H K x).1 hx1
    refine ⟨a1, a2, a3, fun J hJ hpre htop => ?_⟩
    have hJa : J ∈ anc K := by
      simp only [anc, mem_filter, mem_univ, true_and]; exact ⟨hJ, hpre⟩
    apply hx2 J hJa
    simp only [Bad, mem_filter, mem_univ, true_and]
    intro p hp
    simp only [g']
    split_ifs with hpT
    · exact (topv_iff J x).1 htop p hpT
    · rcases mem_union.1 hp with h | h
      · exact hx1 p h
      · exact absurd h hpT
  have hU : ((anc K).biUnion Bad).card ≤ (anc K).card * 3 ^ (2 ^ L - ((C.S K).card + C.s)) := by
    refine le_trans card_biUnion_le ?_
    rw [← smul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum (fun J hJ => le_of_eq (hBc J hJ))
  have h1 := Finset.card_le_card_sdiff_add_card (s := Pos) (t := (anc K).biUnion Bad)
  have h2 := Finset.card_le_card hsub
  have hA := anc_card K
  have hrl := H.r_lt K
  have hR := H.hR
  set E := 3 ^ (2 ^ L - ((C.S K).card + C.s)) with hE
  have hPE : Pos.card = 3 ^ C.s * E := by
    rw [hPc, hE, ← pow_add]; congr 1; omega
  have h3 : (2 * (anc K).card) * E ≤ 3 ^ C.s * E := Nat.mul_le_mul_right E (by omega)
  have h4 : 3 ^ (C.n K - (C.r K + 1 + C.s)) ≤ Pos.card := by
    rw [hPc]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
  rw [mul_assoc] at h3
  have h5 : (anc K).card * E ≤ (anc K).card * E := le_rfl
  nlinarith

lemma V_card (K : C.ι) : (Vset K).card = 3 ^ (2 ^ L - C.n K) := by
  classical
  have := C.T.card_fixed (range (C.n K)) (by
    intro p hp; have := n_le_top K; simp at hp; omega) (fun _ => 0)
  rw [card_range] at this
  rw [← this]
  congr 1
  ext y
  rw [Vset, Finset.mem_filter, Finset.mem_filter]
  simp only [mem_univ, true_and, inV, mem_range]

open Classical in
noncomputable def LK (K : C.ι) : Finset (C.T.F × C.T.F × C.T.F × C.T.F) :=
  univ.filter (fun z => C.inX K (z.1 + z.2.2.1) ∧ C.inV K (z.2.1 + z.2.2.2 - z.1 * z.2.2.1))

lemma LK_card (K : C.ι) :
    (LK K).card = Fintype.card C.T.F * (Fintype.card C.T.F * ((Xset K).card * (Vset K).card)) := by
  classical
  rw [← card_univ, ← card_product, ← card_product, ← card_product]
  apply Finset.card_bij (fun z _ => (z.1, z.2.1, z.1 + z.2.2.1, z.2.1 + z.2.2.2 - z.1 * z.2.2.1))
  · intro z hz
    simp only [LK, mem_filter, mem_univ, true_and] at hz
    simp [Xset, Vset, hz.1, hz.2]
  · rintro ⟨a, b, c, d⟩ _ ⟨a', b', c', d'⟩ _ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, h3, h4⟩ := h
    have hc : c = c' := by linear_combination h3
    subst hc
    have hd : d = d' := by linear_combination h4
    subst hd; rfl
  · rintro ⟨a, b, x, y⟩ hz
    simp only [mem_product, mem_univ, true_and, Xset, Vset, mem_filter] at hz
    refine ⟨(a, b, x - a, y - b + a * (x - a)), ?_, ?_⟩
    · simp only [LK, mem_filter, mem_univ, true_and]
      constructor
      · convert hz.1 using 1; ring
      · convert hz.2 using 1; ring
    · simp only [Prod.mk.injEq, true_and]; constructor <;> ring

lemma inX_inj {J K : C.ι} {x : C.T.F} (hJ : C.inX J x) (hK : C.inX K x) : J = K := by
  rcases le_total (C.lev J) (C.lev K) with h | h
  · exact inX_unique hK hJ h (fun _ _ => rfl)
  · exact (inX_unique hJ hK h (fun _ _ => rfl)).symm

open Classical in
noncomputable def Mset : Finset (C.T.F × C.T.F × C.T.F × C.T.F) :=
  univ.filter (fun z => C.mark z.1 z.2.1 z.2.2.1 z.2.2.2)

lemma M_card (H : C.CountHyp R) :
    Fintype.card C.T.F ^ 2 * ∑ K : C.ι, 3 ^ (2 ^ L - (C.r K + 1 + C.s)) ≤
      2 * (Mset (C := C)).card := by
  classical
  have hsub : univ.biUnion (fun K => LK (C := C) K) ⊆ Mset := by
    intro z hz
    simp only [mem_biUnion, mem_univ, true_and, LK, mem_filter] at hz
    obtain ⟨K, hK⟩ := hz
    simp only [Mset, mem_filter, mem_univ, true_and]
    exact ⟨K, hK⟩
  have hdisj : Set.PairwiseDisjoint ((univ : Finset C.ι) : Set C.ι) (fun K => LK (C := C) K) := by
    intro J _ K _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro z hJ hK
    simp only [LK, mem_filter, mem_univ, true_and] at hJ hK
    exact hne (inX_inj hJ.1 hK.1)
  have h1 := Finset.card_le_card hsub
  rw [card_biUnion hdisj] at h1
  refine le_trans ?_ (Nat.mul_le_mul_left 2 h1)
  rw [Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro K _
  rw [LK_card, V_card]
  have hX := X_card H K
  have hroom := H.room K
  have hnK := n_le_top K
  have hq := C.T.card_F
  have e : 3 ^ (2 ^ L - (C.r K + 1 + C.s)) =
      3 ^ (C.n K - (C.r K + 1 + C.s)) * 3 ^ (2 ^ L - C.n K) := by
    rw [← pow_add]; congr 1; omega
  rw [e]
  have := Nat.mul_le_mul_right (3 ^ (2 ^ L - C.n K)) hX
  have := Nat.mul_le_mul_left (Fintype.card C.T.F ^ 2) this
  calc Fintype.card C.T.F ^ 2 * (3 ^ (C.n K - (C.r K + 1 + C.s)) * 3 ^ (2 ^ L - C.n K))
      ≤ Fintype.card C.T.F ^ 2 * (2 * (Xset K).card * 3 ^ (2 ^ L - C.n K)) := this
    _ = 2 * (Fintype.card C.T.F * (Fintype.card C.T.F * ((Xset K).card *
          3 ^ (2 ^ L - C.n K)))) := by ring

end Cfg

end CG11


open Finset

namespace CG11

lemma geom_sum_two (k : ℕ) : (∑ i ∈ range k, (2 * 3 ^ i : ℤ)) = 3 ^ k - 1 := by
  induction k with
  | zero => simp
  | succ k ih => rw [sum_range_succ, ih, pow_succ]; ring

lemma geo_close (M k : ℕ) (f g : Fin M → Fin 3) (h : ∀ i : Fin M, k ≤ i.val → f i = g i) :
    |((∑ i, (f i : ℕ) * 3 ^ (i : ℕ) : ℕ) : ℤ) - ((∑ i, (g i : ℕ) * 3 ^ (i : ℕ) : ℕ) : ℤ)| < 3 ^ k := by
  push_cast
  rw [← Finset.sum_sub_distrib]
  have hb : ∀ i ∈ (univ : Finset (Fin M)),
      |((f i : ℕ) : ℤ) * 3 ^ (i : ℕ) - ((g i : ℕ) : ℤ) * 3 ^ (i : ℕ)| ≤
        (if (i : ℕ) < k then 2 * 3 ^ (i : ℕ) else 0 : ℤ) := by
    intro i _
    split_ifs with hik
    · rw [← sub_mul, abs_mul, abs_of_pos (by positivity : (0 : ℤ) < 3 ^ (i : ℕ))]
      have h1 := (f i).isLt
      have h2 := (g i).isLt
      have : |((f i : ℕ) : ℤ) - ((g i : ℕ) : ℤ)| ≤ 2 := abs_le.2 ⟨by omega, by omega⟩
      exact mul_le_mul_of_nonneg_right this (by positivity)
    · rw [h i (by omega)]; simp
  calc _ ≤ ∑ i, |((f i : ℕ) : ℤ) * 3 ^ (i : ℕ) - ((g i : ℕ) : ℤ) * 3 ^ (i : ℕ)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin M, (if (i : ℕ) < k then 2 * 3 ^ (i : ℕ) else 0 : ℤ) := Finset.sum_le_sum hb
    _ = ∑ i ∈ range M, (if i < k then 2 * 3 ^ i else 0 : ℤ) :=
        Fin.sum_univ_eq_sum_range (fun i => if i < k then 2 * 3 ^ i else (0 : ℤ)) M
    _ ≤ ∑ i ∈ range k, (2 * 3 ^ i : ℤ) := by
        rw [← Finset.sum_filter]
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro i hi; simp only [mem_filter, mem_range] at hi ⊢; exact hi.2
        · intro i _ _; positivity
    _ < 3 ^ k := by rw [geom_sum_two]; linarith

def toFin3 (z : ZMod 3) : Fin 3 := z

namespace Tower

variable {L : ℕ} (T : Tower L)

def val (x : T.F) : ℕ := (finFunctionFinEquiv (fun i => toFin3 (T.dig x i)) : ℕ)

def rval (x : T.F) : ℕ := (finFunctionFinEquiv (fun i : Fin (2 ^ L) => toFin3 (T.dig x i.rev)) : ℕ)

def idx (a b : T.F) : ℕ := T.val a * 3 ^ (2 ^ L) + T.rval b

variable {T}

lemma val_lt (x : T.F) : T.val x < 3 ^ (2 ^ L) := (finFunctionFinEquiv _).isLt

lemma rval_lt (x : T.F) : T.rval x < 3 ^ (2 ^ L) := (finFunctionFinEquiv _).isLt

lemma val_inj {x y : T.F} (h : T.val x = T.val y) : x = y := by
  have := finFunctionFinEquiv.injective (Fin.ext h)
  apply T.dig_inj
  funext i
  exact congrFun this i

lemma rval_inj {x y : T.F} (h : T.rval x = T.rval y) : x = y := by
  have := finFunctionFinEquiv.injective (Fin.ext h)
  apply T.dig_inj
  funext i
  have := congrFun this i.rev
  simp only [Fin.rev_rev] at this
  exact this

lemma idx_lt (a b : T.F) : T.idx a b < 3 ^ (2 ^ L) * 3 ^ (2 ^ L) := by
  have h1 := val_lt a
  have h2 := rval_lt b
  unfold idx
  nlinarith

lemma idx_inj {a b a' b' : T.F} (h : T.idx a b = T.idx a' b') : a = a' ∧ b = b' := by
  have hQ : 0 < 3 ^ (2 ^ L) := by positivity
  unfold idx at h
  have h1 : (T.val a * 3 ^ (2 ^ L) + T.rval b) / 3 ^ (2 ^ L) = T.val a := by
    rw [add_comm, Nat.add_mul_div_right _ _ hQ, Nat.div_eq_of_lt (rval_lt b), zero_add]
  have h2 : (T.val a' * 3 ^ (2 ^ L) + T.rval b') / 3 ^ (2 ^ L) = T.val a' := by
    rw [add_comm, Nat.add_mul_div_right _ _ hQ, Nat.div_eq_of_lt (rval_lt b'), zero_add]
  have h3 : (T.val a * 3 ^ (2 ^ L) + T.rval b) % 3 ^ (2 ^ L) = T.rval b := by
    rw [add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (rval_lt b)]
  have h4 : (T.val a' * 3 ^ (2 ^ L) + T.rval b') % 3 ^ (2 ^ L) = T.rval b' := by
    rw [add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (rval_lt b')]
  rw [h] at h1 h3
  exact ⟨val_inj (h1.symm.trans h2), rval_inj (h3.symm.trans h4)⟩

lemma val_close {a a' : T.F} {k : ℕ} (h : ∀ p, k ≤ p → T.D a p = T.D a' p) :
    |(T.val a : ℤ) - T.val a'| < 3 ^ k := by
  unfold val
  rw [finFunctionFinEquiv_apply_val, finFunctionFinEquiv_apply_val]
  apply geo_close
  intro i hi
  have := h i.val hi
  simp only [D, i.isLt, dite_true, Fin.eta] at this
  exact this

lemma rval_close {d d' : T.F} {k : ℕ} (hk : k ≤ 2 ^ L) (h : ∀ p, p < k → T.D d p = T.D d' p) :
    |(T.rval d : ℤ) - T.rval d'| < 3 ^ (2 ^ L - k) := by
  unfold rval
  rw [finFunctionFinEquiv_apply_val, finFunctionFinEquiv_apply_val]
  apply geo_close
  intro i hi
  have hr : i.rev.val < k := by rw [Fin.val_rev]; omega
  have := h i.rev.val hr
  simp only [D, i.rev.isLt, dite_true, Fin.eta] at this
  exact this

end Tower

/-- two reals in cells of index distance `< B` are within `B / N` -/
lemma cell_dist {N : ℝ} (hN : 0 < N) {k k' : ℕ} {B : ℝ} {x x' : ℝ}
    (hx : x ∈ Set.Ioo ((k : ℝ) / N) ((k + 1 : ℝ) / N))
    (hx' : x' ∈ Set.Ioo ((k' : ℝ) / N) ((k' + 1 : ℝ) / N))
    (hk : |(k : ℝ) - k'| + 1 ≤ B) : |x - x'| < B / N := by
  obtain ⟨h1, h2⟩ := hx
  obtain ⟨h3, h4⟩ := hx'
  rw [lt_div_iff₀ hN] at h2 h4
  rw [div_lt_iff₀ hN] at h1 h3
  rw [lt_div_iff₀ hN]
  have e : |x - x'| * N = |x * N - x' * N| := by rw [← sub_mul, abs_mul, abs_of_pos hN]
  rw [e, abs_sub_lt_iff]
  have := le_abs_self ((k : ℝ) - k')
  have := neg_abs_le ((k : ℝ) - k')
  constructor <;> linarith

lemma cell_unique {N : ℝ} (hN : 0 < N) {k k' : ℕ} {x : ℝ}
    (hx : x ∈ Set.Ioo ((k : ℝ) / N) ((k + 1 : ℝ) / N))
    (hx' : x ∈ Set.Ioo ((k' : ℝ) / N) ((k' + 1 : ℝ) / N)) : k = k' := by
  obtain ⟨h1, h2⟩ := hx
  obtain ⟨h3, h4⟩ := hx'
  rw [lt_div_iff₀ hN] at h2 h4
  rw [div_lt_iff₀ hN] at h1 h3
  have a1 : (k : ℝ) < k' + 1 := by linarith
  have a2 : (k' : ℝ) < k + 1 := by linarith
  have b1 : k < k' + 1 := by exact_mod_cast a1
  have b2 : k' < k + 1 := by exact_mod_cast a2
  omega

end CG11


open MeasureTheory

namespace CG11

namespace Cfg

variable {L : ℕ} (C : Cfg L)

/-- number of cells per side, as a real number -/
noncomputable def Nr : ℝ := (3 : ℝ) ^ (2 ^ L) * (3 : ℝ) ^ (2 ^ L)

noncomputable def cell (k : ℕ) : Set ℝ := Set.Ioo ((k : ℝ) / Nr (L := L)) ((k + 1 : ℝ) / Nr (L := L))

def row (z : C.T.F × C.T.F × C.T.F × C.T.F) : ℕ := C.T.idx z.1 z.2.1

def col (z : C.T.F × C.T.F × C.T.F × C.T.F) : ℕ := C.T.idx z.2.2.1 z.2.2.2

noncomputable def box (z : C.T.F × C.T.F × C.T.F × C.T.F) : Set (ℝ × ℝ) :=
  cell (L := L) (C.col z) ×ˢ cell (L := L) (C.row z)

noncomputable def E : Set (ℝ × ℝ) := ⋃ z ∈ (Mset (C := C)), C.box z

variable {C}

lemma Nr_pos : 0 < Nr (L := L) := by unfold Nr; positivity

lemma cell_sub {k : ℕ} (hk : k < 3 ^ (2 ^ L) * 3 ^ (2 ^ L)) :
    cell (L := L) k ⊆ Set.Icc 0 1 := by
  intro x hx
  obtain ⟨h1, h2⟩ := hx
  have hN := Nr_pos (L := L)
  have hk' : (k : ℝ) + 1 ≤ Nr (L := L) := by
    have : k + 1 ≤ 3 ^ (2 ^ L) * 3 ^ (2 ^ L) := hk
    unfold Nr
    exact_mod_cast this
  constructor
  · have : 0 ≤ (k : ℝ) / Nr (L := L) := by positivity
    linarith
  · have : ((k : ℝ) + 1) / Nr (L := L) ≤ 1 := by rw [div_le_one hN]; exact hk'
    linarith

lemma E_open : IsOpen (C.E) :=
  isOpen_biUnion fun _ _ => isOpen_Ioo.prod isOpen_Ioo

lemma E_sub : C.E ⊆ Set.Icc 0 1 ×ˢ Set.Icc 0 1 := by
  intro p hp
  simp only [E, Set.mem_iUnion] at hp
  obtain ⟨z, _, h⟩ := hp
  exact ⟨cell_sub (C.T.idx_lt _ _) h.1, cell_sub (C.T.idx_lt _ _) h.2⟩

lemma mem_E {p : ℝ × ℝ} (hp : p ∈ C.E) :
    ∃ z ∈ (Mset (C := C)), p.1 ∈ cell (L := L) (C.col z) ∧ p.2 ∈ cell (L := L) (C.row z) := by
  simp only [E, Set.mem_iUnion] at hp
  obtain ⟨z, hz, h⟩ := hp
  exact ⟨z, hz, h.1, h.2⟩

lemma vol_box (z : C.T.F × C.T.F × C.T.F × C.T.F) :
    volume (C.box z) = ENNReal.ofReal (1 / Nr (L := L)) * ENNReal.ofReal (1 / Nr (L := L)) := by
  rw [box, Measure.volume_eq_prod, Measure.prod_prod, cell, cell, Real.volume_Ioo, Real.volume_Ioo]
  congr 2 <;> ring

lemma E_vol : (volume C.E).toReal = ((Mset (C := C)).card : ℝ) / Nr (L := L) ^ 2 := by
  have hN := Nr_pos (L := L)
  have hdisj : Set.PairwiseDisjoint (↑(Mset (C := C))) C.box := by
    intro z _ z' _ hne
    rw [Function.onFun, box, box, Set.disjoint_prod]
    by_cases hc : C.col z = C.col z'
    · right
      rw [Set.disjoint_left]
      intro y h1 h2
      have hr := cell_unique hN h1 h2
      apply hne
      obtain ⟨a, b, c, d⟩ := z
      obtain ⟨a', b', c', d'⟩ := z'
      obtain ⟨e1, e2⟩ := C.T.idx_inj hr
      obtain ⟨e3, e4⟩ := C.T.idx_inj hc
      simp only at e1 e2 e3 e4
      rw [e1, e2, e3, e4]
    · left
      rw [Set.disjoint_left]
      intro x h1 h2
      exact hc (cell_unique hN h1 h2)
  rw [E, measure_biUnion_finset hdisj (fun z _ => measurableSet_Ioo.prod measurableSet_Ioo)]
  simp_rw [vol_box]
  rw [Finset.sum_const, nsmul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_natCast]
  field_simp

lemma E_nonempty (h : 0 < (Mset (C := C)).card) : C.E.Nonempty := by
  obtain ⟨z, hz⟩ := Finset.card_pos.1 h
  refine ⟨(((C.col z : ℝ) + 1 / 2) / Nr (L := L), ((C.row z : ℝ) + 1 / 2) / Nr (L := L)), ?_⟩
  simp only [E, Set.mem_iUnion]
  have hN := Nr_pos (L := L)
  refine ⟨z, hz, ?_⟩
  simp only [box, cell, Set.mem_prod, Set.mem_Ioo]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> (rw [div_lt_div_iff_of_pos_right hN]; linarith)

lemma idx_closeA {K : C.ι} {a a' b b' : C.T.F} (h : C.closeA K a a') :
    |(C.T.idx a b : ℤ) - C.T.idx a' b'| + 1 ≤ 3 ^ (C.n K - C.s + 1) * 3 ^ (2 ^ L) := by
  have hv := Tower.val_close h
  have hr1 := Tower.rval_lt b
  have hr2 := Tower.rval_lt b'
  have hq : (0 : ℤ) < 3 ^ (2 ^ L) := by positivity
  have hr1' : (C.T.rval b : ℤ) < 3 ^ (2 ^ L) := by exact_mod_cast hr1
  have hr2' : (C.T.rval b' : ℤ) < 3 ^ (2 ^ L) := by exact_mod_cast hr2
  have hr3 : (0 : ℤ) ≤ C.T.rval b := by positivity
  have hr4 : (0 : ℤ) ≤ C.T.rval b' := by positivity
  have hrb : |(C.T.rval b : ℤ) - C.T.rval b'| ≤ 3 ^ (2 ^ L) - 1 := by
    rw [abs_le]; constructor <;> linarith
  have e : (C.T.idx a b : ℤ) - C.T.idx a' b' =
      ((C.T.val a : ℤ) - C.T.val a') * 3 ^ (2 ^ L) + ((C.T.rval b : ℤ) - C.T.rval b') := by
    unfold Tower.idx; push_cast; ring
  rw [e]
  have h1 := abs_add_le (((C.T.val a : ℤ) - C.T.val a') * 3 ^ (2 ^ L))
    ((C.T.rval b : ℤ) - C.T.rval b')
  rw [abs_mul, abs_of_pos hq] at h1
  have h2 : |(C.T.val a : ℤ) - C.T.val a'| ≤ 3 ^ (C.n K - C.s + 1) - 1 := by linarith
  nlinarith

lemma idx_closeB {K : C.ι} {c d c' d' : C.T.F} (h : C.closeB K c d c' d') :
    |(C.T.idx c d : ℤ) - C.T.idx c' d'| + 1 ≤ 3 ^ (2 ^ L - C.n K) := by
  obtain ⟨rfl, h2⟩ := h
  have := Tower.rval_close (n_le_top K) h2
  have e : (C.T.idx c d : ℤ) - C.T.idx c d' = (C.T.rval d : ℤ) - C.T.rval d' := by
    unfold Tower.idx; push_cast; ring
  rw [e]
  linarith

lemma cast_bound {k k' : ℕ} {B : ℕ} (h : |(k : ℤ) - k'| + 1 ≤ (B : ℤ)) :
    |(k : ℝ) - k'| + 1 ≤ (B : ℝ) := by
  have := (Int.cast_le (R := ℝ)).2 h
  push_cast at this
  exact this

/-- the rectangle bound -/
theorem rect_bound {x1 x2 y1 y2 : ℝ}
    (h : ({(x1, y1), (x2, y1), (x2, y2), (x1, y2)} : Set (ℝ × ℝ)) ⊆ C.E) :
    |x1 - x2| * |y1 - y2| <
      ((3 : ℝ) ^ (2 ^ L + 1 - C.s) * 3 ^ (2 ^ L)) / Nr (L := L) ^ 2 := by
  have hN := Nr_pos (L := L)
  obtain ⟨z00, hz00, hx00, hy00⟩ := mem_E (p := (x1, y1)) (h (by simp))
  obtain ⟨z01, hz01, hx01, hy01⟩ := mem_E (p := (x2, y1)) (h (by simp))
  obtain ⟨z11, hz11, hx11, hy11⟩ := mem_E (p := (x2, y2)) (h (by simp))
  obtain ⟨z10, hz10, hx10, hy10⟩ := mem_E (p := (x1, y2)) (h (by simp))
  -- identify the labels
  obtain ⟨a0, b0, c0, d0⟩ := z00
  obtain ⟨a0', b0', c1, d1⟩ := z01
  obtain ⟨a1, b1, c1', d1'⟩ := z11
  obtain ⟨a1', b1', c0', d0'⟩ := z10
  have r1 := C.T.idx_inj (cell_unique hN hy00 hy01)
  have r2 := C.T.idx_inj (cell_unique hN hy11 hy10)
  have c1e := C.T.idx_inj (cell_unique hN hx01 hx11)
  have c2e := C.T.idx_inj (cell_unique hN hx00 hx10)
  obtain ⟨rfl, rfl⟩ := r1
  obtain ⟨rfl, rfl⟩ := r2
  obtain ⟨rfl, rfl⟩ := c1e
  obtain ⟨rfl, rfl⟩ := c2e
  have m00 : C.mark a0 b0 c0 d0 := by
    simp only [Mset, Finset.mem_filter, Finset.mem_univ, true_and] at hz00; exact hz00
  have m01 : C.mark a0 b0 c1 d1 := by
    simp only [Mset, Finset.mem_filter, Finset.mem_univ, true_and] at hz01; exact hz01
  have m11 : C.mark a1 b1 c1 d1 := by
    simp only [Mset, Finset.mem_filter, Finset.mem_univ, true_and] at hz11; exact hz11
  have m10 : C.mark a1 b1 c0 d0 := by
    simp only [Mset, Finset.mem_filter, Finset.mem_univ, true_and] at hz10; exact hz10
  obtain ⟨K, hK⟩ := lemC m00 m01 m10 m11
  have hs := C.hs
  have hsK := s_le_n K
  have hnK := n_le_top K
  have hexp : (3 : ℝ) ^ (2 ^ L + 1 - C.s) * 3 ^ (2 ^ L) =
      ((3 : ℝ) ^ (2 ^ L - C.n K)) * (3 ^ (C.n K - C.s + 1) * 3 ^ (2 ^ L)) := by
    have e : (3 : ℝ) ^ (2 ^ L - C.n K) * 3 ^ (C.n K - C.s + 1) = 3 ^ (2 ^ L + 1 - C.s) := by
      rw [← pow_add]; congr 1; omega
    rw [← e]; ring
  rw [hexp, pow_two, mul_div_mul_comm]
  simp only [row, col] at hx00 hy00 hx01 hy01 hx11 hy11 hx10 hy10
  rcases hK with ⟨hA, hB⟩ | ⟨hB, hA⟩
  · have dy := cell_dist hN hy00 hy10 (cast_bound (B := 3 ^ (C.n K - C.s + 1) * 3 ^ (2 ^ L))
      (by push_cast; exact idx_closeA (b := b0) (b' := b1) hA))
    have dx := cell_dist hN hx00 hx01 (cast_bound (B := 3 ^ (2 ^ L - C.n K))
      (by push_cast; exact idx_closeB hB))
    push_cast at dx dy
    exact mul_lt_mul'' dx dy (abs_nonneg _) (abs_nonneg _)
  · have dy := cell_dist hN hy00 hy10 (cast_bound (B := 3 ^ (2 ^ L - C.n K))
      (by push_cast; exact idx_closeB hB))
    have dx := cell_dist hN hx00 hx01 (cast_bound (B := 3 ^ (C.n K - C.s + 1) * 3 ^ (2 ^ L))
      (by push_cast; exact idx_closeA (b := d0) (b' := d1) hA))
    push_cast at dx dy
    have := mul_lt_mul'' dx dy (abs_nonneg _) (abs_nonneg _)
    linarith

end Cfg

end CG11


open Finset

namespace CG11

namespace Inst

variable (σ : ℕ)

def RR : ℕ := 3 ^ σ
def BB : ℕ := 3 ^ RR σ
def j0 : ℕ := 2 * (σ + 1) + RR σ
def Lof : ℕ := j0 σ + RR σ * BB σ + 1

abbrev Idx : Type := Σ r : Fin (RR σ), (Fin r.val → ZMod 3)

def num {r : ℕ} (u : Fin r → ZMod 3) : ℕ := (finFunctionFinEquiv (fun i => toFin3 (u i)) : ℕ)

variable {σ}

lemma num_lt {r : ℕ} (u : Fin r → ZMod 3) : num u < 3 ^ r := (finFunctionFinEquiv _).isLt

lemma num_inj {r : ℕ} {u u' : Fin r → ZMod 3} (h : num u = num u') : u = u' := by
  have := finFunctionFinEquiv.injective (Fin.ext h)
  funext i
  exact congrFun this i

lemma BB_pos : 0 < BB σ := by unfold BB; positivity

lemma num_lt_BB (K : Idx σ) : num K.2 < BB σ :=
  lt_of_lt_of_le (num_lt K.2) (Nat.pow_le_pow_right (by norm_num) K.1.isLt.le)

def lev (K : Idx σ) : ℕ := j0 σ + 1 + K.1.val * BB σ + num K.2

def rr (K : Idx σ) : ℕ := K.1.val

def W (K : Idx σ) (i : ℕ) : ZMod 3 :=
  if h : i < K.1.val then K.2 ⟨i, h⟩ else if i = K.1.val then 1 else 0

def tt (i : ℕ) : ℕ := 2 ^ (j0 σ + i * BB σ)

lemma s_lt_two_pow_j0 : σ + 1 < 2 ^ j0 σ := by
  have := Nat.lt_two_pow_self (n := j0 σ)
  unfold j0 at *; omega

lemma lev_ge (K : Idx σ) : j0 σ + 1 ≤ lev K := by unfold lev; omega

lemma lev_le_r (K : Idx σ) : lev K + 1 ≤ j0 σ + 1 + (K.1.val + 1) * BB σ := by
  have := num_lt_BB K
  unfold lev; rw [add_mul]; omega

lemma r_mul_le {a b : ℕ} (h : a ≤ b) : a * BB σ ≤ b * BB σ := Nat.mul_le_mul_right _ h

lemma two_pow_ge_s (K : Idx σ) : σ + 1 < 2 ^ lev K :=
  lt_of_lt_of_le s_lt_two_pow_j0 (Nat.pow_le_pow_right (by norm_num) (by have := lev_ge K; omega))

noncomputable def cfg : Cfg (Lof σ) where
  T := tower (Lof σ)
  ι := Idx σ
  s := σ + 1
  lev := lev
  r := rr
  W := W
  t := tt (σ := σ)
  hs := by omega
  lev_le := by
    intro K
    have h1 := lev_le_r K
    have h2 : (K.1.val + 1) * BB σ ≤ RR σ * BB σ := r_mul_le K.1.isLt
    unfold Lof; omega
  lev_inj := by
    rintro ⟨r, u⟩ ⟨r', u'⟩ h
    simp only [lev] at h
    have hB := BB_pos (σ := σ)
    have hu := num_lt_BB ⟨r, u⟩
    have hu' := num_lt_BB ⟨r', u'⟩
    simp only at hu hu'
    have h1 : num u + r.val * BB σ = num u' + r'.val * BB σ := by omega
    have e1 : (num u + r.val * BB σ) / BB σ = r.val := by
      rw [Nat.add_mul_div_right _ _ hB, Nat.div_eq_of_lt hu, zero_add]
    have e2 : (num u' + r'.val * BB σ) / BB σ = r'.val := by
      rw [Nat.add_mul_div_right _ _ hB, Nat.div_eq_of_lt hu', zero_add]
    have hr : r = r' := Fin.ext (by rw [← e1, ← e2, h1])
    subst hr
    have hn : num u = num u' := by omega
    have := num_inj hn
    subst this
    rfl
  gap := by
    intro J K h
    have h1 : 2 ^ lev J * 2 ≤ 2 ^ lev K := by
      rw [← pow_succ]; exact Nat.pow_le_pow_right (by norm_num) h
    have := two_pow_ge_s J
    omega
  s_le := fun K => (two_pow_ge_s K).le
  W_inj := by
    rintro ⟨r, u⟩ ⟨r', u'⟩ h
    have key : ∀ i, W ⟨r, u⟩ i = W ⟨r', u'⟩ i := fun i => congrFun h i
    have hr : r.val = r'.val := by
      by_contra hne
      rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
      · have := key r'.val
        simp only [W] at this
        split_ifs at this <;> first | omega | exact absurd this (by decide)
      · have := key r.val
        simp only [W] at this
        split_ifs at this <;> first | omega | exact absurd this (by decide)
    have hr' : r = r' := Fin.ext hr
    subst hr'
    have : u = u' := by
      funext i
      have := key i.val
      simp only [W, i.isLt, dite_true, Fin.eta] at this
      exact this
    subst this
    rfl
  W_zero := by
    intro K i h
    simp only [W, rr] at h ⊢
    split_ifs <;> first | omega | rfl
  r_mono := by
    intro J K h
    by_contra hlt
    simp only [rr] at hlt
    have h1 := lev_le_r K
    have h2 : (K.1.val + 1) * BB σ ≤ J.1.val * BB σ := r_mul_le (by omega)
    have h3 : j0 σ + 1 + J.1.val * BB σ ≤ lev J := by unfold lev; omega
    omega
  t_lo := by
    intro K i hi
    apply Nat.pow_lt_pow_right (by norm_num)
    have : i * BB σ ≤ K.1.val * BB σ := r_mul_le hi
    unfold lev; simp only [rr] at hi; omega
  t_hi := by
    intro K i hi
    apply Nat.pow_le_pow_right (by norm_num)
    have h1 := lev_le_r K
    have : (K.1.val + 1) * BB σ ≤ i * BB σ := r_mul_le hi
    omega

lemma cfg_n (K : Idx σ) : (cfg (σ := σ)).n K = 2 ^ lev K := rfl

lemma countHyp : (cfg (σ := σ)).CountHyp (RR σ) where
  t_inj := by
    intro i i' h
    have h1 := Nat.pow_right_injective (le_refl 2) h
    have hB := BB_pos (σ := σ)
    have : i * BB σ = i' * BB σ := by omega
    exact Nat.eq_of_mul_eq_mul_right hB this
  t_top := by
    intro J i ⟨h1, h2⟩
    change 2 ^ lev J - (σ + 1) ≤ tt i at h1
    change tt i < 2 ^ lev J at h2
    unfold tt at h1 h2
    have h3 : j0 σ + i * BB σ < lev J := (Nat.pow_lt_pow_iff_right (by norm_num)).1 h2
    have h4 : 2 ^ (j0 σ + i * BB σ) * 2 ≤ 2 ^ lev J := by
      rw [← pow_succ]; exact Nat.pow_le_pow_right (by norm_num) h3
    have h5 : 2 ^ j0 σ ≤ 2 ^ (j0 σ + i * BB σ) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have := s_lt_two_pow_j0 (σ := σ)
    omega
  room := by
    intro K
    change K.1.val + 1 + 2 * (σ + 1) ≤ 2 ^ lev K
    have h1 := Nat.lt_two_pow_self (n := lev K)
    have h2 := lev_ge K
    have h3 := K.1.isLt
    unfold j0 at h2
    omega
  r_lt := fun K => K.1.isLt
  hR := by
    change 2 * 3 ^ σ ≤ 3 ^ (σ + 1)
    rw [pow_succ]; omega

lemma sum_eq :
    ∑ K : Idx σ, 3 ^ (2 ^ Lof σ - (rr K + 1 + (σ + 1))) = 3 ^ σ * 3 ^ (2 ^ Lof σ - (σ + 2)) := by
  have hm : RR σ + σ + 2 ≤ 2 ^ Lof σ := by
    have := Nat.lt_two_pow_self (n := Lof σ)
    unfold Lof j0 at *
    omega
  rw [← Finset.univ_sigma_univ, Finset.sum_sigma]
  have : ∀ r : Fin (RR σ), ∑ u : Fin r.val → ZMod 3, 3 ^ (2 ^ Lof σ - (rr ⟨r, u⟩ + 1 + (σ + 1))) =
      3 ^ (2 ^ Lof σ - (σ + 2)) := by
    intro r
    simp only [rr, Finset.sum_const, Finset.card_univ, Fintype.card_fun, ZMod.card,
      Fintype.card_fin, smul_eq_mul]
    rw [← pow_add]
    congr 1
    have := r.isLt
    omega
  rw [Finset.sum_congr rfl (fun r _ => this r), Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul]
  rfl

end Inst

end CG11


open MeasureTheory

namespace CG11

open Inst

lemma M_lower (σ : ℕ) :
    (3 ^ (2 ^ Lof σ)) ^ 3 ≤ 18 * (Cfg.Mset (C := cfg (σ := σ))).card := by
  have h := Cfg.M_card (countHyp (σ := σ))
  change Fintype.card (tower (Lof σ)).F ^ 2 *
    ∑ K : Idx σ, 3 ^ (2 ^ Lof σ - (rr K + 1 + (σ + 1))) ≤ _ at h
  rw [sum_eq, (tower (Lof σ)).card_eq] at h
  have hm : σ + 2 ≤ 2 ^ Lof σ := by
    have := Nat.lt_two_pow_self (n := Lof σ)
    unfold Lof j0 at *
    omega
  have e : 3 ^ (2 ^ Lof σ) = 3 ^ 2 * (3 ^ σ * 3 ^ (2 ^ Lof σ - (σ + 2))) := by
    rw [← pow_add, ← pow_add]; congr 1; omega
  calc (3 ^ (2 ^ Lof σ)) ^ 3
      = 9 * ((3 ^ (2 ^ Lof σ)) ^ 2 * (3 ^ σ * 3 ^ (2 ^ Lof σ - (σ + 2)))) := by
        rw [pow_succ]
        nth_rw 2 [e]
        ring
    _ ≤ 9 * (2 * (Cfg.Mset (C := cfg (σ := σ))).card) := Nat.mul_le_mul_left 9 h
    _ = 18 * (Cfg.Mset (C := cfg (σ := σ))).card := by ring

end CG11

open CG11 CG11.Inst in
theorem BR.solution : ¬ Boundless.Problems.FC.Green85.Goal := by
  rintro ⟨c, hc, H⟩
  obtain ⟨σ, hσ⟩ := pow_unbounded_of_one_lt (324 / c) (by norm_num : (1 : ℝ) < 3)
  have hM := M_lower σ
  have hMpos : 0 < (Cfg.Mset (C := cfg (σ := σ))).card := by
    have : 0 < (3 ^ (2 ^ Lof σ)) ^ 3 := by positivity
    omega
  obtain ⟨x1, x2, y1, y2, hsub, hle⟩ :=
    H (cfg (σ := σ)).E Cfg.E_open Cfg.E_sub (Cfg.E_nonempty hMpos)
  have hr := Cfg.rect_bound hsub
  rw [Cfg.E_vol] at hle
  have hs : (cfg (σ := σ)).s = σ + 1 := rfl
  rw [hs] at hr
  set M : ℝ := ((Cfg.Mset (C := cfg (σ := σ))).card : ℝ) with hMdef
  set Q : ℝ := (3 : ℝ) ^ (2 ^ Lof σ) with hQ
  set P : ℝ := (3 : ℝ) ^ (2 ^ Lof σ + 1 - (σ + 1)) with hP
  set Z : ℝ := (3 : ℝ) ^ σ with hZ
  have hNr : Cfg.Nr (L := Lof σ) = Q * Q := rfl
  rw [hNr] at hle hr
  have hQpos : 0 < Q := by positivity
  have hPpos : 0 < P := by positivity
  have hm : σ ≤ 2 ^ Lof σ := by
    have := Nat.lt_two_pow_self (n := Lof σ)
    unfold Lof j0 at *
    omega
  have hPZ : P * Z = Q := by
    rw [hP, hZ, hQ, ← pow_add]; congr 1; omega
  have hM' : Q ^ 3 ≤ 18 * M := by
    rw [hQ, hMdef]; exact_mod_cast hM
  have hcZ : 324 < c * Z := by
    rw [div_lt_iff₀ hc] at hσ; linarith
  have h := lt_of_le_of_lt hle hr
  have e1 : c * (M / (Q * Q) ^ 2) ^ 2 = (c * M ^ 2) / (Q * Q) ^ 4 := by ring
  have e2 : P * Q / (Q * Q) ^ 2 = (P * Q * (Q * Q) ^ 2) / (Q * Q) ^ 4 := by
    field_simp
  rw [e1, e2, div_lt_div_iff_of_pos_right (by positivity)] at h
  have a0 : 0 ≤ Q ^ 3 := by positivity
  have a1 : Q ^ 6 ≤ 324 * M ^ 2 := by nlinarith
  have a2 : c * Q ^ 6 ≤ c * (324 * M ^ 2) := mul_le_mul_of_nonneg_left a1 hc.le
  have a3 : c * Q ^ 6 = (c * Z) * (P * Q ^ 5) := by rw [← hPZ]; ring
  have a4 : 324 * (P * Q ^ 5) < (c * Z) * (P * Q ^ 5) :=
    mul_lt_mul_of_pos_right hcZ (by positivity)
  have a5 : P * Q * (Q * Q) ^ 2 = P * Q ^ 5 := by ring
  rw [a5] at h
  nlinarith

