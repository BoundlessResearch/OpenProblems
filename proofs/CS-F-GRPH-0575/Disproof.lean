import Boundless.Problems.Curated.ConsistentlyOrientedDoubleRayUbiquity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Data.Int.Interval
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Basic.Finite.Prod
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Fintype.Card

/-!
# CS-F-GRPH-0575: the consistently oriented double ray is not ubiquitous

We build a loopless digraph `BRG.Vx`/`BRG.Arc` that contains `n` pairwise disjoint consistently
oriented double rays for every `n` (`BRG.n_rays`) but no infinite family of them (`BRG.no_inf`).
The construction follows A. Uyar, "Non-ubiquity of the consistently oriented double ray"
(Zenodo, doi:10.5281/zenodo.25324157): strips of a cyclically identified square grid between
seams of ports, with the cyclic order of the groups reversed in odd strips.  See also
M. Hamann and K. Heuer, "The consistently oriented double ray is not ubiquitous",
arXiv:2612.31222, for an independent planar counterexample.
-/

/-! Lifted grid geometry of one strip (increasing orientation), profiles, the discrete
intermediate value lemma, and the two strip lemmas (passages, excursions). -/

namespace BRG

/-- band condition for a lifted grid point `(x, y)` with group size `m` -/
def band (m x y : ℤ) : Prop := 1 ≤ y / m - x / m ∧ y / m - x / m ≤ m - 1

theorem div_eq_of {m x i : ℤ} (hm : 0 < m) (h1 : m * i ≤ x) (h2 : x < m * i + m) :
    x / m = i := by
  have a : i ≤ x / m := by
    rw [Int.le_ediv_iff_mul_le hm]; linarith [mul_comm m i]
  have b : x / m < i + 1 := by
    rw [Int.ediv_lt_iff_lt_mul hm]; nlinarith
  omega

theorem div_le_of {m x i : ℤ} (hm : 0 < m) (h2 : x < m * i + m) : x / m ≤ i := by
  have b : x / m < i + 1 := by
    rw [Int.ediv_lt_iff_lt_mul hm]; nlinarith
  omega

theorem le_div_of {m x i : ℤ} (hm : 0 < m) (h1 : m * i ≤ x) : i ≤ x / m := by
  rw [Int.le_ediv_iff_mul_le hm]; linarith [mul_comm m i]

theorem lt_of_mul_lt' {m a b : ℤ} (hm : 0 < m) (h : m * a < m * b) : a < b :=
  lt_of_mul_lt_mul_left h hm.le

theorem mul_le_mul' {m a b : ℤ} (hm : 0 < m) (h : a ≤ b) : m * a ≤ m * b :=
  mul_le_mul_of_nonneg_left h hm.le

/-! Extremality of the four kinds of ports on their diagonal. -/

theorem ext_L {m x y g α : ℤ} (hm : 0 < m) (hb : band m x y) (ha : 0 ≤ α)
    (ht : x + y = (m * g + α) + m * (g + 1)) : x ≤ m * g + α := by
  by_contra hc0
  have hc := lt_of_not_ge hc0
  have h1 : y / m ≤ g := div_le_of hm (by nlinarith)
  have h2 : g ≤ x / m := le_div_of hm (by linarith)
  have := hb.1
  omega

theorem ext_B {m x y g α : ℤ} (hm : 0 < m) (hb : band m x y) (ha : α < m)
    (ht : x + y = (m * g - 1) + (m * g + α)) : x ≤ m * g - 1 := by
  by_contra hc0
  have hc := lt_of_not_ge hc0
  have h1 : y / m ≤ g := div_le_of hm (by linarith)
  have h2 : g ≤ x / m := le_div_of hm (by linarith)
  have := hb.1
  omega

theorem ext_T {m x y g α : ℤ} (hm : 0 < m) (hb : band m x y) (ha : 0 ≤ α)
    (ht : x + y = m * (g - m + 1) + (m * g + α)) : m * (g - m + 1) ≤ x := by
  by_contra hc0
  have hc := lt_of_not_ge hc0
  have h1 : x / m ≤ g - m := div_le_of hm (by nlinarith)
  have h2 : g ≤ y / m := le_div_of hm (by linarith)
  have := hb.2
  omega

theorem ext_R {m x y g α : ℤ} (hm : 0 < m) (hb : band m x y) (ha : α < m)
    (ht : x + y = (m * g + α) + (m * (g + m) - 1)) : m * g + α ≤ x := by
  by_contra hc0
  have hc := lt_of_not_ge hc0
  have h1 : x / m ≤ g := div_le_of hm (by linarith)
  have h2 : g + m ≤ y / m := le_div_of hm (by nlinarith)
  have := hb.2
  omega

/-! Discrete intermediate value lemma. -/

theorem int_induct (P : ℤ → Prop) (s : ℤ) (h0 : P s) (hs : ∀ n, s ≤ n → P n → P (n + 1)) :
    ∀ n, s ≤ n → P n := by
  intro n hn
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = s + k := ⟨(n - s).toNat, by omega⟩
  induction k with
  | zero => simpa using h0
  | succ k ih =>
    have := hs (s + k) (by omega) (ih (by omega))
    simpa [add_assoc] using this

theorem ivt (f : ℤ → ℤ) (s e : ℤ) (hse : s ≤ e)
    (hstep : ∀ t, s ≤ t → t < e → f (t + 1) - f t ≤ 1 ∧ f t - f (t + 1) ≤ 1)
    (hs : 0 ≤ f s) (he : f e ≤ 0) : ∃ t, s ≤ t ∧ t ≤ e ∧ f t = 0 := by
  by_contra hc0
  have hc : ∀ t, s ≤ t → t ≤ e → f t ≠ 0 := fun t h1 h2 h3 => hc0 ⟨t, h1, h2, h3⟩
  have key : ∀ t, s ≤ t → (t ≤ e → 0 < f t) := by
    refine int_induct _ s ?_ ?_
    · intro _; have := hc s le_rfl hse; omega
    · intro n hn ih hn1
      have h1 := ih (by omega)
      have h2 := (hstep n hn (by omega)).2
      have h3 := hc (n + 1) (by omega) hn1
      omega
  have := key e hse le_rfl
  omega

/-- monotone 0/1 steps -/
def Step01 (p : ℤ → ℤ) (s e : ℤ) : Prop :=
  ∀ t, s ≤ t → t < e → p (t + 1) = p t ∨ p (t + 1) = p t + 1

theorem step01_mono {p : ℤ → ℤ} {s e : ℤ} (h : Step01 p s e) :
    ∀ t, s ≤ t → t ≤ e → p s ≤ p t ∧ p t ≤ p s + (t - s) := by
  refine int_induct _ s ?_ ?_
  · intro _; constructor <;> omega
  · intro n hn ih hn1
    have h1 := ih (by omega)
    rcases h n hn (by omega) with h2 | h2 <;> constructor <;> omega

/-- A profile: on `[s, e]`, monotone 0/1 steps and all points in the band. -/
def Prof (m : ℤ) (p : ℤ → ℤ) (s e : ℤ) : Prop :=
  s ≤ e ∧ Step01 p s e ∧ ∀ t, s ≤ t → t ≤ e → band m (p t) (t - p t)

/-- the two profiles meet directly -/
def Meet (pA : ℤ → ℤ) (sA eA : ℤ) (pB : ℤ → ℤ) (sB eB : ℤ) : Prop :=
  ∃ t, sA ≤ t ∧ t ≤ eA ∧ sB ≤ t ∧ t ≤ eB ∧ pA t = pB t

theorem meet_of {m : ℤ} {pA pB : ℤ → ℤ} {sA eA sB eB : ℤ}
    (hA : Prof m pA sA eA) (hB : Prof m pB sB eB) (s e : ℤ)
    (hs1 : sA ≤ s) (hs2 : sB ≤ s) (he1 : e ≤ eA) (he2 : e ≤ eB) (hse : s ≤ e)
    (h0 : pB s ≤ pA s) (h1 : pA e ≤ pB e) : Meet pA sA eA pB sB eB := by
  obtain ⟨t, h1t, h2t, h3t⟩ := ivt (fun t => pA t - pB t) s e hse
    (by
      intro t ht1 ht2
      rcases hA.2.1 t (by omega) (by omega) with a | a <;>
      rcases hB.2.1 t (by omega) (by omega) with b | b <;> omega)
    (by omega) (by omega)
  exact ⟨t, by omega, by omega, by omega, by omega, by omega⟩

/-! Lemma 4 (core, untranslated): an `L_i → R_k` profile and a `T_l → B_j` profile with
`i < j ≤ i + m` and `l < k + m` meet. -/

theorem passage_core {m : ℤ} (hm : 0 < m) {pA pB : ℤ → ℤ} {sA eA sB eB i k l j α β γ δ : ℤ}
    (hA : Prof m pA sA eA) (hB : Prof m pB sB eB)
    (hα : 0 ≤ α) (hα' : α < m) (hβ : 0 ≤ β) (hβ' : β < m)
    (hγ : 0 ≤ γ) (hγ' : γ < m) (hδ : 0 ≤ δ) (hδ' : δ < m)
    (hsA : sA = (m * i + α) + m * (i + 1)) (hpsA : pA sA = m * i + α)
    (heA : eA = (m * k + β) + (m * (k + m) - 1)) (hpeA : pA eA = m * k + β)
    (hsB : sB = m * (l - m + 1) + (m * l + γ)) (hpsB : pB sB = m * (l - m + 1))
    (heB : eB = (m * j - 1) + (m * j + δ)) (hpeB : pB eB = m * j - 1)
    (hij : i < j) (hlk : l < k + m) : Meet pA sA eA pB sB eB := by
  have hmj : m * (i + 1) ≤ m * j := mul_le_mul' hm (by omega)
  have hml : m * l ≤ m * (k + m - 1) := mul_le_mul' hm (by omega)
  have e1 : sA ≤ eB := by rw [hsA, heB]; nlinarith
  have e2 : sB ≤ eA := by rw [hsB, heA]; nlinarith
  have hsAeA := hA.1
  have hsBeB := hB.1
  refine meet_of hA hB (max sA sB) (min eA eB) (le_max_left _ _) (le_max_right _ _)
    (min_le_left _ _) (min_le_right _ _) (by omega) ?_ ?_
  · rcases le_total sB sA with h | h
    · rw [max_eq_left h, hpsA]
      exact ext_L hm (hB.2.2 sA h e1) hα (by rw [← hsA]; ring)
    · rw [max_eq_right h, hpsB]
      exact ext_T hm (hA.2.2 sB h e2) hγ (by rw [← hsB]; ring)
  · rcases le_total eA eB with h | h
    · rw [min_eq_left h, hpeA]
      exact ext_R hm (hB.2.2 eA (by omega) h) hβ' (by rw [← heA]; ring)
    · rw [min_eq_right h, hpeB]
      exact ext_B hm (hA.2.2 eB (by omega) h) hδ' (by rw [← heB]; ring)

/-! Lemma 5 (core): excursions versus a barrier `T_h → B_h`. -/

theorem excL_core {m : ℤ} (hm : 0 < m) {pA pB : ℤ → ℤ} {sA eA sB eB p b h α β γ δ : ℤ}
    (hA : Prof m pA sA eA) (hB : Prof m pB sB eB)
    (hα : 0 ≤ α) (hα' : α < m) (_hβ : 0 ≤ β) (_hβ' : β < m)
    (hγ : 0 ≤ γ) (_hγ' : γ < m) (_hδ : 0 ≤ δ) (hδ' : δ < m)
    (hsA : sA = (m * p + α) + m * (p + 1)) (hpsA : pA sA = m * p + α)
    (heA : eA = (m * b - 1) + (m * b + β)) (_hpeA : pA eA = m * b - 1)
    (hsB : sB = m * (h - m + 1) + (m * h + γ)) (hpsB : pB sB = m * (h - m + 1))
    (heB : eB = (m * h - 1) + (m * h + δ)) (hpeB : pB eB = m * h - 1)
    (hph : p < h) (hhb : h < b) : Meet pA sA eA pB sB eB := by
  have h1 : m * (p + 1) ≤ m * h := mul_le_mul' hm (by omega)
  have h2 : m * h ≤ m * (b - 1) := mul_le_mul' hm (by omega)
  have e1 : sA ≤ eB := by rw [hsA, heB]; nlinarith
  have e2 : eB ≤ eA := by rw [heB, heA]; nlinarith
  have hsBeB := hB.1
  refine meet_of hA hB (max sA sB) eB (le_max_left _ _) (le_max_right _ _)
    e2 le_rfl (by omega) ?_ ?_
  · rcases le_total sB sA with h' | h'
    · rw [max_eq_left h', hpsA]
      exact ext_L hm (hB.2.2 sA h' e1) hα (by rw [← hsA]; ring)
    · rw [max_eq_right h', hpsB]
      exact ext_T hm (hA.2.2 sB (by omega) (by omega)) hγ (by rw [← hsB]; ring)
  · rw [hpeB]
    exact ext_B hm (hA.2.2 eB (by omega) e2) hδ' (by rw [← heB]; ring)

theorem excT_core {m : ℤ} (hm : 0 < m) {pA pB : ℤ → ℤ} {sA eA sB eB p c h α β γ δ : ℤ}
    (hA : Prof m pA sA eA) (hB : Prof m pB sB eB)
    (_hα : 0 ≤ α) (hα' : α < m) (hβ : 0 ≤ β) (hβ' : β < m)
    (hγ : 0 ≤ γ) (hγ' : γ < m) (_hδ : 0 ≤ δ) (hδ' : δ < m)
    (hsA : sA = m * (p - m + 1) + (m * p + α)) (_hpsA : pA sA = m * (p - m + 1))
    (heA : eA = (m * c + β) + (m * (c + m) - 1)) (hpeA : pA eA = m * c + β)
    (hsB : sB = m * (h - m + 1) + (m * h + γ)) (hpsB : pB sB = m * (h - m + 1))
    (heB : eB = (m * h - 1) + (m * h + δ)) (hpeB : pB eB = m * h - 1)
    (hph : p < h) (hhb : h < c + m) : Meet pA sA eA pB sB eB := by
  have h1 : m * (p + 1) ≤ m * h := mul_le_mul' hm (by omega)
  have h2 : m * h ≤ m * (c + m - 1) := mul_le_mul' hm (by omega)
  have e1 : sA ≤ sB := by rw [hsA, hsB]; nlinarith
  have e2 : sB ≤ eA := by rw [hsB, heA]; nlinarith
  have hsBeB := hB.1
  have hsAeA := hA.1
  refine meet_of hA hB sB (min eA eB) e1 le_rfl
    (min_le_left _ _) (min_le_right _ _) (by omega) ?_ ?_
  · rw [hpsB]
    exact ext_T hm (hA.2.2 sB e1 e2) hγ (by rw [← hsB]; ring)
  · rcases le_total eA eB with h' | h'
    · rw [min_eq_left h', hpeA]
      exact ext_R hm (hB.2.2 eA (by omega) h') hβ' (by rw [← heA]; ring)
    · rw [min_eq_right h', hpeB]
      exact ext_B hm (hA.2.2 eB (by omega) h') hδ' (by rw [← heB]; ring)

end BRG

/-! Translations of profiles and the strip lemmas in translated form. -/

namespace BRG

theorem band_shift {m x y : ℤ} (hm : 0 < m) (w : ℤ) (h : band m x y) :
    band m (x + m * m * w) (y + m * m * w) := by
  have hx : (x + m * m * w) / m = x / m + m * w := by
    rw [show x + m * m * w = x + (m * w) * m by ring, Int.add_mul_ediv_right _ _ hm.ne']
  have hy : (y + m * m * w) / m = y / m + m * w := by
    rw [show y + m * m * w = y + (m * w) * m by ring, Int.add_mul_ediv_right _ _ hm.ne']
  unfold band at *
  rw [hx, hy]
  constructor <;> linarith [h.1, h.2]

/-- translate a profile by `w` periods `(M, M)` -/
def tr (m w : ℤ) (p : ℤ → ℤ) : ℤ → ℤ := fun t => p (t - 2 * (m * m) * w) + m * m * w

theorem prof_tr {m : ℤ} (hm : 0 < m) {p : ℤ → ℤ} {s e : ℤ} (h : Prof m p s e) (w : ℤ) :
    Prof m (tr m w p) (s + 2 * (m * m) * w) (e + 2 * (m * m) * w) := by
  refine ⟨by linarith [h.1], ?_, ?_⟩
  · intro t h1 h2
    unfold tr
    have := h.2.1 (t - 2 * (m * m) * w) (by linarith) (by linarith)
    rw [show t + 1 - 2 * (m * m) * w = t - 2 * (m * m) * w + 1 by ring]
    rcases this with a | a
    · left; rw [a]
    · right; rw [a]; ring
  · intro t h1 h2
    unfold tr
    have := band_shift hm w (h.2.2 (t - 2 * (m * m) * w) (by linarith) (by linarith))
    convert this using 2
    ring

theorem prof_ends {m : ℤ} {p : ℤ → ℤ} {s e : ℤ} (h : Prof m p s e) :
    p s ≤ p e ∧ e - p e ≥ s - p s := by
  have := step01_mono h.2.1 e h.1 le_rfl
  constructor <;> linarith [this.1, this.2]

/-- Lemma C: positive passage `L_i(α) → R_k(β)` and negative passage `T_l(γ) → B_j(δ)`
meeting no translate of each other have the same group, kept throughout. -/
theorem passage_lemma {m : ℤ} (hm : 0 < m) {pA pB : ℤ → ℤ} {sA eA sB eB i k l j α β γ δ : ℤ}
    (hA : Prof m pA sA eA) (hB : Prof m pB sB eB)
    (hα : 0 ≤ α) (hα' : α < m) (hβ : 0 ≤ β) (hβ' : β < m)
    (hγ : 0 ≤ γ) (hγ' : γ < m) (hδ : 0 ≤ δ) (hδ' : δ < m)
    (hsA : sA = (m * i + α) + m * (i + 1)) (hpsA : pA sA = m * i + α)
    (heA : eA = (m * k + β) + (m * (k + m) - 1)) (hpeA : pA eA = m * k + β)
    (hsB : sB = m * (l - m + 1) + (m * l + γ)) (hpsB : pB sB = m * (l - m + 1))
    (heB : eB = (m * j - 1) + (m * j + δ)) (hpeB : pB eB = m * j - 1)
    (hi : 0 ≤ i) (hi' : i < m) (hl : 0 ≤ l) (hl' : l < m)
    (hno : ∀ w, ¬ Meet pA sA eA (tr m w pB) (sB + 2 * (m * m) * w) (eB + 2 * (m * m) * w)) :
    k = i ∧ j = l ∧ l = i := by
  -- monotonicity
  have mA := prof_ends hA
  have mB := prof_ends hB
  rw [hpsA, hpeA] at mA
  rw [hpsB, hpeB] at mB
  have hki : i ≤ k := by
    have : m * i < m * (k + 1) := by nlinarith
    have := lt_of_mul_lt' hm this; omega
  have hlj : l ≤ j := by
    have : m * l < m * (j + 1) := by rw [hsB, heB] at mB; nlinarith
    have := lt_of_mul_lt' hm this; omega
  -- choose the translate
  set q := (i - j) / m with hq
  have hq1 : m * q ≤ i - j := by
    have := Int.mul_ediv_add_emod (i - j) m
    have h0 := Int.emod_nonneg (i - j) hm.ne'
    linarith
  have hq2 : i - j < m * q + m := by
    have := Int.mul_ediv_add_emod (i - j) m
    have h0 := Int.emod_lt_of_pos (i - j) hm
    linarith
  set w := q + 1 with hw
  have hjw1 : i < j + m * w := by rw [hw, mul_add, mul_one]; linarith
  have hjw2 : j + m * w ≤ i + m := by rw [hw, mul_add, mul_one]; linarith
  -- the translate is a profile from T_{l+mw} to B_{j+mw}
  have hB' := prof_tr hm hB w
  have hlk : k + m ≤ l + m * w := by
    by_contra hc
    have hc' := lt_of_not_ge hc
    apply hno w
    refine passage_core hm hA hB' hα hα' hβ hβ' hγ hγ' hδ hδ' hsA hpsA heA hpeA
      (l := l + m * w) (j := j + m * w) ?_ ?_ ?_ ?_ hjw1 (by linarith)
    · rw [hsB]; ring
    · unfold tr; rw [show sB + 2 * (m * m) * w - 2 * (m * m) * w = sB by ring, hpsB]; ring
    · rw [heB]; ring
    · unfold tr; rw [show eB + 2 * (m * m) * w - 2 * (m * m) * w = eB by ring, hpeB]; ring
  have e1 : k = i := by linarith
  have e2 : j = l := by linarith
  refine ⟨e1, e2, ?_⟩
  -- l + m w = i + m with 0 ≤ i, l < m forces w = 1
  have e3 : l + m * w = i + m := by linarith
  rcases lt_trichotomy w 1 with h | h | h
  · have : m * w ≤ m * 0 := mul_le_mul' hm (by omega)
    linarith
  · rw [h] at e3; linarith
  · have : m * 2 ≤ m * w := mul_le_mul' hm (by omega)
    linarith

/-- Lemma D, excursion `L_p(α) → B_b(β)` versus the barrier `T_h(γ) → B_h(δ)`. -/
theorem excL_lemma {m : ℤ} (hm : 0 < m) {pA pB : ℤ → ℤ} {sA eA sB eB p b h α β γ δ : ℤ}
    (hA : Prof m pA sA eA) (hB : Prof m pB sB eB)
    (hα : 0 ≤ α) (hα' : α < m) (hβ : 0 ≤ β) (hβ' : β < m)
    (hγ : 0 ≤ γ) (hγ' : γ < m) (hδ : 0 ≤ δ) (hδ' : δ < m)
    (hsA : sA = (m * p + α) + m * (p + 1)) (hpsA : pA sA = m * p + α)
    (heA : eA = (m * b - 1) + (m * b + β)) (hpeA : pA eA = m * b - 1)
    (hsB : sB = m * (h - m + 1) + (m * h + γ)) (hpsB : pB sB = m * (h - m + 1))
    (heB : eB = (m * h - 1) + (m * h + δ)) (hpeB : pB eB = m * h - 1)
    (hno : ∀ w, ¬ Meet pA sA eA (tr m w pB) (sB + 2 * (m * m) * w) (eB + 2 * (m * m) * w)) :
    p < b ∧ ∀ w, ¬ (p < h + m * w ∧ h + m * w < b) := by
  have mA := prof_ends hA
  rw [hpsA, hpeA] at mA
  refine ⟨?_, ?_⟩
  · have : m * p < m * b := by linarith
    exact lt_of_mul_lt' hm this
  · rintro w ⟨h1, h2⟩
    apply hno w
    refine excL_core hm hA (prof_tr hm hB w) hα hα' hβ hβ' hγ hγ' hδ hδ' hsA hpsA heA hpeA
      (h := h + m * w) ?_ ?_ ?_ ?_ h1 h2
    · rw [hsB]; ring
    · unfold tr; rw [show sB + 2 * (m * m) * w - 2 * (m * m) * w = sB by ring, hpsB]; ring
    · rw [heB]; ring
    · unfold tr; rw [show eB + 2 * (m * m) * w - 2 * (m * m) * w = eB by ring, hpeB]; ring

/-- Lemma D, excursion `T_p(α) → R_c(β)` versus the barrier `T_h(γ) → B_h(δ)`. -/
theorem excT_lemma {m : ℤ} (hm : 0 < m) {pA pB : ℤ → ℤ} {sA eA sB eB p c h α β γ δ : ℤ}
    (hA : Prof m pA sA eA) (hB : Prof m pB sB eB)
    (hα : 0 ≤ α) (hα' : α < m) (hβ : 0 ≤ β) (hβ' : β < m)
    (hγ : 0 ≤ γ) (hγ' : γ < m) (hδ : 0 ≤ δ) (hδ' : δ < m)
    (hsA : sA = m * (p - m + 1) + (m * p + α)) (hpsA : pA sA = m * (p - m + 1))
    (heA : eA = (m * c + β) + (m * (c + m) - 1)) (hpeA : pA eA = m * c + β)
    (hsB : sB = m * (h - m + 1) + (m * h + γ)) (hpsB : pB sB = m * (h - m + 1))
    (heB : eB = (m * h - 1) + (m * h + δ)) (hpeB : pB eB = m * h - 1)
    (hno : ∀ w, ¬ Meet pA sA eA (tr m w pB) (sB + 2 * (m * m) * w) (eB + 2 * (m * m) * w)) :
    p < c + m ∧ ∀ w, ¬ (p < h + m * w ∧ h + m * w < c + m) := by
  have mA := prof_ends hA
  rw [hpsA, hpeA, hsA, heA] at mA
  refine ⟨?_, ?_⟩
  · have : m * p < m * (c + m) := by nlinarith
    exact lt_of_mul_lt' hm this
  · rintro w ⟨h1, h2⟩
    apply hno w
    refine excT_core hm hA (prof_tr hm hB w) hα hα' hβ hβ' hγ hγ' hδ hδ' hsA hpsA heA hpeA
      (h := h + m * w) ?_ ?_ ?_ ?_ h1 h2
    · rw [hsB]; ring
    · unfold tr; rw [show sB + 2 * (m * m) * w - 2 * (m * m) * w = sB by ring, hpsB]; ring
    · rw [heB]; ring
    · unfold tr; rw [show eB + 2 * (m * m) * w - 2 * (m * m) * w = eB by ring, hpeB]; ring

end BRG

/-! The digraph and lifting of walk segments inside one strip. -/

namespace BRG

def mm (t : ℕ) : ℤ := (t : ℤ) + 3
def MM (t : ℕ) : ℤ := mm t * mm t

theorem mm_pos (t : ℕ) : 0 < mm t := by unfold mm; omega
theorem mm_ge (t : ℕ) : 3 ≤ mm t := by unfold mm; omega
theorem MM_pos (t : ℕ) : 0 < MM t := by unfold MM; have := mm_pos t; positivity

inductive Vx where
  | port (s : ℕ) (pos : Bool) (i a : ℤ)
  | grid (t : ℕ) (r d : ℤ)
  deriving DecidableEq

/-- the grid vertex of strip `t` represented by the lifted point `(x, y)` -/
def vtx (t : ℕ) (x y : ℤ) : Vx := Vx.grid t (x % MM t) (y - x)

/-- label flip: odd strips reverse the cyclic order of the groups -/
def lab (t : ℕ) (i : ℤ) : ℤ := if t % 2 = 0 then i else mm t - 1 - i

def pvalid (t : ℕ) (i a : ℤ) : Prop := 0 ≤ a ∧ a ≤ i ∧ i < mm t

def gvalid (t : ℕ) (r d : ℤ) : Prop := 0 ≤ r ∧ r < MM t ∧ band (mm t) r (r + d)

def Arc : Vx → Vx → Prop
  | .grid t r d, .grid t' r' d' => t' = t ∧ gvalid t r d ∧ gvalid t r' d' ∧
      ((r' = r ∧ d' = d + 1) ∨ (r' = (r + 1) % MM t ∧ d' = d - 1))
  | .port s true i a, .grid t r d => s = t ∧ pvalid t i a ∧ gvalid t r d ∧
      Vx.grid t r d = vtx t (mm t * lab t i + a) (mm t * (lab t i + 1))
  | .port s false i a, .grid t r d => s = t + 1 ∧ pvalid t i a ∧ gvalid t r d ∧
      Vx.grid t r d = vtx t (mm t * (lab t i - mm t + 1)) (mm t * lab t i + a)
  | .grid t r d, .port s true i a => s = t + 1 ∧ pvalid t i a ∧ gvalid t r d ∧
      Vx.grid t r d = vtx t (mm t * lab t i + a) (mm t * (lab t i + mm t) - 1)
  | .grid t r d, .port s false i a => s = t ∧ pvalid t i a ∧ gvalid t r d ∧
      Vx.grid t r d = vtx t (mm t * lab t i - 1) (mm t * lab t i + a)
  | .port _ _ _ _, .port _ _ _ _ => False

theorem arc_irrefl (v : Vx) : ¬ Arc v v := by
  cases v with
  | port s b i a => cases b <;> simp [Arc]
  | grid t r d =>
    simp only [Arc]
    rintro ⟨-, -, -, h | h⟩ <;> omega

/-- position on the line of seams (even) and strips (odd) -/
def pos : Vx → ℤ
  | .port s _ _ _ => 2 * (s : ℤ)
  | .grid t _ _ => 2 * (t : ℤ) + 1

theorem arc_pos {u v : Vx} (h : Arc u v) : pos v - pos u ≤ 1 ∧ pos u - pos v ≤ 1 := by
  cases u with
  | port s b i a =>
    cases v with
    | port _ _ _ _ => cases b <;> simp [Arc] at h
    | grid t r d =>
      cases b <;> simp only [Arc] at h <;> simp only [pos] <;> omega
  | grid t r d =>
    cases v with
    | port s b i a => cases b <;> simp only [Arc] at h <;> simp only [pos] <;> omega
    | grid t' r' d' => simp only [Arc] at h; simp only [pos]; omega

theorem vtx_shift (t : ℕ) (x y w : ℤ) : vtx t (x + MM t * w) (y + MM t * w) = vtx t x y := by
  unfold vtx
  congr 1
  · exact Int.add_mul_emod_self_left x (MM t) w
  · ring

theorem vtx_eq {t : ℕ} {x y x' y' : ℤ} (h : vtx t x y = vtx t x' y') :
    ∃ w, x = x' + MM t * w ∧ y = y' + MM t * w := by
  unfold vtx at h
  simp only [Vx.grid.injEq, true_and] at h
  obtain ⟨h1, h2⟩ := h
  have e1 := Int.mul_ediv_add_emod x (MM t)
  have e2 := Int.mul_ediv_add_emod x' (MM t)
  refine ⟨x / MM t - x' / MM t, ?_, ?_⟩
  · rw [mul_sub]; linarith
  · rw [mul_sub]; linarith

theorem band_of_gvalid {t : ℕ} {x τ : ℤ} (h : gvalid t (x % MM t) (τ - x - x)) :
    band (mm t) x (τ - x) := by
  have hb := band_shift (mm_pos t) (x / MM t) h.2.2
  have e1 : x % MM t + mm t * mm t * (x / MM t) = x := by
    have := Int.mul_ediv_add_emod x (MM t); unfold MM at *; linarith
  rw [e1] at hb
  convert hb using 1
  linarith

/-- the `d`-coordinate of a vertex -/
def gd : Vx → ℤ
  | .port _ _ _ _ => 0
  | .grid _ _ d => d

/-- Lifting a walk segment that stays in the grid of strip `t`. -/
theorem lift_seg (f : ℤ → Vx) (t : ℕ) (a b x0 y0 : ℤ) (hab : a ≤ b)
    (harc : ∀ k, a ≤ k → k ≤ b → Arc (f k) (f (k + 1)))
    (hgrid : ∀ k, a ≤ k → k ≤ b → ∃ r d, f k = Vx.grid t r d)
    (h0 : f a = vtx t x0 y0) :
    ∃ p : ℤ → ℤ, p (x0 + y0) = x0 ∧ Prof (mm t) p (x0 + y0) (x0 + y0 + (b - a)) ∧
      ∀ k, a ≤ k → k ≤ b →
        f k = vtx t (p (x0 + y0 + (k - a))) (x0 + y0 + (k - a) - p (x0 + y0 + (k - a))) := by
  -- the lifted row at index k
  let X : ℤ → ℤ := fun k => (x0 + y0 + (k - a) - gd (f k)) / 2
  have inv : ∀ k, a ≤ k → (k ≤ b → f k = vtx t (X k) (x0 + y0 + (k - a) - X k)) := by
    refine int_induct _ a ?_ ?_
    · intro _
      have hX : X a = x0 := by
        show (x0 + y0 + (a - a) - gd (f a)) / 2 = x0
        rw [h0]; simp only [vtx, gd]
        rw [show x0 + y0 + (a - a) - (y0 - x0) = x0 * 2 by ring]
        simp
      rw [hX, h0]; congr 1; ring
    · intro n hn ih hn1
      have hfn := ih (by omega)
      have ha := harc n hn (by omega)
      obtain ⟨r', d', hr'⟩ := hgrid (n + 1) (by omega) hn1
      rw [hfn, hr'] at ha
      simp only [vtx, Arc] at ha
      obtain ⟨-, -, -, hc | hc⟩ := ha
      · have hX : X (n + 1) = X n := by
          show (x0 + y0 + (n + 1 - a) - gd (f (n + 1))) / 2 = X n
          rw [hr']; simp only [gd]; rw [hc.2]
          rw [show x0 + y0 + (n + 1 - a) - (x0 + y0 + (n - a) - X n - X n + 1) = X n * 2 by
            ring]
          simp
        rw [hr', hX, hc.1, hc.2]; unfold vtx; congr 1; ring
      · have hX : X (n + 1) = X n + 1 := by
          show (x0 + y0 + (n + 1 - a) - gd (f (n + 1))) / 2 = X n + 1
          rw [hr']; simp only [gd]; rw [hc.2]
          rw [show x0 + y0 + (n + 1 - a) - (x0 + y0 + (n - a) - X n - X n - 1) =
            (X n + 1) * 2 by ring]
          simp
        rw [hr', hX, hc.1, hc.2]; unfold vtx; congr 1
        · rw [Int.emod_add_emod]
        · ring
  -- steps of X
  have stepX : ∀ k, a ≤ k → k < b → X (k + 1) = X k ∨ X (k + 1) = X k + 1 := by
    intro n hn hn1
    have hfn := inv n hn (by omega)
    have ha := harc n hn (by omega)
    obtain ⟨r', d', hr'⟩ := hgrid (n + 1) (by omega) (by omega)
    rw [hfn, hr'] at ha
    simp only [vtx, Arc] at ha
    obtain ⟨-, -, -, hc | hc⟩ := ha
    · left
      show (x0 + y0 + (n + 1 - a) - gd (f (n + 1))) / 2 = X n
      rw [hr']; simp only [gd]; rw [hc.2]
      rw [show x0 + y0 + (n + 1 - a) - (x0 + y0 + (n - a) - X n - X n + 1) = X n * 2 by ring]
      simp
    · right
      show (x0 + y0 + (n + 1 - a) - gd (f (n + 1))) / 2 = X n + 1
      rw [hr']; simp only [gd]; rw [hc.2]
      rw [show x0 + y0 + (n + 1 - a) - (x0 + y0 + (n - a) - X n - X n - 1) =
        (X n + 1) * 2 by ring]
      simp
  -- the profile
  refine ⟨fun τ => X (τ - (x0 + y0) + a), ?_, ⟨by omega, ?_, ?_⟩, ?_⟩
  · show X (x0 + y0 - (x0 + y0) + a) = x0
    rw [show x0 + y0 - (x0 + y0) + a = a by ring]
    show (x0 + y0 + (a - a) - gd (f a)) / 2 = x0
    rw [h0]; simp only [vtx, gd]
    rw [show x0 + y0 + (a - a) - (y0 - x0) = x0 * 2 by ring]
    simp
  · intro τ h1 h2
    have := stepX (τ - (x0 + y0) + a) (by omega) (by omega)
    simp only
    rw [show τ + 1 - (x0 + y0) + a = τ - (x0 + y0) + a + 1 by ring]
    exact this
  · intro τ h1 h2
    have hk := inv (τ - (x0 + y0) + a) (by omega) (by omega)
    have ha := harc (τ - (x0 + y0) + a) (by omega) (by omega)
    obtain ⟨r', d', hr'⟩ := hgrid (τ - (x0 + y0) + a) (by omega) (by omega)
    have hv : gvalid t r' d' := by
      rw [hr'] at ha
      revert ha
      cases f (τ - (x0 + y0) + a + 1) with
      | grid _ _ _ => simp only [Arc]; exact fun h => h.2.1
      | port _ b _ _ => cases b <;> simp only [Arc] <;> exact fun h => h.2.2.1
    rw [hk] at hr'
    simp only [vtx, Vx.grid.injEq] at hr'
    obtain ⟨-, hr1, hr2⟩ := hr'
    rw [← hr1, ← hr2] at hv
    simp only
    have := band_of_gvalid (τ := τ) (x := X (τ - (x0 + y0) + a)) (by
      convert hv using 2; ring)
    exact this
  · intro k h1 h2
    have := inv k h1 h2
    simp only
    rw [show x0 + y0 + (k - a) - (x0 + y0) + a = k by ring]
    exact this

end BRG

/-! Trips of walks, their profiles, and the strip lemmas for walks. -/

namespace BRG

def Walk (f : ℤ → Vx) : Prop := ∀ k, Arc (f k) (f (k + 1))

def Inside (f : ℤ → Vx) (t : ℕ) (k0 k1 : ℤ) : Prop :=
  ∀ k, k0 < k → k < k1 → ∃ r d, f k = Vx.grid t r d

theorem lab_range {t : ℕ} {i : ℤ} (h0 : 0 ≤ i) (h1 : i < mm t) : 0 ≤ lab t i ∧ lab t i < mm t := by
  unfold lab; split_ifs <;> omega

theorem lab_inj {t : ℕ} {i i' : ℤ} (h : lab t i = lab t i') : i = i' := by
  unfold lab at h; split_ifs at h <;> omega

theorem small_mul {m x y w : ℤ} (hm : 0 < m) (hx : 0 ≤ x) (hx' : x < m) (hy : 0 ≤ y) (hy' : y < m)
    (h : x + m * w = y) : w = 0 := by
  rcases lt_trichotomy w 0 with h1 | h1 | h1
  · have : m * w ≤ m * (-1) := mul_le_mul' hm (by omega)
    linarith
  · exact h1
  · have : m * 1 ≤ m * w := mul_le_mul' hm (by omega)
    linarith

theorem trip_profile (f : ℤ → Vx) (hf : Walk f) (t : ℕ) (k0 k1 x0 y0 x1 y1 : ℤ)
    (hk : k0 + 1 ≤ k1 - 1) (hin : Inside f t k0 k1)
    (h0 : f (k0 + 1) = vtx t x0 y0) (h1 : f (k1 - 1) = vtx t x1 y1) :
    ∃ p w, Prof (mm t) p (x0 + y0) (x1 + y1 + 2 * (mm t * mm t) * w) ∧ p (x0 + y0) = x0 ∧
      p (x1 + y1 + 2 * (mm t * mm t) * w) = x1 + mm t * mm t * w ∧
      x1 + y1 + 2 * (mm t * mm t) * w = x0 + y0 + ((k1 - 1) - (k0 + 1)) ∧
      ∀ k, k0 < k → k < k1 → f k = vtx t (p (x0 + y0 + (k - (k0 + 1))))
        (x0 + y0 + (k - (k0 + 1)) - p (x0 + y0 + (k - (k0 + 1)))) := by
  obtain ⟨p, hp0, hprof, hvert⟩ := lift_seg f t (k0 + 1) (k1 - 1) x0 y0 hk (fun k _ _ => hf k)
    (fun k h1 h2 => hin k (by omega) (by omega)) h0
  have he := hvert (k1 - 1) hk le_rfl
  rw [h1] at he
  obtain ⟨w, hw1, hw2⟩ := vtx_eq he.symm
  have hτ : x1 + y1 + 2 * (mm t * mm t) * w = x0 + y0 + ((k1 - 1) - (k0 + 1)) := by
    unfold MM at hw1 hw2; linarith
  refine ⟨p, w, ?_, hp0, ?_, hτ, fun k h1 h2 => hvert k (by omega) (by omega)⟩
  · rw [hτ]; exact hprof
  · rw [hτ]; unfold MM at hw1; linarith

theorem nomeet (F G : ℤ → Vx) (t : ℕ) (a0 a1 b0 b1 : ℤ) (pA pB : ℤ → ℤ) (sA eA sB eB : ℤ)
    (hA : ∀ k, a0 < k → k < a1 → F k = vtx t (pA (sA + (k - (a0 + 1))))
        (sA + (k - (a0 + 1)) - pA (sA + (k - (a0 + 1)))))
    (hAe : eA = sA + ((a1 - 1) - (a0 + 1)))
    (hB : ∀ k, b0 < k → k < b1 → G k = vtx t (pB (sB + (k - (b0 + 1))))
        (sB + (k - (b0 + 1)) - pB (sB + (k - (b0 + 1)))))
    (hBe : eB = sB + ((b1 - 1) - (b0 + 1)))
    (hdisj : ∀ k k', a0 < k → k < a1 → b0 < k' → k' < b1 → F k ≠ G k') (w : ℤ) :
    ¬ Meet pA sA eA (tr (mm t) w pB) (sB + 2 * (mm t * mm t) * w)
      (eB + 2 * (mm t * mm t) * w) := by
  rintro ⟨τ, h1, h2, h3, h4, h5⟩
  have eA' := hA (a0 + 1 + (τ - sA)) (by omega) (by omega)
  have eB' := hB (b0 + 1 + (τ - 2 * (mm t * mm t) * w - sB)) (by omega) (by omega)
  rw [show sA + (a0 + 1 + (τ - sA) - (a0 + 1)) = τ by ring] at eA'
  rw [show sB + (b0 + 1 + (τ - 2 * (mm t * mm t) * w - sB) - (b0 + 1)) =
    τ - 2 * (mm t * mm t) * w by ring] at eB'
  unfold tr at h5
  apply hdisj (a0 + 1 + (τ - sA)) (b0 + 1 + (τ - 2 * (mm t * mm t) * w - sB))
    (by omega) (by omega) (by omega) (by omega)
  rw [eA', eB', ← vtx_shift t (pB (τ - 2 * (mm t * mm t) * w))
    (τ - 2 * (mm t * mm t) * w - pB (τ - 2 * (mm t * mm t) * w)) w]
  unfold MM
  congr 1
  rw [h5]; ring

theorem start_pos {f : ℤ → Vx} (hf : Walk f) {t : ℕ} {k0 k1 i a : ℤ} (hk : k0 + 1 < k1)
    (hin : Inside f t k0 k1) (h : f k0 = .port t true i a) :
    pvalid t i a ∧ f (k0 + 1) = vtx t (mm t * lab t i + a) (mm t * (lab t i + 1)) := by
  have ha := hf k0
  obtain ⟨r, d, hr⟩ := hin (k0 + 1) (by omega) hk
  rw [h, hr] at ha
  simp only [Arc] at ha
  exact ⟨ha.2.1, hr.trans ha.2.2.2⟩

theorem start_neg {f : ℤ → Vx} (hf : Walk f) {t : ℕ} {k0 k1 i a : ℤ} (hk : k0 + 1 < k1)
    (hin : Inside f t k0 k1) (h : f k0 = .port (t + 1) false i a) :
    pvalid t i a ∧ f (k0 + 1) = vtx t (mm t * (lab t i - mm t + 1)) (mm t * lab t i + a) := by
  have ha := hf k0
  obtain ⟨r, d, hr⟩ := hin (k0 + 1) (by omega) hk
  rw [h, hr] at ha
  simp only [Arc] at ha
  exact ⟨ha.2.1, hr.trans ha.2.2.2⟩

theorem end_pos {f : ℤ → Vx} (hf : Walk f) {t : ℕ} {k0 k1 i a : ℤ} (hk : k0 + 1 < k1)
    (hin : Inside f t k0 k1) (h : f k1 = .port (t + 1) true i a) :
    pvalid t i a ∧ f (k1 - 1) = vtx t (mm t * lab t i + a) (mm t * (lab t i + mm t) - 1) := by
  have ha := hf (k1 - 1)
  obtain ⟨r, d, hr⟩ := hin (k1 - 1) (by omega) (by omega)
  rw [show k1 - 1 + 1 = k1 by ring, h, hr] at ha
  simp only [Arc] at ha
  exact ⟨ha.2.1, hr.trans ha.2.2.2⟩

theorem end_neg {f : ℤ → Vx} (hf : Walk f) {t : ℕ} {k0 k1 i a : ℤ} (hk : k0 + 1 < k1)
    (hin : Inside f t k0 k1) (h : f k1 = .port t false i a) :
    pvalid t i a ∧ f (k1 - 1) = vtx t (mm t * lab t i - 1) (mm t * lab t i + a) := by
  have ha := hf (k1 - 1)
  obtain ⟨r, d, hr⟩ := hin (k1 - 1) (by omega) (by omega)
  rw [show k1 - 1 + 1 = k1 by ring, h, hr] at ha
  simp only [Arc] at ha
  exact ⟨ha.2.1, hr.trans ha.2.2.2⟩

theorem pv_off {t : ℕ} {i a : ℤ} (h : pvalid t i a) : 0 ≤ a ∧ a < mm t ∧ 0 ≤ i ∧ i < mm t := by
  unfold pvalid at h; omega

/-- Lemma C for walks: a positive passage of `F` and a disjoint negative passage of `G` across
strip `t` carry the same label at all four ports. -/
theorem passC {F G : ℤ → Vx} (hF : Walk F) (hG : Walk G) {t : ℕ}
    {a0 a1 b0 b1 i a i' a' l c l' c' : ℤ}
    (ha : a0 + 1 < a1) (hA0 : F a0 = .port t true i a) (hA1 : F a1 = .port (t + 1) true i' a')
    (hAin : Inside F t a0 a1)
    (hb : b0 + 1 < b1) (hB0 : G b0 = .port (t + 1) false l c) (hB1 : G b1 = .port t false l' c')
    (hBin : Inside G t b0 b1)
    (hdisj : ∀ k k', a0 < k → k < a1 → b0 < k' → k' < b1 → F k ≠ G k') :
    i' = i ∧ l = i ∧ l' = l := by
  have hm := mm_pos t
  obtain ⟨pv1, hs1⟩ := start_pos hF ha hAin hA0
  obtain ⟨pv2, he1⟩ := end_pos hF ha hAin hA1
  obtain ⟨pv3, hs2⟩ := start_neg hG hb hBin hB0
  obtain ⟨pv4, he2⟩ := end_neg hG hb hBin hB1
  obtain ⟨pA, wA, hPA, hA0', hAe', hτA, hvA⟩ :=
    trip_profile F hF t a0 a1 _ _ _ _ (by omega) hAin hs1 he1
  obtain ⟨pB, wB, hPB, hB0', hBe', hτB, hvB⟩ :=
    trip_profile G hG t b0 b1 _ _ _ _ (by omega) hBin hs2 he2
  have o1 := pv_off pv1
  have o2 := pv_off pv2
  have o3 := pv_off pv3
  have o4 := pv_off pv4
  have r1 := lab_range (t := t) (i := i) (by omega) (by omega)
  have r2 := lab_range (t := t) (i := i') (by omega) (by omega)
  have r3 := lab_range (t := t) (i := l) (by omega) (by omega)
  have r4 := lab_range (t := t) (i := l') (by omega) (by omega)
  have key := passage_lemma hm hPA hPB (α := a) (β := a') (γ := c) (δ := c')
    (i := lab t i) (k := lab t i' + mm t * wA) (l := lab t l) (j := lab t l' + mm t * wB)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    rfl hA0' (by ring) (by rw [hAe']; ring) rfl hB0' (by ring) (by rw [hBe']; ring)
    r1.1 r1.2 r3.1 r3.2
    (nomeet F G t a0 a1 b0 b1 pA pB _ _ _ _ hvA hτA hvB hτB hdisj)
  obtain ⟨k1, k2, k3⟩ := key
  have w1 := small_mul hm r2.1 r2.2 r1.1 r1.2 k1
  have w2 := small_mul hm r4.1 r4.2 r3.1 r3.2 k2
  rw [w1, mul_zero, add_zero] at k1
  rw [w2, mul_zero, add_zero] at k2
  exact ⟨lab_inj k1, lab_inj k3, lab_inj k2⟩

end BRG

/-! Excursion lemmas for walks and the cyclic bookkeeping of Lemma E. -/

namespace BRG

theorem mul_range {m w : ℤ} (hm : 0 < m) (h1 : -m < m * w) (h2 : m * w < 2 * m) :
    w = 0 ∨ w = 1 := by
  have a : -1 < w := lt_of_mul_lt' hm (by linarith)
  have b : w < 2 := lt_of_mul_lt' hm (by linarith)
  omega

/-- Lemma D for walks, excursion at the later seam (`Q_{t+1} → … → P_{t+1}`). -/
theorem excT_walk {F G : ℤ → Vx} (hF : Walk F) (hG : Walk G) {t : ℕ}
    {a0 a1 b0 b1 x0 x1 i a i' a' l c l' c' p α q β : ℤ}
    (ha : a0 + 1 < a1) (hA0 : F a0 = .port t true i a) (hA1 : F a1 = .port (t + 1) true i' a')
    (hAin : Inside F t a0 a1)
    (hb : b0 + 1 < b1) (hB0 : G b0 = .port (t + 1) false l c) (hB1 : G b1 = .port t false l' c')
    (hBin : Inside G t b0 b1)
    (hx : x0 + 1 < x1) (hX0 : F x0 = .port (t + 1) false p α)
    (hX1 : F x1 = .port (t + 1) true q β) (hXin : Inside F t x0 x1)
    (hdisj : ∀ k k', a0 < k → k < a1 → b0 < k' → k' < b1 → F k ≠ G k')
    (hdisj2 : ∀ k k', x0 < k → k < x1 → b0 < k' → k' < b1 → F k ≠ G k') :
    pvalid t p α ∧ pvalid t q β ∧ ∃ w, lab t p < lab t q + mm t * w + mm t ∧
      ∀ w', ¬ (lab t p < lab t l + mm t * w' ∧
        lab t l + mm t * w' < lab t q + mm t * w + mm t) := by
  have hm := mm_pos t
  obtain ⟨pv1, hs1⟩ := start_pos hF ha hAin hA0
  obtain ⟨pv2, he1⟩ := end_pos hF ha hAin hA1
  obtain ⟨pv3, hs2⟩ := start_neg hG hb hBin hB0
  obtain ⟨pv4, he2⟩ := end_neg hG hb hBin hB1
  obtain ⟨pv5, hs3⟩ := start_neg hF hx hXin hX0
  obtain ⟨pv6, he3⟩ := end_pos hF hx hXin hX1
  obtain ⟨pA, wA, hPA, hA0', hAe', hτA, hvA⟩ :=
    trip_profile F hF t a0 a1 _ _ _ _ (by omega) hAin hs1 he1
  obtain ⟨pB, wB, hPB, hB0', hBe', hτB, hvB⟩ :=
    trip_profile G hG t b0 b1 _ _ _ _ (by omega) hBin hs2 he2
  obtain ⟨pX, wX, hPX, hX0', hXe', hτX, hvX⟩ :=
    trip_profile F hF t x0 x1 _ _ _ _ (by omega) hXin hs3 he3
  have o1 := pv_off pv1
  have o2 := pv_off pv2
  have o3 := pv_off pv3
  have o4 := pv_off pv4
  have o5 := pv_off pv5
  have o6 := pv_off pv6
  have r1 := lab_range (t := t) (i := i) (by omega) (by omega)
  have r3 := lab_range (t := t) (i := l) (by omega) (by omega)
  have key := passage_lemma hm hPA hPB (α := a) (β := a') (γ := c) (δ := c')
    (i := lab t i) (k := lab t i' + mm t * wA) (l := lab t l) (j := lab t l' + mm t * wB)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    rfl hA0' (by ring) (by rw [hAe']; ring) rfl hB0' (by ring) (by rw [hBe']; ring)
    r1.1 r1.2 r3.1 r3.2
    (nomeet F G t a0 a1 b0 b1 pA pB _ _ _ _ hvA hτA hvB hτB hdisj)
  have hj : lab t l' + mm t * wB = lab t l := key.2.1
  have ex := excT_lemma hm hPX hPB (α := α) (β := β) (γ := c) (δ := c')
    (p := lab t p) (c := lab t q + mm t * wX) (h := lab t l)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by ring) hX0' (by ring) (by rw [hXe']; ring) rfl hB0'
    (by rw [← hj]; ring) (by rw [hBe', ← hj]; ring)
    (nomeet F G t x0 x1 b0 b1 pX pB _ _ _ _ hvX hτX hvB hτB hdisj2)
  refine ⟨pv5, pv6, wX, ?_, ?_⟩
  · linarith [ex.1]
  · intro w' hw'
    exact ex.2 w' ⟨hw'.1, by linarith [hw'.2]⟩

/-- Lemma D for walks, excursion at the earlier seam (`P_t → … → Q_t`). -/
theorem excL_walk {F G : ℤ → Vx} (hF : Walk F) (hG : Walk G) {t : ℕ}
    {a0 a1 b0 b1 x0 x1 i a i' a' l c l' c' p α q β : ℤ}
    (ha : a0 + 1 < a1) (hA0 : F a0 = .port t true i a) (hA1 : F a1 = .port (t + 1) true i' a')
    (hAin : Inside F t a0 a1)
    (hb : b0 + 1 < b1) (hB0 : G b0 = .port (t + 1) false l c) (hB1 : G b1 = .port t false l' c')
    (hBin : Inside G t b0 b1)
    (hx : x0 + 1 < x1) (hX0 : F x0 = .port t true p α)
    (hX1 : F x1 = .port t false q β) (hXin : Inside F t x0 x1)
    (hdisj : ∀ k k', a0 < k → k < a1 → b0 < k' → k' < b1 → F k ≠ G k')
    (hdisj2 : ∀ k k', x0 < k → k < x1 → b0 < k' → k' < b1 → F k ≠ G k') :
    pvalid t p α ∧ pvalid t q β ∧ ∃ w, lab t p < lab t q + mm t * w ∧
      ∀ w', ¬ (lab t p < lab t l + mm t * w' ∧ lab t l + mm t * w' < lab t q + mm t * w) := by
  have hm := mm_pos t
  obtain ⟨pv1, hs1⟩ := start_pos hF ha hAin hA0
  obtain ⟨pv2, he1⟩ := end_pos hF ha hAin hA1
  obtain ⟨pv3, hs2⟩ := start_neg hG hb hBin hB0
  obtain ⟨pv4, he2⟩ := end_neg hG hb hBin hB1
  obtain ⟨pv5, hs3⟩ := start_pos hF hx hXin hX0
  obtain ⟨pv6, he3⟩ := end_neg hF hx hXin hX1
  obtain ⟨pA, wA, hPA, hA0', hAe', hτA, hvA⟩ :=
    trip_profile F hF t a0 a1 _ _ _ _ (by omega) hAin hs1 he1
  obtain ⟨pB, wB, hPB, hB0', hBe', hτB, hvB⟩ :=
    trip_profile G hG t b0 b1 _ _ _ _ (by omega) hBin hs2 he2
  obtain ⟨pX, wX, hPX, hX0', hXe', hτX, hvX⟩ :=
    trip_profile F hF t x0 x1 _ _ _ _ (by omega) hXin hs3 he3
  have o1 := pv_off pv1
  have o2 := pv_off pv2
  have o3 := pv_off pv3
  have o4 := pv_off pv4
  have o5 := pv_off pv5
  have o6 := pv_off pv6
  have r1 := lab_range (t := t) (i := i) (by omega) (by omega)
  have r3 := lab_range (t := t) (i := l) (by omega) (by omega)
  have key := passage_lemma hm hPA hPB (α := a) (β := a') (γ := c) (δ := c')
    (i := lab t i) (k := lab t i' + mm t * wA) (l := lab t l) (j := lab t l' + mm t * wB)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    rfl hA0' (by ring) (by rw [hAe']; ring) rfl hB0' (by ring) (by rw [hBe']; ring)
    r1.1 r1.2 r3.1 r3.2
    (nomeet F G t a0 a1 b0 b1 pA pB _ _ _ _ hvA hτA hvB hτB hdisj)
  have hj : lab t l' + mm t * wB = lab t l := key.2.1
  have ex := excL_lemma hm hPX hPB (α := α) (β := β) (γ := c) (δ := c')
    (p := lab t p) (b := lab t q + mm t * wX) (h := lab t l)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    rfl hX0' (by ring) (by rw [hXe']; ring) rfl hB0'
    (by rw [← hj]; ring) (by rw [hBe', ← hj]; ring)
    (nomeet F G t x0 x1 b0 b1 pX pB _ _ _ _ hvX hτX hvB hτB hdisj2)
  exact ⟨pv5, pv6, wX, ex.1, ex.2⟩

/-! Cyclic bookkeeping. `dist J m x` is the forward distance from `J` to `x` modulo `m`. -/

def dist (J m x : ℤ) : ℤ := if J ≤ x then x - J else x - J + m

/-- left step (strip `s`): from a negative contact `u` to a positive contact `v` -/
theorem left_step {m u v I J w : ℤ} (hm : 0 < m)
    (hu : 0 ≤ u) (hu' : u < m) (hv : 0 ≤ v) (hv' : v < m) (hI : 0 ≤ I) (hI' : I < m)
    (hJ : 0 ≤ J) (hJ' : J < m)
    (h1 : u < v + m * w + m) (h2 : ∀ w', ¬ (u < I + m * w' ∧ I + m * w' < v + m * w + m))
    (hinv : dist J m u < dist J m I) : 0 < dist J m v ∧ dist J m v ≤ dist J m I := by
  have a0 := h2 0
  have a1 := h2 1
  simp only [mul_zero, add_zero, mul_one] at a0 a1
  have hb : v + m * w + m ≤ u + m := by
    by_cases hc : u < I
    · omega
    · omega
  have hw : w + 1 = 0 ∨ w + 1 = 1 := by
    apply mul_range hm
    · rw [mul_add, mul_one]; linarith
    · rw [mul_add, mul_one]; linarith
  rcases hw with hw | hw
  · have : m * w = -m := by
      have : w = -1 := by omega
      rw [this]; ring
    rw [this] at h1 a0 a1
    unfold dist at *
    split_ifs at * <;> omega
  · have : m * w = 0 := by
      have : w = 0 := by omega
      rw [this]; ring
    rw [this] at h1 a0 a1
    unfold dist at *
    split_ifs at * <;> omega

/-- right step (strip `s+1`, modulus `m+1`, labels `C - x`): from a positive contact `v` to a
negative contact `u` -/
theorem right_step {m u v I J C w : ℤ} (hm : 0 < m) (hC : C = m ∨ C = m - 1)
    (hu : 0 ≤ u) (hu' : u < m) (hv : 0 ≤ v) (hv' : v < m) (hI : 0 ≤ I) (hI' : I < m)
    (hJ : 0 ≤ J) (hJ' : J < m)
    (h1 : C - v < C - u + (m + 1) * w)
    (h2 : ∀ w', ¬ (C - v < C - J + (m + 1) * w' ∧ C - J + (m + 1) * w' < C - u + (m + 1) * w))
    (hinv1 : 0 < dist J m v) (hinv2 : dist J m v ≤ dist J m I) : dist J m u < dist J m I := by
  have a0 := h2 0
  have a1 := h2 1
  simp only [mul_zero, add_zero, mul_one] at a0 a1
  have hm1 : (0 : ℤ) < m + 1 := by omega
  have hw : w = 0 ∨ w = 1 := by
    apply mul_range hm1
    · nlinarith
    · have : C - u + (m + 1) * w ≤ C - v + (m + 1) := by
        by_cases hc : C - v < C - J
        · omega
        · omega
      nlinarith
  rcases hw with hw | hw
  · rw [hw] at h1 a0 a1
    simp only [mul_zero, add_zero] at h1 a0 a1
    unfold dist at *
    rcases hC with hC | hC <;> subst hC <;> split_ifs at * <;> omega
  · rw [hw] at h1 a0 a1
    simp only [mul_one] at h1 a0 a1
    unfold dist at *
    rcases hC with hC | hC <;> subst hC <;> split_ifs at * <;> omega

end BRG

/-! Anchors (seam contacts) of walks and segments inside one strip. -/

namespace BRG

open Classical

def IsPort : Vx → Prop
  | .port _ _ _ _ => True
  | .grid _ _ _ => False

theorem isPort_iff (v : Vx) : IsPort v ↔ ∃ σ b x a, v = .port σ b x a := by
  cases v with
  | port σ b x a => simp [IsPort]
  | grid t r d => simp [IsPort]

theorem not_isPort_iff (v : Vx) : ¬ IsPort v ↔ ∃ t r d, v = .grid t r d := by
  cases v with
  | port σ b x a => simp [IsPort]
  | grid t r d => simp [IsPort]

theorem arc_pp {σ σ' : ℕ} {b b' : Bool} {x a x' a' : ℤ} :
    ¬ Arc (.port σ b x a) (.port σ' b' x' a') := by
  cases b <;> cases b' <;> simp [Arc]

theorem arc_pg_t {σ t : ℕ} {x a r d : ℤ} (h : Arc (.port σ true x a) (.grid t r d)) :
    σ = t ∧ pvalid t x a := by
  simp only [Arc] at h; exact ⟨h.1, h.2.1⟩

theorem arc_pg_f {σ t : ℕ} {x a r d : ℤ} (h : Arc (.port σ false x a) (.grid t r d)) :
    σ = t + 1 ∧ pvalid t x a := by
  simp only [Arc] at h; exact ⟨h.1, h.2.1⟩

theorem arc_gp_t {σ t : ℕ} {x a r d : ℤ} (h : Arc (.grid t r d) (.port σ true x a)) :
    σ = t + 1 ∧ pvalid t x a := by
  simp only [Arc] at h; exact ⟨h.1, h.2.1⟩

theorem arc_gp_f {σ t : ℕ} {x a r d : ℤ} (h : Arc (.grid t r d) (.port σ false x a)) :
    σ = t ∧ pvalid t x a := by
  simp only [Arc] at h; exact ⟨h.1, h.2.1⟩

theorem arc_gg {t t' : ℕ} {r d r' d' : ℤ} (h : Arc (.grid t r d) (.grid t' r' d')) : t' = t := by
  simp only [Arc] at h; exact h.1

theorem pos_adj {F : ℤ → Vx} (hF : Walk F) (k : ℤ) :
    pos (F (k + 1)) - pos (F k) ≤ 1 ∧ pos (F k) - pos (F (k + 1)) ≤ 1 := arc_pos (hF k)

/-- after a port comes a grid vertex -/
theorem port_next {F : ℤ → Vx} (hF : Walk F) {k : ℤ} (h : IsPort (F k)) : ¬ IsPort (F (k + 1)) := by
  intro h'
  rw [isPort_iff] at h h'
  obtain ⟨σ, b, x, a, e⟩ := h
  obtain ⟨σ', b', x', a', e'⟩ := h'
  have := hF k
  rw [e, e'] at this
  exact arc_pp this

theorem pos_port_eq {v : Vx} {n : ℤ} (h : IsPort v) (hp : pos v = 2 * n) :
    ∃ b x a, v = .port n.toNat b x a := by
  rw [isPort_iff] at h
  obtain ⟨σ, b, x, a, rfl⟩ := h
  simp only [pos] at hp
  exact ⟨b, x, a, by congr; omega⟩

theorem pos_odd_grid {v : Vx} (hp : pos v % 2 = 1) : ¬ IsPort v := by
  intro h
  rw [isPort_iff] at h
  obtain ⟨σ, b, x, a, rfl⟩ := h
  simp only [pos] at hp
  omega

theorem pos_even_port {v : Vx} (hp : pos v % 2 = 0) : IsPort v := by
  cases v with
  | port _ _ _ _ => trivial
  | grid t r d => simp only [pos] at hp; omega

/-- a segment without ports stays in one strip -/
theorem inside_of_noport {F : ℤ → Vx} (hF : Walk F) {k0 k1 : ℤ} (hk : k0 + 1 < k1)
    (hno : ∀ k, k0 < k → k < k1 → ¬ IsPort (F k)) :
    ∃ t : ℕ, Inside F t k0 k1 ∧ pos (F (k0 + 1)) = 2 * t + 1 ∧ pos (F (k1 - 1)) = 2 * t + 1 := by
  obtain ⟨t, r, d, e⟩ := (not_isPort_iff _).1 (hno (k0 + 1) (by omega) hk)
  have key : ∀ k, k0 + 1 ≤ k → (k < k1 → ∃ r d, F k = .grid t r d) := by
    refine int_induct _ (k0 + 1) (fun _ => ⟨r, d, e⟩) ?_
    intro n hn ih hn1
    obtain ⟨r1, d1, e1⟩ := ih (by omega)
    obtain ⟨t2, r2, d2, e2⟩ := (not_isPort_iff _).1 (hno (n + 1) (by omega) hn1)
    have := hF n
    rw [e1, e2] at this
    have ht := arc_gg this
    subst ht
    exact ⟨r2, d2, e2⟩
  refine ⟨t, fun k h1 h2 => key k (by omega) h2, ?_, ?_⟩
  · rw [e]; rfl
  · obtain ⟨r', d', e'⟩ := key (k1 - 1) (by omega) (by omega)
    rw [e']; rfl

/-- the previous port before `k` (at or after `u0`) -/
theorem prev_anchor {F : ℤ → Vx} {u0 k : ℤ} (h0 : IsPort (F u0)) (hk : u0 < k) :
    ∃ k', u0 ≤ k' ∧ k' < k ∧ IsPort (F k') ∧ ∀ k'', k' < k'' → k'' < k → ¬ IsPort (F k'') := by
  have ex : ∃ n : ℕ, IsPort (F (k - 1 - n)) :=
    ⟨(k - 1 - u0).toNat, by rw [show k - 1 - ((k - 1 - u0).toNat : ℤ) = u0 by omega]; exact h0⟩
  have hmin := Nat.find_min' ex (m := (k - 1 - u0).toNat)
    (by rw [show k - 1 - ((k - 1 - u0).toNat : ℤ) = u0 by omega]; exact h0)
  refine ⟨k - 1 - Nat.find ex, by omega, by omega, Nat.find_spec ex, ?_⟩
  intro k'' h1 h2 hp
  have := Nat.find_min ex (m := (k - 1 - k'').toNat) (by omega)
  apply this
  rw [show k - 1 - ((k - 1 - k'').toNat : ℤ) = k'' by omega]
  exact hp

/-- the next port after `u0` (at or before `u1`) -/
theorem next_anchor {F : ℤ → Vx} {u0 u1 : ℤ} (h1 : IsPort (F u1)) (hu : u0 < u1) :
    ∃ k, u0 < k ∧ k ≤ u1 ∧ IsPort (F k) ∧ ∀ k'', u0 < k'' → k'' < k → ¬ IsPort (F k'') := by
  have ex : ∃ n : ℕ, IsPort (F (u0 + 1 + n)) :=
    ⟨(u1 - u0 - 1).toNat, by rw [show u0 + 1 + ((u1 - u0 - 1).toNat : ℤ) = u1 by omega]; exact h1⟩
  have hmin := Nat.find_min' ex (m := (u1 - u0 - 1).toNat)
    (by rw [show u0 + 1 + ((u1 - u0 - 1).toNat : ℤ) = u1 by omega]; exact h1)
  refine ⟨u0 + 1 + Nat.find ex, by omega, by omega, Nat.find_spec ex, ?_⟩
  intro k'' h2 h3 hp
  have := Nat.find_min ex (m := (k'' - u0 - 1).toNat) (by omega)
  apply this
  rw [show u0 + 1 + ((k'' - u0 - 1).toNat : ℤ) = k'' by omega]
  exact hp

theorem lab_succ {s : ℕ} {x : ℤ} :
    lab (s + 1) x = (if s % 2 = 0 then mm s else mm s - 1) - lab s x := by
  unfold lab mm
  split_ifs <;> push_cast <;> omega

theorem mm_succ (s : ℕ) : mm (s + 1) = mm s + 1 := by unfold mm; push_cast; ring

end BRG

/-! Lemma E: the label of a disjoint anti-ray cannot change across a seam. -/

namespace BRG

open Classical

theorem pos_even_of_port {v : Vx} (h : IsPort v) : pos v % 2 = 0 := by
  rw [isPort_iff] at h
  obtain ⟨σ, b, x, a, rfl⟩ := h
  simp only [pos]; omega

/-- a port-free segment from seam `s` to seam `s+1` is a positive passage with the label of a
disjoint negative passage of strip `s` -/
theorem first_trip {F G : ℤ → Vx} (hF : Walk F) (hG : Walk G) {s : ℕ} {u0 k b0 b1 i γ i' γ' : ℤ}
    (hk : u0 < k) (hp0 : pos (F u0) = 2 * (s : ℤ)) (hpk : pos (F k) = 2 * (s : ℤ) + 2)
    (hP0 : IsPort (F u0)) (hPk : IsPort (F k))
    (hno : ∀ k'', u0 < k'' → k'' < k → ¬ IsPort (F k''))
    (hb : b0 + 1 < b1) (hB0 : G b0 = .port (s + 1) false i γ) (hB1 : G b1 = .port s false i' γ')
    (hBin : Inside G s b0 b1)
    (hdisj : ∀ k'' k', u0 < k'' → k'' < k → b0 < k' → k' < b1 → F k'' ≠ G k') :
    u0 + 1 < k ∧ Inside F s u0 k ∧ (∃ a0, F u0 = .port s true i a0) ∧
      (∃ a1, F k = .port (s + 1) true i a1) ∧ i' = i := by
  have h1 : u0 + 1 < k := by
    by_contra hc
    have : k = u0 + 1 := by omega
    subst this
    exact port_next hF hP0 hPk
  obtain ⟨t, hin, ht1, ht2⟩ := inside_of_noport hF h1 hno
  have a1 := pos_adj hF u0
  have a2 := pos_adj hF (k - 1)
  rw [show k - 1 + 1 = k by ring] at a2
  have ht : t = s := by omega
  subst ht
  obtain ⟨b0', x0, a0, e0⟩ := pos_port_eq hP0 hp0
  rw [show ((t : ℤ)).toNat = t by omega] at e0
  obtain ⟨bk, xk, ak, ek⟩ := pos_port_eq hPk (n := (t : ℤ) + 1) (by rw [hpk]; ring)
  rw [show ((t : ℤ) + 1).toNat = t + 1 by omega] at ek
  obtain ⟨r1, d1, g1⟩ := hin (u0 + 1) (by omega) h1
  obtain ⟨r2, d2, g2⟩ := hin (k - 1) (by omega) (by omega)
  have arc1 := hF u0
  rw [e0, g1] at arc1
  have arc2 := hF (k - 1)
  rw [show k - 1 + 1 = k by ring, ek, g2] at arc2
  cases b0'
  · have := (arc_pg_f arc1).1; omega
  cases bk
  · have := (arc_gp_f arc2).1; omega
  obtain ⟨e1, e2, e3⟩ := passC hF hG h1 e0 ek hin hb hB0 hB1 hBin hdisj
  subst e1
  exact ⟨h1, hin, ⟨a0, by rw [e0, e2]⟩, ⟨ak, by rw [ek, e2]⟩, by rw [e3, e2]⟩

/-- in a walk, every port of seam `s+1` carries a label valid for strip `s` -/
theorem walk_port_valid {F : ℤ → Vx} (hF : Walk F) {s : ℕ} {k x a : ℤ} {b : Bool}
    (h : F k = .port (s + 1) b x a) : pvalid s x a := by
  cases b
  · have hn := port_next hF (k := k) (by rw [h]; trivial)
    obtain ⟨t, r, d, e⟩ := (not_isPort_iff _).1 hn
    have arc := hF k
    rw [h, e] at arc
    obtain ⟨h1, h2⟩ := arc_pg_f arc
    have : t = s := by omega
    subst this; exact h2
  · have hp : ¬ IsPort (F (k - 1)) := by
      intro hp
      exact port_next hF hp (by rw [show k - 1 + 1 = k by ring, h]; trivial)
    obtain ⟨t, r, d, e⟩ := (not_isPort_iff _).1 hp
    have arc := hF (k - 1)
    rw [show k - 1 + 1 = k by ring, h, e] at arc
    obtain ⟨h1, h2⟩ := arc_gp_t arc
    have : t = s := by omega
    subst this; exact h2

/-- Lemma E -/
theorem lemmaE {F G : ℤ → Vx} (hF : Walk F) (hG : Walk G) {s : ℕ}
    {u0 u1 b0 b1 c0 c1 i γ i' γ' j δ j' δ' : ℤ}
    (hu : u0 < u1) (hF0 : pos (F u0) = 2 * (s : ℤ)) (hF1 : pos (F u1) = 2 * (s : ℤ) + 4)
    (hFin : ∀ k, u0 < k → k < u1 → 2 * (s : ℤ) < pos (F k) ∧ pos (F k) < 2 * (s : ℤ) + 4)
    (hb : b0 + 1 < b1) (hB0 : G b0 = .port (s + 1) false i γ) (hB1 : G b1 = .port s false i' γ')
    (hBin : Inside G s b0 b1)
    (hc : c0 + 1 < c1) (hC0 : G c0 = .port (s + 1 + 1) false j δ)
    (hC1 : G c1 = .port (s + 1) false j' δ') (hCin : Inside G (s + 1) c0 c1)
    (hdisj : ∀ k k', u0 ≤ k → k ≤ u1 → ((b0 < k' ∧ k' < b1) ∨ (c0 < k' ∧ k' < c1)) →
      F k ≠ G k') :
    i = j := by
  by_contra hij
  have hm := mm_pos s
  have hP0 : IsPort (F u0) := pos_even_port (by rw [hF0]; omega)
  have hP1 : IsPort (F u1) := pos_even_port (by rw [hF1]; omega)
  -- labels of the barriers are in range
  obtain ⟨pvB, -⟩ := start_neg hG hb hBin hB0
  obtain ⟨pvC, -⟩ := start_neg hG hc hCin hC0
  have oB := pv_off pvB
  have oC := pv_off pvC
  -- a port-free segment from seam `s` to seam `s+2` is impossible
  have noshort : ∀ k0 k1, u0 ≤ k0 → k1 ≤ u1 → k0 < k1 → pos (F k0) = 2 * (s : ℤ) →
      pos (F k1) = 2 * (s : ℤ) + 4 → (∀ k'', k0 < k'' → k'' < k1 → ¬ IsPort (F k'')) → False := by
    intro k0 k1 h1 h2 h3 h4 h5 h6
    have hk : k0 + 1 < k1 := by
      by_contra hc'
      have := pos_adj hF k0
      rw [show k1 = k0 + 1 by omega] at h5
      omega
    obtain ⟨t, -, ht1, ht2⟩ := inside_of_noport hF hk h6
    have a1 := pos_adj hF k0
    have a2 := pos_adj hF (k1 - 1)
    rw [show k1 - 1 + 1 = k1 by ring] at a2
    omega
  -- the first trip
  obtain ⟨kf, hkf1, hkf2, hkfP, hkfno⟩ := next_anchor (F := F) hP1 hu
  have hkf3 : kf < u1 := by
    by_contra hc'
    exact noshort u0 u1 le_rfl le_rfl hu hF0 hF1 (fun k'' h1 h2 => hkfno k'' h1 (by omega))
  have hkfpos : pos (F kf) = 2 * (s : ℤ) + 2 := by
    have := hFin kf hkf1 hkf3
    have := pos_even_of_port hkfP
    omega
  obtain ⟨hkf4, hinF, ⟨ai0, hFu0⟩, ⟨akf, hFkf⟩, -⟩ := first_trip hF hG hkf1 hF0 hkfpos hP0 hkfP hkfno
    hb hB0 hB1 hBin (fun k'' k' h1 h2 h3 h4 => hdisj k'' k' (by omega) (by omega) (Or.inl ⟨h3, h4⟩))
  -- the last trip
  obtain ⟨kl, hkl1, hkl2, hklP, hklno⟩ := prev_anchor (F := F) hP0 hu
  have hkl3 : u0 < kl := by
    by_contra hc'
    exact noshort u0 u1 le_rfl le_rfl hu hF0 hF1 (fun k'' h1 h2 => hklno k'' (by omega) h2)
  have hklpos : pos (F kl) = 2 * (s : ℤ) + 2 := by
    have := hFin kl hkl3 hkl2
    have := pos_even_of_port hklP
    omega
  obtain ⟨hkl4, hinL, ⟨akl, hFkl⟩, ⟨au1, hFu1⟩, -⟩ := first_trip (s := s + 1) hF hG hkl2
    (by rw [hklpos]; push_cast; ring) (by rw [hF1]; push_cast; ring) hklP hP1 hklno
    hc hC0 hC1 hCin (fun k'' k' h1 h2 h3 h4 => hdisj k'' k' (by omega) (by omega) (Or.inr ⟨h3, h4⟩))
  have hjm : j < mm s := (pv_off (walk_port_valid hF hFkl)).2.2.2
  set I := lab s i with hI
  set J := lab s j with hJ
  have rI := lab_range (t := s) (i := i) (by omega) (by omega)
  have rJ := lab_range (t := s) (i := j) (by omega) hjm
  have hIJ : I ≠ J := fun h => hij (lab_inj h)
  have dI : 0 < dist J (mm s) I := by unfold dist; split_ifs <;> omega
  have inv : ∀ n : ℕ, ∀ k, k = u0 + 1 + n → k < u1 → IsPort (F k) →
      ∀ b x a, F k = .port (s + 1) b x a →
        (b = true → 0 < dist J (mm s) (lab s x) ∧ dist J (mm s) (lab s x) ≤ dist J (mm s) I) ∧
        (b = false → dist J (mm s) (lab s x) < dist J (mm s) I) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
    intro k hk hk1 hkP b x a hFk
    have hkpos : pos (F k) = 2 * (s : ℤ) + 2 := by rw [hFk]; simp only [pos]; push_cast; ring
    obtain ⟨k', hk'1, hk'2, hk'P, hk'no⟩ := prev_anchor (F := F) hP0 (show u0 < k by omega)
    have hk'3 : k' + 1 < k := by
      by_contra hc'
      exact port_next hF hk'P (by rw [show k' + 1 = k by omega]; exact hkP)
    obtain ⟨t, hin, ht1, ht2⟩ := inside_of_noport hF hk'3 hk'no
    have pvx := pv_off (walk_port_valid hF hFk)
    have rx := lab_range (t := s) (i := x) pvx.2.2.1 pvx.2.2.2
    rcases eq_or_lt_of_le hk'1 with h | h
    · -- the first trip
      have hk'no' : ∀ k'', u0 < k'' → k'' < k → ¬ IsPort (F k'') := by rw [h]; exact hk'no
      obtain ⟨-, -, -, ⟨a1, hF1'⟩, -⟩ := first_trip hF hG (show u0 < k by omega) hF0 hkpos hP0 hkP
        hk'no' hb hB0 hB1 hBin
        (fun k'' k2 h1 h2 h3 h4 => hdisj k'' k2 (by omega) (by omega) (Or.inl ⟨h3, h4⟩))
      rw [hFk] at hF1'
      simp only [Vx.port.injEq] at hF1'
      obtain ⟨-, hb', hx', -⟩ := hF1'
      subst hb' hx'
      refine ⟨fun _ => ⟨dI, le_rfl⟩, fun h => by simp at h⟩
    · have hk'pos : pos (F k') = 2 * (s : ℤ) + 2 := by
        have := hFin k' h (by omega)
        have := pos_even_of_port hk'P
        omega
      obtain ⟨b', x', a', hFk'0⟩ := pos_port_eq hk'P (n := (s : ℤ) + 1) (by rw [hk'pos]; ring)
      have hFk'' : F k' = .port (s + 1) b' x' a' := by rw [hFk'0]; congr 1
      have ih' := ih (k' - u0 - 1).toNat (by omega) k' (by omega) (by omega) hk'P b' x' a' hFk''
      have pvx' := pv_off (walk_port_valid hF hFk'')
      have rx' := lab_range (t := s) (i := x') pvx'.2.2.1 pvx'.2.2.2
      obtain ⟨r1, d1, g1⟩ := hin (k' + 1) (by omega) hk'3
      obtain ⟨r2, d2, g2⟩ := hin (k - 1) (by omega) (by omega)
      have arc1 := hF k'
      rw [hFk'', g1] at arc1
      have arc2 := hF (k - 1)
      rw [show k - 1 + 1 = k by ring, hFk, g2] at arc2
      cases b'
      · -- negative contact: a left excursion in strip `s`
        have ht : t = s := by have := (arc_pg_f arc1).1; omega
        subst ht
        cases b
        · have := (arc_gp_f arc2).1; omega
        obtain ⟨-, -, w, e1, e2⟩ := excT_walk hF hG hkf4 hFu0 hFkf hinF hb hB0 hB1 hBin
          hk'3 hFk'' hFk hin
          (fun k'' k2 h1 h2 h3 h4 => hdisj k'' k2 (by omega) (by omega) (Or.inl ⟨h3, h4⟩))
          (fun k'' k2 h1 h2 h3 h4 => hdisj k'' k2 (by omega) (by omega) (Or.inl ⟨h3, h4⟩))
        have := left_step hm rx'.1 rx'.2 rx.1 rx.2 rI.1 rI.2 rJ.1 rJ.2 e1 e2 (ih'.2 rfl)
        exact ⟨fun _ => this, fun h => by simp at h⟩
      · -- positive contact: a right excursion in strip `s+1`
        have ht : t = s + 1 := by have := (arc_pg_t arc1).1; omega
        subst ht
        cases b
        swap
        · have := (arc_gp_t arc2).1; omega
        obtain ⟨-, -, w, e1, e2⟩ := excL_walk hF hG hkl4 hFkl hFu1 hinL hc hC0 hC1 hCin
          hk'3 hFk'' hFk hin
          (fun k'' k2 h1 h2 h3 h4 => hdisj k'' k2 (by omega) (by omega) (Or.inr ⟨h3, h4⟩))
          (fun k'' k2 h1 h2 h3 h4 => hdisj k'' k2 (by omega) (by omega) (Or.inr ⟨h3, h4⟩))
        rw [lab_succ, lab_succ, mm_succ] at e1
        have e2' : ∀ w', ¬ ((if s % 2 = 0 then mm s else mm s - 1) - lab s x' <
            (if s % 2 = 0 then mm s else mm s - 1) - J + (mm s + 1) * w' ∧
            (if s % 2 = 0 then mm s else mm s - 1) - J + (mm s + 1) * w' <
            (if s % 2 = 0 then mm s else mm s - 1) - lab s x + (mm s + 1) * w) := by
          intro w'
          have := e2 w'
          rw [lab_succ, lab_succ, lab_succ, mm_succ] at this
          exact this
        have hC : (if s % 2 = 0 then mm s else mm s - 1) = mm s ∨
            (if s % 2 = 0 then mm s else mm s - 1) = mm s - 1 := by
          split_ifs <;> simp
        have := right_step hm hC rx.1 rx.2 rx'.1 rx'.2 rI.1 rI.2 rJ.1 rJ.2 e1 e2'
          (ih'.1 rfl).1 (ih'.1 rfl).2
        exact ⟨fun h => by simp at h, fun _ => this⟩
  have fin := inv (kl - u0 - 1).toNat kl (by omega) hkl2 hklP true j akl hFkl
  have := (fin.1 rfl).1
  unfold dist at this
  split_ifs at this <;> omega

end BRG

/-! Injective walks reach arbitrarily late seams; existence of passages. -/

namespace BRG

open Classical

theorem gvalid_bounds {t : ℕ} {r d : ℤ} (h : gvalid t r d) :
    0 ≤ r ∧ r < MM t ∧ -MM t < d ∧ d < 2 * MM t := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have hm := mm_pos t
  have e1 : 0 ≤ r / mm t := Int.ediv_nonneg h1 hm.le
  have e2 : r / mm t ≤ mm t - 1 := by
    have : r / mm t < mm t := by
      rw [Int.ediv_lt_iff_lt_mul hm]; unfold MM at h2; linarith
    omega
  have e3 : 1 ≤ (r + d) / mm t := by omega
  have e4 : (r + d) / mm t ≤ 2 * mm t - 2 := by omega
  have f3 : mm t ≤ r + d := by
    have := (Int.le_ediv_iff_mul_le hm).1 e3; linarith
  have f4 : r + d < (2 * mm t - 1) * mm t := by
    have : (r + d) / mm t < 2 * mm t - 1 := by omega
    exact (Int.ediv_lt_iff_lt_mul hm).1 this
  refine ⟨h1, h2, ?_, ?_⟩
  · unfold MM at h2 ⊢; nlinarith
  · unfold MM at *; nlinarith

/-- vertices with an outgoing arc at bounded position form a finite set -/
theorem finite_low (N : ℕ) : {v : Vx | (∃ w, Arc v w) ∧ pos v ≤ 2 * (N : ℤ)}.Finite := by
  let B : ℤ := 2 * ((N : ℤ) + 3) * ((N : ℤ) + 3)
  let S1 : Set Vx := (fun q : ℕ × Bool × ℤ × ℤ => Vx.port q.1 q.2.1 q.2.2.1 q.2.2.2) ''
    (Set.Iic N ×ˢ (Set.univ ×ˢ (Set.Icc 0 ((N : ℤ) + 3) ×ˢ Set.Icc 0 ((N : ℤ) + 3))))
  let S2 : Set Vx := (fun q : ℕ × ℤ × ℤ => Vx.grid q.1 q.2.1 q.2.2) ''
    (Set.Iic N ×ˢ (Set.Icc (-B) B ×ˢ Set.Icc (-B) B))
  have f1 : S1.Finite := by
    apply Set.Finite.image
    exact (Set.finite_Iic N).prod (Set.finite_univ.prod
      ((Set.finite_Icc _ _).prod (Set.finite_Icc _ _)))
  have f2 : S2.Finite := by
    apply Set.Finite.image
    exact (Set.finite_Iic N).prod ((Set.finite_Icc _ _).prod (Set.finite_Icc _ _))
  apply (f1.union f2).subset
  rintro v ⟨⟨w, hw⟩, hp⟩
  cases v with
  | port σ b x a =>
    left
    simp only [pos] at hp
    cases w with
    | port _ _ _ _ => exact absurd hw arc_pp
    | grid t r d =>
      have hv : σ ≤ N ∧ 0 ≤ x ∧ x ≤ (N : ℤ) + 3 ∧ 0 ≤ a ∧ a ≤ (N : ℤ) + 3 := by
        cases b
        · obtain ⟨h1, h2⟩ := arc_pg_f hw
          unfold pvalid mm at h2; omega
        · obtain ⟨h1, h2⟩ := arc_pg_t hw
          unfold pvalid mm at h2; omega
      exact ⟨(σ, b, x, a), ⟨hv.1, trivial, ⟨hv.2.1, hv.2.2.1⟩, ⟨hv.2.2.2.1, hv.2.2.2.2⟩⟩, rfl⟩
  | grid t r d =>
    right
    simp only [pos] at hp
    have hg : gvalid t r d := by
      cases w with
      | grid _ _ _ => simp only [Arc] at hw; exact hw.2.1
      | port _ b _ _ => cases b <;> simp only [Arc] at hw <;> exact hw.2.2.1
    have hb := gvalid_bounds hg
    have hM : MM t ≤ ((N : ℤ) + 3) * ((N : ℤ) + 3) := by
      unfold MM mm
      have : (t : ℤ) + 3 ≤ (N : ℤ) + 3 := by omega
      nlinarith
    have ht : t ≤ N := by omega
    refine ⟨(t, r, d), ⟨ht, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, rfl⟩ <;> simp only [B] <;> nlinarith

theorem has_arc {F : ℤ → Vx} (hF : Walk F) (k : ℤ) : ∃ w, Arc (F k) w := ⟨F (k + 1), hF k⟩

theorem fwd_unbounded {F : ℤ → Vx} (hF : Walk F) (hinj : Function.Injective F) (N : ℕ) :
    ∃ k : ℕ, 2 * (N : ℤ) < pos (F k) := by
  by_contra hc0
  have hc : ∀ k : ℕ, pos (F k) ≤ 2 * (N : ℤ) := fun k => by
    by_contra h; exact hc0 ⟨k, by omega⟩
  apply Set.not_infinite.2 (finite_low N)
  exact Set.infinite_of_injective_forall_mem (f := fun k : ℕ => F k)
    (fun a b h => by have := hinj h; exact_mod_cast this) (fun k => ⟨has_arc hF k, hc k⟩)

theorem bwd_unbounded {F : ℤ → Vx} (hF : Walk F) (hinj : Function.Injective F) (N : ℕ) :
    ∃ k : ℕ, 2 * (N : ℤ) < pos (F (-(k : ℤ))) := by
  by_contra hc0
  have hc : ∀ k : ℕ, pos (F (-(k : ℤ))) ≤ 2 * (N : ℤ) := fun k => by
    by_contra h; exact hc0 ⟨k, by omega⟩
  apply Set.not_infinite.2 (finite_low N)
  exact Set.infinite_of_injective_forall_mem (f := fun k : ℕ => F (-(k : ℤ)))
    (fun a b h => by have := hinj h; omega) (fun k => ⟨has_arc hF _, hc k⟩)

/-- forward crossing of the levels `L < H` -/
theorem crossing_fwd {F : ℤ → Vx} (hF : Walk F) {L H : ℤ} (hLH : L < H)
    (h0 : pos (F 0) < L) (hK : ∃ k : ℕ, H ≤ pos (F k)) :
    ∃ a0 a1 : ℤ, 0 ≤ a0 ∧ a0 < a1 ∧ pos (F a0) = L ∧ pos (F a1) = H ∧
      ∀ k, a0 < k → k < a1 → L < pos (F k) ∧ pos (F k) < H := by
  let n1 := Nat.find hK
  have hn1 : H ≤ pos (F n1) := Nat.find_spec hK
  have hlt : ∀ k : ℕ, k < n1 → pos (F k) < H := fun k hk => by
    have := Nat.find_min hK hk; omega
  have hn1pos : 0 < n1 := by
    by_contra hc
    have : n1 = 0 := by omega
    rw [this] at hn1; simp at hn1; omega
  have hn1eq : pos (F n1) = H := by
    have := pos_adj hF ((n1 : ℤ) - 1)
    rw [show (n1 : ℤ) - 1 + 1 = n1 by ring] at this
    have := hlt (n1 - 1) (by omega)
    rw [show ((n1 - 1 : ℕ) : ℤ) = (n1 : ℤ) - 1 by omega] at this
    omega
  have ex : ∃ n : ℕ, pos (F ((n1 : ℤ) - 1 - n)) ≤ L :=
    ⟨n1 - 1, by rw [show (n1 : ℤ) - 1 - ((n1 - 1 : ℕ) : ℤ) = 0 by omega]; omega⟩
  let n0 := Nat.find ex
  have hn0 : pos (F ((n1 : ℤ) - 1 - n0)) ≤ L := Nat.find_spec ex
  have hn0le : n0 ≤ n1 - 1 := Nat.find_min' ex
    (by rw [show (n1 : ℤ) - 1 - ((n1 - 1 : ℕ) : ℤ) = 0 by omega]; omega)
  have hgt : ∀ k, (n1 : ℤ) - 1 - n0 < k → k < n1 → L < pos (F k) := by
    intro k h1 h2
    have := Nat.find_min ex (m := ((n1 : ℤ) - 1 - k).toNat) (by omega)
    rw [show (n1 : ℤ) - 1 - (((n1 : ℤ) - 1 - k).toNat : ℤ) = k by omega] at this
    omega
  refine ⟨(n1 : ℤ) - 1 - n0, n1, by omega, by omega, ?_, hn1eq, ?_⟩
  · have := pos_adj hF ((n1 : ℤ) - 1 - n0)
    by_cases hc : (n1 : ℤ) - 1 - n0 + 1 < n1
    · have := hgt _ (by omega) hc; omega
    · rw [show (n1 : ℤ) - 1 - n0 + 1 = n1 by omega] at this; omega
  · intro k h1 h2
    refine ⟨hgt k h1 h2, ?_⟩
    have := hlt k.toNat (by omega)
    rw [show ((k.toNat : ℕ) : ℤ) = k by omega] at this
    exact this

end BRG

/-! No infinite family of disjoint double rays. -/

namespace BRG

open Classical

theorem crossing_bwd {F : ℤ → Vx} (hF : Walk F) {L H : ℤ} (hLH : L < H)
    (h0 : pos (F 0) < L) (hK : ∃ k : ℕ, H ≤ pos (F (-(k : ℤ)))) :
    ∃ b0 b1 : ℤ, b0 < b1 ∧ b1 ≤ 0 ∧ pos (F b0) = H ∧ pos (F b1) = L ∧
      ∀ k, b0 < k → k < b1 → L < pos (F k) ∧ pos (F k) < H := by
  let n0 := Nat.find hK
  have hn0 : H ≤ pos (F (-(n0 : ℤ))) := Nat.find_spec hK
  have hlt : ∀ k, -(n0 : ℤ) < k → k ≤ 0 → pos (F k) < H := fun k h1 h2 => by
    have := Nat.find_min hK (m := (-k).toNat) (by omega)
    rw [show -(((-k).toNat : ℕ) : ℤ) = k by omega] at this
    omega
  have hn0pos : 0 < n0 := by
    by_contra hc
    have : n0 = 0 := by omega
    rw [this] at hn0; simp at hn0; omega
  have hn0eq : pos (F (-(n0 : ℤ))) = H := by
    have := pos_adj hF (-(n0 : ℤ))
    have := hlt (-(n0 : ℤ) + 1) (by omega) (by omega)
    omega
  have ex : ∃ n : ℕ, pos (F (-(n0 : ℤ) + 1 + n)) ≤ L :=
    ⟨n0 - 1, by rw [show -(n0 : ℤ) + 1 + ((n0 - 1 : ℕ) : ℤ) = 0 by omega]; omega⟩
  let n1 := Nat.find ex
  have hn1 : pos (F (-(n0 : ℤ) + 1 + n1)) ≤ L := Nat.find_spec ex
  have hn1le : n1 ≤ n0 - 1 := Nat.find_min' ex
    (by rw [show -(n0 : ℤ) + 1 + ((n0 - 1 : ℕ) : ℤ) = 0 by omega]; omega)
  have hgt : ∀ k, -(n0 : ℤ) < k → k < -(n0 : ℤ) + 1 + n1 → L < pos (F k) := by
    intro k h1 h2
    have := Nat.find_min ex (m := (k + n0 - 1).toNat) (by omega)
    rw [show -(n0 : ℤ) + 1 + (((k + n0 - 1).toNat : ℕ) : ℤ) = k by omega] at this
    omega
  refine ⟨-(n0 : ℤ), -(n0 : ℤ) + 1 + n1, by omega, by omega, hn0eq, ?_, ?_⟩
  · have := pos_adj hF (-(n0 : ℤ) + 1 + n1 - 1)
    rw [show -(n0 : ℤ) + 1 + n1 - 1 + 1 = -(n0 : ℤ) + 1 + n1 by ring] at this
    by_cases hc : -(n0 : ℤ) < -(n0 : ℤ) + 1 + n1 - 1
    · have := hgt _ hc (by omega); omega
    · rw [show -(n0 : ℤ) + 1 + n1 - 1 = -(n0 : ℤ) by omega] at this; omega
  · intro k h1 h2
    exact ⟨hgt k h1 h2, hlt k h1 (by omega)⟩

/-- a segment from seam `s` to seam `s+1` through levels strictly between is a positive passage -/
theorem trip_pos {F : ℤ → Vx} (hF : Walk F) {s : ℕ} {a0 a1 : ℤ} (ha : a0 < a1)
    (h0 : pos (F a0) = 2 * (s : ℤ)) (h1 : pos (F a1) = 2 * (s : ℤ) + 2)
    (hin : ∀ k, a0 < k → k < a1 → 2 * (s : ℤ) < pos (F k) ∧ pos (F k) < 2 * (s : ℤ) + 2) :
    a0 + 1 < a1 ∧ Inside F s a0 a1 ∧ ∃ i a i' a', F a0 = .port s true i a ∧
      F a1 = .port (s + 1) true i' a' := by
  have hk : a0 + 1 < a1 := by
    by_contra hc
    have := pos_adj hF a0
    rw [show a0 + 1 = a1 by omega] at this
    omega
  obtain ⟨t, hI, ht1, ht2⟩ := inside_of_noport hF hk
    (fun k h1 h2 => pos_odd_grid (by have := hin k h1 h2; omega))
  have ht : t = s := by have := hin (a0 + 1) (by omega) hk; omega
  subst ht
  obtain ⟨b, x, a, e0⟩ := pos_port_eq (pos_even_port (by rw [h0]; omega)) h0
  rw [show ((t : ℤ)).toNat = t by omega] at e0
  obtain ⟨b', x', a', e1⟩ := pos_port_eq (n := (t : ℤ) + 1) (pos_even_port (by rw [h1]; omega))
    (by rw [h1]; ring)
  rw [show ((t : ℤ) + 1).toNat = t + 1 by omega] at e1
  obtain ⟨r1, d1, g1⟩ := hI (a0 + 1) (by omega) hk
  obtain ⟨r2, d2, g2⟩ := hI (a1 - 1) (by omega) (by omega)
  have arc1 := hF a0
  rw [e0, g1] at arc1
  have arc2 := hF (a1 - 1)
  rw [show a1 - 1 + 1 = a1 by ring, e1, g2] at arc2
  cases b
  · have := (arc_pg_f arc1).1; omega
  cases b'
  · have := (arc_gp_f arc2).1; omega
  exact ⟨hk, hI, x, a, x', a', e0, e1⟩

/-- a segment from seam `s+1` to seam `s` through levels strictly between is a negative passage -/
theorem trip_neg {F : ℤ → Vx} (hF : Walk F) {s : ℕ} {b0 b1 : ℤ} (hb : b0 < b1)
    (h0 : pos (F b0) = 2 * (s : ℤ) + 2) (h1 : pos (F b1) = 2 * (s : ℤ))
    (hin : ∀ k, b0 < k → k < b1 → 2 * (s : ℤ) < pos (F k) ∧ pos (F k) < 2 * (s : ℤ) + 2) :
    b0 + 1 < b1 ∧ Inside F s b0 b1 ∧ ∃ l c l' c', F b0 = .port (s + 1) false l c ∧
      F b1 = .port s false l' c' := by
  have hk : b0 + 1 < b1 := by
    by_contra hc
    have := pos_adj hF b0
    rw [show b0 + 1 = b1 by omega] at this
    omega
  obtain ⟨t, hI, ht1, ht2⟩ := inside_of_noport hF hk
    (fun k h1 h2 => pos_odd_grid (by have := hin k h1 h2; omega))
  have ht : t = s := by have := hin (b0 + 1) (by omega) hk; omega
  subst ht
  obtain ⟨b, x, a, e0⟩ := pos_port_eq (n := (t : ℤ) + 1) (pos_even_port (by rw [h0]; omega))
    (by rw [h0]; ring)
  rw [show ((t : ℤ) + 1).toNat = t + 1 by omega] at e0
  obtain ⟨b', x', a', e1⟩ := pos_port_eq (pos_even_port (by rw [h1]; omega)) h1
  rw [show ((t : ℤ)).toNat = t by omega] at e1
  obtain ⟨r1, d1, g1⟩ := hI (b0 + 1) (by omega) hk
  obtain ⟨r2, d2, g2⟩ := hI (b1 - 1) (by omega) (by omega)
  have arc1 := hF b0
  rw [e0, g1] at arc1
  have arc2 := hF (b1 - 1)
  rw [show b1 - 1 + 1 = b1 by ring, e1, g2] at arc2
  cases b
  swap
  · have := (arc_pg_t arc1).1; omega
  cases b'
  swap
  · have := (arc_gp_t arc2).1; omega
  exact ⟨hk, hI, x, a, x', a', e0, e1⟩

theorem pos_nonneg (v : Vx) : 0 ≤ pos v := by
  cases v <;> simp only [pos] <;> omega

/-- existence of a positive passage of the forward part -/
theorem exists_pos_pass {F : ℤ → Vx} (hF : Walk F) (hinj : Function.Injective F) {s : ℕ}
    (h0 : pos (F 0) < 2 * (s : ℤ)) :
    ∃ a0 a1 i a i' a', 0 ≤ a0 ∧ a0 + 1 < a1 ∧ Inside F s a0 a1 ∧ F a0 = .port s true i a ∧
      F a1 = .port (s + 1) true i' a' := by
  obtain ⟨k, hk⟩ := fwd_unbounded hF hinj (s + 1)
  obtain ⟨a0, a1, h1, h2, h3, h4, h5⟩ := crossing_fwd hF (L := 2 * (s : ℤ))
    (H := 2 * (s : ℤ) + 2) (by omega) h0 ⟨k, by push_cast at hk; omega⟩
  obtain ⟨h6, h7, i, a, i', a', e0, e1⟩ := trip_pos hF h2 h3 h4 h5
  exact ⟨a0, a1, i, a, i', a', h1, h6, h7, e0, e1⟩

/-- existence of a negative passage of the backward part -/
theorem exists_neg_pass {F : ℤ → Vx} (hF : Walk F) (hinj : Function.Injective F) {s : ℕ}
    (h0 : pos (F 0) < 2 * (s : ℤ)) :
    ∃ b0 b1 l c l' c', b1 ≤ 0 ∧ b0 + 1 < b1 ∧ Inside F s b0 b1 ∧
      F b0 = .port (s + 1) false l c ∧ F b1 = .port s false l' c' := by
  obtain ⟨k, hk⟩ := bwd_unbounded hF hinj (s + 1)
  obtain ⟨b0, b1, h1, h2, h3, h4, h5⟩ := crossing_bwd hF (L := 2 * (s : ℤ))
    (H := 2 * (s : ℤ) + 2) (by omega) h0 ⟨k, by push_cast at hk; omega⟩
  obtain ⟨h6, h7, l, c, l', c', e0, e1⟩ := trip_neg hF h1 h3 h4 h5
  exact ⟨b0, b1, l, c, l', c', h2, h6, h7, e0, e1⟩

end BRG

/-! The digraph has no infinite family of pairwise disjoint double rays. -/

namespace BRG

open Classical

theorem no_inf (Fam : ℕ → ℤ → Vx) (hw : ∀ n, Walk (Fam n))
    (hi : ∀ n, Function.Injective (Fam n))
    (hd : ∀ n n', n ≠ n' → ∀ a b, Fam n a ≠ Fam n' b) : False := by
  have hQ := hw 0
  have hQi := hi 0
  set s0 : ℕ := (pos (Fam 0 0)).toNat + 1 with hs0
  have hs0' : pos (Fam 0 0) < 2 * (s0 : ℤ) := by have := pos_nonneg (Fam 0 0); omega
  obtain ⟨rb0, rb1, lstar, rc, rl', rc', hr1, hr2, hr3, hr4, hr5⟩ := exists_neg_pass hQ hQi hs0'
  have hl0 : 0 ≤ lstar := (pv_off (start_neg hQ hr2 hr3 hr4).1).2.2.1
  have key : ∀ s : ℕ, s0 ≤ s → ∀ b0 b1 l c l' c', b1 ≤ 0 → b0 + 1 < b1 →
      Inside (Fam 0) s b0 b1 → Fam 0 b0 = .port (s + 1) false l c →
      Fam 0 b1 = .port s false l' c' → l = lstar := by
    intro s hs
    induction s, hs using Nat.le_induction with
    | base =>
      intro b0 b1 l c l' c' h1 h2 h3 h4 h5
      obtain ⟨a0, a1, i, a, i', a', g1, g2, g3, g4, g5⟩ := exists_pos_pass hQ hQi hs0'
      have e1 := passC hQ hQ g2 g4 g5 g3 h2 h4 h5 h3
        (fun k k' h6 h7 h8 h9 h => by have := hQi h; omega)
      have e2 := passC hQ hQ g2 g4 g5 g3 hr2 hr4 hr5 hr3
        (fun k k' h6 h7 h8 h9 h => by have := hQi h; omega)
      rw [e1.2.1, e2.2.1]
    | succ s hs ih =>
      intro b0 b1 l c l' c' h1 h2 h3 h4 h5
      have hps : pos (Fam 0 0) < 2 * (s : ℤ) := by omega
      obtain ⟨d0, d1, m0, mc, m', mc', g1, g2, g3, g4, g5⟩ := exists_neg_pass hQ hQi hps
      have hm0 := ih d0 d1 m0 mc m' mc' g1 g2 g3 g4 g5
      obtain ⟨k, hk⟩ := fwd_unbounded hQ hQi (s + 2)
      obtain ⟨u0, u1, f1, f2, f3, f4, f5⟩ := crossing_fwd hQ (L := 2 * (s : ℤ))
        (H := 2 * (s : ℤ) + 4) (by omega) hps ⟨k, by push_cast at hk; omega⟩
      have E := lemmaE hQ hQ f2 f3 f4 f5 g2 g4 g5 g3 h2 h4 h5 h3
        (fun k1 k2 h6 h7 h8 h => by have := hQi h; rcases h8 with h8 | h8 <;> omega)
      rw [← E, hm0]
  -- counting
  set N : ℕ := lstar.toNat + 2 with hN
  set S : ℕ := s0 + (Finset.range (N + 1)).sup (fun n => (pos (Fam n 0)).toNat) + 1 with hSdef
  have hS : ∀ n, n ≤ N → pos (Fam n 0) < 2 * (S : ℤ) := by
    intro n hn
    have h1 : (pos (Fam n 0)).toNat ≤ (Finset.range (N + 1)).sup (fun n => (pos (Fam n 0)).toNat) :=
      Finset.le_sup (f := fun n => (pos (Fam n 0)).toNat) (Finset.mem_range.2 (by omega))
    have := pos_nonneg (Fam n 0)
    omega
  have hS0 : s0 ≤ S := by omega
  obtain ⟨a0, a1, i, a, i', a', g1, g2, g3, g4, g5⟩ := exists_pos_pass hQ hQi (hS 0 (by omega))
  have hlab : i = lstar := by
    obtain ⟨d0, d1, m0, mc, m', mc', e1, e2, e3, e4, e5⟩ := exists_neg_pass hQ hQi (hS 0 (by omega))
    have h1 := key S hS0 d0 d1 m0 mc m' mc' e1 e2 e3 e4 e5
    have p := passC hQ hQ g2 g4 g5 g3 e2 e4 e5 e3
      (fun k k' h6 h7 h8 h9 h => by have := hQi h; omega)
    rw [← h1, p.2.1]
  have hex : ∀ n : Fin N, ∃ b0 c, 0 ≤ c ∧ c ≤ lstar ∧
      Fam (n + 1) b0 = .port (S + 1) false lstar c := by
    intro n
    have hn := hS (n + 1) (by omega)
    obtain ⟨b0, b1, l, c, l', c', e1, e2, e3, e4, e5⟩ :=
      exists_neg_pass (hw (n + 1)) (hi (n + 1)) hn
    have p := passC hQ (hw (n + 1)) g2 g4 g5 g3 e2 e4 e5 e3
      (fun k k' _ _ _ _ => hd 0 (n + 1) (by omega) k k')
    have pv := (start_neg (hw (n + 1)) e2 e3 e4).1
    unfold pvalid at pv
    refine ⟨b0, c, pv.1, by rw [← hlab, ← p.2.1]; exact pv.2.1, ?_⟩
    rw [e4, p.2.1, hlab]
  choose b c hc using hex
  let φ : Fin N → Fin (lstar.toNat + 1) := fun n => ⟨(c n).toNat, by have := hc n; omega⟩
  have hφ : Function.Injective φ := by
    intro n n' h
    simp only [φ, Fin.mk.injEq] at h
    have h1 := hc n
    have h2 := hc n'
    have hcc : c n = c n' := by omega
    by_contra hne
    apply hd (n + 1) (n' + 1) (by
      intro h3; apply hne; exact Fin.ext (by omega)) (b n) (b n')
    rw [h1.2.2, h2.2.2, hcc]
  have := Fintype.card_le_of_injective φ hφ
  simp only [Fintype.card_fin] at this
  omega

end BRG

/-! Building a double ray from a set with successors and predecessors along a lex key. -/

namespace BRG

open Classical

def LexLt (p q : ℤ × ℤ) : Prop := p.1 < q.1 ∨ (p.1 = q.1 ∧ p.2 < q.2)

theorem lexlt_trans {p q r : ℤ × ℤ} (h1 : LexLt p q) (h2 : LexLt q r) : LexLt p r := by
  unfold LexLt at *; omega

theorem lexlt_irrefl (p : ℤ × ℤ) : ¬ LexLt p p := by unfold LexLt; omega

theorem double_ray_of (S : Vx → Prop) (key : Vx → ℤ × ℤ) (v0 : Vx) (h0 : S v0)
    (hsucc : ∀ v, S v → ∃ w, S w ∧ Arc v w ∧ LexLt (key v) (key w))
    (hpred : ∀ v, S v → ∃ u, S u ∧ Arc u v ∧ LexLt (key u) (key v)) :
    ∃ f : ℤ → Vx, (∀ k, S (f k)) ∧ Function.Injective f ∧ ∀ k, Arc (f k) (f (k + 1)) := by
  choose nx hnx using hsucc
  choose pv hpv using hpred
  let T := {v // S v}
  let N : T → T := fun v => ⟨nx v.1 v.2, (hnx v.1 v.2).1⟩
  let P : T → T := fun v => ⟨pv v.1 v.2, (hpv v.1 v.2).1⟩
  let g : ℤ → T := fun k => if 0 ≤ k then N^[k.toNat] ⟨v0, h0⟩ else P^[(-k).toNat] ⟨v0, h0⟩
  have step : ∀ k, Arc (g k).1 (g (k + 1)).1 ∧ LexLt (key (g k).1) (key (g (k + 1)).1) := by
    intro k
    by_cases hk : 0 ≤ k
    · have e1 : g k = N^[k.toNat] ⟨v0, h0⟩ := by
        show (if 0 ≤ k then _ else _) = _
        simp only [hk, ↓reduceIte]
      have e2 : g (k + 1) = N (N^[k.toNat] ⟨v0, h0⟩) := by
        show (if 0 ≤ k + 1 then _ else _) = _
        have hk1 : 0 ≤ k + 1 := by omega
        simp only [hk1, ↓reduceIte]
        rw [show (k + 1).toNat = k.toNat + 1 by omega, Function.iterate_succ_apply']
      rw [e1, e2]
      exact (hnx _ _).2
    · obtain ⟨n, hn⟩ : ∃ n : ℕ, (-k).toNat = n + 1 := ⟨(-k).toNat - 1, by omega⟩
      have e1 : g k = P (P^[n] ⟨v0, h0⟩) := by
        show (if 0 ≤ k then _ else _) = _
        simp only [hk, ↓reduceIte]
        rw [hn, Function.iterate_succ_apply']
      have e2 : g (k + 1) = P^[n] ⟨v0, h0⟩ := by
        show (if 0 ≤ k + 1 then _ else _) = _
        by_cases hk1 : 0 ≤ k + 1
        · simp only [hk1, ↓reduceIte]
          rw [show (k + 1).toNat = 0 by omega, show n = 0 by omega]
          rfl
        · simp only [hk1, ↓reduceIte]
          rw [show (-(k + 1)).toNat = n by omega]
      rw [e1, e2]
      exact (hpv _ _).2
  have mono' : ∀ k k' : ℤ, k < k' → LexLt (key (g k).1) (key (g k').1) := by
    intro k k' hkk
    obtain ⟨n, hn⟩ : ∃ n : ℕ, k' = k + n + 1 := ⟨(k' - k - 1).toNat, by omega⟩
    subst hn
    have key2 : ∀ n : ℕ, LexLt (key (g k).1) (key (g (k + n + 1)).1) := by
      intro n
      induction n with
      | zero => simpa using (step k).2
      | succ n ih =>
        have := (step (k + n + 1)).2
        have e : (k + ((n + 1 : ℕ) : ℤ) + 1) = k + n + 1 + 1 := by push_cast; ring
        rw [e]
        exact lexlt_trans ih this
    exact key2 n
  refine ⟨fun k => (g k).1, fun k => (g k).2, ?_, fun k => (step k).1⟩
  intro k k' h
  by_contra hne
  rcases lt_or_gt_of_ne hne with h1 | h1
  · have := mono' k k' h1
    simp only at h
    rw [h] at this
    exact lexlt_irrefl _ this
  · have := mono' k' k h1
    simp only at h
    rw [h] at this
    exact lexlt_irrefl _ this

end BRG

/-! Geometry for the construction of `n` disjoint double rays. -/

namespace BRG

open Classical

theorem emod_range (x : ℤ) (t : ℕ) : 0 ≤ x % MM t ∧ x % MM t < MM t :=
  ⟨Int.emod_nonneg _ (MM_pos t).ne', Int.emod_lt_of_pos _ (MM_pos t)⟩

theorem gvalid_vtx {s : ℕ} {x y : ℤ} (h : band (mm s) x y) : gvalid s (x % MM s) (y - x) := by
  refine ⟨(emod_range x s).1, (emod_range x s).2, ?_⟩
  have := band_shift (mm_pos s) (-(x / MM s)) h
  have e : x % MM s = x + mm s * mm s * (-(x / MM s)) := by rw [Int.emod_def]; unfold MM; ring
  rw [e]
  convert this using 1
  ring

theorem arc_down {s : ℕ} {x y : ℤ} (h1 : band (mm s) x y) (h2 : band (mm s) (x + 1) y) :
    Arc (vtx s x y) (vtx s (x + 1) y) := by
  simp only [Arc, vtx]
  refine ⟨trivial, gvalid_vtx h1, gvalid_vtx h2, Or.inr ⟨?_, by ring⟩⟩
  rw [Int.emod_add_emod]

theorem arc_right {s : ℕ} {x y : ℤ} (h1 : band (mm s) x y) (h2 : band (mm s) x (y + 1)) :
    Arc (vtx s x y) (vtx s x (y + 1)) := by
  simp only [Arc, vtx]
  exact ⟨trivial, gvalid_vtx h1, gvalid_vtx h2, Or.inl ⟨trivial, by ring⟩⟩

theorem band_of_div {m x y A B C D : ℤ} (h1 : A ≤ x / m) (h2 : x / m ≤ B) (h3 : C ≤ y / m)
    (h4 : y / m ≤ D) (h5 : 1 ≤ C - B) (h6 : D - A ≤ m - 1) : band m x y := by
  unfold band; omega

theorem col_band {m g a x : ℤ} (hm : 0 < m) (ha : 0 ≤ a) (ha' : a < m)
    (h1 : m * (g - m + 1) ≤ x) (h2 : x ≤ m * g - 1) : band m x (m * g + a) :=
  band_of_div (A := g - m + 1) (B := g - 1) (C := g) (D := g) (le_div_of hm h1)
    (div_le_of hm (by linarith [show m * (g - 1) = m * g - m by ring]))
    (le_div_of hm (by linarith)) (div_le_of hm (by linarith)) (by omega) (by omega)

theorem row_band {m g b y : ℤ} (hm : 0 < m) (hb : 0 ≤ b) (hb' : b < m)
    (h1 : m * (g + 1) ≤ y) (h2 : y ≤ m * (g + m) - 1) : band m (m * g + b) y :=
  band_of_div (A := g) (B := g) (C := g + 1) (D := g + m - 1) (le_div_of hm (by linarith))
    (div_le_of hm (by linarith)) (le_div_of hm h1)
    (div_le_of hm (by linarith [show m * (g + m - 1) = m * (g + m) - m by ring]))
    (by omega) (by omega)

/-- the connection inside strip `t` from `T_t(a)` to `R_t(b)` (lifted coordinates) -/
def conn (t : ℕ) (a b x y : ℤ) : Prop :=
  (y = mm t * t + a ∧ -2 * mm t ≤ x ∧ x ≤ -mm t + b) ∨
  (x = -mm t + b ∧ mm t * t + a ≤ y ∧ y ≤ mm t * t + mm t + a) ∨
  (y = mm t * t + mm t + a ∧ -mm t + b ≤ x ∧ x ≤ mm t * t + b) ∨
  (x = mm t * t + b ∧ mm t * t + mm t + a ≤ y ∧ y ≤ mm t * t + MM t - 1)

theorem MM_eq (t : ℕ) : MM t = mm t * t + 3 * mm t := by unfold MM mm; ring

theorem P_nonneg (t : ℕ) : 0 ≤ mm t * (t : ℤ) := by
  have := mm_pos t; positivity

theorem conn_band {t : ℕ} {a b x y : ℤ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = t)
    (h : conn t a b x y) : band (mm t) x y := by
  have hm := mm_pos t
  have hme : mm t = (t : ℤ) + 3 := rfl
  have hP := P_nonneg t
  have hM := MM_eq t
  have e1 : mm t * ((t : ℤ) + 1) = mm t * t + mm t := by ring
  have e4 : mm t * ((t : ℤ) + mm t - 1) = mm t * t + MM t - mm t := by unfold MM; ring
  rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · exact band_of_div (A := -2) (B := -1) (C := t) (D := t) (le_div_of hm (by linarith))
      (div_le_of hm (by linarith)) (le_div_of hm (by linarith)) (div_le_of hm (by linarith))
      (by omega) (by omega)
  · exact band_of_div (A := -1) (B := -1) (C := t) (D := t + 1) (le_div_of hm (by linarith))
      (div_le_of hm (by linarith)) (le_div_of hm (by linarith))
      (div_le_of hm (by linarith)) (by omega) (by omega)
  · exact band_of_div (A := -1) (B := t) (C := t + 1) (D := t + 1) (le_div_of hm (by linarith))
      (div_le_of hm (by linarith)) (le_div_of hm (by linarith))
      (div_le_of hm (by linarith)) (by omega) (by omega)
  · exact band_of_div (A := t) (B := t) (C := t + 1) (D := t + mm t - 1)
      (le_div_of hm (by linarith)) (div_le_of hm (by linarith))
      (le_div_of hm (by linarith)) (div_le_of hm (by linarith)) (by omega) (by omega)

/-! Keys. -/

def liftx (t : ℕ) (r : ℤ) : ℤ := if MM t - 2 * mm t ≤ r then r - MM t else r

def keyF (t : ℕ) (b : ℤ) : Vx → ℤ × ℤ
  | .port σ false _ _ => (-2 * (σ : ℤ), 0)
  | .port σ true _ _ => (2 * (σ : ℤ), 0)
  | .grid s r d => if s = t then (0, 2 * liftx t r + d)
      else if r = mm s * lab s t + b then (2 * (s : ℤ) + 1, d) else (-2 * (s : ℤ) - 1, -d)

theorem emod_self_of {x M : ℤ} (h0 : 0 ≤ x) (h1 : x < M) : x % M = x := Int.emod_eq_of_lt h0 h1

theorem key_conn {t : ℕ} {b x y : ℤ} (h1 : -2 * mm t ≤ x) (h2 : x < MM t - 2 * mm t) :
    keyF t b (vtx t x y) = (0, x + y) := by
  have hm := mm_pos t
  have hm3 := mm_ge t
  have hM := MM_pos t
  have hl : liftx t (x % MM t) = x := by
    unfold liftx
    by_cases hx : 0 ≤ x
    · rw [emod_self_of hx (by linarith)]
      have hn : ¬ (MM t - 2 * mm t ≤ x) := by linarith
      simp only [hn, ↓reduceIte]
    · have e : x % MM t = x + MM t := by
        rw [show x % MM t = (x + MM t * 1) % MM t by rw [Int.add_mul_emod_self_left]]
        rw [mul_one]
        exact emod_self_of (by unfold MM at *; nlinarith) (by linarith)
      have hp : MM t - 2 * mm t ≤ x + MM t := by linarith
      rw [e]
      simp only [hp, ↓reduceIte]
      ring
  simp only [vtx, keyF, ↓reduceIte]
  rw [hl]
  congr 1
  ring

theorem col_not_row {m g b x : ℤ} (hm : 0 < m) (hb : 0 ≤ b) (hb' : b < m)
    (h1 : m * (g - m + 1) ≤ x) (h2 : x ≤ m * g - 1) : x % (m * m) ≠ m * g + b := by
  intro h
  have e := Int.mul_ediv_add_emod x (m * m)
  rw [h] at e
  set q := x / (m * m)
  have hmm : 0 < m * m := by positivity
  have hq : q < 0 := by
    by_contra hq'
    have : 0 ≤ m * m * q := mul_nonneg hmm.le (by omega)
    linarith
  have h3 : m * m * q ≤ m * m * (-1) := mul_le_mul_of_nonneg_left (by omega) hmm.le
  have h4 : m * (g - m + 1) = m * g - m * m + m := by ring
  linarith

theorem key_col {t s : ℕ} {a b x : ℤ} (hs : s ≠ t) (hb : 0 ≤ b) (hb' : b < mm s)
    (h1 : mm s * (lab s t - mm s + 1) ≤ x) (h2 : x ≤ mm s * lab s t - 1) :
    keyF t b (vtx s x (mm s * lab s t + a)) = (-2 * (s : ℤ) - 1, -(mm s * lab s t + a - x)) := by
  have hne : ¬ (x % MM s = mm s * lab s t + b) := by
    unfold MM; exact col_not_row (mm_pos s) hb hb' h1 h2
  simp only [vtx, keyF, hs, hne, ↓reduceIte]

theorem key_row {t s : ℕ} {b y : ℤ} (hs : s ≠ t) (hb : 0 ≤ b) (hb' : b < mm s)
    (hg : 0 ≤ lab s t) (hg' : lab s t < mm s) :
    keyF t b (vtx s (mm s * lab s t + b) y) = (2 * (s : ℤ) + 1, y - (mm s * lab s t + b)) := by
  have hm := mm_pos s
  have e : (mm s * lab s t + b) % MM s = mm s * lab s t + b := by
    apply emod_self_of (by nlinarith)
    unfold MM
    nlinarith
  simp only [vtx, keyF, hs, e, ↓reduceIte]

/-! Port arcs. -/

theorem T_band {s : ℕ} {i a : ℤ} (hp : pvalid s i a) :
    band (mm s) (mm s * (lab s i - mm s + 1)) (mm s * lab s i + a) := by
  have o := pv_off hp
  have r := lab_range (t := s) o.2.2.1 o.2.2.2
  have e : mm s * (lab s i - mm s + 1) = mm s * lab s i - mm s * mm s + mm s := by ring
  have : 3 * mm s ≤ mm s * mm s := by nlinarith [mm_ge s]
  exact col_band (mm_pos s) o.1 o.2.1 le_rfl (by linarith)

theorem B_band {s : ℕ} {i a : ℤ} (hp : pvalid s i a) :
    band (mm s) (mm s * lab s i - 1) (mm s * lab s i + a) := by
  have o := pv_off hp
  have r := lab_range (t := s) o.2.2.1 o.2.2.2
  have e : mm s * (lab s i - mm s + 1) = mm s * lab s i - mm s * mm s + mm s := by ring
  have : 3 * mm s ≤ mm s * mm s := by nlinarith [mm_ge s]
  exact col_band (mm_pos s) o.1 o.2.1 (by linarith) le_rfl

theorem L_band {s : ℕ} {i a : ℤ} (hp : pvalid s i a) :
    band (mm s) (mm s * lab s i + a) (mm s * (lab s i + 1)) := by
  have o := pv_off hp
  have r := lab_range (t := s) o.2.2.1 o.2.2.2
  have e : mm s * (lab s i + mm s) = mm s * lab s i + mm s * mm s := by ring
  have e' : mm s * (lab s i + 1) = mm s * lab s i + mm s := by ring
  have : 3 * mm s ≤ mm s * mm s := by nlinarith [mm_ge s]
  exact row_band (mm_pos s) o.1 o.2.1 le_rfl (by linarith)

theorem R_band {s : ℕ} {i a : ℤ} (hp : pvalid s i a) :
    band (mm s) (mm s * lab s i + a) (mm s * (lab s i + mm s) - 1) := by
  have o := pv_off hp
  have r := lab_range (t := s) o.2.2.1 o.2.2.2
  have e : mm s * (lab s i + mm s) = mm s * lab s i + mm s * mm s := by ring
  have e' : mm s * (lab s i + 1) = mm s * lab s i + mm s := by ring
  have : 3 * mm s ≤ mm s * mm s := by nlinarith [mm_ge s]
  exact row_band (mm_pos s) o.1 o.2.1 (by linarith) le_rfl

theorem arc_Qtop {s : ℕ} {i a : ℤ} (hp : pvalid s i a) :
    Arc (.port (s + 1) false i a) (vtx s (mm s * (lab s i - mm s + 1)) (mm s * lab s i + a)) := by
  simp only [Arc, vtx]
  exact ⟨trivial, hp, gvalid_vtx (T_band hp), trivial⟩

theorem arc_Qbot {s : ℕ} {i a : ℤ} (hp : pvalid s i a) :
    Arc (vtx s (mm s * lab s i - 1) (mm s * lab s i + a)) (.port s false i a) := by
  simp only [Arc, vtx]
  exact ⟨trivial, hp, gvalid_vtx (B_band hp), trivial⟩

theorem arc_Pstart {s : ℕ} {i a : ℤ} (hp : pvalid s i a) :
    Arc (.port s true i a) (vtx s (mm s * lab s i + a) (mm s * (lab s i + 1))) := by
  simp only [Arc, vtx]
  exact ⟨trivial, hp, gvalid_vtx (L_band hp), trivial⟩

theorem arc_Pend {s : ℕ} {i a : ℤ} (hp : pvalid s i a) :
    Arc (vtx s (mm s * lab s i + a) (mm s * (lab s i + mm s) - 1)) (.port (s + 1) true i a) := by
  simp only [Arc, vtx]
  exact ⟨trivial, hp, gvalid_vtx (R_band hp), trivial⟩

end BRG

/-! The vertex sets of the `n` disjoint double rays, successors and predecessors. -/

namespace BRG

open Classical

def qP (t : ℕ) (a : ℤ) (v : Vx) : Prop := ∃ σ : ℕ, t + 1 ≤ σ ∧ v = .port σ false t a
def pP (t : ℕ) (b : ℤ) (v : Vx) : Prop := ∃ σ : ℕ, t + 1 ≤ σ ∧ v = .port σ true t b
def colP (t : ℕ) (a : ℤ) (v : Vx) : Prop :=
  ∃ s : ℕ, t + 1 ≤ s ∧ ∃ x, mm s * (lab s t - mm s + 1) ≤ x ∧ x ≤ mm s * lab s t - 1 ∧
    v = vtx s x (mm s * lab s t + a)
def rowP (t : ℕ) (b : ℤ) (v : Vx) : Prop :=
  ∃ s : ℕ, t + 1 ≤ s ∧ ∃ y, mm s * (lab s t + 1) ≤ y ∧ y ≤ mm s * (lab s t + mm s) - 1 ∧
    v = vtx s (mm s * lab s t + b) y
def cP (t : ℕ) (a b : ℤ) (v : Vx) : Prop := ∃ x y, conn t a b x y ∧ v = vtx t x y
def SS (t : ℕ) (a b : ℤ) (v : Vx) : Prop :=
  qP t a v ∨ colP t a v ∨ cP t a b v ∨ pP t b v ∨ rowP t b v

theorem lab_even {t : ℕ} (ht : t % 2 = 0) (i : ℤ) : lab t i = i := by
  unfold lab; simp [ht]

theorem pv_s {t s : ℕ} {a : ℤ} (hts : t ≤ s) (ha : 0 ≤ a) (hat : a ≤ t) : pvalid s t a := by
  unfold pvalid mm; omega

theorem lab_rng {t s : ℕ} (hts : t ≤ s) : 0 ≤ lab s t ∧ lab s t < mm s :=
  lab_range (by omega) (by unfold mm; omega)

theorem sq3 (s : ℕ) : 3 * mm s ≤ mm s * mm s := by nlinarith [mm_ge s]

/-- connection steps forward -/
theorem conn_succ {t : ℕ} {a b x y : ℤ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = t)
    (h : conn t a b x y) (hne : ¬ (x = mm t * t + b ∧ y = mm t * t + MM t - 1)) :
    (conn t a b (x + 1) y) ∨ (conn t a b x (y + 1)) := by
  have hme : mm t = (t : ℤ) + 3 := rfl
  have hP := P_nonneg t
  have hM := MM_eq t
  unfold conn
  rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · rcases lt_or_eq_of_le h3 with h4 | h4
    · left; left; exact ⟨h1, by omega, by omega⟩
    · right; right; left; exact ⟨h4, by omega, by omega⟩
  · rcases lt_or_eq_of_le h3 with h4 | h4
    · right; right; left; exact ⟨h1, by omega, by omega⟩
    · left; right; right; left; exact ⟨h4, by omega, by omega⟩
  · rcases lt_or_eq_of_le h3 with h4 | h4
    · left; right; right; left; exact ⟨h1, by omega, by omega⟩
    · right; right; right; right; exact ⟨h4, by omega, by omega⟩
  · rcases lt_or_eq_of_le h3 with h4 | h4
    · right; right; right; right; exact ⟨h1, by omega, by omega⟩
    · exact absurd ⟨h1, h4⟩ hne

theorem conn_pred {t : ℕ} {a b x y : ℤ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = t)
    (h : conn t a b x y) (hne : ¬ (x = -2 * mm t ∧ y = mm t * t + a)) :
    (conn t a b (x - 1) y) ∨ (conn t a b x (y - 1)) := by
  have hme : mm t = (t : ℤ) + 3 := rfl
  have hP := P_nonneg t
  have hM := MM_eq t
  unfold conn
  rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · rcases lt_or_eq_of_le h2 with h4 | h4
    · left; left; exact ⟨h1, by omega, by omega⟩
    · exact absurd ⟨h4.symm, h1⟩ hne
  · rcases lt_or_eq_of_le h2 with h4 | h4
    · right; right; left; exact ⟨h1, by omega, by omega⟩
    · left; left; exact ⟨h4.symm, by omega, by omega⟩
  · rcases lt_or_eq_of_le h2 with h4 | h4
    · left; right; right; left; exact ⟨h1, by omega, by omega⟩
    · right; right; left; exact ⟨h4.symm, by omega, by omega⟩
  · rcases lt_or_eq_of_le h2 with h4 | h4
    · right; right; right; right; exact ⟨h1, by omega, by omega⟩
    · left; right; right; left; exact ⟨h4.symm, by omega, by omega⟩

theorem conn_xrange {t : ℕ} {a b x y : ℤ} (hb : 0 ≤ b) (hab : a + b = t) (ha : 0 ≤ a)
    (h : conn t a b x y) : -2 * mm t ≤ x ∧ x < MM t - 2 * mm t := by
  have hme : mm t = (t : ℤ) + 3 := rfl
  have hP := P_nonneg t
  have hM := MM_eq t
  unfold conn at h
  omega

theorem T_eq {t : ℕ} (ht : t % 2 = 0) (a : ℤ) :
    vtx t (mm t * (lab t t - mm t + 1)) (mm t * lab t t + a) = vtx t (-2 * mm t) (mm t * t + a) := by
  rw [lab_even ht]
  congr 1
  unfold mm; ring

theorem R_eq {t : ℕ} (ht : t % 2 = 0) (b : ℤ) :
    vtx t (mm t * lab t t + b) (mm t * (lab t t + mm t) - 1) =
      vtx t (mm t * t + b) (mm t * t + MM t - 1) := by
  rw [lab_even ht]
  congr 1
  unfold MM; ring

theorem lex_of {p q : ℤ × ℤ} (h : p.1 < q.1 ∨ (p.1 = q.1 ∧ p.2 < q.2)) : LexLt p q := h

theorem SS_succ {t : ℕ} (ht : t % 2 = 0) {a b : ℤ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = t)
    (v : Vx) (hv : SS t a b v) :
    ∃ w, SS t a b w ∧ Arc v w ∧ LexLt (keyF t b v) (keyF t b w) := by
  have hat : a ≤ t := by omega
  have hbt : b ≤ t := by omega
  rcases hv with ⟨σ, hσ, rfl⟩ | ⟨s, hs, x, hx1, hx2, rfl⟩ | ⟨x, y, hc, rfl⟩ | ⟨σ, hσ, rfl⟩ |
    ⟨s, hs, y, hy1, hy2, rfl⟩
  · -- Q port
    by_cases h2 : t + 2 ≤ σ
    · obtain ⟨s, rfl⟩ : ∃ s, σ = s + 1 := ⟨σ - 1, by omega⟩
      have r := lab_rng (t := t) (s := s) (by omega)
      have e : mm s * (lab s t - mm s + 1) = mm s * lab s t - mm s * mm s + mm s := by ring
      have := sq3 s
      refine ⟨_, Or.inr (Or.inl ⟨s, by omega, _, le_rfl, by linarith, rfl⟩),
        arc_Qtop (pv_s (by omega) ha hat), ?_⟩
      rw [key_col (by omega) hb (by unfold mm at *; omega) le_rfl (by linarith)]
      apply lex_of; simp only [keyF]; left; push_cast; omega
    · have hσ' : σ = t + 1 := by omega
      subst hσ'
      have hcx := conn_xrange hb hab ha (x := -2 * mm t) (y := mm t * t + a)
        (by unfold conn; have := mm_pos t; left; omega)
      refine ⟨vtx t (-2 * mm t) (mm t * t + a),
        Or.inr (Or.inr (Or.inl ⟨_, _, by unfold conn; have := mm_pos t; left; omega, rfl⟩)), ?_, ?_⟩
      · rw [← T_eq ht a]; exact arc_Qtop (pv_s le_rfl ha hat)
      · rw [key_conn hcx.1 hcx.2]
        apply lex_of; simp only [keyF]; left; push_cast; omega
  · -- column
    have r := lab_rng (t := t) (s := s) (by omega)
    have hst : s ≠ t := by omega
    have hbm : b < mm s := by unfold mm; omega
    have ham : a < mm s := by unfold mm; omega
    rcases lt_or_eq_of_le hx2 with h | h
    · refine ⟨vtx s (x + 1) (mm s * lab s t + a),
        Or.inr (Or.inl ⟨s, hs, x + 1, by linarith, by linarith, rfl⟩),
        arc_down (col_band (mm_pos s) ha ham hx1 hx2) (col_band (mm_pos s) ha ham
          (by linarith) (by linarith)), ?_⟩
      rw [key_col hst hb hbm hx1 hx2, key_col hst hb hbm (by linarith) (by linarith)]
      apply lex_of; right; constructor <;> simp
    · subst h
      refine ⟨.port s false t a, Or.inl ⟨s, hs, rfl⟩, arc_Qbot (pv_s (by omega) ha hat), ?_⟩
      rw [key_col hst hb hbm hx1 le_rfl]
      apply lex_of; simp only [keyF]; left; omega
  · -- connection
    have hcb := conn_band ha hb hab hc
    have hcx := conn_xrange hb hab ha hc
    by_cases hend : x = mm t * t + b ∧ y = mm t * t + MM t - 1
    · obtain ⟨rfl, rfl⟩ := hend
      refine ⟨.port (t + 1) true t b, Or.inr (Or.inr (Or.inr (Or.inl ⟨t + 1, le_rfl, rfl⟩))), ?_, ?_⟩
      · rw [← R_eq ht b]; exact arc_Pend (pv_s le_rfl hb hbt)
      · rw [key_conn hcx.1 hcx.2]
        apply lex_of; simp only [keyF]; left; push_cast; omega
    · rcases conn_succ ha hb hab hc hend with h | h
      · have hcx' := conn_xrange hb hab ha h
        refine ⟨vtx t (x + 1) y, Or.inr (Or.inr (Or.inl ⟨_, _, h, rfl⟩)),
          arc_down hcb (conn_band ha hb hab h), ?_⟩
        rw [key_conn hcx.1 hcx.2, key_conn hcx'.1 hcx'.2]
        apply lex_of; right; constructor <;> simp
      · have hcx' := conn_xrange hb hab ha h
        refine ⟨vtx t x (y + 1), Or.inr (Or.inr (Or.inl ⟨_, _, h, rfl⟩)),
          arc_right hcb (conn_band ha hb hab h), ?_⟩
        rw [key_conn hcx.1 hcx.2, key_conn hcx'.1 hcx'.2]
        apply lex_of; right; constructor <;> simp
  · -- P port
    have r := lab_rng (t := t) (s := σ) (by omega)
    have hst : σ ≠ t := by omega
    have hbm : b < mm σ := by unfold mm; omega
    refine ⟨vtx σ (mm σ * lab σ t + b) (mm σ * (lab σ t + 1)),
      Or.inr (Or.inr (Or.inr (Or.inr ⟨σ, hσ, _, le_rfl, ?_, rfl⟩))),
      arc_Pstart (pv_s (by omega) hb hbt), ?_⟩
    · have e : mm σ * (lab σ t + mm σ) = mm σ * lab σ t + mm σ * mm σ := by ring
      have e' : mm σ * (lab σ t + 1) = mm σ * lab σ t + mm σ := by ring
      have := sq3 σ
      linarith
    · rw [key_row hst hb hbm r.1 r.2]
      apply lex_of; simp only [keyF]; left; omega
  · -- row
    have r := lab_rng (t := t) (s := s) (by omega)
    have hst : s ≠ t := by omega
    have hbm : b < mm s := by unfold mm; omega
    rcases lt_or_eq_of_le hy2 with h | h
    · refine ⟨vtx s (mm s * lab s t + b) (y + 1),
        Or.inr (Or.inr (Or.inr (Or.inr ⟨s, hs, y + 1, by linarith, by linarith, rfl⟩))),
        arc_right (row_band (mm_pos s) hb hbm hy1 hy2) (row_band (mm_pos s) hb hbm
          (by linarith) (by linarith)), ?_⟩
      rw [key_row hst hb hbm r.1 r.2, key_row hst hb hbm r.1 r.2]
      apply lex_of; right; constructor <;> simp
    · subst h
      refine ⟨.port (s + 1) true t b, Or.inr (Or.inr (Or.inr (Or.inl ⟨s + 1, by omega, rfl⟩))),
        arc_Pend (pv_s (by omega) hb hbt), ?_⟩
      rw [key_row hst hb hbm r.1 r.2]
      apply lex_of; simp only [keyF]; left; push_cast; omega

end BRG

/-! Predecessors, disjointness, and `n` disjoint double rays. -/

namespace BRG

open Classical

theorem SS_pred {t : ℕ} (ht : t % 2 = 0) {a b : ℤ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = t)
    (v : Vx) (hv : SS t a b v) :
    ∃ u, SS t a b u ∧ Arc u v ∧ LexLt (keyF t b u) (keyF t b v) := by
  have hat : a ≤ t := by omega
  have hbt : b ≤ t := by omega
  rcases hv with ⟨σ, hσ, rfl⟩ | ⟨s, hs, x, hx1, hx2, rfl⟩ | ⟨x, y, hc, rfl⟩ | ⟨σ, hσ, rfl⟩ |
    ⟨s, hs, y, hy1, hy2, rfl⟩
  · -- Q port: bottom of the column of strip σ
    have r := lab_rng (t := t) (s := σ) (by omega)
    have hst : σ ≠ t := by omega
    have hbm : b < mm σ := by unfold mm; omega
    have e : mm σ * (lab σ t - mm σ + 1) = mm σ * lab σ t - mm σ * mm σ + mm σ := by ring
    have := sq3 σ
    refine ⟨_, Or.inr (Or.inl ⟨σ, hσ, _, by linarith, le_rfl, rfl⟩),
      arc_Qbot (pv_s (by omega) ha hat), ?_⟩
    rw [key_col hst hb hbm (by linarith) le_rfl]
    apply lex_of; simp only [keyF]; left; omega
  · -- column
    have r := lab_rng (t := t) (s := s) (by omega)
    have hst : s ≠ t := by omega
    have hbm : b < mm s := by unfold mm; omega
    have ham : a < mm s := by unfold mm; omega
    rcases lt_or_eq_of_le hx1 with h | h
    · have hA := arc_down (s := s) (x := x - 1) (y := mm s * lab s t + a)
        (col_band (mm_pos s) ha ham (by linarith) (by linarith))
        (by rw [sub_add_cancel]; exact col_band (mm_pos s) ha ham hx1 hx2)
      rw [sub_add_cancel] at hA
      refine ⟨_, Or.inr (Or.inl ⟨s, hs, x - 1, by linarith, by linarith, rfl⟩), hA, ?_⟩
      rw [key_col hst hb hbm hx1 hx2, key_col hst hb hbm (by linarith) (by linarith)]
      apply lex_of; right; constructor <;> simp
    · subst h
      refine ⟨.port (s + 1) false t a, Or.inl ⟨s + 1, by omega, rfl⟩,
        arc_Qtop (pv_s (by omega) ha hat), ?_⟩
      rw [key_col hst hb hbm le_rfl hx2]
      apply lex_of; simp only [keyF]; left; push_cast; omega
  · -- connection
    have hcb := conn_band ha hb hab hc
    have hcx := conn_xrange hb hab ha hc
    by_cases hst : x = -2 * mm t ∧ y = mm t * t + a
    · obtain ⟨rfl, rfl⟩ := hst
      refine ⟨.port (t + 1) false t a, Or.inl ⟨t + 1, le_rfl, rfl⟩, ?_, ?_⟩
      · rw [← T_eq ht a]; exact arc_Qtop (pv_s le_rfl ha hat)
      · rw [key_conn hcx.1 hcx.2]
        apply lex_of; simp only [keyF]; left; push_cast; omega
    · rcases conn_pred ha hb hab hc hst with h | h
      · have hcx' := conn_xrange hb hab ha h
        have hA := arc_down (s := t) (x := x - 1) (y := y) (conn_band ha hb hab h)
          (by rw [sub_add_cancel]; exact hcb)
        rw [sub_add_cancel] at hA
        refine ⟨vtx t (x - 1) y, Or.inr (Or.inr (Or.inl ⟨_, _, h, rfl⟩)), hA, ?_⟩
        rw [key_conn hcx.1 hcx.2, key_conn hcx'.1 hcx'.2]
        apply lex_of; right; constructor <;> simp
      · have hcx' := conn_xrange hb hab ha h
        have hA := arc_right (s := t) (x := x) (y := y - 1) (conn_band ha hb hab h)
          (by rw [sub_add_cancel]; exact hcb)
        rw [sub_add_cancel] at hA
        refine ⟨vtx t x (y - 1), Or.inr (Or.inr (Or.inl ⟨_, _, h, rfl⟩)), hA, ?_⟩
        rw [key_conn hcx.1 hcx.2, key_conn hcx'.1 hcx'.2]
        apply lex_of; right; constructor <;> simp
  · -- P port
    by_cases h2 : t + 2 ≤ σ
    · obtain ⟨s, rfl⟩ : ∃ s, σ = s + 1 := ⟨σ - 1, by omega⟩
      have r := lab_rng (t := t) (s := s) (by omega)
      have hst : s ≠ t := by omega
      have hbm : b < mm s := by unfold mm; omega
      have e : mm s * (lab s t + mm s) = mm s * lab s t + mm s * mm s := by ring
      have e' : mm s * (lab s t + 1) = mm s * lab s t + mm s := by ring
      have := sq3 s
      refine ⟨_, Or.inr (Or.inr (Or.inr (Or.inr ⟨s, by omega, _, by linarith, le_rfl, rfl⟩))),
        arc_Pend (pv_s (by omega) hb hbt), ?_⟩
      rw [key_row hst hb hbm r.1 r.2]
      apply lex_of; simp only [keyF]; left; push_cast; omega
    · have hσ' : σ = t + 1 := by omega
      subst hσ'
      have hc : conn t a b (mm t * t + b) (mm t * t + MM t - 1) := by
        have hme : mm t = (t : ℤ) + 3 := rfl
        have hP := P_nonneg t
        have hM := MM_eq t
        unfold conn; right; right; right; exact ⟨rfl, by omega, le_rfl⟩
      have hcx := conn_xrange hb hab ha hc
      refine ⟨_, Or.inr (Or.inr (Or.inl ⟨_, _, hc, rfl⟩)), ?_, ?_⟩
      · rw [← R_eq ht b]; exact arc_Pend (pv_s le_rfl hb hbt)
      · rw [key_conn hcx.1 hcx.2]
        apply lex_of; simp only [keyF]; left; push_cast; omega
  · -- row
    have r := lab_rng (t := t) (s := s) (by omega)
    have hst : s ≠ t := by omega
    have hbm : b < mm s := by unfold mm; omega
    rcases lt_or_eq_of_le hy1 with h | h
    · have hA := arc_right (s := s) (x := mm s * lab s t + b) (y := y - 1)
        (row_band (mm_pos s) hb hbm (by linarith) (by linarith))
        (by rw [sub_add_cancel]; exact row_band (mm_pos s) hb hbm hy1 hy2)
      rw [sub_add_cancel] at hA
      refine ⟨_, Or.inr (Or.inr (Or.inr (Or.inr ⟨s, hs, y - 1, by linarith, by linarith, rfl⟩))),
        hA, ?_⟩
      rw [key_row hst hb hbm r.1 r.2, key_row hst hb hbm r.1 r.2]
      apply lex_of; right; constructor <;> simp
    · subst h
      refine ⟨.port s true t b, Or.inr (Or.inr (Or.inr (Or.inl ⟨s, hs, rfl⟩))),
        arc_Pstart (pv_s (by omega) hb hbt), ?_⟩
      rw [key_row hst hb hbm r.1 r.2]
      apply lex_of; simp only [keyF]; left; omega

theorem vtx_ne_port {s σ : ℕ} {x y i a : ℤ} {b : Bool} : vtx s x y ≠ .port σ b i a := by
  unfold vtx; simp

theorem vtx_strip {s s' : ℕ} {x y x' y' : ℤ} (h : vtx s x y = vtx s' x' y') : s = s' := by
  unfold vtx at h; simp only [Vx.grid.injEq] at h; exact h.1

theorem row_r {s t : ℕ} {b : ℤ} (hts : t ≤ s) (hb : 0 ≤ b) (hbm : b < mm s) :
    (mm s * lab s t + b) % MM s = mm s * lab s t + b := by
  have r := lab_rng (t := t) (s := s) hts
  have hm := mm_pos s
  apply emod_self_of (by nlinarith)
  unfold MM
  nlinarith

theorem conn_yrange {t : ℕ} {a b x y : ℤ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = t)
    (h : conn t a b x y) : mm t * t + a ≤ y ∧ y ≤ mm t * t + MM t - 1 := by
  have hme : mm t = (t : ℤ) + 3 := rfl
  have hP := P_nonneg t
  have hM := MM_eq t
  rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ <;> omega

theorem conn_disj {t : ℕ} {a b a' b' x y : ℤ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = t)
    (ha' : 0 ≤ a') (hb' : 0 ≤ b') (hab' : a' + b' = t)
    (h : conn t a b x y) (h' : conn t a' b' x y) : a = a' := by
  have hme : mm t = (t : ℤ) + 3 := rfl
  have hP := P_nonneg t
  have hM := MM_eq t
  rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ <;>
  rcases h' with ⟨g1, g2, g3⟩ | ⟨g1, g2, g3⟩ | ⟨g1, g2, g3⟩ | ⟨g1, g2, g3⟩ <;> omega

theorem SS_disj {t : ℕ} {a b a' b' : ℤ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = t)
    (ha' : 0 ≤ a') (hb' : 0 ≤ b') (hab' : a' + b' = t) {v : Vx}
    (h : SS t a b v) (h' : SS t a' b' v) : a = a' := by
  have hM : ∀ s : ℕ, t ≤ s → (t : ℤ) < MM s := fun s hs => by
    have := sq3 s; unfold MM; unfold mm at *; omega
  rcases h with ⟨σ, hσ, rfl⟩ | ⟨s, hs, x, hx1, hx2, rfl⟩ | ⟨x, y, hc, rfl⟩ | ⟨σ, hσ, rfl⟩ |
    ⟨s, hs, y, hy1, hy2, rfl⟩ <;>
  rcases h' with ⟨σ', hσ', h2⟩ | ⟨s', hs', x', hx1', hx2', h2⟩ | ⟨x', y', hc', h2⟩ |
    ⟨σ', hσ', h2⟩ | ⟨s', hs', y', hy1', hy2', h2⟩
  -- port / port
  · simp only [Vx.port.injEq] at h2; exact h2.2.2.2
  · exact absurd h2.symm vtx_ne_port
  · exact absurd h2.symm vtx_ne_port
  · simp at h2
  · exact absurd h2.symm vtx_ne_port
  -- column
  · exact absurd h2 vtx_ne_port
  · have := vtx_strip h2
    subst this
    obtain ⟨w, -, hw2⟩ := vtx_eq h2
    have := small_mul (MM_pos s) ha (by linarith [hM s (by omega)]) ha'
      (by linarith [hM s (by omega)]) (w := -w) (by linarith)
    have : w = 0 := by omega
    subst this
    linarith
  · have := vtx_strip h2; omega
  · exact absurd h2 vtx_ne_port
  · have := vtx_strip h2
    subst this
    have hbm : b' < mm s := by unfold mm; omega
    unfold vtx at h2
    simp only [Vx.grid.injEq] at h2
    exfalso
    apply col_not_row (mm_pos s) hb' hbm hx1 hx2
    have := row_r (t := t) (s := s) (by omega) hb' hbm
    unfold MM at this h2
    rw [h2.2.1, this]
  -- connection
  · exact absurd h2 vtx_ne_port
  · have := vtx_strip h2; omega
  · obtain ⟨w, hw1, hw2⟩ := vtx_eq h2
    have y1 := conn_yrange ha hb hab hc
    have y2 := conn_yrange ha' hb' hab' hc'
    have hMp := MM_pos t
    have : w = 0 := by
      have c1 : MM t * w < MM t * 1 := by linarith
      have c2 : MM t * (-1) < MM t * w := by linarith
      have := lt_of_mul_lt' hMp c1
      have := lt_of_mul_lt' hMp c2
      omega
    subst this
    simp only [mul_zero, add_zero] at hw1 hw2
    subst hw1 hw2
    exact conn_disj ha hb hab ha' hb' hab' hc hc'
  · exact absurd h2 vtx_ne_port
  · have := vtx_strip h2; omega
  -- P port
  · simp at h2
  · exact absurd h2.symm vtx_ne_port
  · exact absurd h2.symm vtx_ne_port
  · simp only [Vx.port.injEq] at h2; omega
  · exact absurd h2.symm vtx_ne_port
  -- row
  · exact absurd h2 vtx_ne_port
  · have := vtx_strip h2
    subst this
    have hbm : b < mm s := by unfold mm; omega
    unfold vtx at h2
    simp only [Vx.grid.injEq] at h2
    exfalso
    apply col_not_row (mm_pos s) hb hbm hx1' hx2'
    have := row_r (t := t) (s := s) (by omega) hb hbm
    unfold MM at this h2
    rw [← h2.2.1, this]
  · have := vtx_strip h2; omega
  · exact absurd h2 vtx_ne_port
  · have := vtx_strip h2
    subst this
    have hbm : b < mm s := by unfold mm; omega
    have hbm' : b' < mm s := by unfold mm; omega
    unfold vtx at h2
    simp only [Vx.grid.injEq] at h2
    rw [row_r (t := t) (s := s) (by omega) hb hbm,
      row_r (t := t) (s := s) (by omega) hb' hbm'] at h2
    omega

theorem n_rays (n : ℕ) : ∃ F : Fin n → ℤ → Vx,
    (∀ j, Function.Injective (F j) ∧ ∀ k, Arc (F j k) (F j (k + 1))) ∧
      ∀ j j', j ≠ j' → ∀ k k', F j k ≠ F j' k' := by
  have ht : (2 * n) % 2 = 0 := by omega
  have ex : ∀ j : Fin n, ∃ f : ℤ → Vx, (∀ k, SS (2 * n) j ((2 * n : ℕ) - (j : ℤ)) (f k)) ∧
      Function.Injective f ∧ ∀ k, Arc (f k) (f (k + 1)) := by
    intro j
    have hj := j.2
    exact double_ray_of _ (keyF (2 * n) ((2 * n : ℕ) - (j : ℤ))) (.port (2 * n + 1) false (2 * n) j)
      (Or.inl ⟨2 * n + 1, le_rfl, rfl⟩)
      (SS_succ ht (by omega) (by push_cast; omega) (by ring))
      (SS_pred ht (by omega) (by push_cast; omega) (by ring))
  choose F hF using ex
  refine ⟨F, fun j => ⟨(hF j).2.1, (hF j).2.2⟩, ?_⟩
  intro j j' hne k k' heq
  have h1 := (hF j).1 k
  have h2 := (hF j').1 k'
  rw [heq] at h1
  have hj := j.2
  have hj' := j'.2
  have := SS_disj (by omega) (by push_cast; omega) (by ring) (by omega) (by push_cast; omega)
    (by ring) h1 h2
  exact hne (Fin.ext (by omega))

end BRG

open Boundless.Problems.Curated.ConsistentlyOrientedDoubleRayUbiquity in
theorem BR.solution : ¬ Boundless.Problems.Curated.ConsistentlyOrientedDoubleRayUbiquity.Goal := by
  intro hG
  let D : Digraph := ⟨BRG.Vx, BRG.Arc, BRG.arc_irrefl⟩
  have hn : ∀ n, HasNDisjointDoubleRays D n := by
    intro n
    obtain ⟨F, hF1, hF2⟩ := BRG.n_rays n
    exact ⟨F, fun j => ⟨(hF1 j).1, (hF1 j).2⟩, fun j j' h a b => hF2 j j' h a b⟩
  obtain ⟨F, hF1, hF2⟩ := hG D hn
  exact BRG.no_inf F (fun n => (hF1 n).2) (fun n => (hF1 n).1) hF2
