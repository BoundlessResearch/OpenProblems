/-
Proof of `Boundless.Problems.Curated.SimonyiSandglass.Upper`:
for every `n` and every recovering pair `(𝒜, ℬ)` of families of subsets of `Fin n`,
`|𝒜| · |ℬ| ≤ (22543 / 10000)^n`.

Formalization following:
- R. Holzman and J. Körner, "Cancellative pairs of families of sets",
  European Journal of Combinatorics 16 (1995), 263-266.
- B. Janzer, "A new upper bound for cancellative pairs", arXiv:1708.02833 (2017).
- D. Soltész, "New bounds on Simonyi's conjecture", European Journal of Combinatorics 70 (2018),
  251-267 (the reduction to uniform pairs).
- A. Mond, V. Souza, and L. Versteegen, "The sandglass conjecture beyond cancellative pairs",
  arXiv:2508.21819 (2025).
-/
import Boundless.Problems.Curated.SimonyiSandglass
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

namespace MathCoComb0097Upper

open Finset BigOperators
open Boundless.Problems.Curated.SimonyiSandglass

/-! ### Part 1: Certified integer `Real.log` engine and binary entropy in nats -/

private def S : ℤ := 100000000

private def divCeil (a b : ℤ) : ℤ := -((-a) / b)

private lemma divFloor_le (a : ℤ) {b : ℤ} (hb : 0 < b) :
    ((a / b : ℤ) : ℝ) ≤ (a : ℝ) / (b : ℝ) := by
  have hmod : 0 ≤ a % b := Int.emod_nonneg a (ne_of_gt hb)
  have hdiv : a % b + b * (a / b) = a := Int.emod_add_mul_ediv a b
  have hbR : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  rw [le_div_iff₀ hbR]
  have hZ : b * (a / b) ≤ a := by omega
  have hR : (b : ℝ) * ((a / b : ℤ) : ℝ) ≤ (a : ℝ) := by exact_mod_cast hZ
  linarith

private lemma le_divCeil (a : ℤ) {b : ℤ} (hb : 0 < b) :
    (a : ℝ) / (b : ℝ) ≤ ((divCeil a b : ℤ) : ℝ) := by
  have h := divFloor_le (-a) hb
  dsimp [divCeil]
  push_cast at h ⊢
  rw [neg_div] at h
  linarith

private lemma artanh2_bounds {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    2 * (t + t ^ 3 / 3) ≤ Real.log ((1 + t) / (1 - t)) ∧
    Real.log ((1 + t) / (1 - t)) ≤ 2 * (t + t ^ 3 / 3) + 2 * t ^ 5 / (5 * (1 - t ^ 2)) := by
  have hderiv_log : ∀ x ∈ Set.Icc (0 : ℝ) t,
      HasDerivAt (fun u => Real.log ((1 + u) / (1 - u))) (2 / (1 - x ^ 2)) x := by
    intro x hx
    have hx1 : 0 < 1 + x := by linarith [hx.1]
    have hx2 : 0 < 1 - x := by linarith [hx.2]
    have h1 : HasDerivAt (fun u => Real.log (1 + u)) (1 / (1 + x)) x := by
      have := (hasDerivAt_id x).const_add 1
      simpa using this.log (ne_of_gt hx1)
    have h2 : HasDerivAt (fun u => Real.log (1 - u)) (-1 / (1 - x)) x := by
      have := (hasDerivAt_id x).const_sub 1
      simpa using this.log (ne_of_gt hx2)
    have hsub := h1.sub h2
    have hval : 1 / (1 + x) - -1 / (1 - x) = 2 / (1 - x ^ 2) := by
      have h12 : 1 - x ^ 2 ≠ 0 := by nlinarith
      field_simp [ne_of_gt hx1, ne_of_gt hx2, h12]
      ring
    rw [hval] at hsub
    refine hsub.congr_of_eventuallyEq ?_
    have hopen : Set.Ioo (-1 : ℝ) 1 ∈ nhds x :=
      Ioo_mem_nhds (by linarith [hx.1]) (by linarith [hx.2])
    filter_upwards [hopen] with u hu
    exact Real.log_div (by linarith [hu.1]) (by linarith [hu.2])
  constructor
  · let f : ℝ → ℝ := fun u => Real.log ((1 + u) / (1 - u)) - 2 * (u + u ^ 3 / 3)
    have hdf : ∀ x ∈ Set.Icc (0 : ℝ) t,
        HasDerivAt f (2 * x ^ 4 / (1 - x ^ 2)) x := by
      intro x hx
      have hpoly : HasDerivAt (fun u : ℝ => 2 * (u + u ^ 3 / 3)) (2 + 2 * x ^ 2) x := by
        have h3 : HasDerivAt (fun u : ℝ => u ^ 3 / 3) (x ^ 2) x := by
          have := (hasDerivAt_pow 3 x).div_const 3
          exact this.congr_deriv (by ring)
        have hadd : HasDerivAt (fun u : ℝ => u + u ^ 3 / 3) (1 + x ^ 2) x :=
          (hasDerivAt_id' x).add h3
        exact (hadd.const_mul 2).congr_deriv (by ring)
      have hs := (hderiv_log x hx).sub hpoly
      refine hs.congr_deriv ?_
      have hne : 1 - x ^ 2 ≠ 0 := by nlinarith [hx.1, hx.2]
      field_simp [hne]; ring
    have hcont : ContinuousOn f (Set.Icc 0 t) :=
      fun x hx => (hdf x hx).continuousAt.continuousWithinAt
    have hmono : MonotoneOn f (Set.Icc 0 t) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 t) hcont ?_ ?_
      · intro x hx
        exact (hdf x (interior_subset hx)).differentiableAt.differentiableWithinAt
      · intro x hx
        have hxm := interior_subset hx
        rw [(hdf x hxm).deriv]
        have hden : 0 < 1 - x ^ 2 := by nlinarith [hxm.1, hxm.2]
        positivity
    have hf0 : f 0 = 0 := by simp [f]
    have hle := hmono (Set.left_mem_Icc.mpr ht0) (Set.right_mem_Icc.mpr ht0) ht0
    rw [hf0] at hle
    dsimp [f] at hle; linarith
  · let c := 1 - t ^ 2
    have hc : 0 < c := by dsimp [c]; nlinarith
    let g : ℝ → ℝ := fun u =>
      2 * (u + u ^ 3 / 3) + 2 * u ^ 5 / (5 * c) - Real.log ((1 + u) / (1 - u))
    have hdg : ∀ x ∈ Set.Icc (0 : ℝ) t,
        HasDerivAt g (2 * x ^ 4 / c - 2 * x ^ 4 / (1 - x ^ 2)) x := by
      intro x hx
      have hpoly : HasDerivAt (fun u : ℝ => 2 * (u + u ^ 3 / 3) + 2 * u ^ 5 / (5 * c))
          (2 + 2 * x ^ 2 + 2 * x ^ 4 / c) x := by
        have h3 : HasDerivAt (fun u : ℝ => u ^ 3 / 3) (x ^ 2) x :=
          ((hasDerivAt_pow 3 x).div_const 3).congr_deriv (by ring)
        have h5 : HasDerivAt (fun u : ℝ => 2 * u ^ 5 / (5 * c)) (2 * x ^ 4 / c) x :=
          (((hasDerivAt_pow 5 x).const_mul 2).div_const (5 * c)).congr_deriv
            (by field_simp [ne_of_gt hc]; ring)
        have hadd : HasDerivAt (fun u : ℝ => u + u ^ 3 / 3) (1 + x ^ 2) x :=
          (hasDerivAt_id' x).add h3
        exact ((hadd.const_mul 2).add h5).congr_deriv (by ring)
      have hs := hpoly.sub (hderiv_log x hx)
      refine hs.congr_deriv ?_
      have hne : 1 - x ^ 2 ≠ 0 := by nlinarith [hx.1, hx.2]
      field_simp [ne_of_gt hc, hne]; ring
    have hcont : ContinuousOn g (Set.Icc 0 t) :=
      fun x hx => (hdg x hx).continuousAt.continuousWithinAt
    have hmono : MonotoneOn g (Set.Icc 0 t) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 t) hcont ?_ ?_
      · intro x hx
        exact (hdg x (interior_subset hx)).differentiableAt.differentiableWithinAt
      · intro x hx
        have hxm := interior_subset hx
        rw [(hdg x hxm).deriv]
        have hden : 0 < 1 - x ^ 2 := by nlinarith [hxm.1, hxm.2]
        have hcle : c ≤ 1 - x ^ 2 := by dsimp [c]; nlinarith [hxm.1, hxm.2]
        have hfrac : 2 * x ^ 4 / (1 - x ^ 2) ≤ 2 * x ^ 4 / c :=
          div_le_div_of_nonneg_left (by positivity) hc hcle
        linarith
    have hg0 : g 0 = 0 := by simp [g]
    have hle := hmono (Set.left_mem_Icc.mpr ht0) (Set.right_mem_Icc.mpr ht0) ht0
    rw [hg0] at hle
    dsimp [g, c] at hle; linarith

private def lnRatio2Lo (p q : ℤ) : ℤ :=
  (2 * S * p) / q + (2 * S * (p * p * p)) / (3 * (q * q * q))

private def lnRatio2Hi (p q : ℤ) : ℤ :=
  divCeil (2 * S * p) q + divCeil (2 * S * (p * p * p)) (3 * (q * q * q)) + 2

private lemma lnRatio2_sound {a b : ℕ} (hb : 0 < b) (hab : b ≤ a) (h32 : 32 * (a - b) ≤ a + b) :
    let p : ℤ := (a : ℤ) - (b : ℤ)
    let q : ℤ := (a : ℤ) + (b : ℤ)
    ((lnRatio2Lo p q : ℤ) : ℝ) / (S : ℝ) ≤ Real.log ((a : ℝ) / (b : ℝ)) ∧
    Real.log ((a : ℝ) / (b : ℝ)) ≤ ((lnRatio2Hi p q : ℤ) : ℝ) / (S : ℝ) := by
  intro p q
  have hbR : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  have haR : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (lt_of_lt_of_le hb hab)
  have hq_pos : (0 : ℤ) < q := by dsimp [q]; omega
  have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq_pos
  have hp_nn : (0 : ℤ) ≤ p := by dsimp [p]; omega
  have hpR : (0 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_nn
  let t : ℝ := (p : ℝ) / (q : ℝ)
  have ht0 : 0 ≤ t := div_nonneg hpR (le_of_lt hqR)
  have h32R : 32 * (p : ℝ) ≤ (q : ℝ) := by
    have h32Z : 32 * p ≤ q := by dsimp [p, q]; omega
    exact_mod_cast h32Z
  have ht32 : t ≤ 1 / 32 := by
    dsimp [t]; rw [div_le_div_iff₀ hqR (by norm_num : (0 : ℝ) < 32)]; linarith
  have ht1 : t < 1 := by linarith
  have hratio : (1 + t) / (1 - t) = (a : ℝ) / (b : ℝ) := by
    have hqm : (q : ℝ) - (p : ℝ) = 2 * (b : ℝ) := by dsimp [p, q]; push_cast; ring
    have hqp : (q : ℝ) + (p : ℝ) = 2 * (a : ℝ) := by dsimp [p, q]; push_cast; ring
    dsimp [t]
    have h1t : 1 - (p : ℝ) / (q : ℝ) = 2 * (b : ℝ) / (q : ℝ) := by
      field_simp [ne_of_gt hqR]; linarith
    have h1p : 1 + (p : ℝ) / (q : ℝ) = 2 * (a : ℝ) / (q : ℝ) := by
      field_simp [ne_of_gt hqR]; linarith
    rw [h1p, h1t]
    field_simp [ne_of_gt hqR, ne_of_gt hbR]
  have ⟨hlo, hhi⟩ := artanh2_bounds ht0 ht1
  rw [hratio] at hlo hhi
  have hS : (0 : ℝ) < (S : ℝ) := by dsimp [S]; norm_num
  have hq3_pos : (0 : ℤ) < 3 * (q * q * q) := by positivity
  have h1lo := divFloor_le (2 * S * p) hq_pos
  have h2lo := divFloor_le (2 * S * (p * p * p)) hq3_pos
  have h1hi := le_divCeil (2 * S * p) hq_pos
  have h2hi := le_divCeil (2 * S * (p * p * p)) hq3_pos
  constructor
  · dsimp [lnRatio2Lo]
    rw [div_le_iff₀ hS]
    push_cast at h1lo h2lo ⊢
    have hterm : 2 * (t + t ^ 3 / 3) * (S : ℝ) =
        2 * (S : ℝ) * (p : ℝ) / (q : ℝ) +
        2 * (S : ℝ) * ((p : ℝ) * (p : ℝ) * (p : ℝ)) / (3 * ((q : ℝ) * (q : ℝ) * (q : ℝ))) := by
      dsimp [t]; field_simp [ne_of_gt hqR]
    nlinarith
  · dsimp [lnRatio2Hi]
    rw [le_div_iff₀ hS]
    push_cast at h1hi h2hi ⊢
    have hrem : 2 * t ^ 5 / (5 * (1 - t ^ 2)) * (S : ℝ) ≤ 2 := by
      have hden : (5 : ℝ) * (1 - (1 / 32 : ℝ) ^ 2) ≤ 5 * (1 - t ^ 2) := by nlinarith
      have hden0 : (0 : ℝ) < 5 * (1 - (1 / 32 : ℝ) ^ 2) := by norm_num
      have hnum : t ^ 5 ≤ (1 / 32 : ℝ) ^ 5 := pow_le_pow_left₀ ht0 ht32 5
      have hfrac : 2 * t ^ 5 / (5 * (1 - t ^ 2)) ≤
          2 * (1 / 32 : ℝ) ^ 5 / (5 * (1 - (1 / 32 : ℝ) ^ 2)) := by
        calc 2 * t ^ 5 / (5 * (1 - t ^ 2))
            ≤ 2 * (1 / 32 : ℝ) ^ 5 / (5 * (1 - t ^ 2)) := by
              gcongr
          _ ≤ 2 * (1 / 32 : ℝ) ^ 5 / (5 * (1 - (1 / 32 : ℝ) ^ 2)) :=
              div_le_div_of_nonneg_left (by positivity) hden0 hden
      have hconst : 2 * (1 / 32 : ℝ) ^ 5 / (5 * (1 - (1 / 32 : ℝ) ^ 2)) * (S : ℝ) ≤ 2 := by
        dsimp [S]; norm_num
      nlinarith
    have hterm : 2 * (t + t ^ 3 / 3) * (S : ℝ) =
        2 * (S : ℝ) * (p : ℝ) / (q : ℝ) +
        2 * (S : ℝ) * ((p : ℝ) * (p : ℝ) * (p : ℝ)) / (3 * ((q : ℝ) * (q : ℝ) * (q : ℝ))) := by
      dsimp [t]; field_simp [ne_of_gt hqR]
    nlinarith

private def lnTabLo : ℕ → ℤ
  | 0 => 0
  | k + 1 => lnTabLo k + lnRatio2Lo 1 (33 + 2 * (k : ℤ))

private def lnTabHi : ℕ → ℤ
  | 0 => 0
  | k + 1 => lnTabHi k + lnRatio2Hi 1 (33 + 2 * (k : ℤ))

private lemma lnTab_sound (k : ℕ) :
    ((lnTabLo k : ℤ) : ℝ) / (S : ℝ) ≤ Real.log (((16 + k : ℕ) : ℝ) / 16) ∧
    Real.log (((16 + k : ℕ) : ℝ) / 16) ≤ ((lnTabHi k : ℤ) : ℝ) / (S : ℝ) := by
  induction k with
  | zero => simp [lnTabLo, lnTabHi]
  | succ k ih =>
    have hstep := lnRatio2_sound (a := 16 + (k + 1)) (b := 16 + k) (by omega) (by omega) (by omega)
    have hp : ((16 + (k + 1) : ℕ) : ℤ) - ((16 + k : ℕ) : ℤ) = 1 := by omega
    have hq : ((16 + (k + 1) : ℕ) : ℤ) + ((16 + k : ℕ) : ℤ) = 33 + 2 * (k : ℤ) := by omega
    dsimp only at hstep
    rw [hp, hq] at hstep
    have hlog : Real.log (((16 + (k + 1) : ℕ) : ℝ) / 16) =
        Real.log (((16 + k : ℕ) : ℝ) / 16) +
        Real.log (((16 + (k + 1) : ℕ) : ℝ) / ((16 + k : ℕ) : ℝ)) := by
      rw [← Real.log_mul (by positivity) (by positivity)]
      congr 1
      have hne : ((16 + k : ℕ) : ℝ) ≠ 0 := by positivity
      field_simp [hne]
    rw [hlog]
    simp only [lnTabLo, lnTabHi, Int.cast_add, add_div]
    exact ⟨add_le_add ih.1 hstep.1, add_le_add ih.2 hstep.2⟩

private def ln2Lo : ℤ := lnTabLo 16
private def ln2Hi : ℤ := lnTabHi 16

private lemma ln2_sound :
    ((ln2Lo : ℤ) : ℝ) / (S : ℝ) ≤ Real.log 2 ∧
    Real.log 2 ≤ ((ln2Hi : ℤ) : ℝ) / (S : ℝ) := by
  have h := lnTab_sound 16
  have h2 : (((16 + 16 : ℕ) : ℝ) / 16) = (2 : ℝ) := by norm_num
  rw [h2] at h
  exact h

private def scaleUp : ℕ → ℕ → ℕ → ℤ → ℕ × ℕ × ℤ
  | 0, a, b, e => (a, b, e)
  | fuel + 1, a, b, e => if a ≥ 2 * b then scaleUp fuel a (2 * b) (e + 1) else (a, b, e)

private def scaleDown : ℕ → ℕ → ℕ → ℤ → ℕ × ℕ × ℤ
  | 0, a, b, e => (a, b, e)
  | fuel + 1, a, b, e => if a < b then scaleDown fuel (2 * a) b (e - 1) else (a, b, e)

private lemma scaleUp_sound (fuel a b : ℕ) (e : ℤ) (ha : 0 < a) (hb : 0 < b) :
    let r := scaleUp fuel a b e
    0 < r.1 ∧ 0 < r.2.1 ∧
    Real.log ((a : ℝ) / (b : ℝ)) + (e : ℝ) * Real.log 2 =
      Real.log ((r.1 : ℝ) / (r.2.1 : ℝ)) + (r.2.2 : ℝ) * Real.log 2 := by
  induction fuel generalizing a b e with
  | zero => exact ⟨ha, hb, rfl⟩
  | succ fuel ih =>
    dsimp only [scaleUp]
    split_ifs with h
    · have hb2 : 0 < 2 * b := by omega
      have hrec := ih a (2 * b) (e + 1) ha hb2
      refine ⟨hrec.1, hrec.2.1, ?_⟩
      rw [← hrec.2.2]
      have hlog : Real.log ((a : ℝ) / ((2 * b : ℕ) : ℝ)) =
          Real.log ((a : ℝ) / (b : ℝ)) - Real.log 2 := by
        have heq : (a : ℝ) / ((2 * b : ℕ) : ℝ) = ((a : ℝ) / (b : ℝ)) / 2 := by push_cast; ring
        rw [heq, Real.log_div (by positivity) (by norm_num)]
      rw [hlog, Int.cast_add, Int.cast_one]; ring
    · exact ⟨ha, hb, rfl⟩

private lemma scaleDown_sound (fuel a b : ℕ) (e : ℤ) (ha : 0 < a) (hb : 0 < b) :
    let r := scaleDown fuel a b e
    0 < r.1 ∧ 0 < r.2.1 ∧
    Real.log ((a : ℝ) / (b : ℝ)) + (e : ℝ) * Real.log 2 =
      Real.log ((r.1 : ℝ) / (r.2.1 : ℝ)) + (r.2.2 : ℝ) * Real.log 2 := by
  induction fuel generalizing a b e with
  | zero => exact ⟨ha, hb, rfl⟩
  | succ fuel ih =>
    dsimp only [scaleDown]
    split_ifs with h
    · have ha2 : 0 < 2 * a := by omega
      have hrec := ih (2 * a) b (e - 1) ha2 hb
      refine ⟨hrec.1, hrec.2.1, ?_⟩
      rw [← hrec.2.2]
      have hlog : Real.log (((2 * a : ℕ) : ℝ) / (b : ℝ)) =
          Real.log ((a : ℝ) / (b : ℝ)) + Real.log 2 := by
        rw [Nat.cast_mul, Nat.cast_ofNat, mul_div_assoc,
          Real.log_mul (by norm_num) (by positivity)]
        ring
      rw [hlog, Int.cast_sub, Int.cast_one]; ring
    · exact ⟨ha, hb, rfl⟩

private def lnFastBounds (num den : ℕ) : ℤ × ℤ × Bool :=
  if num == 0 || den == 0 then (0, 0, false)
  else
    let r1 := scaleUp 48 num den 0
    let r2 := scaleDown 48 r1.1 r1.2.1 r1.2.2
    let a := r2.1
    let b := r2.2.1
    let e := r2.2.2
    if b == 0 || a < b || a ≥ 2 * b then (0, 0, false)
    else
      let k := (16 * a) / b - 16
      let ap := 16 * a
      let bp := (16 + k) * b
      let p : ℤ := (ap : ℤ) - (bp : ℤ)
      let q : ℤ := (ap : ℤ) + (bp : ℤ)
      let loY := lnRatio2Lo p q
      let hiY := lnRatio2Hi p q
      let loE := if e ≥ 0 then e * ln2Lo else e * ln2Hi
      let hiE := if e ≥ 0 then e * ln2Hi else e * ln2Lo
      (lnTabLo k + loY + loE, lnTabHi k + hiY + hiE, true)

private lemma lnFastBounds_sound (num den : ℕ)
    (hok : (lnFastBounds num den).2.2 = true) :
    0 < num ∧ 0 < den ∧
    ((lnFastBounds num den).1 : ℝ) / (S : ℝ) ≤ Real.log ((num : ℝ) / (den : ℝ)) ∧
    Real.log ((num : ℝ) / (den : ℝ)) ≤ ((lnFastBounds num den).2.1 : ℝ) / (S : ℝ) := by
  unfold lnFastBounds at hok ⊢
  have h0 : ¬((num == 0 || den == 0) = true) := by
    intro h; simp only [h, ite_true] at hok; cases hok
  simp only [h0] at hok ⊢
  have hnum : 0 < num := by
    by_contra h; push Not at h
    have : num = 0 := by omega
    simp [this] at h0
  have hden : 0 < den := by
    by_contra h; push Not at h
    have : den = 0 := by omega
    simp [this] at h0
  set r1 := scaleUp 48 num den 0
  set r2 := scaleDown 48 r1.1 r1.2.1 r1.2.2
  set a := r2.1
  set b := r2.2.1
  set e := r2.2.2
  have hbad : ¬((b == 0 || decide (a < b) || decide (a ≥ 2 * b)) = true) := by
    intro h; simp only [h, ite_true] at hok; cases hok
  simp only [hbad] at hok ⊢
  · have h1 := scaleUp_sound 48 num den 0 hnum hden
    have h2 := scaleDown_sound 48 r1.1 r1.2.1 r1.2.2 h1.1 h1.2.1
    have hlog_eq : Real.log ((num : ℝ) / (den : ℝ)) =
        Real.log ((a : ℝ) / (b : ℝ)) + (e : ℝ) * Real.log 2 := by
      have ha1 := h1.2.2
      have ha2 := h2.2.2
      simp only [Int.cast_zero, zero_mul, add_zero] at ha1
      linarith
    have hb_pos : 0 < b := h2.2.1
    have hba : b ≤ a := by
      by_contra h; push Not at h
      have : (b == 0 || decide (a < b) || decide (a ≥ 2 * b)) = true := by simp [h]
      exact hbad this
    have ha2b : a < 2 * b := by
      by_contra h; push Not at h
      have : (b == 0 || decide (a < b) || decide (a ≥ 2 * b)) = true := by simp [h]
      exact hbad this
    set k := (16 * a) / b - 16
    have hk_le : 16 * b ≤ 16 * a := by omega
    have hq_ge : 16 ≤ (16 * a) / b := by
      rw [Nat.le_div_iff_mul_le hb_pos]; omega
    have hq_lt : (16 * a) / b < 32 := by
      rw [Nat.div_lt_iff_lt_mul hb_pos]; omega
    have hk_ge_mul : (16 + k) * b ≤ 16 * a := by
      have h16k : 16 + k = (16 * a) / b := by omega
      rw [h16k]
      exact Nat.div_mul_le_self (16 * a) b
    have hk_lt_mul : 16 * a < (16 + k + 1) * b := by
      have h16k : 16 + k = (16 * a) / b := by omega
      rw [h16k]
      have := Nat.lt_mul_div_succ (16 * a) hb_pos
      nlinarith
    set ap := 16 * a
    set bp := (16 + k) * b
    have hbp_pos : 0 < bp := by dsimp [bp]; positivity
    have h32 : 32 * (ap - bp) ≤ ap + bp := by
      have hdiff : ap - bp < b := by
        have hstep : (16 + k + 1) * b = (16 + k) * b + b := by ring
        dsimp [ap, bp]; omega
      have hsum : 32 * b ≤ ap + bp := by dsimp [ap, bp]; nlinarith
      omega
    have hrat := lnRatio2_sound hbp_pos hk_ge_mul h32
    have htab := lnTab_sound k
    have hap_pos : 0 < ap := lt_of_lt_of_le hbp_pos hk_ge_mul
    have hsplit : Real.log ((a : ℝ) / (b : ℝ)) =
        Real.log (((16 + k : ℕ) : ℝ) / 16) + Real.log ((ap : ℝ) / (bp : ℝ)) := by
      have hapR : (0 : ℝ) < (ap : ℝ) := by exact_mod_cast hap_pos
      have hbpR : (0 : ℝ) < (bp : ℝ) := by exact_mod_cast hbp_pos
      rw [← Real.log_mul (by positivity) (ne_of_gt (div_pos hapR hbpR))]
      congr 1
      dsimp [ap, bp]
      push_cast
      have hbR : (b : ℝ) ≠ 0 := ne_of_gt (by exact_mod_cast hb_pos)
      have hkR : (16 + (k : ℝ)) ≠ 0 := by positivity
      field_simp [hbR, hkR]
    have hS : (0 : ℝ) < (S : ℝ) := by dsimp [S]; norm_num
    have h2b := ln2_sound
    have he_lo : ((if e ≥ 0 then e * ln2Lo else e * ln2Hi : ℤ) : ℝ) / (S : ℝ) ≤
        (e : ℝ) * Real.log 2 := by
      split_ifs with he
      · have heR : (0 : ℝ) ≤ (e : ℝ) := by exact_mod_cast he
        push_cast; rw [mul_div_assoc]
        exact mul_le_mul_of_nonneg_left h2b.1 heR
      · have heR : (e : ℝ) ≤ 0 := by
          have : e ≤ 0 := by omega
          exact_mod_cast this
        push_cast; rw [mul_div_assoc]
        exact mul_le_mul_of_nonpos_left h2b.2 heR
    have he_hi : (e : ℝ) * Real.log 2 ≤
        ((if e ≥ 0 then e * ln2Hi else e * ln2Lo : ℤ) : ℝ) / (S : ℝ) := by
      split_ifs with he
      · have heR : (0 : ℝ) ≤ (e : ℝ) := by exact_mod_cast he
        push_cast; rw [mul_div_assoc]
        exact mul_le_mul_of_nonneg_left h2b.2 heR
      · have heR : (e : ℝ) ≤ 0 := by
          have : e ≤ 0 := by omega
          exact_mod_cast this
        push_cast; rw [mul_div_assoc]
        exact mul_le_mul_of_nonpos_left h2b.1 heR
    refine ⟨hnum, hden, ?_, ?_⟩
    · rw [hlog_eq, hsplit]
      change (((lnTabLo k + lnRatio2Lo ((ap : ℤ) - (bp : ℤ)) ((ap : ℤ) + (bp : ℤ)) +
          (if e ≥ 0 then e * ln2Lo else e * ln2Hi) : ℤ) : ℝ) / (S : ℝ)) ≤ _
      rw [Int.cast_add, Int.cast_add, add_div, add_div]
      linarith [htab.1, hrat.1, he_lo]
    · rw [hlog_eq, hsplit]
      change _ ≤ (((lnTabHi k + lnRatio2Hi ((ap : ℤ) - (bp : ℤ)) ((ap : ℤ) + (bp : ℤ)) +
          (if e ≥ 0 then e * ln2Hi else e * ln2Lo) : ℤ) : ℝ) / (S : ℝ))
      rw [Int.cast_add, Int.cast_add, add_div, add_div]
      linarith [htab.2, hrat.2, he_hi]

/-- Binary entropy in nats (`Real.log 0 = 0` makes `H 0 = H 1 = 0`). -/
private noncomputable def H (x : ℝ) : ℝ :=
  -x * Real.log x - (1 - x) * Real.log (1 - x)

private lemma H_zero : H 0 = 0 := by simp [H]
private lemma H_one : H 1 = 0 := by simp [H]
private lemma H_symm (x : ℝ) : H (1 - x) = H x := by dsimp [H]; ring_nf

private lemma H_nonneg {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) : 0 ≤ H x := by
  dsimp [H]
  have h1 : 0 ≤ -x * Real.log x := by
    rcases eq_or_lt_of_le hx0 with rfl | hpos
    · simp
    · have : Real.log x ≤ 0 := Real.log_nonpos (le_of_lt hpos) hx1
      nlinarith
  have h2 : 0 ≤ -(1 - x) * Real.log (1 - x) := by
    rcases eq_or_lt_of_le (show 0 ≤ 1 - x by linarith) with h0 | hpos
    · rw [← h0]; simp
    · have : Real.log (1 - x) ≤ 0 := Real.log_nonpos (le_of_lt hpos) (by linarith)
      nlinarith
  linarith

private lemma H_le_tangent {x c : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hc0 : 0 < c) (hc1 : c < 1) :
    H x ≤ -Real.log (1 - c) + Real.log ((1 - c) / c) * x := by
  have hc1' : 0 < 1 - c := by linarith
  have hlog_div : Real.log ((1 - c) / c) = Real.log (1 - c) - Real.log c :=
    Real.log_div (ne_of_gt hc1') (ne_of_gt hc0)
  rw [hlog_div]
  rcases eq_or_lt_of_le hx0 with rfl | hxpos
  · rw [H_zero]
    have : Real.log (1 - c) ≤ 0 := Real.log_nonpos (le_of_lt hc1') (by linarith)
    linarith
  · rcases eq_or_lt_of_le hx1 with rfl | hxlt
    · rw [H_one]
      have : Real.log c ≤ 0 := Real.log_nonpos (le_of_lt hc0) (le_of_lt hc1)
      linarith
    · have hx1' : 0 < 1 - x := by linarith
      have h1 : Real.log (c / x) ≤ c / x - 1 := Real.log_le_sub_one_of_pos (div_pos hc0 hxpos)
      have h2 : Real.log ((1 - c) / (1 - x)) ≤ (1 - c) / (1 - x) - 1 :=
        Real.log_le_sub_one_of_pos (div_pos hc1' hx1')
      rw [Real.log_div (ne_of_gt hc0) (ne_of_gt hxpos)] at h1
      rw [Real.log_div (ne_of_gt hc1') (ne_of_gt hx1')] at h2
      have hm1 : x * (Real.log c - Real.log x) ≤ c - x := by
        have := mul_le_mul_of_nonneg_left h1 (le_of_lt hxpos)
        field_simp [ne_of_gt hxpos] at this; linarith
      have hm2 : (1 - x) * (Real.log (1 - c) - Real.log (1 - x)) ≤ (1 - c) - (1 - x) := by
        have := mul_le_mul_of_nonneg_left h2 (le_of_lt hx1')
        field_simp [ne_of_gt hx1'] at this; linarith
      dsimp [H]; linarith

private lemma H_hasDerivAt {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    HasDerivAt H (Real.log ((1 - x) / x)) x := by
  have hx1' : 0 < 1 - x := by linarith
  have h1 : HasDerivAt (fun u => -u * Real.log u) (-(Real.log x + 1)) x :=
    (((hasDerivAt_id' x).neg).mul (Real.hasDerivAt_log (ne_of_gt hx0))).congr_deriv
      (by simp only [Pi.neg_apply]; field_simp [ne_of_gt hx0]; ring)
  have h2 : HasDerivAt (fun u => (1 - u) * Real.log (1 - u)) (-(Real.log (1 - x) + 1)) x := by
    have hsub : HasDerivAt (fun u : ℝ => 1 - u) (-1) x :=
      ((hasDerivAt_id' x).const_sub 1).congr_deriv (by ring)
    have hlog : HasDerivAt (fun u : ℝ => Real.log (1 - u)) (-1 / (1 - x)) x :=
      (hsub.log (ne_of_gt hx1')).congr_deriv (by ring)
    exact (hsub.mul hlog).congr_deriv (by field_simp [ne_of_gt hx1']; ring)
  exact (h1.sub h2).congr_deriv (by rw [Real.log_div (ne_of_gt hx1') (ne_of_gt hx0)]; ring)

private lemma H_continuousOn : ContinuousOn H (Set.Icc 0 1) := by
  have h1 : Continuous (fun x : ℝ => x * Real.log x) := Real.continuous_mul_log
  have h2 : Continuous (fun x : ℝ => (1 - x) * Real.log (1 - x)) :=
    h1.comp (continuous_const.sub continuous_id)
  have h3 : Continuous H := by
    have heq : H = fun x => -(x * Real.log x) - (1 - x) * Real.log (1 - x) := by
      funext x; dsimp [H]; ring
    rw [heq]; exact h1.neg.sub h2
  exact h3.continuousOn

private lemma H_antitoneOn_half : AntitoneOn H (Set.Icc (1 / 2 : ℝ) 1) := by
  refine antitoneOn_of_deriv_nonpos (convex_Icc _ _)
    (H_continuousOn.mono (Set.Icc_subset_Icc (by norm_num) le_rfl)) ?_ ?_
  · intro x hx
    rw [interior_Icc] at hx
    exact (H_hasDerivAt (by linarith [hx.1]) hx.2).differentiableAt.differentiableWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    rw [(H_hasDerivAt (by linarith [hx.1]) hx.2).deriv]
    exact Real.log_nonpos (div_nonneg (by linarith [hx.2]) (by linarith [hx.1]))
      ((div_le_one (by linarith [hx.1])).mpr (by linarith [hx.1]))

private def hFastBounds (a b : ℕ) : ℤ × ℤ × Bool :=
  if a == 0 || b ≤ a then (0, 0, false)
  else
    let (l1Lo, l1Hi, ok1) := lnFastBounds a b
    let (l2Lo, l2Hi, ok2) := lnFastBounds (b - a) b
    let aZ : ℤ := a
    let bZ : ℤ := b
    let baZ : ℤ := (b - a : ℕ)
    ( (-aZ * l1Hi) / bZ + (-baZ * l2Hi) / bZ,
      divCeil (-aZ * l1Lo) bZ + divCeil (-baZ * l2Lo) bZ,
      ok1 && ok2 )

private lemma hFastBounds_sound (a b : ℕ) (hok : (hFastBounds a b).2.2 = true) :
    0 < a ∧ a < b ∧
    ((hFastBounds a b).1 : ℝ) / (S : ℝ) ≤ H ((a : ℝ) / (b : ℝ)) ∧
    H ((a : ℝ) / (b : ℝ)) ≤ ((hFastBounds a b).2.1 : ℝ) / (S : ℝ) := by
  unfold hFastBounds at hok ⊢
  by_cases hbad : (a == 0 || decide (b ≤ a)) = true
  · simp [hbad] at hok
  · simp only [hbad, Bool.false_eq_true, ↓reduceIte] at hok ⊢
    have ha : 0 < a := by
      by_contra h; push Not at h
      have : a = 0 := by omega
      simp [this] at hbad
    have hab : a < b := by
      by_contra h; push Not at h
      have : (a == 0 || decide (b ≤ a)) = true := by simp [h]
      exact hbad this
    have hok1 : (lnFastBounds a b).2.2 = true := (Bool.and_eq_true _ _).mp hok |>.1
    have hok2 : (lnFastBounds (b - a) b).2.2 = true := (Bool.and_eq_true _ _).mp hok |>.2
    have h1 := lnFastBounds_sound a b hok1
    have h2 := lnFastBounds_sound (b - a) b hok2
    have hbZ : (0 : ℤ) < (b : ℤ) := by omega
    have hbR : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (lt_trans ha hab)
    have hS : (0 : ℝ) < (S : ℝ) := by dsimp [S]; norm_num
    have h1sub : 1 - (a : ℝ) / (b : ℝ) = ((b - a : ℕ) : ℝ) / (b : ℝ) := by
      rw [Nat.cast_sub (le_of_lt hab)]; field_simp [ne_of_gt hbR]
    refine ⟨ha, hab, ?_, ?_⟩
    · dsimp [H]; rw [h1sub]
      have hf1 := divFloor_le (-(a : ℤ) * (lnFastBounds a b).2.1) hbZ
      have hf2 := divFloor_le (-((b - a : ℕ) : ℤ) * (lnFastBounds (b - a) b).2.1) hbZ
      push_cast at hf1 hf2 ⊢
      have hm1 : -(a : ℝ) / (b : ℝ) * (((lnFastBounds a b).2.1 : ℝ) / (S : ℝ)) ≤
          -((a : ℝ) / (b : ℝ)) * Real.log ((a : ℝ) / (b : ℝ)) := by
        have := mul_le_mul_of_nonneg_left h1.2.2.2 (show (0 : ℝ) ≤ (a : ℝ) / (b : ℝ) by positivity)
        have hneg : -(a : ℝ) / (b : ℝ) = -((a : ℝ) / (b : ℝ)) := by ring
        rw [hneg]; linarith
      have hm2 : -((b - a : ℕ) : ℝ) / (b : ℝ) *
            (((lnFastBounds (b - a) b).2.1 : ℝ) / (S : ℝ)) ≤
          -(((b - a : ℕ) : ℝ) / (b : ℝ)) * Real.log (((b - a : ℕ) : ℝ) / (b : ℝ)) := by
        have := mul_le_mul_of_nonneg_left h2.2.2.2
          (show (0 : ℝ) ≤ ((b - a : ℕ) : ℝ) / (b : ℝ) by positivity)
        have hneg : -((b - a : ℕ) : ℝ) / (b : ℝ) = -(((b - a : ℕ) : ℝ) / (b : ℝ)) := by ring
        rw [hneg]; linarith
      rw [add_div]
      have hr1 : (((-(a : ℤ) * (lnFastBounds a b).2.1) / (b : ℤ) : ℤ) : ℝ) / (S : ℝ) ≤
          -(a : ℝ) / (b : ℝ) * (((lnFastBounds a b).2.1 : ℝ) / (S : ℝ)) := by
        have := div_le_div_of_nonneg_right hf1 (le_of_lt hS)
        convert this using 1; ring
      have hr2 : (((-((b - a : ℕ) : ℤ) * (lnFastBounds (b - a) b).2.1) / (b : ℤ) : ℤ) : ℝ) /
            (S : ℝ) ≤
          -((b - a : ℕ) : ℝ) / (b : ℝ) * (((lnFastBounds (b - a) b).2.1 : ℝ) / (S : ℝ)) := by
        have := div_le_div_of_nonneg_right hf2 (le_of_lt hS)
        convert this using 1; ring
      linarith
    · dsimp [H]; rw [h1sub]
      have hc1 := le_divCeil (-(a : ℤ) * (lnFastBounds a b).1) hbZ
      have hc2 := le_divCeil (-((b - a : ℕ) : ℤ) * (lnFastBounds (b - a) b).1) hbZ
      push_cast at hc1 hc2 ⊢
      have hm1 : -((a : ℝ) / (b : ℝ)) * Real.log ((a : ℝ) / (b : ℝ)) ≤
          -(a : ℝ) / (b : ℝ) * (((lnFastBounds a b).1 : ℝ) / (S : ℝ)) := by
        have := mul_le_mul_of_nonneg_left h1.2.2.1 (show (0 : ℝ) ≤ (a : ℝ) / (b : ℝ) by positivity)
        have hneg : -(a : ℝ) / (b : ℝ) = -((a : ℝ) / (b : ℝ)) := by ring
        rw [hneg]; linarith
      have hm2 : -(((b - a : ℕ) : ℝ) / (b : ℝ)) * Real.log (((b - a : ℕ) : ℝ) / (b : ℝ)) ≤
          -((b - a : ℕ) : ℝ) / (b : ℝ) * (((lnFastBounds (b - a) b).1 : ℝ) / (S : ℝ)) := by
        have := mul_le_mul_of_nonneg_left h2.2.2.1
          (show (0 : ℝ) ≤ ((b - a : ℕ) : ℝ) / (b : ℝ) by positivity)
        have hneg : -((b - a : ℕ) : ℝ) / (b : ℝ) = -(((b - a : ℕ) : ℝ) / (b : ℝ)) := by ring
        rw [hneg]; linarith
      rw [add_div]
      have hr1 : -(a : ℝ) / (b : ℝ) * (((lnFastBounds a b).1 : ℝ) / (S : ℝ)) ≤
          ((divCeil (-(a : ℤ) * (lnFastBounds a b).1) (b : ℤ) : ℤ) : ℝ) / (S : ℝ) := by
        have := div_le_div_of_nonneg_right hc1 (le_of_lt hS)
        convert this using 1; ring
      have hr2 : -((b - a : ℕ) : ℝ) / (b : ℝ) * (((lnFastBounds (b - a) b).1 : ℝ) / (S : ℝ)) ≤
          ((divCeil (-((b - a : ℕ) : ℤ) * (lnFastBounds (b - a) b).1) (b : ℤ) : ℤ) : ℝ) /
            (S : ℝ) := by
        have := div_le_div_of_nonneg_right hc2 (le_of_lt hS)
        convert this using 1; ring
      linarith

/-! ### Part 2: Discrete Shannon entropy, subadditivity, and Holzman-Körner -/

private noncomputable def ent {α : Type*} (s : Finset α) (w : α → ℝ) : ℝ :=
  -∑ x ∈ s, w x * Real.log (w x)

private lemma kl_nonneg {α : Type*} (s : Finset α) (p q : α → ℝ)
    (hp : ∀ x ∈ s, 0 ≤ p x) (hq : ∀ x ∈ s, 0 ≤ q x)
    (hsupp : ∀ x ∈ s, 0 < p x → 0 < q x)
    (hsum_p : ∑ x ∈ s, p x = 1) (hsum_q : ∑ x ∈ s, q x ≤ 1) :
    ∑ x ∈ s, p x * Real.log (q x) ≤ ∑ x ∈ s, p x * Real.log (p x) := by
  have hterm : ∀ x ∈ s, p x * Real.log (q x) - p x * Real.log (p x) ≤ q x - p x := by
    intro x hx
    rcases eq_or_lt_of_le (hp x hx) with h0 | hpos
    · rw [← h0]; simp [hq x hx]
    · have hqpos := hsupp x hx hpos
      have hlog := Real.log_le_sub_one_of_pos (div_pos hqpos hpos)
      rw [Real.log_div (ne_of_gt hqpos) (ne_of_gt hpos)] at hlog
      have := mul_le_mul_of_nonneg_left hlog (le_of_lt hpos)
      field_simp [ne_of_gt hpos] at this
      linarith
  have hsum := sum_le_sum hterm
  rw [sum_sub_distrib, sum_sub_distrib, hsum_p] at hsum
  linarith

private lemma prod_bernoulli_sum {n : ℕ} (m : Fin n → ℝ) :
    ∑ A : Finset (Fin n),
      (∏ i : Fin n, if i ∈ A then m i else 1 - m i) = 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    let f : Finset (Fin (n + 1)) → ℝ :=
      fun A => ∏ i : Fin (n + 1), if i ∈ A then m i else 1 - m i
    have hsplit : ∑ A : Finset (Fin (n + 1)), f A =
        (∑ B : Finset (Fin n), f (B.map Fin.castSuccEmb)) +
        (∑ B : Finset (Fin n), f (insert (Fin.last n) (B.map Fin.castSuccEmb))) := by
      let S0 : Finset (Finset (Fin (n + 1))) := univ.filter fun A => Fin.last n ∉ A
      let S1 : Finset (Finset (Fin (n + 1))) := univ.filter fun A => Fin.last n ∈ A
      have hunion : (univ : Finset (Finset (Fin (n + 1)))) = S0 ∪ S1 := by
        ext A; simp only [S0, S1, mem_union, mem_filter, mem_univ, true_and]
        exact ⟨fun _ => (em (Fin.last n ∈ A)).symm, fun _ => trivial⟩
      have hdisj : Disjoint S0 S1 := by
        rw [disjoint_left]; intro A h0 h1; simp [S0, S1] at h0 h1; exact h0 h1
      rw [hunion, sum_union hdisj]
      congr 1
      · symm
        refine sum_nbij (fun B : Finset (Fin n) => B.map Fin.castSuccEmb) ?_ ?_ ?_ (fun _ _ => rfl)
        · intro B _; simp only [S0, mem_filter, mem_univ, true_and, mem_map]
          rintro ⟨j, _, hj⟩; exact Fin.castSucc_ne_last j hj
        · intro B1 _ B2 _ h; exact map_injective _ h
        · intro A hA
          have hAnot : Fin.last n ∉ A := (mem_filter.mp hA).2
          let B : Finset (Fin n) := univ.filter fun j => j.castSucc ∈ A
          refine ⟨B, mem_univ _, ?_⟩
          ext x; simp only [B, mem_map, mem_filter, mem_univ, true_and, Fin.coe_castSuccEmb]
          constructor
          · rintro ⟨j, hj, rfl⟩; exact hj
          · intro hx
            have hne : x ≠ Fin.last n := fun h => hAnot (h ▸ hx)
            have hlt : x.val < n := lt_of_le_of_ne (Nat.lt_succ_iff.mp x.isLt)
              (fun h => hne (Fin.ext h))
            exact ⟨⟨x.val, hlt⟩, hx, Fin.ext rfl⟩
      · symm
        refine sum_nbij (fun B : Finset (Fin n) => insert (Fin.last n) (B.map Fin.castSuccEmb))
          ?_ ?_ ?_ (fun _ _ => rfl)
        · intro B _; simp [S1]
        · intro B1 _ B2 _ h
          have h1 : Fin.last n ∉ B1.map Fin.castSuccEmb := by
            simp only [mem_map]; rintro ⟨j, _, hj⟩; exact Fin.castSucc_ne_last j hj
          have h2 : Fin.last n ∉ B2.map Fin.castSuccEmb := by
            simp only [mem_map]; rintro ⟨j, _, hj⟩; exact Fin.castSucc_ne_last j hj
          have heq : B1.map Fin.castSuccEmb = B2.map Fin.castSuccEmb := by
            have := congrArg (fun X => X.erase (Fin.last n)) h
            simpa [erase_insert h1, erase_insert h2] using this
          exact map_injective _ heq
        · intro A hA
          have hAin : Fin.last n ∈ A := (mem_filter.mp hA).2
          let B : Finset (Fin n) := univ.filter fun j => j.castSucc ∈ A
          refine ⟨B, mem_univ _, ?_⟩
          ext x; simp only [B, mem_insert, mem_map, mem_filter, mem_univ, true_and,
            Fin.coe_castSuccEmb]
          constructor
          · rintro (rfl | ⟨j, hj, rfl⟩)
            · exact hAin
            · exact hj
          · intro hx
            by_cases hne : x = Fin.last n
            · exact Or.inl hne
            · have hlt : x.val < n := lt_of_le_of_ne (Nat.lt_succ_iff.mp x.isLt)
                (fun h => hne (Fin.ext h))
              exact Or.inr ⟨⟨x.val, hlt⟩, hx, Fin.ext rfl⟩
    have hf0 : ∀ B : Finset (Fin n),
        f (B.map Fin.castSuccEmb) =
        (1 - m (Fin.last n)) * ∏ j : Fin n, if j ∈ B then m j.castSucc else 1 - m j.castSucc := by
      intro B
      dsimp [f]; rw [Fin.prod_univ_castSucc]
      have hnot : Fin.last n ∉ B.map Fin.castSuccEmb := by
        simp only [mem_map]; rintro ⟨j, _, hj⟩; exact Fin.castSucc_ne_last j hj
      simp only [hnot, ite_false]; rw [mul_comm]
      congr 1
      refine prod_congr rfl fun j _ => ?_
      have hmem : j.castSucc ∈ B.map Fin.castSuccEmb ↔ j ∈ B := by simp
      simp [hmem]
    have hf1 : ∀ B : Finset (Fin n),
        f (insert (Fin.last n) (B.map Fin.castSuccEmb)) =
        m (Fin.last n) * ∏ j : Fin n, if j ∈ B then m j.castSucc else 1 - m j.castSucc := by
      intro B
      dsimp [f]; rw [Fin.prod_univ_castSucc]
      simp only [mem_insert_self, ite_true]; rw [mul_comm]
      congr 1
      refine prod_congr rfl fun j _ => ?_
      have hmem : j.castSucc ∈ insert (Fin.last n) (B.map Fin.castSuccEmb) ↔ j ∈ B := by
        simp [Fin.castSucc_ne_last]
      simp [hmem]
    rw [hsplit]
    simp_rw [hf0, hf1, ← mul_sum, ih (fun j => m j.castSucc)]
    ring

private lemma ent_subadd {n : ℕ} (w : Finset (Fin n) → ℝ)
    (hw : ∀ A, 0 ≤ w A) (hsum : ∑ A : Finset (Fin n), w A = 1) :
    ent univ w ≤ ∑ i : Fin n, H (∑ A : Finset (Fin n), if i ∈ A then w A else 0) := by
  let m : Fin n → ℝ := fun i => ∑ A : Finset (Fin n), if i ∈ A then w A else 0
  have hm0 : ∀ i, 0 ≤ m i := fun i => sum_nonneg fun A _ => by split_ifs; exact hw A; exact le_rfl
  have hm1 : ∀ i, m i ≤ 1 := fun i => by
    dsimp [m]; rw [← hsum]
    exact sum_le_sum fun A _ => by split_ifs; exact le_rfl; exact hw A
  have hm1_eq : ∀ i, 1 - m i = ∑ A : Finset (Fin n), if i ∈ A then 0 else w A := fun i => by
    dsimp [m]; rw [← hsum, ← sum_sub_distrib]
    refine sum_congr rfl fun A _ => by split_ifs <;> ring
  let q : Finset (Fin n) → ℝ := fun A => ∏ i : Fin n, if i ∈ A then m i else 1 - m i
  have hq0 : ∀ A, 0 ≤ q A := fun A => prod_nonneg fun i _ => by
    split_ifs; exact hm0 i; linarith [hm1 i]
  have hsupp : ∀ A ∈ (univ : Finset (Finset (Fin n))), 0 < w A → 0 < q A := by
    intro A _ hpos
    refine prod_pos fun i _ => ?_
    split_ifs with hi
    · have hle : w A ≤ m i :=
        single_le_sum (f := fun X => if i ∈ X then w X else 0)
          (fun X _ => by split_ifs; exact hw X; exact le_rfl) (mem_univ A) |> fun h => by
            simpa [hi] using h
      linarith
    · rw [hm1_eq i]
      have hle : w A ≤ ∑ X : Finset (Fin n), if i ∈ X then 0 else w X :=
        single_le_sum (f := fun X => if i ∈ X then 0 else w X)
          (fun X _ => by split_ifs; exact le_rfl; exact hw X) (mem_univ A) |> fun h => by
            simpa [hi] using h
      linarith
  have hqsum : ∑ A : Finset (Fin n), q A = 1 := prod_bernoulli_sum m
  have hkl := kl_nonneg univ w q (fun A _ => hw A) (fun A _ => hq0 A) hsupp hsum (le_of_eq hqsum)
  have hlogq : ∑ A : Finset (Fin n), w A * Real.log (q A) = -∑ i : Fin n, H (m i) := by
    have hA : ∀ A : Finset (Fin n),
        w A * Real.log (q A) =
        ∑ i : Fin n, w A * Real.log (if i ∈ A then m i else 1 - m i) := by
      intro A
      rcases eq_or_lt_of_le (hw A) with h0 | hpos
      · simp [← h0]
      · have hne : ∀ i ∈ (univ : Finset (Fin n)), (if i ∈ A then m i else 1 - m i) ≠ 0 := by
          intro i _
          have hqpos := hsupp A (mem_univ A) hpos
          by_contra hz
          have : q A = 0 := prod_eq_zero (mem_univ i) hz
          linarith
        rw [show q A = ∏ i ∈ univ, if i ∈ A then m i else 1 - m i from rfl,
          Real.log_prod hne, mul_sum]
    simp_rw [hA]
    rw [sum_comm, ← sum_neg_distrib]
    refine sum_congr rfl fun i _ => ?_
    have hsplit : ∑ A : Finset (Fin n), w A * Real.log (if i ∈ A then m i else 1 - m i) =
        (∑ A : Finset (Fin n), if i ∈ A then w A * Real.log (m i) else 0) +
        (∑ A : Finset (Fin n), if i ∈ A then 0 else w A * Real.log (1 - m i)) := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun A _ => by split_ifs <;> ring
    rw [hsplit]
    have h1 : (∑ A : Finset (Fin n), if i ∈ A then w A * Real.log (m i) else 0) =
        m i * Real.log (m i) := by
      dsimp [m]; rw [sum_mul]
      refine sum_congr rfl fun A _ => by split_ifs <;> ring
    have h2 : (∑ A : Finset (Fin n), if i ∈ A then 0 else w A * Real.log (1 - m i)) =
        (1 - m i) * Real.log (1 - m i) := by
      rw [hm1_eq i, sum_mul]
      refine sum_congr rfl fun A _ => by split_ifs <;> ring
    rw [h1, h2]; dsimp [H]; ring
  dsimp [ent]; linarith

private lemma ent_le_neg_log_max {α : Type*} (s : Finset α) (w : α → ℝ) {M : ℝ}
    (hw : ∀ x ∈ s, 0 ≤ w x) (hsum : ∑ x ∈ s, w x = 1)
    (hle : ∀ x ∈ s, w x ≤ M) :
    -Real.log M ≤ ent s w := by
  dsimp [ent]
  have h1 : ∑ x ∈ s, w x * Real.log (w x) ≤ ∑ x ∈ s, w x * Real.log M := by
    refine sum_le_sum fun x hx => ?_
    rcases eq_or_lt_of_le (hw x hx) with h0 | hpos
    · simp [← h0]
    · exact mul_le_mul_of_nonneg_left (Real.log_le_log hpos (hle x hx)) (le_of_lt hpos)
  rw [← sum_mul, hsum, one_mul] at h1
  linarith

/-- Cancellative pairs: `A \ B = A' \ B → A = A'` and `B \ A = B' \ A → B = B'`. -/
private def Cancellative {n : ℕ} (𝒜 ℬ : Finset (Finset (Fin n))) : Prop :=
  (∀ A ∈ 𝒜, ∀ A' ∈ 𝒜, ∀ B ∈ ℬ, A \ B = A' \ B → A = A') ∧
  (∀ B ∈ ℬ, ∀ B' ∈ ℬ, ∀ A ∈ 𝒜, B \ A = B' \ A → B = B')

private lemma recovering_cancellative {n : ℕ} {𝒜 ℬ : Finset (Finset (Fin n))}
    (h : Recovering 𝒜 ℬ) : Cancellative 𝒜 ℬ :=
  ⟨fun A hA A' hA' B hB heq => (h A hA A' hA' B hB B hB).1 heq,
   fun B hB B' hB' A hA heq => (h A hA A hA B hB B' hB').2 heq⟩

private lemma cancellative_symm {n : ℕ} {𝒜 ℬ : Finset (Finset (Fin n))}
    (h : Cancellative 𝒜 ℬ) : Cancellative ℬ 𝒜 :=
  ⟨h.2, h.1⟩

private lemma recovering_symm {n : ℕ} {𝒜 ℬ : Finset (Finset (Fin n))}
    (h : Recovering 𝒜 ℬ) : Recovering ℬ 𝒜 :=
  fun B hB B' hB' A hA A' hA' =>
    ⟨(h A hA A' hA' B hB B' hB').2, (h A hA A' hA' B hB B' hB').1⟩

private lemma holzman_korner_one_side {n : ℕ} {𝒜 ℬ : Finset (Finset (Fin n))}
    (hcan : Cancellative 𝒜 ℬ) (hA : 𝒜.Nonempty) (hB : ℬ.Nonempty) :
    let p : Fin n → ℝ := fun i => ((𝒜.filter fun A => i ∉ A).card : ℝ) / (𝒜.card : ℝ)
    let q : Fin n → ℝ := fun i => ((ℬ.filter fun B => i ∉ B).card : ℝ) / (ℬ.card : ℝ)
    Real.log (𝒜.card : ℝ) ≤ ∑ i : Fin n, q i * H (p i) := by
  intro p q
  have hApos : (0 : ℝ) < (𝒜.card : ℝ) := by exact_mod_cast hA.card_pos
  have hBpos : (0 : ℝ) < (ℬ.card : ℝ) := by exact_mod_cast hB.card_pos
  have hforB : ∀ B ∈ ℬ, Real.log (𝒜.card : ℝ) ≤ ∑ i : Fin n, if i ∉ B then H (p i) else 0 := by
    intro B hBmem
    let img : Finset (Finset (Fin n)) := 𝒜.image (· \ B)
    have hinj : Set.InjOn (· \ B) (𝒜 : Set (Finset (Fin n))) :=
      fun A1 h1 A2 h2 heq => hcan.1 A1 h1 A2 h2 B hBmem heq
    have hcard : img.card = 𝒜.card := card_image_of_injOn hinj
    let w : Finset (Fin n) → ℝ := fun X => if X ∈ img then 1 / (𝒜.card : ℝ) else 0
    have hw0 : ∀ X, 0 ≤ w X := fun X => by dsimp [w]; split_ifs; positivity; exact le_rfl
    have hwsum : ∑ X : Finset (Fin n), w X = 1 := by
      dsimp [w]
      rw [sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul, hcard]
      field_simp [ne_of_gt hApos]
    have hent : ent univ w = Real.log (𝒜.card : ℝ) := by
      dsimp [ent, w]
      have hterm : ∀ X : Finset (Fin n),
          (if X ∈ img then 1 / (𝒜.card : ℝ) else 0) *
            Real.log (if X ∈ img then 1 / (𝒜.card : ℝ) else 0) =
          if X ∈ img then (1 / (𝒜.card : ℝ)) * Real.log (1 / (𝒜.card : ℝ)) else 0 := by
        intro X; split_ifs <;> simp
      simp_rw [hterm]
      rw [sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul, hcard, one_div, Real.log_inv]
      field_simp [ne_of_gt hApos]
    have hsub := ent_subadd w hw0 hwsum
    rw [hent] at hsub
    refine le_trans hsub (le_of_eq (sum_congr rfl fun i _ => ?_))
    by_cases hiB : i ∈ B
    · simp only [hiB, not_true_eq_false, ite_false]
      have hm0 : (∑ X : Finset (Fin n), if i ∈ X then w X else 0) = 0 := by
        refine sum_eq_zero fun X _ => ?_
        split_ifs with hiX
        · dsimp [w]
          have hnot : X ∉ img := by
            intro hmem
            obtain ⟨A, _, rfl⟩ := mem_image.mp hmem
            exact (mem_sdiff.mp hiX).2 hiB
          simp only [hnot, ite_false]
        · rfl
      rw [hm0, H_zero]
    · simp only [hiB, not_false_eq_true, ite_true]
      have hm_eq : (∑ X : Finset (Fin n), if i ∈ X then w X else 0) = 1 - p i := by
        have hcnt : (img.filter fun X => i ∈ X).card = (𝒜.filter fun A => i ∈ A).card := by
          have hbij : (𝒜.filter fun A => i ∈ A).image (· \ B) = img.filter fun X => i ∈ X := by
            ext X; simp only [img, mem_image, mem_filter]
            constructor
            · rintro ⟨A, ⟨hAm, hiA⟩, rfl⟩
              exact ⟨⟨A, hAm, rfl⟩, mem_sdiff.mpr ⟨hiA, hiB⟩⟩
            · rintro ⟨⟨A, hAm, rfl⟩, hiAB⟩
              exact ⟨A, ⟨hAm, (mem_sdiff.mp hiAB).1⟩, rfl⟩
          rw [← hbij]
          exact (card_image_of_injOn (hinj.mono (by intro A hA; exact (mem_filter.mp hA).1)))
        have hsum_ite : (∑ X : Finset (Fin n), if i ∈ X then w X else 0) =
            ((img.filter fun X => i ∈ X).card : ℝ) / (𝒜.card : ℝ) := by
          have heq : ∀ X : Finset (Fin n),
              (if i ∈ X then w X else 0) =
              if X ∈ img.filter (fun X => i ∈ X) then 1 / (𝒜.card : ℝ) else 0 := by
            intro X; simp only [w, mem_filter]; split_ifs <;> tauto
          simp_rw [heq]
          rw [sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul, mul_one_div]
        rw [hsum_ite, hcnt]
        have hcomp : (𝒜.filter fun A => i ∈ A).card + (𝒜.filter fun A => i ∉ A).card = 𝒜.card :=
          card_filter_add_card_filter_not (fun A => i ∈ A)
        dsimp [p]
        have hR : ((𝒜.filter fun A => i ∈ A).card : ℝ) +
            ((𝒜.filter fun A => i ∉ A).card : ℝ) = (𝒜.card : ℝ) := by exact_mod_cast hcomp
        field_simp [ne_of_gt hApos]; linarith
      rw [hm_eq, H_symm]
  have hsumB := sum_le_sum hforB
  rw [sum_const, nsmul_eq_mul, sum_comm] at hsumB
  have hrew : ∑ i : Fin n, ∑ B ∈ ℬ, (if i ∉ B then H (p i) else 0) =
      (ℬ.card : ℝ) * ∑ i : Fin n, q i * H (p i) := by
    rw [mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    dsimp [q]; field_simp [ne_of_gt hBpos]
  rw [hrew] at hsumB
  exact le_of_mul_le_mul_left hsumB hBpos

private lemma holzman_korner {n : ℕ} {𝒜 ℬ : Finset (Finset (Fin n))}
    (hcan : Cancellative 𝒜 ℬ) (hA : 𝒜.Nonempty) (hB : ℬ.Nonempty) :
    let p : Fin n → ℝ := fun i => ((𝒜.filter fun A => i ∉ A).card : ℝ) / (𝒜.card : ℝ)
    let q : Fin n → ℝ := fun i => ((ℬ.filter fun B => i ∉ B).card : ℝ) / (ℬ.card : ℝ)
    Real.log ((𝒜.card * ℬ.card : ℕ) : ℝ) ≤ ∑ i : Fin n, (p i * H (q i) + q i * H (p i)) := by
  intro p q
  have h1 := holzman_korner_one_side hcan hA hB
  have h2 := holzman_korner_one_side (cancellative_symm hcan) hB hA
  have hApos : (0 : ℝ) < (𝒜.card : ℝ) := by exact_mod_cast hA.card_pos
  have hBpos : (0 : ℝ) < (ℬ.card : ℝ) := by exact_mod_cast hB.card_pos
  rw [Nat.cast_mul, Real.log_mul (ne_of_gt hApos) (ne_of_gt hBpos)]
  rw [sum_add_distrib]
  linarith

/-! ### Part 3: Product trick and uniformity reduction (Janzer Lemma 2 / MSV Lemma 2.1) -/

private def Uniform {n : ℕ} (k : ℕ) (𝒜 ℬ : Finset (Finset (Fin n))) : Prop :=
  (∀ A ∈ 𝒜, A.card = k) ∧ (∀ B ∈ ℬ, B.card = k)

private def prodSet {n m : ℕ} (A : Finset (Fin n)) (B : Finset (Fin m)) :
    Finset (Fin (n + m)) :=
  A.map ⟨Fin.castAdd m, Fin.castAdd_injective n m⟩ ∪
  B.map ⟨Fin.natAdd n, Fin.natAdd_injective m n⟩

private lemma prodSet_inj {n m : ℕ} {A1 A2 : Finset (Fin n)} {B1 B2 : Finset (Fin m)}
    (h : prodSet A1 B1 = prodSet A2 B2) : A1 = A2 ∧ B1 = B2 := by
  constructor
  · ext i
    have hi : Fin.castAdd m i ∈ prodSet A1 B1 ↔ Fin.castAdd m i ∈ prodSet A2 B2 := by rw [h]
    simp only [prodSet, mem_union, mem_map, Function.Embedding.coeFn_mk] at hi
    have hno : ∀ (X : Finset (Fin m)), ¬ ∃ j ∈ X, Fin.natAdd n j = Fin.castAdd m i := by
      rintro X ⟨j, _, hj⟩
      have := congrArg Fin.val hj; simp at this; omega
    simpa [hno B1, hno B2, Fin.castAdd_injective n m |>.eq_iff] using hi
  · ext j
    have hj : Fin.natAdd n j ∈ prodSet A1 B1 ↔ Fin.natAdd n j ∈ prodSet A2 B2 := by rw [h]
    simp only [prodSet, mem_union, mem_map, Function.Embedding.coeFn_mk] at hj
    have hno : ∀ (X : Finset (Fin n)), ¬ ∃ i ∈ X, Fin.castAdd m i = Fin.natAdd n j := by
      rintro X ⟨i, _, hi⟩
      have := congrArg Fin.val hi; simp at this; omega
    simpa [hno A1, hno A2, Fin.natAdd_injective m n |>.eq_iff] using hj

private lemma prodSet_sdiff {n m : ℕ} (A1 A2 : Finset (Fin n)) (B1 B2 : Finset (Fin m)) :
    prodSet A1 B1 \ prodSet A2 B2 = prodSet (A1 \ A2) (B1 \ B2) := by
  ext x
  simp only [prodSet, mem_sdiff, mem_union, mem_map, Function.Embedding.coeFn_mk]
  by_cases hx : x.val < n
  · let i : Fin n := ⟨x.val, hx⟩
    have hxi : x = Fin.castAdd m i := Fin.ext rfl
    rw [hxi]
    have hne : ∀ j : Fin m, Fin.natAdd n j ≠ Fin.castAdd m i := by
      intro j hj; have := congrArg Fin.val hj; simp at this; omega
    simp [hne, Fin.castAdd_injective n m |>.eq_iff]
  · let j : Fin m := ⟨x.val - n, by omega⟩
    have hxj : x = Fin.natAdd n j := Fin.ext (by simp [j]; omega)
    rw [hxj]
    have hne : ∀ i : Fin n, Fin.castAdd m i ≠ Fin.natAdd n j := by
      intro i hi; have := congrArg Fin.val hi; simp at this; omega
    simp [hne, Fin.natAdd_injective m n |>.eq_iff]

private lemma prodSet_card {n m : ℕ} (A : Finset (Fin n)) (B : Finset (Fin m)) :
    (prodSet A B).card = A.card + B.card := by
  dsimp [prodSet]
  have hdisj : Disjoint (A.map ⟨Fin.castAdd m, Fin.castAdd_injective n m⟩)
      (B.map ⟨Fin.natAdd n, Fin.natAdd_injective m n⟩) := by
    rw [disjoint_left]
    intro x h1 h2
    obtain ⟨i, _, rfl⟩ := mem_map.mp h1
    obtain ⟨j, _, hj⟩ := mem_map.mp h2
    have := congrArg Fin.val hj; simp at this; omega
  rw [card_union_of_disjoint hdisj, card_map, card_map]

private def prodFam {n m : ℕ}
    (𝒜1 : Finset (Finset (Fin n))) (𝒜2 : Finset (Finset (Fin m))) :
    Finset (Finset (Fin (n + m))) :=
  (𝒜1 ×ˢ 𝒜2).image fun p => prodSet p.1 p.2

private lemma prodFam_card {n m : ℕ}
    (𝒜1 : Finset (Finset (Fin n))) (𝒜2 : Finset (Finset (Fin m))) :
    (prodFam 𝒜1 𝒜2).card = 𝒜1.card * 𝒜2.card := by
  dsimp [prodFam]
  rw [card_image_of_injective _ (fun p1 p2 h => by
    have := prodSet_inj h; exact Prod.ext this.1 this.2), card_product]

private lemma prodFam_cancellative {n m : ℕ}
    {𝒜1 ℬ1 : Finset (Finset (Fin n))} {𝒜2 ℬ2 : Finset (Finset (Fin m))}
    (h1 : Cancellative 𝒜1 ℬ1) (h2 : Cancellative 𝒜2 ℬ2) :
    Cancellative (prodFam 𝒜1 𝒜2) (prodFam ℬ1 ℬ2) := by
  constructor
  · intro X hX X' hX' Y hY heq
    obtain ⟨⟨A1, A2⟩, hA, rfl⟩ := mem_image.mp hX
    obtain ⟨⟨A1', A2'⟩, hA', rfl⟩ := mem_image.mp hX'
    obtain ⟨⟨B1, B2⟩, hB, rfl⟩ := mem_image.mp hY
    rw [mem_product] at hA hA' hB
    rw [prodSet_sdiff, prodSet_sdiff] at heq
    obtain ⟨h1eq, h2eq⟩ := prodSet_inj heq
    rw [h1.1 A1 hA.1 A1' hA'.1 B1 hB.1 h1eq, h2.1 A2 hA.2 A2' hA'.2 B2 hB.2 h2eq]
  · intro Y hY Y' hY' X hX heq
    obtain ⟨⟨B1, B2⟩, hB, rfl⟩ := mem_image.mp hY
    obtain ⟨⟨B1', B2'⟩, hB', rfl⟩ := mem_image.mp hY'
    obtain ⟨⟨A1, A2⟩, hA, rfl⟩ := mem_image.mp hX
    rw [mem_product] at hA hB hB'
    rw [prodSet_sdiff, prodSet_sdiff] at heq
    obtain ⟨h1eq, h2eq⟩ := prodSet_inj heq
    rw [h1.2 B1 hB.1 B1' hB'.1 A1 hA.1 h1eq, h2.2 B2 hB.2 B2' hB'.2 A2 hA.2 h2eq]

private lemma prodFam_recovering {n m : ℕ}
    {𝒜1 ℬ1 : Finset (Finset (Fin n))} {𝒜2 ℬ2 : Finset (Finset (Fin m))}
    (h1 : Recovering 𝒜1 ℬ1) (h2 : Recovering 𝒜2 ℬ2) :
    Recovering (prodFam 𝒜1 𝒜2) (prodFam ℬ1 ℬ2) := by
  intro X hX X' hX' Y hY Y' hY'
  obtain ⟨⟨A1, A2⟩, hA, rfl⟩ := mem_image.mp hX
  obtain ⟨⟨A1', A2'⟩, hA', rfl⟩ := mem_image.mp hX'
  obtain ⟨⟨B1, B2⟩, hB, rfl⟩ := mem_image.mp hY
  obtain ⟨⟨B1', B2'⟩, hB', rfl⟩ := mem_image.mp hY'
  rw [mem_product] at hA hA' hB hB'
  constructor
  · intro heq
    rw [prodSet_sdiff, prodSet_sdiff] at heq
    obtain ⟨h1eq, h2eq⟩ := prodSet_inj heq
    rw [(h1 A1 hA.1 A1' hA'.1 B1 hB.1 B1' hB'.1).1 h1eq,
        (h2 A2 hA.2 A2' hA'.2 B2 hB.2 B2' hB'.2).1 h2eq]
  · intro heq
    rw [prodSet_sdiff, prodSet_sdiff] at heq
    obtain ⟨h1eq, h2eq⟩ := prodSet_inj heq
    rw [(h1 A1 hA.1 A1' hA'.1 B1 hB.1 B1' hB'.1).2 h1eq,
        (h2 A2 hA.2 A2' hA'.2 B2 hB.2 B2' hB'.2).2 h2eq]

private lemma prodFam_uniform {n m k1 k2 : ℕ}
    {𝒜1 ℬ1 : Finset (Finset (Fin n))} {𝒜2 ℬ2 : Finset (Finset (Fin m))}
    (h1 : Uniform k1 𝒜1 ℬ1) (h2 : Uniform k2 𝒜2 ℬ2) :
    Uniform (k1 + k2) (prodFam 𝒜1 𝒜2) (prodFam ℬ1 ℬ2) := by
  constructor
  · intro X hX
    obtain ⟨⟨A1, A2⟩, hA, rfl⟩ := mem_image.mp hX
    rw [mem_product] at hA
    rw [prodSet_card, h1.1 A1 hA.1, h2.1 A2 hA.2]
  · intro Y hY
    obtain ⟨⟨B1, B2⟩, hB, rfl⟩ := mem_image.mp hY
    rw [mem_product] at hB
    rw [prodSet_card, h1.2 B1 hB.1, h2.2 B2 hB.2]

private def mapFam {m1 m2 : ℕ} (e : Fin m1 ≃ Fin m2)
    (𝒜 : Finset (Finset (Fin m1))) : Finset (Finset (Fin m2)) :=
  𝒜.image (·.map e.toEmbedding)

private lemma mapFam_card {m1 m2 : ℕ} (e : Fin m1 ≃ Fin m2) (𝒜 : Finset (Finset (Fin m1))) :
    (mapFam e 𝒜).card = 𝒜.card :=
  card_image_of_injective _ (map_injective e.toEmbedding)

private lemma mapFam_uniform {m1 m2 k : ℕ} (e : Fin m1 ≃ Fin m2)
    {𝒜 ℬ : Finset (Finset (Fin m1))} (hu : Uniform k 𝒜 ℬ) :
    Uniform k (mapFam e 𝒜) (mapFam e ℬ) := by
  constructor
  · intro X hX; obtain ⟨A, hA, rfl⟩ := mem_image.mp hX; rw [card_map, hu.1 A hA]
  · intro Y hY; obtain ⟨B, hB, rfl⟩ := mem_image.mp hY; rw [card_map, hu.2 B hB]

private lemma mapFam_slice {m1 m2 : ℕ} (e : Fin m1 ≃ Fin m2)
    (𝒜 : Finset (Finset (Fin m1))) (s : ℕ) :
    ((mapFam e 𝒜).filter fun X => X.card = s).card = (𝒜.filter fun A => A.card = s).card := by
  symm
  refine card_bij (fun A _ => A.map e.toEmbedding) ?_ ?_ ?_
  · intro A hA; rw [mem_filter] at hA ⊢
    exact ⟨mem_image.mpr ⟨A, hA.1, rfl⟩, by rw [card_map, hA.2]⟩
  · intro A1 _ A2 _ h; exact map_injective e.toEmbedding h
  · intro X hX; rw [mem_filter] at hX
    obtain ⟨A, hA, rfl⟩ := mem_image.mp hX.1
    exact ⟨A, mem_filter.mpr ⟨hA, by simpa using hX.2⟩, rfl⟩

private lemma mapFam_cancellative {m1 m2 : ℕ} (e : Fin m1 ≃ Fin m2)
    {𝒜 ℬ : Finset (Finset (Fin m1))} (hc : Cancellative 𝒜 ℬ) :
    Cancellative (mapFam e 𝒜) (mapFam e ℬ) := by
  have hsdiff : ∀ A B : Finset (Fin m1), (A \ B).map e.toEmbedding =
      A.map e.toEmbedding \ B.map e.toEmbedding := by
    intro A B; ext y; simp only [mem_map, mem_sdiff]
    constructor
    · rintro ⟨x, ⟨hx1, hx2⟩, rfl⟩
      exact ⟨⟨x, hx1, rfl⟩, fun ⟨x', hx', hxx'⟩ => hx2 ((e.injective hxx') ▸ hx')⟩
    · rintro ⟨⟨x, hx1, rfl⟩, hnot⟩
      exact ⟨x, ⟨hx1, fun hx2 => hnot ⟨x, hx2, rfl⟩⟩, rfl⟩
  constructor
  · intro X1 h1 X2 h2 Y hY heq
    obtain ⟨A1, hA1, rfl⟩ := mem_image.mp h1
    obtain ⟨A2, hA2, rfl⟩ := mem_image.mp h2
    obtain ⟨B, hB, rfl⟩ := mem_image.mp hY
    rw [← hsdiff, ← hsdiff] at heq
    rw [hc.1 A1 hA1 A2 hA2 B hB (map_injective e.toEmbedding heq)]
  · intro Y1 h1 Y2 h2 X hX heq
    obtain ⟨B1, hB1, rfl⟩ := mem_image.mp h1
    obtain ⟨B2, hB2, rfl⟩ := mem_image.mp h2
    obtain ⟨A, hA, rfl⟩ := mem_image.mp hX
    rw [← hsdiff, ← hsdiff] at heq
    rw [hc.2 B1 hB1 B2 hB2 A hA (map_injective e.toEmbedding heq)]

private lemma mapFam_recovering {m1 m2 : ℕ} (e : Fin m1 ≃ Fin m2)
    {𝒜 ℬ : Finset (Finset (Fin m1))} (hr : Recovering 𝒜 ℬ) :
    Recovering (mapFam e 𝒜) (mapFam e ℬ) := by
  have hsdiff : ∀ A B : Finset (Fin m1), (A \ B).map e.toEmbedding =
      A.map e.toEmbedding \ B.map e.toEmbedding := by
    intro A B; ext y; simp only [mem_map, mem_sdiff]
    constructor
    · rintro ⟨x, ⟨hx1, hx2⟩, rfl⟩
      exact ⟨⟨x, hx1, rfl⟩, fun ⟨x', hx', hxx'⟩ => hx2 ((e.injective hxx') ▸ hx')⟩
    · rintro ⟨⟨x, hx1, rfl⟩, hnot⟩
      exact ⟨x, ⟨hx1, fun hx2 => hnot ⟨x, hx2, rfl⟩⟩, rfl⟩
  intro X1 h1 X2 h2 Y1 h3 Y2 h4
  obtain ⟨A1, hA1, rfl⟩ := mem_image.mp h1
  obtain ⟨A2, hA2, rfl⟩ := mem_image.mp h2
  obtain ⟨B1, hB1, rfl⟩ := mem_image.mp h3
  obtain ⟨B2, hB2, rfl⟩ := mem_image.mp h4
  constructor
  · intro heq; rw [← hsdiff, ← hsdiff] at heq
    rw [(hr A1 hA1 A2 hA2 B1 hB1 B2 hB2).1 (map_injective e.toEmbedding heq)]
  · intro heq; rw [← hsdiff, ← hsdiff] at heq
    rw [(hr A1 hA1 A2 hA2 B1 hB1 B2 hB2).2 (map_injective e.toEmbedding heq)]

private lemma pow_fam_exists {n : ℕ} (t : ℕ) (ht : 1 ≤ t)
    (P : ∀ m, Finset (Finset (Fin m)) → Finset (Finset (Fin m)) → Prop)
    (hprod : ∀ {m1 m2} {A1 B1 A2 B2}, P m1 A1 B1 → P m2 A2 B2 →
      P (m1 + m2) (prodFam A1 A2) (prodFam B1 B2))
    (hequiv : ∀ {m1 m2} (e : Fin m1 ≃ Fin m2) {A B}, P m1 A B → P m2 (mapFam e A) (mapFam e B))
    {𝒜 ℬ : Finset (Finset (Fin n))} (hP : P n 𝒜 ℬ) :
    ∃ (𝒜' ℬ' : Finset (Finset (Fin (t * n)))),
      P (t * n) 𝒜' ℬ' ∧ 𝒜'.card = 𝒜.card ^ t ∧ ℬ'.card = ℬ.card ^ t ∧
      (∀ k, Uniform k 𝒜 ℬ → Uniform (t * k) 𝒜' ℬ') ∧
      ((∀ s, (𝒜.filter fun X => X.card = s).card = (ℬ.filter fun X => X.card = s).card) →
        ∀ s, (𝒜'.filter fun X => X.card = s).card = (ℬ'.filter fun X => X.card = s).card) := by
  induction t with
  | zero => omega
  | succ t ih =>
    cases t with
    | zero =>
      let e : Fin n ≃ Fin (1 * n) := finCongr (by omega)
      refine ⟨mapFam e 𝒜, mapFam e ℬ, hequiv e hP, ?_, ?_, ?_, ?_⟩
      · rw [mapFam_card, pow_one]
      · rw [mapFam_card, pow_one]
      · intro k hk
        have h1k : (0 + 1) * k = k := by omega
        rw [h1k]; exact mapFam_uniform e hk
      · intro hsym s; rw [mapFam_slice, mapFam_slice, hsym s]
    | succ t =>
      obtain ⟨𝒜1, ℬ1, hP1, hcA1, hcB1, hu1, hsym1⟩ := ih (by omega)
      let e : Fin ((t + 1) * n + n) ≃ Fin ((t + 2) * n) := finCongr (by ring)
      let 𝒜2 := prodFam 𝒜1 𝒜
      let ℬ2 := prodFam ℬ1 ℬ
      have hP2 := hprod hP1 hP
      have hcA2 : 𝒜2.card = 𝒜.card ^ (t + 2) := by rw [prodFam_card, hcA1]; ring
      have hcB2 : ℬ2.card = ℬ.card ^ (t + 2) := by rw [prodFam_card, hcB1]; ring
      have hu2 : ∀ k, Uniform k 𝒜 ℬ → Uniform ((t + 2) * k) 𝒜2 ℬ2 := by
        intro k hk
        have := prodFam_uniform (hu1 k hk) hk
        rwa [show (t + 1) * k + k = (t + 2) * k by ring] at this
      have hsym2 : (∀ s, (𝒜.filter fun X => X.card = s).card =
            (ℬ.filter fun X => X.card = s).card) →
          ∀ s, (𝒜2.filter fun X => X.card = s).card =
            (ℬ2.filter fun X => X.card = s).card := by
        intro hsym s
        have hslice : ∀ {m1 m2 : ℕ} (X1 : Finset (Finset (Fin m1)))
            (X2 : Finset (Finset (Fin m2))),
            ((prodFam X1 X2).filter fun X => X.card = s).card =
            ∑ r ∈ range (s + 1),
              (X1.filter fun A => A.card = r).card * (X2.filter fun B => B.card = s - r).card := by
          intro m1 m2 X1 X2
          have hbij : ((prodFam X1 X2).filter fun X => X.card = s).card =
              ((X1 ×ˢ X2).filter fun p => p.1.card + p.2.card = s).card := by
            symm
            refine card_bij (fun p _ => prodSet p.1 p.2) ?_ ?_ ?_
            · intro p hp
              rw [mem_filter] at hp
              exact mem_filter.mpr ⟨mem_image.mpr ⟨p, hp.1, rfl⟩, by rw [prodSet_card]; exact hp.2⟩
            · intro p1 _ p2 _ heq
              have := prodSet_inj heq; exact Prod.ext this.1 this.2
            · intro X hX
              rw [mem_filter] at hX
              obtain ⟨p, hp, rfl⟩ := mem_image.mp hX.1
              exact ⟨p, mem_filter.mpr ⟨hp, by rw [prodSet_card] at hX; exact hX.2⟩, rfl⟩
          rw [hbij]
          have hpart : (X1 ×ˢ X2).filter (fun p => p.1.card + p.2.card = s) =
              (range (s + 1)).biUnion fun r =>
                (X1.filter fun A => A.card = r) ×ˢ (X2.filter fun B => B.card = s - r) := by
            ext ⟨A, B⟩
            simp only [mem_filter, mem_product, mem_biUnion, mem_range]
            constructor
            · rintro ⟨⟨h1, h2⟩, hsum⟩
              exact ⟨A.card, by omega, ⟨h1, rfl⟩, ⟨h2, by omega⟩⟩
            · rintro ⟨r, hr, ⟨h1, rfl⟩, ⟨h2, hB⟩⟩
              exact ⟨⟨h1, h2⟩, by omega⟩
          rw [hpart, card_biUnion]
          · refine sum_congr rfl fun r _ => card_product _ _
          · intro r1 _ r2 _ hne
            refine Finset.disjoint_left.mpr ?_
            rintro ⟨A, B⟩ h1 h2
            simp only [mem_product, mem_filter] at h1 h2
            exact hne (h1.1.2.symm.trans h2.1.2)
        rw [hslice, hslice]
        refine sum_congr rfl fun r _ => ?_
        rw [hsym1 hsym r, hsym (s - r)]
      refine ⟨mapFam e 𝒜2, mapFam e ℬ2, hequiv e hP2, ?_, ?_, ?_, ?_⟩
      · rw [mapFam_card, hcA2]
      · rw [mapFam_card, hcB2]
      · intro k hk; exact mapFam_uniform e (hu2 k hk)
      · intro hsym s; rw [mapFam_slice, mapFam_slice, hsym2 hsym s]

private lemma prod_symm_slices {n : ℕ} (𝒜 ℬ : Finset (Finset (Fin n))) (s : ℕ) :
    ((prodFam 𝒜 ℬ).filter fun X => X.card = s).card =
    ((prodFam ℬ 𝒜).filter fun X => X.card = s).card := by
  refine card_bij (fun X _ =>
    let swap : Fin (n + n) ≃ Fin (n + n) :=
      { toFun := fun i => if h : i.val < n then Fin.natAdd n ⟨i.val, h⟩
                          else Fin.castAdd n ⟨i.val - n, by omega⟩
        invFun := fun i => if h : i.val < n then Fin.natAdd n ⟨i.val, h⟩
                           else Fin.castAdd n ⟨i.val - n, by omega⟩
        left_inv := fun i => by
          apply Fin.ext; dsimp only
          by_cases h1 : i.val < n
          · simp only [h1, dite_true, Fin.val_natAdd, show ¬(n + i.val < n) by omega,
              dite_false, Fin.val_castAdd]; omega
          · have hlt : i.val - n < n := by have := i.isLt; omega
            simp only [h1, dite_false, Fin.val_castAdd, hlt, dite_true, Fin.val_natAdd]; omega
        right_inv := fun i => by
          apply Fin.ext; dsimp only
          by_cases h1 : i.val < n
          · simp only [h1, dite_true, Fin.val_natAdd, show ¬(n + i.val < n) by omega,
              dite_false, Fin.val_castAdd]; omega
          · have hlt : i.val - n < n := by have := i.isLt; omega
            simp only [h1, dite_false, Fin.val_castAdd, hlt, dite_true, Fin.val_natAdd]; omega }
    X.image swap) ?_ ?_ ?_
  · intro X hX
    rw [mem_filter] at hX ⊢
    obtain ⟨⟨A, B⟩, hAB, rfl⟩ := mem_image.mp hX.1
    rw [mem_product] at hAB
    have hswap : (prodSet A B).image (fun i : Fin (n + n) =>
        if h : i.val < n then Fin.natAdd n ⟨i.val, h⟩
        else Fin.castAdd n ⟨i.val - n, by omega⟩) = prodSet B A := by
      ext x; simp only [prodSet, mem_image, mem_union, mem_map, Function.Embedding.coeFn_mk]
      constructor
      · rintro ⟨y, (⟨i, hi, rfl⟩ | ⟨j, hj, rfl⟩), rfl⟩
        · refine Or.inr ⟨i, hi, ?_⟩
          apply Fin.ext; simp [i.isLt]
        · refine Or.inl ⟨j, hj, ?_⟩
          apply Fin.ext; simp
      · rintro (⟨j, hj, rfl⟩ | ⟨i, hi, rfl⟩)
        · refine ⟨Fin.natAdd n j, Or.inr ⟨j, hj, rfl⟩, ?_⟩
          apply Fin.ext; simp
        · refine ⟨Fin.castAdd n i, Or.inl ⟨i, hi, rfl⟩, ?_⟩
          apply Fin.ext; simp [i.isLt]
    refine ⟨mem_image.mpr ⟨(B, A), mem_product.mpr ⟨hAB.2, hAB.1⟩, ?_⟩, ?_⟩
    · exact hswap.symm
    · rw [← hX.2]
      exact card_image_of_injective _ (Equiv.injective _)
  · intro X1 _ X2 _ h
    exact image_injective (Equiv.injective _) h
  · intro Y hY
    rw [mem_filter] at hY
    obtain ⟨⟨B, A⟩, hBA, rfl⟩ := mem_image.mp hY.1
    rw [mem_product] at hBA
    refine ⟨prodSet A B, mem_filter.mpr ⟨mem_image.mpr ⟨(A, B), mem_product.mpr ⟨hBA.2, hBA.1⟩,
      rfl⟩, by rw [prodSet_card, add_comm, ← prodSet_card, hY.2]⟩, ?_⟩
    ext x; simp only [prodSet, mem_image, mem_union, mem_map, Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨y, (⟨i, hi, rfl⟩ | ⟨j, hj, rfl⟩), rfl⟩
      · exact Or.inr ⟨i, hi, Fin.ext (by simp [i.isLt])⟩
      · exact Or.inl ⟨j, hj, Fin.ext (by simp)⟩
    · rintro (⟨j, hj, rfl⟩ | ⟨i, hi, rfl⟩)
      · exact ⟨Fin.natAdd n j, Or.inr ⟨j, hj, rfl⟩, Fin.ext (by simp)⟩
      · exact ⟨Fin.castAdd n i, Or.inl ⟨i, hi, rfl⟩, Fin.ext (by simp [i.isLt])⟩

private lemma exists_pow_gt_sq_scaled {R : ℝ} (hR : 1 < R) {c : ℕ} (hc : 2 ≤ c) :
    ∃ t : ℕ, 1 ≤ t ∧ ((t * c + 1 : ℕ) : ℝ) ^ 2 < R ^ t := by
  let δ := R - 1
  have hδ : 0 < δ := by dsimp [δ]; linarith
  obtain ⟨T, hT⟩ := exists_nat_gt (100 * (c : ℝ) ^ 2 / δ ^ 3 + 10)
  refine ⟨T + 10, by omega, ?_⟩
  have ht3 : 3 ≤ T + 10 := by omega
  have ht10 : (10 : ℝ) ≤ ((T + 10 : ℕ) : ℝ) := by exact_mod_cast (show 10 ≤ T + 10 by omega)
  have hbinom : (((T + 10 : ℕ) : ℝ) * (((T + 10 : ℕ) : ℝ) - 1) *
      (((T + 10 : ℕ) : ℝ) - 2) / 6) * δ ^ 3 ≤ R ^ (T + 10) := by
    have h1 : R = 1 + δ := by dsimp [δ]; ring
    rw [h1, add_pow]
    have hle := single_le_sum
      (f := fun k => (1 : ℝ) ^ k * δ ^ (T + 10 - k) * ((T + 10).choose k : ℝ))
      (fun k _ => by positivity)
      (show T + 10 - 3 ∈ range (T + 10 + 1) from mem_range.mpr (by omega))
    rw [one_pow, one_mul, show T + 10 - (T + 10 - 3) = 3 by omega, Nat.choose_symm ht3] at hle
    have hN : 6 * (T + 10).choose 3 = (T + 10) * (T + 9) * (T + 8) := by
      have hmul := Nat.choose_mul_factorial_mul_factorial ht3
      have hfac : (T + 10).factorial = (T + 10) * (T + 9) * (T + 8) * (T + 7).factorial := by
        simp only [show T + 10 = (T + 9) + 1 by omega, show T + 9 = (T + 8) + 1 by omega,
          show T + 8 = (T + 7) + 1 by omega, Nat.factorial_succ]; ring
      rw [hfac, show T + 10 - 3 = T + 7 by omega, show Nat.factorial 3 = 6 by decide] at hmul
      have hpos : 0 < (T + 7).factorial := Nat.factorial_pos _
      nlinarith
    have hR' : ((T + 10).choose 3 : ℝ) =
        ((T + 10 : ℕ) : ℝ) * (((T + 10 : ℕ) : ℝ) - 1) * (((T + 10 : ℕ) : ℝ) - 2) / 6 := by
      have := congrArg (Nat.cast (R := ℝ)) hN
      push_cast at this ⊢; linarith
    rw [← hR', mul_comm]; exact hle
  have hcR : (2 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc
  set x : ℝ := ((T + 10 : ℕ) : ℝ)
  have hlhs : (((T + 10) * c + 1 : ℕ) : ℝ) ^ 2 ≤ 2 * (c : ℝ) ^ 2 * x ^ 2 := by
    have heq : (((T + 10) * c + 1 : ℕ) : ℝ) = x * (c : ℝ) + 1 := by dsimp [x]; push_cast; ring
    rw [heq]
    have hxc10 : 10 ≤ x * (c : ℝ) := by nlinarith
    have hxc2 : (x * (c : ℝ) + 1) ^ 2 = (x * (c : ℝ)) ^ 2 + 2 * (x * (c : ℝ)) + 1 := by ring
    have hsq1 : (x * (c : ℝ)) ^ 2 ≥ 10 * (x * (c : ℝ)) := by nlinarith
    nlinarith
  have hgtT : 100 * (c : ℝ) ^ 2 < x * δ ^ 3 := by
    have ht_gt : 100 * (c : ℝ) ^ 2 / δ ^ 3 < x := by dsimp [x]; push_cast; linarith
    exact (div_lt_iff₀ (by positivity : 0 < δ ^ 3)).mp ht_gt
  have h1 : x ^ 2 / 2 ≤ (x - 1) * (x - 2) := by nlinarith
  have h2 : x ^ 3 / 12 ≤ x * (x - 1) * (x - 2) / 6 := by
    have hm := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ x by linarith)
    linarith
  have h3 : 2 * (c : ℝ) ^ 2 * x ^ 2 < (x ^ 3 / 12) * δ ^ 3 := by
    have hm := mul_lt_mul_of_pos_right hgtT (show (0 : ℝ) < x ^ 2 / 12 by positivity)
    have hl : 100 * (c : ℝ) ^ 2 * (x ^ 2 / 12) = (25 / 3) * ((c : ℝ) ^ 2 * x ^ 2) := by ring
    have hr : x * δ ^ 3 * (x ^ 2 / 12) = (x ^ 3 / 12) * δ ^ 3 := by ring
    have hnn : 0 ≤ (c : ℝ) ^ 2 * x ^ 2 := by positivity
    linarith
  have h4 := mul_le_mul_of_nonneg_right h2 (by positivity : 0 ≤ δ ^ 3)
  linarith

/-- Product-trick uniformity reduction (Janzer Lemma 2 / MSV Lemma 2.1). -/
private lemma uniform_reduction
    (P : ∀ m, Finset (Finset (Fin m)) → Finset (Finset (Fin m)) → Prop)
    (hprod : ∀ {m1 m2} {A1 B1 A2 B2}, P m1 A1 B1 → P m2 A2 B2 →
      P (m1 + m2) (prodFam A1 A2) (prodFam B1 B2))
    (hequiv : ∀ {m1 m2} (e : Fin m1 ≃ Fin m2) {A B}, P m1 A B → P m2 (mapFam e A) (mapFam e B))
    (hsymm : ∀ {m} {A B}, P m A B → P m B A)
    (hmono : ∀ {m} {A A' B B' : Finset (Finset (Fin m))},
      A' ⊆ A → B' ⊆ B → P m A B → P m A' B')
    {M : ℕ} (hM : 1 ≤ M) {β : ℝ} (hβ : 0 < β)
    (hunif : ∀ (m k : ℕ) (𝒜 ℬ : Finset (Finset (Fin m))),
      P m 𝒜 ℬ → Uniform k 𝒜 ℬ → M ∣ k → ((𝒜.card * ℬ.card : ℕ) : ℝ) ≤ β ^ m) :
    ∀ (n : ℕ) (𝒜 ℬ : Finset (Finset (Fin n))), P n 𝒜 ℬ →
      ((𝒜.card * ℬ.card : ℕ) : ℝ) ≤ β ^ n := by
  intro n 𝒜 ℬ hP
  by_contra hgt
  push Not at hgt
  have hApos : 0 < 𝒜.card := by
    by_contra h; push Not at h
    have : 𝒜.card = 0 := by omega
    rw [this, zero_mul, Nat.cast_zero] at hgt
    linarith [pow_pos hβ n]
  have hBpos : 0 < ℬ.card := by
    by_contra h; push Not at h
    have : ℬ.card = 0 := by omega
    rw [this, mul_zero, Nat.cast_zero] at hgt
    linarith [pow_pos hβ n]
  have hn_pos : 1 ≤ n := by
    by_contra h; push Not at h
    have hn0 : n = 0 := by omega
    subst hn0
    have hle1 : 𝒜.card ≤ 1 := by
      calc 𝒜.card ≤ (univ : Finset (Finset (Fin 0))).card := card_le_card (subset_univ _)
        _ = 1 := by decide
    have hle2 : ℬ.card ≤ 1 := by
      calc ℬ.card ≤ (univ : Finset (Finset (Fin 0))).card := card_le_card (subset_univ _)
        _ = 1 := by decide
    have hle : ((𝒜.card * ℬ.card : ℕ) : ℝ) ≤ 1 := by
      have : 𝒜.card * ℬ.card ≤ 1 := by nlinarith
      exact_mod_cast this
    rw [pow_zero] at hgt; linarith
  -- Symmetrize: (𝒜1, ℬ1) = (𝒜 × ℬ, ℬ × 𝒜) on 2n
  let 𝒜1 := prodFam 𝒜 ℬ
  let ℬ1 := prodFam ℬ 𝒜
  have hP1 : P (n + n) 𝒜1 ℬ1 := hprod hP (hsymm hP)
  have hc1 : ((𝒜1.card * ℬ1.card : ℕ) : ℝ) = ((𝒜.card * ℬ.card : ℕ) : ℝ) ^ 2 := by
    rw [prodFam_card, prodFam_card]; push_cast; ring
  have hgt1 : β ^ (n + n) < ((𝒜1.card * ℬ1.card : ℕ) : ℝ) := by
    rw [hc1, pow_add]
    have hnn : 0 ≤ β ^ n := le_of_lt (pow_pos hβ n)
    nlinarith
  let R : ℝ := ((𝒜1.card * ℬ1.card : ℕ) : ℝ) / β ^ (n + n)
  have hR : 1 < R := (one_lt_div (pow_pos hβ (n + n))).mpr hgt1
  obtain ⟨t, ht1, ht_ineq⟩ := exists_pow_gt_sq_scaled hR (show 2 ≤ n + n by omega)
  obtain ⟨𝒜t, ℬt, hPt, hcAt, hcBt, _, hsymt⟩ :=
    pow_fam_exists t ht1 P (fun h1 h2 => hprod h1 h2) (fun e _ _ h => hequiv e h) hP1
  have hsym_slices := hsymt (prod_symm_slices 𝒜 ℬ)
  -- Pigeonhole over slice sizes k ∈ {0, ..., t*(n+n)}
  let N := t * (n + n)
  have hsumA : ∑ k ∈ range (N + 1), (𝒜t.filter fun X => X.card = k).card = 𝒜t.card := by
    rw [← card_biUnion]
    · congr 1; ext X; simp only [mem_biUnion, mem_range, mem_filter]
      constructor
      · rintro ⟨k, _, hX, _⟩; exact hX
      · intro hX
        have hle : X.card ≤ N := by
          calc X.card ≤ (univ : Finset (Fin N)).card := card_le_card (subset_univ X)
            _ = N := by simp
        exact ⟨X.card, by omega, hX, rfl⟩
    · intro k1 _ k2 _ hne
      change Disjoint _ _
      rw [disjoint_left]; intro X h1 h2
      rw [mem_filter] at h1 h2; exact hne (h1.2.symm.trans h2.2)
  have hex_k : ∃ k ∈ range (N + 1),
      𝒜t.card ≤ (N + 1) * (𝒜t.filter fun X => X.card = k).card := by
    by_contra hall; push Not at hall
    have hlt : ∑ k ∈ range (N + 1), (N + 1) * (𝒜t.filter fun X => X.card = k).card <
        ∑ _k ∈ range (N + 1), 𝒜t.card :=
      sum_lt_sum_of_nonempty ⟨0, mem_range.mpr (by omega)⟩ hall
    rw [← mul_sum, hsumA, sum_const, card_range, smul_eq_mul] at hlt
    omega
  obtain ⟨k0, _, hk0⟩ := hex_k
  let 𝒜u := 𝒜t.filter fun X => X.card = k0
  let ℬu := ℬt.filter fun X => X.card = k0
  have hPu : P N 𝒜u ℬu := hmono (filter_subset _ _) (filter_subset _ _) hPt
  have hu_unif : Uniform k0 𝒜u ℬu :=
    ⟨fun A hA => (mem_filter.mp hA).2, fun B hB => (mem_filter.mp hB).2⟩
  have hcard_eq : 𝒜u.card = ℬu.card := hsym_slices k0
  have hAu_gt : β ^ N < ((𝒜u.card * ℬu.card : ℕ) : ℝ) := by
    have hprod_t : ((𝒜t.card * ℬt.card : ℕ) : ℝ) = ((𝒜1.card * ℬ1.card : ℕ) : ℝ) ^ t := by
      rw [hcAt, hcBt]; push_cast; ring
    have hR_eq : R ^ t = ((𝒜t.card * ℬt.card : ℕ) : ℝ) / β ^ N := by
      dsimp [R, N]; rw [div_pow, hprod_t, ← pow_mul, mul_comm (n + n) t]
    rw [hR_eq, lt_div_iff₀ (pow_pos hβ N)] at ht_ineq
    have hN1 : ((𝒜t.card : ℝ)) ≤ ((N + 1 : ℕ) : ℝ) * (𝒜u.card : ℝ) := by exact_mod_cast hk0
    have hAB_eq : 𝒜t.card = ℬt.card := by
      rw [hcAt, hcBt, prodFam_card, prodFam_card, mul_comm]
    have hsq : ((𝒜t.card * ℬt.card : ℕ) : ℝ) ≤
        ((N + 1 : ℕ) : ℝ) ^ 2 * ((𝒜u.card * ℬu.card : ℕ) : ℝ) := by
      rw [← hAB_eq, ← hcard_eq, Nat.cast_mul, Nat.cast_mul]
      have hnn1 : (0 : ℝ) ≤ (𝒜t.card : ℝ) := Nat.cast_nonneg _
      have hnn2 : (0 : ℝ) ≤ ((N + 1 : ℕ) : ℝ) * (𝒜u.card : ℝ) := by positivity
      have hm := mul_le_mul hN1 hN1 hnn1 hnn2
      have heq : ((N + 1 : ℕ) : ℝ) * (𝒜u.card : ℝ) * (((N + 1 : ℕ) : ℝ) * (𝒜u.card : ℝ)) =
          ((N + 1 : ℕ) : ℝ) ^ 2 * ((𝒜u.card : ℝ) * (𝒜u.card : ℝ)) := by ring
      linarith
    have hpos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) ^ 2 := by positivity
    nlinarith
  -- Take M-th power to get uniformity M * k0 divisible by M
  obtain ⟨𝒜M, ℬM, hPM, hcAM, hcBM, huM, _⟩ :=
    pow_fam_exists M hM P (fun h1 h2 => hprod h1 h2) (fun e _ _ h => hequiv e h) hPu
  have hbound := hunif (M * N) (M * k0) 𝒜M ℬM hPM (huM k0 hu_unif) ⟨k0, rfl⟩
  have hgtM : β ^ (M * N) < ((𝒜M.card * ℬM.card : ℕ) : ℝ) := by
    rw [hcAM, hcBM, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, ← mul_pow, ← Nat.cast_mul,
      mul_comm M N, pow_mul]
    exact pow_lt_pow_left₀ hAu_gt (le_of_lt (pow_pos hβ N)) (by omega)
  linarith

/-! ### Part 4: Janzer's cancellative bound `|𝒜| |ℬ| ≤ (2269800 / 1000000)^n` -/

private lemma cancellative_uniform_le_pow {n k : ℕ} {𝒜 ℬ : Finset (Finset (Fin n))}
    (hcan : Cancellative 𝒜 ℬ) (hu : Uniform k 𝒜 ℬ) :
    𝒜.card * ℬ.card ≤ 2 ^ (2 * (n - k)) := by
  by_cases hA : 𝒜 = ∅
  · subst hA; simp
  by_cases hB : ℬ = ∅
  · subst hB; simp
  obtain ⟨A0, hA0⟩ := nonempty_iff_ne_empty.mpr hA
  obtain ⟨B0, hB0⟩ := nonempty_iff_ne_empty.mpr hB
  have hleA : 𝒜.card ≤ 2 ^ (n - k) := by
    have hinj : Set.InjOn (· \ B0) (𝒜 : Set (Finset (Fin n))) :=
      fun A1 h1 A2 h2 heq => hcan.1 A1 h1 A2 h2 B0 hB0 heq
    have hsub : 𝒜.image (· \ B0) ⊆ (univ \ B0).powerset := by
      intro X hX
      obtain ⟨A, _, rfl⟩ := mem_image.mp hX
      rw [mem_powerset]; intro x hx; rw [mem_sdiff] at hx ⊢; exact ⟨mem_univ _, hx.2⟩
    have hc : (univ \ B0).card = n - k := by
      rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, hu.2 B0 hB0]
    calc 𝒜.card = (𝒜.image (· \ B0)).card := (card_image_of_injOn hinj).symm
      _ ≤ (univ \ B0).powerset.card := card_le_card hsub
      _ = 2 ^ (n - k) := by rw [card_powerset, hc]
  have hleB : ℬ.card ≤ 2 ^ (n - k) := by
    have hinj : Set.InjOn (· \ A0) (ℬ : Set (Finset (Fin n))) :=
      fun B1 h1 B2 h2 heq => hcan.2 B1 h1 B2 h2 A0 hA0 heq
    have hsub : ℬ.image (· \ A0) ⊆ (univ \ A0).powerset := by
      intro X hX
      obtain ⟨B, _, rfl⟩ := mem_image.mp hX
      rw [mem_powerset]; intro x hx; rw [mem_sdiff] at hx ⊢; exact ⟨mem_univ _, hx.2⟩
    have hc : (univ \ A0).card = n - k := by
      rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, hu.1 A0 hA0]
    calc ℬ.card = (ℬ.image (· \ A0)).card := (card_image_of_injOn hinj).symm
      _ ≤ (univ \ A0).powerset.card := card_le_card hsub
      _ = 2 ^ (n - k) := by rw [card_powerset, hc]
  calc 𝒜.card * ℬ.card ≤ 2 ^ (n - k) * 2 ^ (n - k) := Nat.mul_le_mul hleA hleB
    _ = 2 ^ (2 * (n - k)) := by rw [← pow_add, two_mul]

private noncomputable def fJanzer (p q : ℝ) : ℝ := p * H q + q * H p

-- Janzer Lemma 5: on [1/2, 2/3], H(4/(9p)) + (4/(9p)) * ln((1-p)/p) > 0
private def lem5Check : Bool :=
  let checkSeg (an ad bn bd : ℕ) : Bool :=
    let un := 4 * ad
    let ud := 9 * an
    let (hLo, _, ok1) := hFastBounds un ud
    let (dLo, _, ok2) := lnFastBounds (bd - bn) bn
    ok1 && ok2 && decide ((ud : ℤ) * hLo + (un : ℤ) * dLo > 0)
  checkSeg 12 24 13 24 && checkSeg 13 24 14 24 &&
  checkSeg 14 24 15 24 && checkSeg 15 24 16 24

private lemma lem5Check_true : lem5Check = true := by decide

private lemma janzer_lem5_seg (an ad bn bd : ℕ) (han : 0 < an) (hbn : bn < bd)
    (ha_lo : ad ≤ 2 * an) (hb_hi : 3 * bn ≤ 2 * bd)
    (hcheck :
      let un := 4 * ad
      let ud := 9 * an
      let (hLo, _, ok1) := hFastBounds un ud
      let (dLo, _, ok2) := lnFastBounds (bd - bn) bn
      (ok1 && ok2 && decide ((ud : ℤ) * hLo + (un : ℤ) * dLo > 0)) = true)
    {p : ℝ} (hp1 : (an : ℝ) / (ad : ℝ) ≤ p) (hp2 : p ≤ (bn : ℝ) / (bd : ℝ)) :
    0 < H (4 / (9 * p)) + (4 / (9 * p)) * Real.log ((1 - p) / p) := by
  set un := 4 * ad
  set ud := 9 * an
  have hok1 : (hFastBounds un ud).2.2 = true := by
    simp only [Bool.and_eq_true] at hcheck; exact hcheck.1.1
  have hok2 : (lnFastBounds (bd - bn) bn).2.2 = true := by
    simp only [Bool.and_eq_true] at hcheck; exact hcheck.1.2
  have hposZ : (ud : ℤ) * (hFastBounds un ud).1 +
      (un : ℤ) * (lnFastBounds (bd - bn) bn).1 > 0 := by
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hcheck; exact hcheck.2
  have hh := hFastBounds_sound un ud hok1
  have hd := lnFastBounds_sound (bd - bn) bn hok2
  have had : 0 < ad := by omega
  have hbd : 0 < bd := by omega
  have hp_lo : (1 / 2 : ℝ) ≤ p := by
    have h1 : (ad : ℝ) ≤ 2 * (an : ℝ) := by exact_mod_cast ha_lo
    have : (1 / 2 : ℝ) ≤ (an : ℝ) / (ad : ℝ) := by
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]; linarith
    linarith
  have hp_hi : p ≤ 2 / 3 := by
    have h1 : 3 * (bn : ℝ) ≤ 2 * (bd : ℝ) := by exact_mod_cast hb_hi
    have : (bn : ℝ) / (bd : ℝ) ≤ 2 / 3 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    linarith
  have hp_pos : 0 < p := by linarith
  have hu_le : 4 / (9 * p) ≤ (un : ℝ) / (ud : ℝ) := by
    dsimp [un, ud]
    have hpa : (an : ℝ) ≤ p * (ad : ℝ) := (div_le_iff₀ (by positivity : (0 : ℝ) < ad)).mp hp1
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    push_cast; nlinarith
  have hu_ge : (1 / 2 : ℝ) ≤ 4 / (9 * p) := by
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]; linarith
  have hu_le1 : (un : ℝ) / (ud : ℝ) ≤ 1 := by
    dsimp [un, ud]
    rw [div_le_one (by positivity)]; push_cast
    have : (ad : ℝ) ≤ 2 * (an : ℝ) := by exact_mod_cast ha_lo
    linarith
  have hH_ge : H ((un : ℝ) / (ud : ℝ)) ≤ H (4 / (9 * p)) :=
    H_antitoneOn_half ⟨hu_ge, by linarith⟩ ⟨by linarith, hu_le1⟩ hu_le
  have hlog_ge : Real.log (((bd - bn : ℕ) : ℝ) / (bn : ℝ)) ≤ Real.log ((1 - p) / p) := by
    have hbn_pos : 0 < bn := by
      by_contra h; push Not at h
      have : bn = 0 := by omega
      rw [this, Nat.cast_zero, zero_div] at hp2; linarith
    have h1sub : ((bd - bn : ℕ) : ℝ) / (bn : ℝ) =
        (1 - (bn : ℝ) / (bd : ℝ)) / ((bn : ℝ) / (bd : ℝ)) := by
      rw [Nat.cast_sub (le_of_lt hbn)]
      field_simp [ne_of_gt (show (0 : ℝ) < bd by positivity),
        ne_of_gt (show (0 : ℝ) < bn by positivity)]
    have hpos_lhs : (0 : ℝ) < ((bd - bn : ℕ) : ℝ) / (bn : ℝ) :=
      div_pos (by exact_mod_cast Nat.sub_pos_of_lt hbn) (by positivity)
    rw [h1sub] at hpos_lhs ⊢
    refine Real.log_le_log hpos_lhs ?_
    have hbnR : (0 : ℝ) < (bn : ℝ) / (bd : ℝ) := by positivity
    rw [div_le_div_iff₀ hbnR hp_pos]
    nlinarith
  have hlog_neg : Real.log ((1 - p) / p) ≤ 0 :=
    Real.log_nonpos (div_nonneg (by linarith) (le_of_lt hp_pos))
      ((div_le_one hp_pos).mpr (by linarith))
  have hmul_ge : ((un : ℝ) / (ud : ℝ)) * Real.log (((bd - bn : ℕ) : ℝ) / (bn : ℝ)) ≤
      (4 / (9 * p)) * Real.log ((1 - p) / p) := by
    have h1 : ((un : ℝ) / (ud : ℝ)) * Real.log (((bd - bn : ℕ) : ℝ) / (bn : ℝ)) ≤
        ((un : ℝ) / (ud : ℝ)) * Real.log ((1 - p) / p) :=
      mul_le_mul_of_nonneg_left hlog_ge (by positivity)
    have h2 : ((un : ℝ) / (ud : ℝ)) * Real.log ((1 - p) / p) ≤
        (4 / (9 * p)) * Real.log ((1 - p) / p) :=
      mul_le_mul_of_nonpos_right hu_le hlog_neg
    linarith
  have hS : (0 : ℝ) < (S : ℝ) := by dsimp [S]; norm_num
  have hnum_pos : (0 : ℝ) < ((hFastBounds un ud).1 : ℝ) / (S : ℝ) +
      ((un : ℝ) / (ud : ℝ)) * (((lnFastBounds (bd - bn) bn).1 : ℝ) / (S : ℝ)) := by
    have hR : (0 : ℝ) < (ud : ℝ) * ((hFastBounds un ud).1 : ℝ) +
        (un : ℝ) * ((lnFastBounds (bd - bn) bn).1 : ℝ) := by exact_mod_cast hposZ
    have hden : (0 : ℝ) < (ud : ℝ) * (S : ℝ) := by positivity
    have heq : ((hFastBounds un ud).1 : ℝ) / (S : ℝ) +
        ((un : ℝ) / (ud : ℝ)) * (((lnFastBounds (bd - bn) bn).1 : ℝ) / (S : ℝ)) =
        ((ud : ℝ) * ((hFastBounds un ud).1 : ℝ) +
          (un : ℝ) * ((lnFastBounds (bd - bn) bn).1 : ℝ)) / ((ud : ℝ) * (S : ℝ)) := by
      field_simp [ne_of_gt hS, show (ud : ℝ) ≠ 0 by positivity]
    rw [heq]; exact div_pos hR hden
  have hmul2 : ((un : ℝ) / (ud : ℝ)) * (((lnFastBounds (bd - bn) bn).1 : ℝ) / (S : ℝ)) ≤
      ((un : ℝ) / (ud : ℝ)) * Real.log (((bd - bn : ℕ) : ℝ) / (bn : ℝ)) :=
    mul_le_mul_of_nonneg_left hd.2.2.1 (by positivity)
  linarith [hh.2.2.1]

private lemma janzer_lem5_deriv_pos {p : ℝ} (hp1 : (1 / 2 : ℝ) ≤ p) (hp2 : p ≤ 2 / 3) :
    0 < H (4 / (9 * p)) + (4 / (9 * p)) * Real.log ((1 - p) / p) := by
  have hc := lem5Check_true
  dsimp [lem5Check] at hc
  simp only [Bool.and_eq_true] at hc
  by_cases h1 : p ≤ (13 : ℝ) / 24
  · exact janzer_lem5_seg 12 24 13 24 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by simpa [Bool.and_eq_true] using hc.1.1.1) (by push_cast; linarith) (by push_cast; linarith)
  · by_cases h2 : p ≤ (14 : ℝ) / 24
    · exact janzer_lem5_seg 13 24 14 24 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by simpa [Bool.and_eq_true] using hc.1.1.2)
        (by push_cast; linarith) (by push_cast; linarith)
    · by_cases h3 : p ≤ (15 : ℝ) / 24
      · exact janzer_lem5_seg 14 24 15 24 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by simpa [Bool.and_eq_true] using hc.1.2)
          (by push_cast; linarith) (by push_cast; linarith)
      · exact janzer_lem5_seg 15 24 16 24 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by simpa [Bool.and_eq_true] using hc.2) (by push_cast; linarith) (by push_cast; linarith)

private lemma janzer_diag_mono {κ b s : ℝ} (hκ : 0 ≤ κ)
    (hb : 0 < b) (hbs : b ≤ s) (hs : s ≤ 2 / 3) :
    2 * b * H b + 2 * κ * b ≤ 2 * s * H s + 2 * κ * s := by
  let φ : ℝ → ℝ := fun x => 2 * x * H x + 2 * κ * x
  have hφ_deriv : ∀ x ∈ Set.Ioo b s,
      HasDerivAt φ (2 * (H x + x * Real.log ((1 - x) / x) + κ)) x := by
    intro x hx
    have hx0 : 0 < x := lt_trans hb hx.1
    have hx1 : x < 1 := by linarith [hx.2]
    have h1 := ((hasDerivAt_id' x).const_mul 2).mul (H_hasDerivAt hx0 hx1)
    have h2 := (hasDerivAt_id' x).const_mul (2 * κ)
    exact (h1.add h2).congr_deriv (by ring)
  have hφ_cont : ContinuousOn φ (Set.Icc b s) :=
    ((continuous_const.mul continuous_id).continuousOn.mul
      (H_continuousOn.mono (Set.Icc_subset_Icc (le_of_lt hb) (by linarith)))).add
      (continuous_const.mul continuous_id).continuousOn
  have hφ_mono : MonotoneOn φ (Set.Icc b s) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc b s) hφ_cont ?_ ?_
    · intro x hx; rw [interior_Icc] at hx
      exact (hφ_deriv x hx).differentiableAt.differentiableWithinAt
    · intro x hx; rw [interior_Icc] at hx
      rw [(hφ_deriv x hx).deriv]
      have hx0 : 0 < x := lt_trans hb hx.1
      have hx23 : x ≤ 2 / 3 := by linarith [hx.2]
      by_cases hx_half : x ≤ 1 / 2
      · have hlog_nn : 0 ≤ Real.log ((1 - x) / x) :=
          Real.log_nonneg ((one_le_div hx0).mpr (by linarith))
        have hHx : 0 ≤ H x := H_nonneg (le_of_lt hx0) (by linarith)
        nlinarith
      · push Not at hx_half
        have hpos5 := janzer_lem5_deriv_pos (le_of_lt hx_half) hx23
        have hxle : x ≤ 4 / (9 * x) := by rw [le_div_iff₀ (by linarith)]; nlinarith
        have hHge : H (4 / (9 * x)) ≤ H x :=
          H_antitoneOn_half ⟨le_of_lt hx_half, by linarith⟩
            ⟨by linarith, by rw [div_le_one (by linarith)]; linarith⟩ hxle
        have hlog_neg : Real.log ((1 - x) / x) ≤ 0 :=
          Real.log_nonpos (div_nonneg (by linarith) (le_of_lt hx0))
            ((div_le_one hx0).mpr (by linarith))
        have hmul : (4 / (9 * x)) * Real.log ((1 - x) / x) ≤ x * Real.log ((1 - x) / x) :=
          mul_le_mul_of_nonpos_right hxle hlog_neg
        linarith
  exact hφ_mono (Set.left_mem_Icc.mpr hbs) (Set.right_mem_Icc.mpr hbs) hbs

private lemma janzer_horiz_mono {γ κ b u v : ℝ} (hγ : 9 / 4 ≤ γ) (hκ : 0 ≤ κ)
    (hb0 : 0 < b) (hb1 : b ≤ 1) (hu0 : 0 ≤ u) (huv : u ≤ v) (hvb : v ≤ b) (hvprod : v * b ≤ 1 / γ) :
    fJanzer u b + κ * (u + b) ≤ fJanzer v b + κ * (v + b) := by
  have hγpos : 0 < γ := by linarith
  let ψ : ℝ → ℝ := fun x => fJanzer x b + κ * (x + b)
  have hψ_cont : ContinuousOn ψ (Set.Icc u v) := by
    have h1 : ContinuousOn (fun x => x * H b) (Set.Icc u v) :=
      (continuous_id.mul continuous_const).continuousOn
    have h2 : ContinuousOn (fun x => b * H x) (Set.Icc u v) :=
      continuousOn_const.mul (H_continuousOn.mono (Set.Icc_subset_Icc hu0 (by linarith)))
    have h3 : ContinuousOn (fun x => κ * (x + b)) (Set.Icc u v) :=
      (continuous_const.mul (continuous_id.add continuous_const)).continuousOn
    exact (h1.add h2).add h3
  have hψ_deriv : ∀ x ∈ Set.Ioo u v,
      HasDerivAt ψ (H b + b * Real.log ((1 - x) / x) + κ) x := by
    intro x hx
    have hx0 : 0 < x := by linarith [hx.1]
    have hx1 : x < 1 := by
      by_contra h; push Not at h
      have h1 : (1 : ℝ) ≤ 1 / γ := by nlinarith [hx.2]
      have : γ ≤ 1 := by have := (le_div_iff₀ hγpos).mp h1; linarith
      linarith
    have h1 : HasDerivAt (fun y => y * H b) (H b) x :=
      ((hasDerivAt_id' x).mul_const (H b)).congr_deriv (by ring)
    have h2 : HasDerivAt (fun y => b * H y) (b * Real.log ((1 - x) / x)) x :=
      (H_hasDerivAt hx0 hx1).const_mul b
    have h3 : HasDerivAt (fun y => κ * (y + b)) κ x :=
      (((hasDerivAt_id' x).add_const b).const_mul κ).congr_deriv (by ring)
    exact ((h1.add h2).add h3).congr_deriv (by ring)
  have hmono : MonotoneOn ψ (Set.Icc u v) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc u v) hψ_cont ?_ ?_
    · intro x hx; rw [interior_Icc] at hx
      exact (hψ_deriv x hx).differentiableAt.differentiableWithinAt
    · intro x hx; rw [interior_Icc] at hx
      rw [(hψ_deriv x hx).deriv]
      have hx0 : 0 < x := by linarith [hx.1]
      by_cases hx_half : x ≤ 1 / 2
      · have hlog_nn : 0 ≤ Real.log ((1 - x) / x) :=
          Real.log_nonneg ((one_le_div hx0).mpr (by linarith))
        have hHb_nn : 0 ≤ H b := H_nonneg (le_of_lt hb0) hb1
        nlinarith
      · push Not at hx_half
        have h49 : 1 / γ ≤ 4 / 9 := by rw [div_le_div_iff₀ hγpos (by norm_num)]; linarith
        have hxb : x * b ≤ 4 / 9 := by nlinarith [hx.2]
        have hx23 : x ≤ 2 / 3 := by nlinarith [hx.2]
        have hble : b ≤ 4 / (9 * x) := by rw [le_div_iff₀ (by linarith)]; linarith
        have hpos5 := janzer_lem5_deriv_pos (le_of_lt hx_half) hx23
        have hHge : H (4 / (9 * x)) ≤ H b :=
          H_antitoneOn_half ⟨by linarith [hx.2], hb1⟩
            ⟨by linarith [hx.2], by rw [div_le_one (by linarith)]; linarith⟩ hble
        have hlog_neg : Real.log ((1 - x) / x) ≤ 0 :=
          Real.log_nonpos (div_nonneg (by linarith [hx.2]) (le_of_lt hx0))
            ((div_le_one hx0).mpr (by linarith))
        have hmul : (4 / (9 * x)) * Real.log ((1 - x) / x) ≤ b * Real.log ((1 - x) / x) :=
          mul_le_mul_of_nonpos_right hble hlog_neg
        linarith
  exact hmono (Set.left_mem_Icc.mpr huv) (Set.right_mem_Icc.mpr huv) huv

private lemma janzer_push_to_hyperbola {γ κ p q : ℝ} (hγ : 9 / 4 ≤ γ) (hκ : 0 ≤ κ)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hpq : p * q ≤ 1 / γ) :
    ∃ p' : ℝ, 1 / γ ≤ p' ∧ p' ≤ 1 ∧
      fJanzer p q + κ * (p + q) ≤ fJanzer p' (1 / (γ * p')) + κ * (p' + 1 / (γ * p')) := by
  have hγpos : 0 < γ := by linarith
  suffices hsym : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 1 → a * b ≤ 1 / γ →
      ∃ p' : ℝ, 1 / γ ≤ p' ∧ p' ≤ 1 ∧
        fJanzer a b + κ * (a + b) ≤ fJanzer p' (1 / (γ * p')) + κ * (p' + 1 / (γ * p')) by
    rcases le_total p q with hle | hle
    · exact hsym p q hp0 hle hq1 hpq
    · obtain ⟨p', hp'1, hp'2, hbd⟩ := hsym q p hq0 hle hp1 (by linarith)
      refine ⟨p', hp'1, hp'2, ?_⟩
      have hcomm : fJanzer p q + κ * (p + q) = fJanzer q p + κ * (q + p) := by
        dsimp [fJanzer]; ring
      linarith
  intro a b ha0 hab hb1 hab_prod
  let s := 1 / Real.sqrt γ
  have hs0 : 0 < s := by dsimp [s]; positivity
  have hs_sq : s * s = 1 / γ := by
    dsimp [s]; rw [div_mul_div_comm, one_mul, Real.mul_self_sqrt (le_of_lt hγpos)]
  have hs23 : s ≤ 2 / 3 := by
    dsimp [s]; rw [div_le_div_iff₀ (Real.sqrt_pos.mpr hγpos) (by norm_num)]
    have : (3 / 2 : ℝ) ≤ Real.sqrt γ := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3 / 2)]
      exact Real.sqrt_le_sqrt (by linarith)
    linarith
  have hinv_s : 1 / (γ * s) = s := by
    field_simp [ne_of_gt hγpos, ne_of_gt hs0]
    have := congrArg (· * γ) hs_sq
    field_simp [ne_of_gt hγpos] at this; linarith
  by_cases hb_small : b < 1 / γ
  · have hH_mono : MonotoneOn H (Set.Icc (0 : ℝ) (1 / 2)) := by
      intro x hx y hy hxy
      rw [← H_symm x, ← H_symm y]
      exact H_antitoneOn_half ⟨by linarith [hy.2], by linarith [hy.1]⟩
        ⟨by linarith [hx.2], by linarith [hx.1]⟩ (by linarith)
    have h12 : (1 / γ : ℝ) ≤ 1 / 2 := by rw [div_le_div_iff₀ hγpos (by norm_num)]; linarith
    by_cases hγ4 : 4 ≤ γ
    · have hs_half : s ≤ 1 / 2 := by
        dsimp [s]; rw [div_le_div_iff₀ (Real.sqrt_pos.mpr hγpos) (by norm_num)]
        have : (2 : ℝ) ≤ Real.sqrt γ := by
          rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
          exact Real.sqrt_le_sqrt (by linarith)
        linarith
      have h1γ_s : 1 / γ ≤ s := by nlinarith [hs_sq]
      have hHa : H a ≤ H s := hH_mono ⟨ha0, by linarith⟩ ⟨le_of_lt hs0, hs_half⟩ (by linarith)
      have hHb : H b ≤ H s := hH_mono ⟨by linarith, by linarith⟩ ⟨le_of_lt hs0, hs_half⟩
        (by linarith)
      have hHs : 0 ≤ H s := H_nonneg (le_of_lt hs0) (by linarith)
      refine ⟨s, h1γ_s, by linarith, ?_⟩
      rw [hinv_s]; dsimp [fJanzer]; nlinarith
    · have hs_gt : (1 / 2 : ℝ) < s := by
        dsimp [s]; rw [div_lt_div_iff₀ (by norm_num) (Real.sqrt_pos.mpr hγpos)]
        have : Real.sqrt γ < 2 := by
          rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
          exact Real.sqrt_lt_sqrt (le_of_lt hγpos) (by linarith)
        linarith
      have hHa : H a ≤ H (1 / 2) := hH_mono ⟨ha0, by linarith⟩ ⟨by norm_num, le_rfl⟩ (by linarith)
      have hHb : H b ≤ H (1 / 2) := hH_mono ⟨by linarith, by linarith⟩ ⟨by norm_num, le_rfl⟩
        (by linarith)
      have hHhalf : 0 ≤ H (1 / 2) := H_nonneg (by norm_num) (by norm_num)
      have hstep1 : fJanzer a b + κ * (a + b) ≤ 2 * (1 / 2) * H (1 / 2) + 2 * κ * (1 / 2) := by
        dsimp [fJanzer]; nlinarith
      have hstep2 := janzer_diag_mono hκ (by norm_num) (le_of_lt hs_gt) hs23
      refine ⟨s, by nlinarith [hs_sq, hs23, hs0], by linarith, ?_⟩
      rw [hinv_s]; dsimp [fJanzer] at hstep1 ⊢; linarith
  · push Not at hb_small
    have hbpos : 0 < b := lt_of_lt_of_le (div_pos one_pos hγpos) hb_small
    by_cases hb_hi : 1 / γ ≤ b * b
    · let xmax := 1 / (γ * b)
      have hax : a ≤ xmax := by
        dsimp [xmax]; rw [le_div_iff₀ (mul_pos hγpos hbpos)]
        have := mul_le_mul_of_nonneg_left hab_prod (le_of_lt hγpos)
        field_simp [ne_of_gt hγpos] at this; linarith
      have hxb : xmax ≤ b := by
        dsimp [xmax]; rw [div_le_iff₀ (mul_pos hγpos hbpos)]
        have := (div_le_iff₀ hγpos).mp hb_hi; linarith
      have hstep := janzer_horiz_mono hγ hκ hbpos hb1 ha0 hax hxb (by
        dsimp [xmax]; field_simp [ne_of_gt hγpos, ne_of_gt hbpos]; exact le_rfl)
      refine ⟨b, hb_small, hb1, ?_⟩
      have hcomm : fJanzer b (1 / (γ * b)) + κ * (b + 1 / (γ * b)) =
          fJanzer xmax b + κ * (xmax + b) := by dsimp [fJanzer, xmax]; ring
      linarith
    · push Not at hb_hi
      have hstep1 := janzer_horiz_mono hγ hκ hbpos hb1 ha0 hab le_rfl (le_of_lt hb_hi)
      have hbs : b ≤ s := by nlinarith [hs_sq]
      have hstep2 := janzer_diag_mono hκ hbpos hbs hs23
      refine ⟨s, by nlinarith [hs_sq, hs23, hs0], by linarith, ?_⟩
      rw [hinv_s]; dsimp [fJanzer] at hstep1 ⊢; linarith

-- Janzer Lemma 7 (sigmaopt)
private noncomputable def gLog (x : ℝ) : ℝ := Real.log (1 - x) / x

private lemma gLog_hasDerivAt {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    HasDerivAt gLog (-1 / (x * (1 - x)) - gLog x / x) x := by
  have hx1' : 0 < 1 - x := by linarith
  have h1 : HasDerivAt (fun u : ℝ => Real.log (1 - u)) (-1 / (1 - x)) x :=
    (((hasDerivAt_id' x).const_sub 1).log (ne_of_gt hx1')).congr_deriv (by ring)
  have h := h1.div (hasDerivAt_id' x) (ne_of_gt hx0)
  refine h.congr_deriv ?_
  dsimp [gLog]; field_simp [ne_of_gt hx0, ne_of_gt hx1']

private lemma gLog_antitone : StrictAntiOn gLog (Set.Ioo (0 : ℝ) 1) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioo 0 1)
    (fun x hx => (gLog_hasDerivAt hx.1 hx.2).continuousAt.continuousWithinAt) ?_
  intro x hx
  rw [interior_Ioo] at hx
  rw [(gLog_hasDerivAt hx.1 hx.2).deriv]
  have hx1 : 0 < 1 - x := by linarith [hx.2]
  have hstrict : -Real.log (1 - x) < x / (1 - x) := by
    let y := x / (1 - x)
    have hy : 0 < y := div_pos hx.1 hx1
    have h1y : 1 + y = 1 / (1 - x) := by dsimp [y]; field_simp [ne_of_gt hx1]; ring
    have hlt : Real.log (1 + y) < y := by
      have hs := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr (show 0 < 1 + y by linarith))
      have h2s : Real.log (1 + y) = 2 * Real.log (Real.sqrt (1 + y)) := by
        rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ← Real.log_pow, Real.sq_sqrt (by linarith)]
      have hsqrt_lt : Real.sqrt (1 + y) < 1 + y / 2 := by
        rw [Real.sqrt_lt' (by linarith)]; nlinarith
      linarith
    rw [h1y, one_div, Real.log_inv] at hlt
    exact hlt
  dsimp [gLog]
  have heq : -1 / (x * (1 - x)) - Real.log (1 - x) / x / x =
      (-x / (1 - x) - Real.log (1 - x)) / x ^ 2 := by
    field_simp [ne_of_gt hx.1, ne_of_gt hx1]
  rw [heq]
  exact div_neg_of_neg_of_pos (by rw [neg_div]; linarith) (sq_pos_of_pos hx.1)

private lemma janzer_aux_neg {a : ℝ} (ha : 1 < a) : -a + 1 / a + 2 * Real.log a < 0 := by
  let ψ : ℝ → ℝ := fun u => -u + 1 / u + 2 * Real.log u
  have hd : ∀ u ∈ Set.Ici (1 : ℝ), HasDerivAt ψ (-((1 - u) ^ 2 / u ^ 2)) u := by
    intro u hu
    have hu1 : 1 ≤ u := hu
    have hu0 : 0 < u := by linarith
    have h1 : HasDerivAt (fun x : ℝ => -x) (-1) u := (hasDerivAt_id' u).neg
    have h2 : HasDerivAt (fun x : ℝ => 1 / x) (-1 / u ^ 2) u :=
      ((hasDerivAt_const u (1 : ℝ)).div (hasDerivAt_id' u) (ne_of_gt hu0)).congr_deriv (by ring)
    have h3 : HasDerivAt (fun x : ℝ => 2 * Real.log x) (2 * u⁻¹) u :=
      (Real.hasDerivAt_log (ne_of_gt hu0)).const_mul 2
    exact ((h1.add h2).add h3).congr_deriv (by field_simp [ne_of_gt hu0]; ring)
  have hanti : StrictAntiOn ψ (Set.Ici 1) := by
    refine strictAntiOn_of_deriv_neg (convex_Ici 1)
      (fun u hu => (hd u hu).continuousAt.continuousWithinAt) ?_
    intro u hu
    rw [interior_Ici] at hu
    have hu1 : 1 < u := hu
    rw [(hd u (Set.mem_Ici.mpr (le_of_lt hu1))).deriv]
    have h1 : 0 < (1 - u) ^ 2 := sq_pos_of_ne_zero (by linarith)
    have h2 : 0 < u ^ 2 := sq_pos_of_pos (by linarith)
    have : 0 < (1 - u) ^ 2 / u ^ 2 := div_pos h1 h2
    linarith
  have hψ1 : ψ 1 = 0 := by simp [ψ]
  have := hanti (Set.mem_Ici.mpr (le_refl (1 : ℝ))) (Set.mem_Ici.mpr (le_of_lt ha)) ha
  rwa [hψ1] at this

private lemma janzer_sigmaopt {γ p0 : ℝ} (hγ : 1 < γ)
    (hp0_lo : 1 / γ < p0) (hp0_lt : p0 < 1 / (γ * p0)) :
    let q0 := 1 / (γ * p0)
    let κ := (1 / γ) * (gLog p0 - gLog q0) / (q0 - p0)
    0 < κ ∧
    ∀ p : ℝ, 1 / γ ≤ p → p ≤ 1 →
      fJanzer p (1 / (γ * p)) + κ * (p + 1 / (γ * p)) ≤
      fJanzer p0 q0 + κ * (p0 + q0) := by
  intro q0 κ
  have hγpos : 0 < γ := by linarith
  have hp0_pos : 0 < p0 := lt_trans (div_pos one_pos hγpos) hp0_lo
  have hq0_lt1 : q0 < 1 := by
    dsimp [q0]; rw [div_lt_one (mul_pos hγpos hp0_pos)]
    have := (div_lt_iff₀ hγpos).mp hp0_lo; linarith
  have hκ_pos : 0 < κ := by
    have hgt : gLog q0 < gLog p0 :=
      gLog_antitone ⟨hp0_pos, lt_trans hp0_lt hq0_lt1⟩
        ⟨lt_trans hp0_pos hp0_lt, hq0_lt1⟩ hp0_lt
    dsimp [κ]
    exact div_pos (mul_pos (div_pos one_pos hγpos) (by linarith)) (by linarith)
  refine ⟨hκ_pos, ?_⟩
  let s := 1 / Real.sqrt γ
  have hs0 : 0 < s := by dsimp [s]; positivity
  have hs_sq : s * s = 1 / γ := by
    dsimp [s]; rw [div_mul_div_comm, one_mul, Real.mul_self_sqrt (le_of_lt hγpos)]
  have hp0_s : p0 < s := by
    have : p0 * p0 < 1 / γ := by
      have := (lt_div_iff₀ (mul_pos hγpos hp0_pos)).mp hp0_lt
      rw [lt_div_iff₀ hγpos]; linarith
    nlinarith [hs_sq]
  -- By p ↔ 1/(γ*p) symmetry, WLOG p ∈ [1/γ, s]
  suffices hhalf : ∀ p : ℝ, 1 / γ ≤ p → p ≤ s →
      fJanzer p (1 / (γ * p)) + κ * (p + 1 / (γ * p)) ≤
      fJanzer p0 q0 + κ * (p0 + q0) by
    intro p hp1 hp2
    rcases le_total p s with hle | hle
    · exact hhalf p hp1 hle
    · let p' := 1 / (γ * p)
      have hp_pos : 0 < p := lt_of_lt_of_le (div_pos one_pos hγpos) hp1
      have hp'1 : 1 / γ ≤ p' := by
        dsimp [p']; rw [div_le_div_iff₀ hγpos (mul_pos hγpos hp_pos)]; nlinarith
      have hp's : p' ≤ s := by
        dsimp [p']; rw [div_le_iff₀ (mul_pos hγpos hp_pos)]
        have : γ * s * s = 1 := by
          have := congrArg (· * γ) hs_sq
          field_simp [ne_of_gt hγpos] at this; linarith
        nlinarith
      have hinv : 1 / (γ * p') = p := by
        dsimp [p']; field_simp [ne_of_gt hγpos, ne_of_gt hp_pos]
      have hsym : fJanzer p (1 / (γ * p)) + κ * (p + 1 / (γ * p)) =
          fJanzer p' (1 / (γ * p')) + κ * (p' + 1 / (γ * p')) := by
        rw [hinv]; dsimp [p', fJanzer]; ring
      rw [hsym]; exact hhalf p' hp'1 hp's
  -- On (1/γ, s), define σ(p) = (gLog p - gLog (1/(γ*p))) / (1/(γ*p) - p) and show σ decreasing.
  let σ : ℝ → ℝ := fun p => (gLog p - gLog (1 / (γ * p))) / (1 / (γ * p) - p)
  have hσ_anti : StrictAntiOn σ (Set.Ioo (1 / γ) s) := by
    have hσ_deriv : ∀ p ∈ Set.Ioo (1 / γ) s,
        let q := 1 / (γ * p)
        HasDerivAt σ ((-(q - p) * (1 / (1 - p) + 1 / (1 - q)) +
          2 * p * gLog p - 2 * q * gLog q) / (p * (q - p) ^ 2)) p := by
      intro p hp
      set q := 1 / (γ * p)
      have hp_pos : 0 < p := lt_trans (div_pos one_pos hγpos) hp.1
      have hq_lt1 : q < 1 := by
        dsimp [q]; rw [div_lt_one (mul_pos hγpos hp_pos)]
        have := (div_lt_iff₀ hγpos).mp hp.1; linarith
      have hp_lt_q : p < q := by
        have hp2 : p * p < 1 / γ := by nlinarith [hp.2, hs_sq]
        dsimp [q]; rw [lt_div_iff₀ (mul_pos hγpos hp_pos)]
        have := (lt_div_iff₀ hγpos).mp hp2; linarith
      have hp_lt1 : p < 1 := lt_trans hp_lt_q hq_lt1
      have hq_pos : 0 < q := lt_trans hp_pos hp_lt_q
      have hq_deriv : HasDerivAt (fun u : ℝ => 1 / (γ * u)) (-q / p) p := by
        have h1 : HasDerivAt (fun u : ℝ => γ * u) γ p :=
          ((hasDerivAt_id' p).const_mul γ).congr_deriv (by ring)
        have h2 := (hasDerivAt_const p (1 : ℝ)).div h1 (ne_of_gt (mul_pos hγpos hp_pos))
        exact h2.congr_deriv (by dsimp [q]; field_simp [ne_of_gt hγpos, ne_of_gt hp_pos]; ring)
      have hgp := gLog_hasDerivAt hp_pos hp_lt1
      have hgq := (gLog_hasDerivAt hq_pos hq_lt1).comp p hq_deriv
      have hnum := hgp.sub hgq
      have hden := hq_deriv.sub (hasDerivAt_id' p)
      have hdiv := hnum.div hden (by linarith : q - p ≠ 0)
      refine hdiv.congr_deriv ?_
      have h1p : 1 - p ≠ 0 := by linarith
      have h1q : 1 - q ≠ 0 := by linarith
      have hqp : q - p ≠ 0 := by linarith
      simp only [Pi.sub_apply, Function.comp_apply]
      change (((-1 / (p * (1 - p)) - gLog p / p - (-1 / (q * (1 - q)) - gLog q / q) * (-q / p)) *
          (q - p) - (gLog p - gLog q) * (-q / p - 1)) / (q - p) ^ 2) = _
      field_simp [ne_of_gt hp_pos, ne_of_gt hq_pos, h1p, h1q, hqp]
      ring
    refine strictAntiOn_of_deriv_neg (convex_Ioo _ _)
      (fun p hp => (hσ_deriv p hp).continuousAt.continuousWithinAt) ?_
    intro p hp
    rw [interior_Ioo] at hp
    rw [(hσ_deriv p hp).deriv]
    set q := 1 / (γ * p)
    have hp_pos : 0 < p := lt_trans (div_pos one_pos hγpos) hp.1
    have hq_lt1 : q < 1 := by
      dsimp [q]; rw [div_lt_one (mul_pos hγpos hp_pos)]
      have := (div_lt_iff₀ hγpos).mp hp.1; linarith
    have hp_lt_q : p < q := by
      have hp2 : p * p < 1 / γ := by nlinarith [hp.2, hs_sq]
      dsimp [q]; rw [lt_div_iff₀ (mul_pos hγpos hp_pos)]
      have := (lt_div_iff₀ hγpos).mp hp2; linarith
    have h1p : 0 < 1 - p := by linarith
    have h1q : 0 < 1 - q := by linarith
    let a := (1 - p) / (1 - q)
    have ha : 1 < a := (one_lt_div h1q).mpr (by linarith)
    have hnum_eq : -(q - p) * (1 / (1 - p) + 1 / (1 - q)) +
        2 * p * gLog p - 2 * q * gLog q = -a + 1 / a + 2 * Real.log a := by
      have hpg : p * gLog p = Real.log (1 - p) := by
        dsimp [gLog]; field_simp [ne_of_gt hp_pos]
      have hqg : q * gLog q = Real.log (1 - q) := by
        dsimp [gLog]; field_simp [ne_of_gt (lt_trans hp_pos hp_lt_q)]
      rw [mul_assoc 2 p, hpg, mul_assoc 2 q, hqg]
      have hloga : Real.log a = Real.log (1 - p) - Real.log (1 - q) :=
        Real.log_div (ne_of_gt h1p) (ne_of_gt h1q)
      rw [hloga]; dsimp [a]
      field_simp [ne_of_gt h1p, ne_of_gt h1q]; ring
    rw [hnum_eq]
    exact div_neg_of_neg_of_pos (janzer_aux_neg ha)
      (mul_pos hp_pos (sq_pos_of_ne_zero (by linarith)))
  -- Compute derivative of L(p) = fJanzer p (1/(γ*p)) + κ*(p + 1/(γ*p)) on (1/γ, s)
  let L : ℝ → ℝ := fun p => fJanzer p (1 / (γ * p)) + κ * (p + 1 / (γ * p))
  have hL_cont : ContinuousOn L (Set.Icc (1 / γ) s) := by
    have hq_cont : ContinuousOn (fun p => 1 / (γ * p)) (Set.Icc (1 / γ) s) :=
      continuousOn_const.div (continuousOn_const.mul continuousOn_id) (fun p hp =>
        ne_of_gt (mul_pos hγpos (lt_of_lt_of_le (div_pos one_pos hγpos) hp.1)))
    have hHp : ContinuousOn H (Set.Icc (1 / γ) s) :=
      H_continuousOn.mono (Set.Icc_subset_Icc (le_of_lt (div_pos one_pos hγpos))
        (by
          have : 1 < Real.sqrt γ := by
            rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one hγ
          dsimp [s]; rw [div_le_one (Real.sqrt_pos.mpr hγpos)]; linarith))
    have hHq : ContinuousOn (fun p => H (1 / (γ * p))) (Set.Icc (1 / γ) s) :=
      H_continuousOn.comp hq_cont (fun p hp => by
        have hp_pos : 0 < p := lt_of_lt_of_le (div_pos one_pos hγpos) hp.1
        refine ⟨by positivity, ?_⟩
        rw [div_le_one (mul_pos hγpos hp_pos)]
        have := (div_le_iff₀ hγpos).mp hp.1; linarith)
    exact ((continuousOn_id.mul hHq).add (hq_cont.mul hHp)).add
      (continuousOn_const.mul (continuousOn_id.add hq_cont))
  have hL_deriv : ∀ p ∈ Set.Ioo (1 / γ) s,
      HasDerivAt L (((1 / (γ * p) - p) / p) * ((1 / γ) * σ p - κ)) p := by
    intro p hp
    set q := 1 / (γ * p)
    have hp_pos : 0 < p := lt_trans (div_pos one_pos hγpos) hp.1
    have hq_lt1 : q < 1 := by
      dsimp [q]; rw [div_lt_one (mul_pos hγpos hp_pos)]
      have := (div_lt_iff₀ hγpos).mp hp.1; linarith
    have hp_lt_q : p < q := by
      have hp2 : p * p < 1 / γ := by nlinarith [hp.2, hs_sq]
      dsimp [q]; rw [lt_div_iff₀ (mul_pos hγpos hp_pos)]
      have := (lt_div_iff₀ hγpos).mp hp2; linarith
    have hp_lt1 : p < 1 := lt_trans hp_lt_q hq_lt1
    have hq_pos : 0 < q := lt_trans hp_pos hp_lt_q
    have hq_deriv : HasDerivAt (fun u : ℝ => 1 / (γ * u)) (-q / p) p := by
      have h1 : HasDerivAt (fun u : ℝ => γ * u) γ p :=
        ((hasDerivAt_id' p).const_mul γ).congr_deriv (by ring)
      have h2 := (hasDerivAt_const p (1 : ℝ)).div h1 (ne_of_gt (mul_pos hγpos hp_pos))
      exact h2.congr_deriv (by dsimp [q]; field_simp [ne_of_gt hγpos, ne_of_gt hp_pos]; ring)
    have hHp := H_hasDerivAt hp_pos hp_lt1
    have hHq := (H_hasDerivAt hq_pos hq_lt1).comp p hq_deriv
    have hterm1 := (hasDerivAt_id' p).mul hHq
    have hterm2 := hq_deriv.mul hHp
    have hterm3 := ((hasDerivAt_id' p).add hq_deriv).const_mul κ
    have htot := (hterm1.add hterm2).add hterm3
    refine htot.congr_deriv ?_
    -- Algebra check: H(q) + p*(-q/p)*log((1-q)/q) + (-q/p)*H(p) + q*log((1-p)/p) + κ*(1 - q/p)
    -- = q*(log(1-p)/p - log(1-q)/q) + κ*(1 - q/p) = (q - p)/p * (p*q*(gLog p - gLog q)/(q-p) - κ)!
    have hlogp : Real.log ((1 - p) / p) = Real.log (1 - p) - Real.log p :=
      Real.log_div (by linarith) (ne_of_gt hp_pos)
    have hlogq : Real.log ((1 - q) / q) = Real.log (1 - q) - Real.log q :=
      Real.log_div (by linarith) (ne_of_gt hq_pos)
    have hqp : q - p ≠ 0 := by linarith
    have hγne : γ ≠ 0 := ne_of_gt hγpos
    have hpne : p ≠ 0 := ne_of_gt hp_pos
    have h1p2g : 1 - p ^ 2 * γ ≠ 0 := by
      have hp2 : p * p < 1 / γ := by nlinarith [hp.2, hs_sq]
      have := (lt_div_iff₀ hγpos).mp hp2
      nlinarith
    simp only [Function.comp_apply]
    change 1 * H q + p * (Real.log ((1 - q) / q) * (-q / p)) +
        (-q / p * H p + q * Real.log ((1 - p) / p)) + κ * (1 + -q / p) =
        ((q - p) / p) * ((1 / γ) * ((gLog p - gLog q) / (q - p)) - κ)
    dsimp only [H, gLog]
    rw [hlogp, hlogq]
    dsimp only [q] at hqp ⊢
    field_simp [hγne, hpne, hqp, h1p2g]
    field_simp [h1p2g]
    ring
  have hκ_eq : κ = (1 / γ) * σ p0 := by dsimp [κ, σ, q0]; ring
  -- Increasing on [1/γ, p0] and decreasing on [p0, s]
  have hinc : MonotoneOn L (Set.Icc (1 / γ) p0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (hL_cont.mono (Set.Icc_subset_Icc le_rfl (le_of_lt hp0_s))) ?_ ?_
    · intro p hp; rw [interior_Icc] at hp
      exact (hL_deriv p ⟨hp.1, lt_trans hp.2 hp0_s⟩).differentiableAt.differentiableWithinAt
    · intro p hp; rw [interior_Icc] at hp
      have hp_in : p ∈ Set.Ioo (1 / γ) s := ⟨hp.1, lt_trans hp.2 hp0_s⟩
      rw [(hL_deriv p hp_in).deriv, hκ_eq]
      have hσ_gt : σ p0 < σ p := hσ_anti hp_in ⟨hp0_lo, hp0_s⟩ hp.2
      have hp_pos : 0 < p := lt_trans (div_pos one_pos hγpos) hp.1
      have hqp : 0 < 1 / (γ * p) - p := by
        have hp2 : p * p < 1 / γ := by nlinarith [hp_in.2, hs_sq]
        have := (lt_div_iff₀ hγpos).mp hp2
        have : p < 1 / (γ * p) := by rw [lt_div_iff₀ (mul_pos hγpos hp_pos)]; linarith
        linarith
      exact mul_nonneg (div_nonneg (le_of_lt hqp) (le_of_lt hp_pos))
        (by nlinarith [div_pos one_pos hγpos])
  have hdec : AntitoneOn L (Set.Icc p0 s) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc _ _)
      (hL_cont.mono (Set.Icc_subset_Icc (le_of_lt hp0_lo) le_rfl)) ?_ ?_
    · intro p hp; rw [interior_Icc] at hp
      exact (hL_deriv p ⟨lt_trans hp0_lo hp.1, hp.2⟩).differentiableAt.differentiableWithinAt
    · intro p hp; rw [interior_Icc] at hp
      have hp_in : p ∈ Set.Ioo (1 / γ) s := ⟨lt_trans hp0_lo hp.1, hp.2⟩
      rw [(hL_deriv p hp_in).deriv, hκ_eq]
      have hσ_lt : σ p < σ p0 := hσ_anti ⟨hp0_lo, hp0_s⟩ hp_in hp.1
      have hp_pos : 0 < p := lt_trans (div_pos one_pos hγpos) hp_in.1
      have hqp : 0 < 1 / (γ * p) - p := by
        have hp2 : p * p < 1 / γ := by nlinarith [hp_in.2, hs_sq]
        have := (lt_div_iff₀ hγpos).mp hp2
        have : p < 1 / (γ * p) := by rw [lt_div_iff₀ (mul_pos hγpos hp_pos)]; linarith
        linarith
      exact mul_nonpos_of_nonneg_of_nonpos (div_nonneg (le_of_lt hqp) (le_of_lt hp_pos))
        (by nlinarith [div_pos one_pos hγpos])
  intro p hp1 hps
  rcases le_total p p0 with hle | hle
  · exact hinc ⟨hp1, hle⟩ ⟨le_of_lt hp0_lo, le_rfl⟩ hle
  · exact hdec ⟨le_rfl, le_of_lt hp0_s⟩ ⟨hle, hps⟩ hle

-- Janzer Proposition 4 (combining Lemmas 5, 6, 7 and Holzman-Körner)
private lemma janzer_prop4 {k n0 : ℕ} {r1 γ p0 : ℝ}
    (hk : 1 ≤ k) (hn0 : 2 * k ≤ n0) (hr1 : 1 < r1) (hγ : max (9 / 4) r1 ≤ γ)
    (hp0_lo : 1 / γ < p0) (hp0_lt : p0 < 1 / (γ * p0))
    (hbase : ∀ (𝒜 ℬ : Finset (Finset (Fin n0))),
      Cancellative 𝒜 ℬ → Uniform k 𝒜 ℬ → ((𝒜.card * ℬ.card : ℕ) : ℝ) ≤ r1 ^ n0)
    (hopt :
      let q0 := 1 / (γ * p0)
      let κ := (1 / γ) * (gLog p0 - gLog q0) / (q0 - p0)
      fJanzer p0 q0 + κ * (p0 + q0 - 2 * (1 - (k : ℝ) / (n0 : ℝ))) ≤ Real.log r1) :
    ∀ n : ℕ, n0 ≤ n → ∀ (𝒜 ℬ : Finset (Finset (Fin n))),
      Cancellative 𝒜 ℬ → Uniform k 𝒜 ℬ →
      ((𝒜.card * ℬ.card : ℕ) : ℝ) ≤ r1 ^ n0 * γ ^ (n - n0) := by
  intro n hn
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn
  clear hn
  induction d with
  | zero =>
    intro 𝒜 ℬ hcan hu
    simpa using hbase 𝒜 ℬ hcan hu
  | succ d ih =>
    intro 𝒜 ℬ hcan hu
    set m := n0 + d
    have hm_ge : n0 ≤ m := by dsimp [m]; omega
    have hγpos : 0 < γ := by linarith [le_max_left (9 / 4 : ℝ) r1]
    have hγ94 : 9 / 4 ≤ γ := le_trans (le_max_left _ _) hγ
    have hr1_le_γ : r1 ≤ γ := le_trans (le_max_right _ _) hγ
    by_cases hA : 𝒜 = ∅
    · subst hA; simp; positivity
    by_cases hB : ℬ = ∅
    · subst hB; simp; positivity
    have hAne : 𝒜.Nonempty := nonempty_iff_ne_empty.mpr hA
    have hBne : ℬ.Nonempty := nonempty_iff_ne_empty.mpr hB
    have hApos : (0 : ℝ) < (𝒜.card : ℝ) := by exact_mod_cast hAne.card_pos
    have hBpos : (0 : ℝ) < (ℬ.card : ℝ) := by exact_mod_cast hBne.card_pos
    let p : Fin (m + 1) → ℝ := fun i => ((𝒜.filter fun A => i ∉ A).card : ℝ) / (𝒜.card : ℝ)
    let q : Fin (m + 1) → ℝ := fun i => ((ℬ.filter fun B => i ∉ B).card : ℝ) / (ℬ.card : ℝ)
    -- Case 1: some coordinate i has p i * q i ≥ 1 / γ -> restrict to Fin m!
    by_cases hex : ∃ i : Fin (m + 1), 1 / γ ≤ p i * q i
    · obtain ⟨i, hi⟩ := hex
      -- Delete coordinate i using Fin.succAbove i
      let del : Finset (Fin (m + 1)) → Finset (Fin m) :=
        fun X => univ.filter fun j => i.succAbove j ∈ X
      let 𝒜' := (𝒜.filter fun A => i ∉ A).image del
      let ℬ' := (ℬ.filter fun B => i ∉ B).image del
      have hdel_inj : ∀ X1 X2 : Finset (Fin (m + 1)), i ∉ X1 → i ∉ X2 → del X1 = del X2 →
          X1 = X2 := by
        intro X1 X2 h1 h2 heq
        ext x
        by_cases hxi : x = i
        · subst hxi; simp [h1, h2]
        · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hxi
          have := Finset.ext_iff.mp heq j
          simpa [del] using this
      have hdel_sdiff : ∀ X Y : Finset (Fin (m + 1)), del (X \ Y) = del X \ del Y := by
        intro X Y; ext j; simp [del]
      have hdel_card : ∀ X : Finset (Fin (m + 1)), i ∉ X → (del X).card = X.card := by
        intro X hX
        refine card_bij (fun j _ => i.succAbove j) (fun j hj => (mem_filter.mp hj).2)
          (fun _ _ _ _ h => Fin.succAbove_right_injective h) ?_
        intro x hx
        have hne : x ≠ i := fun h => hX (h ▸ hx)
        obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hne
        exact ⟨j, mem_filter.mpr ⟨mem_univ _, hx⟩, rfl⟩
      have hcan' : Cancellative 𝒜' ℬ' := by
        constructor
        · intro X1 hX1 X2 hX2 Y hY heq
          obtain ⟨A1, hA1, rfl⟩ := mem_image.mp hX1
          obtain ⟨A2, hA2, rfl⟩ := mem_image.mp hX2
          obtain ⟨B, hB, rfl⟩ := mem_image.mp hY
          rw [mem_filter] at hA1 hA2 hB
          rw [← hdel_sdiff, ← hdel_sdiff] at heq
          have h1 := hdel_inj (A1 \ B) (A2 \ B) (fun h => hA1.2 (mem_sdiff.mp h).1)
            (fun h => hA2.2 (mem_sdiff.mp h).1) heq
          rw [hcan.1 A1 hA1.1 A2 hA2.1 B hB.1 h1]
        · intro Y1 hY1 Y2 hY2 X hX heq
          obtain ⟨B1, hB1, rfl⟩ := mem_image.mp hY1
          obtain ⟨B2, hB2, rfl⟩ := mem_image.mp hY2
          obtain ⟨A, hA, rfl⟩ := mem_image.mp hX
          rw [mem_filter] at hB1 hB2 hA
          rw [← hdel_sdiff, ← hdel_sdiff] at heq
          have h1 := hdel_inj (B1 \ A) (B2 \ A) (fun h => hB1.2 (mem_sdiff.mp h).1)
            (fun h => hB2.2 (mem_sdiff.mp h).1) heq
          rw [hcan.2 B1 hB1.1 B2 hB2.1 A hA.1 h1]
      have hu' : Uniform k 𝒜' ℬ' := by
        constructor
        · intro X hX; obtain ⟨A, hA, rfl⟩ := mem_image.mp hX
          rw [mem_filter] at hA; rw [hdel_card A hA.2, hu.1 A hA.1]
        · intro Y hY; obtain ⟨B, hB, rfl⟩ := mem_image.mp hY
          rw [mem_filter] at hB; rw [hdel_card B hB.2, hu.2 B hB.1]
      have hcA' : 𝒜'.card = (𝒜.filter fun A => i ∉ A).card :=
        card_image_of_injOn fun A1 h1 A2 h2 heq =>
          hdel_inj A1 A2 (mem_filter.mp h1).2 (mem_filter.mp h2).2 heq
      have hcB' : ℬ'.card = (ℬ.filter fun B => i ∉ B).card :=
        card_image_of_injOn fun B1 h1 B2 h2 heq =>
          hdel_inj B1 B2 (mem_filter.mp h1).2 (mem_filter.mp h2).2 heq
      have hih := ih 𝒜' ℬ' hcan' hu'
      have hrel : (p i * q i) * ((𝒜.card * ℬ.card : ℕ) : ℝ) = ((𝒜'.card * ℬ'.card : ℕ) : ℝ) := by
        dsimp [p, q]; rw [hcA', hcB']; push_cast; field_simp [ne_of_gt hApos, ne_of_gt hBpos]
      have hbound : ((𝒜.card * ℬ.card : ℕ) : ℝ) ≤ γ * ((𝒜'.card * ℬ'.card : ℕ) : ℝ) := by
        have := mul_le_mul_of_nonneg_right hi
          (by positivity : (0 : ℝ) ≤ ((𝒜.card * ℬ.card : ℕ) : ℝ))
        rw [hrel] at this
        have := mul_le_mul_of_nonneg_left this (le_of_lt hγpos)
        field_simp [ne_of_gt hγpos] at this; linarith
      have hexp : n0 + (d + 1) - n0 = d + 1 := by omega
      have hexp2 : n0 + d - n0 = d := by omega
      rw [hexp, pow_succ]
      rw [hexp2] at hih
      have hmul := mul_le_mul_of_nonneg_left hih (le_of_lt hγpos)
      linarith
    · -- Case 2: p i * q i < 1 / γ for all i -> Holzman-Körner + Lemmas 5 & 7!
      push Not at hex
      have hhk := holzman_korner hcan hAne hBne
      set q0 := 1 / (γ * p0)
      set κ := (1 / γ) * (gLog p0 - gLog q0) / (q0 - p0)
      obtain ⟨hκ_pos, hsig⟩ := janzer_sigmaopt (by linarith) hp0_lo hp0_lt
      have hterm : ∀ i : Fin (m + 1),
          fJanzer (p i) (q i) + κ * (p i + q i) ≤ fJanzer p0 q0 + κ * (p0 + q0) := by
        intro i
        have hp0i : 0 ≤ p i := by dsimp [p]; positivity
        have hq0i : 0 ≤ q i := by dsimp [q]; positivity
        have hp1i : p i ≤ 1 := by
          dsimp [p]; rw [div_le_one hApos]
          exact_mod_cast card_le_card (filter_subset _ _)
        have hq1i : q i ≤ 1 := by
          dsimp [q]; rw [div_le_one hBpos]
          exact_mod_cast card_le_card (filter_subset _ _)
        obtain ⟨p', hp'1, hp'2, hpush⟩ :=
          janzer_push_to_hyperbola hγ94 (le_of_lt hκ_pos) hp0i hp1i hq0i hq1i (le_of_lt (hex i))
        exact le_trans hpush (hsig p' hp'1 hp'2)
      -- Sum of p i = (m + 1) - k, sum of q i = (m + 1) - k
      have hsum_p : ∑ i : Fin (m + 1), p i = ((m + 1 : ℕ) : ℝ) - (k : ℝ) := by
        dsimp [p]; rw [← sum_div]
        have hcnt : ∑ i : Fin (m + 1), (𝒜.filter fun A => i ∉ A).card = 𝒜.card * (m + 1 - k) := by
          have : ∑ i : Fin (m + 1), (𝒜.filter fun A => i ∉ A).card =
              ∑ A ∈ 𝒜, (univ.filter fun i : Fin (m + 1) => i ∉ A).card := by
            simp_rw [card_filter]; rw [sum_comm]
          rw [this]
          have heq : ∀ A ∈ 𝒜, (univ.filter fun i : Fin (m + 1) => i ∉ A).card = m + 1 - k := by
            intro A hA
            have h1 : (univ.filter fun i : Fin (m + 1) => i ∉ A) = univ \ A := by
              ext i; simp
            rw [h1, card_sdiff_of_subset (subset_univ A), card_univ, Fintype.card_fin, hu.1 A hA]
            dsimp [m]; omega
          rw [sum_congr rfl heq, sum_const, smul_eq_mul]
        have hk_le : k ≤ m + 1 := by omega
        have hR : (∑ i : Fin (m + 1), ((𝒜.filter fun A => i ∉ A).card : ℝ)) =
            (𝒜.card : ℝ) * (((m + 1 : ℕ) : ℝ) - (k : ℝ)) := by
          rw [← Nat.cast_sum, hcnt, Nat.cast_mul, Nat.cast_sub hk_le]
        rw [hR]; field_simp [ne_of_gt hApos]
      have hsum_q : ∑ i : Fin (m + 1), q i = ((m + 1 : ℕ) : ℝ) - (k : ℝ) := by
        dsimp [q]; rw [← sum_div]
        have hcnt : ∑ i : Fin (m + 1), (ℬ.filter fun B => i ∉ B).card = ℬ.card * (m + 1 - k) := by
          have : ∑ i : Fin (m + 1), (ℬ.filter fun B => i ∉ B).card =
              ∑ B ∈ ℬ, (univ.filter fun i : Fin (m + 1) => i ∉ B).card := by
            simp_rw [card_filter]; rw [sum_comm]
          rw [this]
          have heq : ∀ B ∈ ℬ, (univ.filter fun i : Fin (m + 1) => i ∉ B).card = m + 1 - k := by
            intro B hB
            have h1 : (univ.filter fun i : Fin (m + 1) => i ∉ B) = univ \ B := by
              ext i; simp
            rw [h1, card_sdiff_of_subset (subset_univ B), card_univ, Fintype.card_fin, hu.2 B hB]
            dsimp [m]; omega
          rw [sum_congr rfl heq, sum_const, smul_eq_mul]
        have hk_le : k ≤ m + 1 := by omega
        have hR : (∑ i : Fin (m + 1), ((ℬ.filter fun B => i ∉ B).card : ℝ)) =
            (ℬ.card : ℝ) * (((m + 1 : ℕ) : ℝ) - (k : ℝ)) := by
          rw [← Nat.cast_sum, hcnt, Nat.cast_mul, Nat.cast_sub hk_le]
        rw [hR]; field_simp [ne_of_gt hBpos]
      have hsum_all := sum_le_sum fun i (_ : i ∈ univ) => hterm i
      rw [sum_add_distrib, ← mul_sum, sum_add_distrib, hsum_p, hsum_q,
        sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum_all
      have havg_ge : ((m + 1 : ℕ) : ℝ) * (1 - (k : ℝ) / (n0 : ℝ)) ≤
          ((m + 1 : ℕ) : ℝ) - (k : ℝ) := by
        have hn0pos : (0 : ℝ) < (n0 : ℝ) := by exact_mod_cast (show 0 < n0 by omega)
        have hle : (n0 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast (show n0 ≤ m + 1 by omega)
        have : (k : ℝ) / ((m + 1 : ℕ) : ℝ) ≤ (k : ℝ) / (n0 : ℝ) :=
          div_le_div_of_nonneg_left (by positivity) hn0pos hle
        have hm1pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
        have hm := mul_le_mul_of_nonneg_left this (le_of_lt hm1pos)
        rw [mul_div_cancel₀ _ (ne_of_gt hm1pos)] at hm
        linarith
      have hlog_le : Real.log ((𝒜.card * ℬ.card : ℕ) : ℝ) ≤
          ((m + 1 : ℕ) : ℝ) * Real.log r1 := by
        have h1 : ∑ i : Fin (m + 1), fJanzer (p i) (q i) ≤
            ((m + 1 : ℕ) : ℝ) * (fJanzer p0 q0 + κ * (p0 + q0 - 2 * (1 - (k : ℝ) / (n0 : ℝ)))) := by
          have hm := mul_le_mul_of_nonneg_left havg_ge (le_of_lt hκ_pos)
          linarith [hsum_all]
        have h2 := mul_le_mul_of_nonneg_left hopt (by positivity : (0 : ℝ) ≤ ((m + 1 : ℕ) : ℝ))
        exact le_trans hhk (le_trans h1 h2)
      have hpow_le : ((𝒜.card * ℬ.card : ℕ) : ℝ) ≤ r1 ^ (m + 1) := by
        have hexp := Real.exp_le_exp.mpr hlog_le
        rw [Real.exp_log (by positivity), Real.exp_nat_mul, Real.exp_log (by linarith)] at hexp
        exact hexp
      have hgrow : r1 ^ (m + 1) ≤ r1 ^ n0 * γ ^ (n0 + (d + 1) - n0) := by
        have h1 : m + 1 = n0 + (d + 1) := by dsimp [m]; omega
        rw [h1, show n0 + (d + 1) - n0 = d + 1 by omega, pow_add]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) hr1_le_γ _)
          (pow_nonneg (by linarith) _)
      exact le_trans hpow_le hgrow

-- Certified integer verifier for a Janzer step (M=1000, G_D=5000, R_D=10^6, P_D=2000)
private structure JStep where
  L1 : ℕ
  L2 : ℕ
  gN : ℕ
  r1N : ℕ
  r2N : ℕ
  p0N : ℕ

private def checkJStepOpt (L1 gN p0N : ℕ)
    (lpLo lpHi lqLo lqHi hpHi hqHi lr1Lo : ℤ) : Bool :=
  let q0N := 5000 * 2000
  let q0D := gN * p0N
  let gpLo : ℤ := (lpLo * 2000) / (p0N : ℤ)
  let gpHi : ℤ := divCeil (lpHi * 2000) (p0N : ℤ)
  let gqLo : ℤ := (lqLo * (q0D : ℤ)) / (q0N : ℤ)
  let gqHi : ℤ := divCeil (lqHi * (q0D : ℤ)) (q0N : ℤ)
  let dqN : ℤ := (q0N : ℤ) * 2000 - (p0N : ℤ) * (q0D : ℤ)
  let dqD : ℤ := 2000 * (q0D : ℤ)
  let numLo : ℤ := (gpLo - gqHi) * 5000 * dqD
  let numHi : ℤ := (gpHi - gqLo) * 5000 * dqD
  let denK : ℤ := (gN : ℤ) * dqN
  let kapLo : ℤ := numLo / denK
  let kapHi : ℤ := divCeil numHi denK
  let dNum : ℤ := ((p0N : ℤ) * (q0D : ℤ) + (q0N : ℤ) * 2000) * (L1 : ℤ) -
      2 * ((L1 : ℤ) - 1000) * 2000 * (q0D : ℤ)
  let dDen : ℤ := 2000 * (q0D : ℤ) * (L1 : ℤ)
  let kdHi : ℤ := if dNum ≥ 0 then divCeil (kapHi * dNum) dDen
                  else divCeil (kapLo * dNum) dDen
  let fHi : ℤ := divCeil ((p0N : ℤ) * hqHi) 2000 + divCeil ((q0N : ℤ) * hpHi) (q0D : ℤ)
  decide (kapLo ≥ 0 ∧ fHi + kdHi ≤ lr1Lo)

private def checkJStep (st : JStep) : Bool :=
  if st.L1 < 2000 || st.L2 < st.L1 || st.r1N ≤ 1000000 || st.gN * 4 < 9 * 5000 ||
      st.r1N * 5000 > st.gN * 1000000 || st.p0N == 0 || st.p0N ≥ 2000 then false
  else
    let q0N : ℕ := 5000 * 2000
    let q0D := st.gN * st.p0N
    if !(st.p0N * q0D < q0N * 2000 && q0N < q0D) then false
    else
      let r1 := lnFastBounds (2000 - st.p0N) 2000
      let r2 := lnFastBounds (q0D - q0N) q0D
      let r3 := hFastBounds st.p0N 2000
      let r4 := hFastBounds q0N q0D
      let r5 := lnFastBounds st.r1N 1000000
      let r6 := lnFastBounds st.r2N 1000000
      let r7 := lnFastBounds st.gN 5000
      if !(r1.2.2 && r2.2.2 && r3.2.2 && r4.2.2 && r5.2.2 && r6.2.2 && r7.2.2) then false
      else
        let optOk := checkJStepOpt st.L1 st.gN st.p0N r1.1 r1.2.1 r2.1 r2.2.1 r3.2.1 r4.2.1 r5.1
        let stepOk := if st.L2 == st.L1 then true
          else decide ((st.L2 : ℤ) * r6.1 ≥
            (st.L1 : ℤ) * r5.2.1 + ((st.L2 : ℤ) - (st.L1 : ℤ)) * r7.2.1)
        optOk && stepOk

private lemma gLog_scaled_bounds {n d : ℕ} {lLo lHi : ℤ}
    (hn : 0 < n) (hlt : n < d)
    (hlo : (lLo : ℝ) / (S : ℝ) ≤ Real.log (((d - n : ℕ) : ℝ) / (d : ℝ)))
    (hhi : Real.log (((d - n : ℕ) : ℝ) / (d : ℝ)) ≤ (lHi : ℝ) / (S : ℝ)) :
    (((lLo * (d : ℤ)) / (n : ℤ) : ℤ) : ℝ) / (S : ℝ) ≤ gLog ((n : ℝ) / (d : ℝ)) ∧
    gLog ((n : ℝ) / (d : ℝ)) ≤ ((divCeil (lHi * (d : ℤ)) (n : ℤ) : ℤ) : ℝ) / (S : ℝ) := by
  have hd : 0 < d := lt_trans hn hlt
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hS : (0 : ℝ) < (S : ℝ) := by dsimp [S]; norm_num
  have hdn : 1 - (n : ℝ) / (d : ℝ) = ((d - n : ℕ) : ℝ) / (d : ℝ) := by
    rw [Nat.cast_sub (le_of_lt hlt)]; field_simp [ne_of_gt hdR]
  have hg : gLog ((n : ℝ) / (d : ℝ)) =
      Real.log (((d - n : ℕ) : ℝ) / (d : ℝ)) * ((d : ℝ) / (n : ℝ)) := by
    dsimp [gLog]; rw [hdn, div_div_eq_mul_div, mul_div_assoc]
  rw [hg]
  have hdn_nn : (0 : ℝ) ≤ (d : ℝ) / (n : ℝ) := by positivity
  constructor
  · have hf := divFloor_le (lLo * (d : ℤ)) (by exact_mod_cast hn : (0 : ℤ) < (n : ℤ))
    push_cast at hf
    have hd1 := div_le_div_of_nonneg_right hf (le_of_lt hS)
    have hm := mul_le_mul_of_nonneg_right hlo hdn_nn
    have ha : (lLo : ℝ) * (d : ℝ) / (n : ℝ) / (S : ℝ) =
        (lLo : ℝ) / (S : ℝ) * ((d : ℝ) / (n : ℝ)) := by ring
    linarith
  · have hc := le_divCeil (lHi * (d : ℤ)) (by exact_mod_cast hn : (0 : ℤ) < (n : ℤ))
    push_cast at hc
    have hd1 := div_le_div_of_nonneg_right hc (le_of_lt hS)
    have hm := mul_le_mul_of_nonneg_right hhi hdn_nn
    have ha : (lHi : ℝ) * (d : ℝ) / (n : ℝ) / (S : ℝ) =
        (lHi : ℝ) / (S : ℝ) * ((d : ℝ) / (n : ℝ)) := by ring
    linarith

private lemma kap_div_bounds {GD gN : ℕ} {gpLo gpHi gqLo gqHi dqN dqD : ℤ} {gp gq : ℝ}
    (hgN : 0 < gN) (hdqN : 0 < dqN) (hdqD : 0 < dqD)
    (hgp1 : (gpLo : ℝ) / (S : ℝ) ≤ gp) (hgp2 : gp ≤ (gpHi : ℝ) / (S : ℝ))
    (hgq1 : (gqLo : ℝ) / (S : ℝ) ≤ gq) (hgq2 : gq ≤ (gqHi : ℝ) / (S : ℝ)) :
    let denK : ℤ := (gN : ℤ) * dqN
    ((((gpLo - gqHi) * (GD : ℤ) * dqD) / denK : ℤ) : ℝ) / (S : ℝ) ≤
      (gp - gq) * ((GD : ℝ) * (dqD : ℝ) / (denK : ℝ)) ∧
    (gp - gq) * ((GD : ℝ) * (dqD : ℝ) / (denK : ℝ)) ≤
      ((divCeil ((gpHi - gqLo) * (GD : ℤ) * dqD) denK : ℤ) : ℝ) / (S : ℝ) := by
  intro denK
  have hS : (0 : ℝ) < (S : ℝ) := by dsimp [S]; norm_num
  have hdenK_pos : (0 : ℤ) < denK := mul_pos (Int.natCast_pos.mpr hgN) hdqN
  have hfac_nn : (0 : ℝ) ≤ (GD : ℝ) * (dqD : ℝ) / (denK : ℝ) := by
    have h1 : (0 : ℝ) < (dqD : ℝ) := Int.cast_pos.mpr hdqD
    have h2 : (0 : ℝ) < (denK : ℝ) := Int.cast_pos.mpr hdenK_pos
    positivity
  constructor
  · have hf := divFloor_le ((gpLo - gqHi) * (GD : ℤ) * dqD) hdenK_pos
    have hd1 := div_le_div_of_nonneg_right hf (le_of_lt hS)
    have hdiff : ((gpLo : ℝ) - (gqHi : ℝ)) / (S : ℝ) ≤ gp - gq := by rw [sub_div]; linarith
    have hmul := mul_le_mul_of_nonneg_right hdiff hfac_nn
    have heq : (((gpLo - gqHi) * (GD : ℤ) * dqD : ℤ) : ℝ) / (denK : ℝ) / (S : ℝ) =
        ((gpLo : ℝ) - (gqHi : ℝ)) / (S : ℝ) * ((GD : ℝ) * (dqD : ℝ) / (denK : ℝ)) := by
      push_cast; ring
    linarith
  · have hc := le_divCeil ((gpHi - gqLo) * (GD : ℤ) * dqD) hdenK_pos
    have hd1 := div_le_div_of_nonneg_right hc (le_of_lt hS)
    have hdiff : gp - gq ≤ ((gpHi : ℝ) - (gqLo : ℝ)) / (S : ℝ) := by rw [sub_div]; linarith
    have hmul := mul_le_mul_of_nonneg_right hdiff hfac_nn
    have heq : (((gpHi - gqLo) * (GD : ℤ) * dqD : ℤ) : ℝ) / (denK : ℝ) / (S : ℝ) =
        ((gpHi : ℝ) - (gqLo : ℝ)) / (S : ℝ) * ((GD : ℝ) * (dqD : ℝ) / (denK : ℝ)) := by
      push_cast; ring
    linarith

private lemma checkJStep_kap_sound_gen {GD PD gN p0N : ℕ}
    {lpLo lpHi lqLo lqHi : ℤ}
    (hGD : 0 < GD) (hPD : 0 < PD)
    (hgN_pos : 0 < gN) (hp0_posN : 0 < p0N) (hp0_ltN : p0N < PD)
    (hq1 : p0N * (gN * p0N) < GD * PD * PD) (hq2 : GD * PD < gN * p0N)
    (h1lo : (lpLo : ℝ) / (S : ℝ) ≤ Real.log (((PD - p0N : ℕ) : ℝ) / (PD : ℝ)))
    (h1hi : Real.log (((PD - p0N : ℕ) : ℝ) / (PD : ℝ)) ≤ (lpHi : ℝ) / (S : ℝ))
    (h2lo : (lqLo : ℝ) / (S : ℝ) ≤
      Real.log (((gN * p0N - GD * PD : ℕ) : ℝ) / ((gN * p0N : ℕ) : ℝ)))
    (h2hi : Real.log (((gN * p0N - GD * PD : ℕ) : ℝ) / ((gN * p0N : ℕ) : ℝ)) ≤
      (lqHi : ℝ) / (S : ℝ)) :
    let q0N : ℕ := GD * PD
    let q0D := gN * p0N
    let gpLo : ℤ := (lpLo * (PD : ℤ)) / (p0N : ℤ)
    let gpHi : ℤ := divCeil (lpHi * (PD : ℤ)) (p0N : ℤ)
    let gqLo : ℤ := (lqLo * (q0D : ℤ)) / (q0N : ℤ)
    let gqHi : ℤ := divCeil (lqHi * (q0D : ℤ)) (q0N : ℤ)
    let dqN : ℤ := (q0N : ℤ) * (PD : ℤ) - (p0N : ℤ) * (q0D : ℤ)
    let dqD : ℤ := (PD : ℤ) * (q0D : ℤ)
    let kapLo : ℤ := ((gpLo - gqHi) * (GD : ℤ) * dqD) / ((gN : ℤ) * dqN)
    let kapHi : ℤ := divCeil ((gpHi - gqLo) * (GD : ℤ) * dqD) ((gN : ℤ) * dqN)
    let γ : ℝ := (gN : ℝ) / (GD : ℝ)
    let p0 : ℝ := (p0N : ℝ) / (PD : ℝ)
    let q0 : ℝ := 1 / (γ * p0)
    let κ : ℝ := (1 / γ) * (gLog p0 - gLog q0) / (q0 - p0)
    (kapLo : ℝ) / (S : ℝ) ≤ κ ∧ κ ≤ (kapHi : ℝ) / (S : ℝ) := by
  intro q0N q0D gpLo gpHi gqLo gqHi dqN dqD kapLo kapHi γ p0 q0 κ
  have hq0N_pos : 0 < q0N := Nat.mul_pos hGD hPD
  have hq0D_pos : 0 < q0D := Nat.mul_pos hgN_pos hp0_posN
  have hGD_ne : (GD : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr hGD)
  have hPD_ne : (PD : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr hPD)
  have hgN_ne : (gN : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr hgN_pos)
  have hp0_ne : (p0N : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr hp0_posN)
  have hq0D_ne : (q0D : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr hq0D_pos)
  have hq0_eq : q0 = (q0N : ℝ) / (q0D : ℝ) := by
    dsimp [q0, γ, p0, q0N, q0D]; push_cast
    field_simp [hGD_ne, hPD_ne, hgN_ne, hp0_ne]
  have hgp := gLog_scaled_bounds hp0_posN hp0_ltN h1lo h1hi
  have hgq := gLog_scaled_bounds hq0N_pos hq2 h2lo h2hi
  have hgq_lo : (gqLo : ℝ) / (S : ℝ) ≤ gLog q0 := by rw [hq0_eq]; exact hgq.1
  have hgq_hi : gLog q0 ≤ (gqHi : ℝ) / (S : ℝ) := by rw [hq0_eq]; exact hgq.2
  have hdq_pos : (0 : ℤ) < dqN := by
    have h1 : ((p0N * (gN * p0N) : ℕ) : ℤ) < ((GD * PD * PD : ℕ) : ℤ) :=
      Int.ofNat_lt.mpr hq1
    dsimp [dqN, q0N, q0D]; push_cast at h1 ⊢; linarith
  have hdqD_pos : (0 : ℤ) < dqD :=
    mul_pos (Int.natCast_pos.mpr hPD) (Int.natCast_pos.mpr hq0D_pos)
  have hκ_eq : κ = (gLog p0 - gLog q0) * ((GD : ℝ) * (dqD : ℝ) / (((gN : ℤ) * dqN : ℤ) : ℝ)) := by
    have hdqN_ne : (dqN : ℝ) ≠ 0 := ne_of_gt (Int.cast_pos.mpr hdq_pos)
    have hdqD_ne : (dqD : ℝ) ≠ 0 := ne_of_gt (Int.cast_pos.mpr hdqD_pos)
    have hqp : q0 - p0 = (dqN : ℝ) / (dqD : ℝ) := by
      rw [hq0_eq]; dsimp [p0, dqN, dqD]; push_cast; field_simp [hPD_ne, hq0D_ne]
    dsimp only [κ]; rw [hqp]; dsimp [γ]; push_cast
    field_simp [hGD_ne, hgN_ne, hdqN_ne, hdqD_ne]
  rw [hκ_eq]
  exact kap_div_bounds (GD := GD) hgN_pos hdq_pos hdqD_pos hgp.1 hgp.2 hgq_lo hgq_hi

private lemma checkJStep_kap_sound {gN p0N : ℕ}
    {lpLo lpHi lqLo lqHi : ℤ}
    (hgN_pos : 0 < gN) (hp0_posN : 0 < p0N) (hp0_ltN : p0N < 2000)
    (hq1 : p0N * (gN * p0N) < 5000 * 2000 * 2000) (hq2 : 5000 * 2000 < gN * p0N)
    (h1lo : (lpLo : ℝ) / (S : ℝ) ≤ Real.log (((2000 - p0N : ℕ) : ℝ) / 2000))
    (h1hi : Real.log (((2000 - p0N : ℕ) : ℝ) / 2000) ≤ (lpHi : ℝ) / (S : ℝ))
    (h2lo : (lqLo : ℝ) / (S : ℝ) ≤
      Real.log (((gN * p0N - 5000 * 2000 : ℕ) : ℝ) / ((gN * p0N : ℕ) : ℝ)))
    (h2hi : Real.log (((gN * p0N - 5000 * 2000 : ℕ) : ℝ) / ((gN * p0N : ℕ) : ℝ)) ≤
      (lqHi : ℝ) / (S : ℝ)) :
    let q0N : ℕ := 5000 * 2000
    let q0D := gN * p0N
    let gpLo : ℤ := (lpLo * 2000) / (p0N : ℤ)
    let gpHi : ℤ := divCeil (lpHi * 2000) (p0N : ℤ)
    let gqLo : ℤ := (lqLo * (q0D : ℤ)) / (q0N : ℤ)
    let gqHi : ℤ := divCeil (lqHi * (q0D : ℤ)) (q0N : ℤ)
    let dqN : ℤ := (q0N : ℤ) * 2000 - (p0N : ℤ) * (q0D : ℤ)
    let dqD : ℤ := 2000 * (q0D : ℤ)
    let kapLo : ℤ := ((gpLo - gqHi) * 5000 * dqD) / ((gN : ℤ) * dqN)
    let kapHi : ℤ := divCeil ((gpHi - gqLo) * 5000 * dqD) ((gN : ℤ) * dqN)
    let γ : ℝ := (gN : ℝ) / 5000
    let p0 : ℝ := (p0N : ℝ) / 2000
    let q0 : ℝ := 1 / (γ * p0)
    let κ : ℝ := (1 / γ) * (gLog p0 - gLog q0) / (q0 - p0)
    (kapLo : ℝ) / (S : ℝ) ≤ κ ∧ κ ≤ (kapHi : ℝ) / (S : ℝ) := by
  have h := checkJStep_kap_sound_gen (GD := 5000) (PD := 2000)
    (by norm_num) (by norm_num) hgN_pos hp0_posN hp0_ltN hq1 hq2
    (by rw [Nat.cast_ofNat]; exact h1lo) (by rw [Nat.cast_ofNat]; exact h1hi) h2lo h2hi
  simp only [Nat.cast_ofNat] at h
  exact h

private lemma checkJStep_opt_sound {L1 gN r1N p0N : ℕ}
    {lpLo lpHi lqLo lqHi hpHi hqHi lr1Lo : ℤ}
    (hL1 : 2000 ≤ L1) (hgN_pos : 0 < gN) (hp0_posN : 0 < p0N) (hp0_ltN : p0N < 2000)
    (hq1 : p0N * (gN * p0N) < 5000 * 2000 * 2000) (hq2 : 5000 * 2000 < gN * p0N)
    (h1lo : (lpLo : ℝ) / (S : ℝ) ≤ Real.log (((2000 - p0N : ℕ) : ℝ) / 2000))
    (h1hi : Real.log (((2000 - p0N : ℕ) : ℝ) / 2000) ≤ (lpHi : ℝ) / (S : ℝ))
    (h2lo : (lqLo : ℝ) / (S : ℝ) ≤
      Real.log (((gN * p0N - 5000 * 2000 : ℕ) : ℝ) / ((gN * p0N : ℕ) : ℝ)))
    (h2hi : Real.log (((gN * p0N - 5000 * 2000 : ℕ) : ℝ) / ((gN * p0N : ℕ) : ℝ)) ≤
      (lqHi : ℝ) / (S : ℝ))
    (h3hi : H ((p0N : ℝ) / 2000) ≤ (hpHi : ℝ) / (S : ℝ))
    (h4hi : H (((5000 * 2000 : ℕ) : ℝ) / ((gN * p0N : ℕ) : ℝ)) ≤ (hqHi : ℝ) / (S : ℝ))
    (h5lo : (lr1Lo : ℝ) / (S : ℝ) ≤ Real.log ((r1N : ℝ) / 1000000))
    (hoptB : checkJStepOpt L1 gN p0N lpLo lpHi lqLo lqHi hpHi hqHi lr1Lo = true) :
    let r1 : ℝ := (r1N : ℝ) / 1000000
    let γ : ℝ := (gN : ℝ) / 5000
    let p0 : ℝ := (p0N : ℝ) / 2000
    let q0 : ℝ := 1 / (γ * p0)
    let κ : ℝ := (1 / γ) * (gLog p0 - gLog q0) / (q0 - p0)
    fJanzer p0 q0 + κ * (p0 + q0 - 2 * (1 - (1000 : ℝ) / (L1 : ℝ))) ≤ Real.log r1 := by
  intro r1 γ p0 q0 κ
  have hkap := checkJStep_kap_sound hgN_pos hp0_posN hp0_ltN hq1 hq2 h1lo h1hi h2lo h2hi
  have hopt := (of_decide_eq_true hoptB).2
  have hS : (0 : ℝ) < (S : ℝ) := by dsimp [S]; norm_num
  set q0N := 5000 * 2000
  set q0D := gN * p0N
  have hL1_pos : 0 < L1 := by omega
  have hq0D_pos : 0 < q0D := Nat.mul_pos hgN_pos hp0_posN
  have hq0_eq : q0 = (q0N : ℝ) / (q0D : ℝ) := by
    dsimp [q0, γ, p0, q0N, q0D]; push_cast
    field_simp [ne_of_gt (show (0 : ℝ) < (gN : ℝ) by exact_mod_cast hgN_pos),
      ne_of_gt (show (0 : ℝ) < (p0N : ℝ) by exact_mod_cast hp0_posN)]
    norm_num
  let gpLo : ℤ := (lpLo * 2000) / (p0N : ℤ)
  let gpHi : ℤ := divCeil (lpHi * 2000) (p0N : ℤ)
  let gqLo : ℤ := (lqLo * (q0D : ℤ)) / (q0N : ℤ)
  let gqHi : ℤ := divCeil (lqHi * (q0D : ℤ)) (q0N : ℤ)
  let dqN : ℤ := (q0N : ℤ) * 2000 - (p0N : ℤ) * (q0D : ℤ)
  let dqD : ℤ := 2000 * (q0D : ℤ)
  let kapLo : ℤ := ((gpLo - gqHi) * 5000 * dqD) / ((gN : ℤ) * dqN)
  let kapHi : ℤ := divCeil ((gpHi - gqLo) * 5000 * dqD) ((gN : ℤ) * dqN)
  have hkap_lo : (kapLo : ℝ) / (S : ℝ) ≤ κ := hkap.1
  have hkap_hi : κ ≤ (kapHi : ℝ) / (S : ℝ) := hkap.2
  let dNum : ℤ := ((p0N : ℤ) * (q0D : ℤ) + (q0N : ℤ) * 2000) * (L1 : ℤ) -
      2 * ((L1 : ℤ) - 1000) * 2000 * (q0D : ℤ)
  let dDen : ℤ := 2000 * (q0D : ℤ) * (L1 : ℤ)
  have hdDen_pos : (0 : ℤ) < dDen := by
    dsimp [dDen]
    exact mul_pos (mul_pos (by norm_num) (by exact_mod_cast hq0D_pos)) (by exact_mod_cast hL1_pos)
  have hdelta_eq : p0 + q0 - 2 * (1 - (1000 : ℝ) / (L1 : ℝ)) = (dNum : ℝ) / (dDen : ℝ) := by
    rw [hq0_eq]; dsimp [p0, dNum, dDen]; push_cast
    have hq0D_ne : (q0D : ℝ) ≠ 0 := ne_of_gt (by exact_mod_cast hq0D_pos)
    have hL1_ne : (L1 : ℝ) ≠ 0 := ne_of_gt (by exact_mod_cast hL1_pos)
    field_simp [hq0D_ne, hL1_ne]
  let kdHi : ℤ := if dNum ≥ 0 then divCeil (kapHi * dNum) dDen
                  else divCeil (kapLo * dNum) dDen
  have hkd_le : κ * (p0 + q0 - 2 * (1 - (1000 : ℝ) / (L1 : ℝ))) ≤ (kdHi : ℝ) / (S : ℝ) := by
    rw [hdelta_eq]; dsimp [kdHi]
    split_ifs with hd
    · have hdR : (0 : ℝ) ≤ (dNum : ℝ) / (dDen : ℝ) :=
        div_nonneg (by exact_mod_cast hd) (by positivity)
      have hmul := mul_le_mul_of_nonneg_right hkap_hi hdR
      have hc := le_divCeil (kapHi * dNum) hdDen_pos
      have := div_le_div_of_nonneg_right hc (le_of_lt hS)
      push_cast at this
      have heq : (kapHi : ℝ) / (S : ℝ) * ((dNum : ℝ) / (dDen : ℝ)) =
          (kapHi : ℝ) * (dNum : ℝ) / (dDen : ℝ) / (S : ℝ) := by ring
      linarith
    · have hdZ : dNum ≤ 0 := by omega
      have hdR : (dNum : ℝ) / (dDen : ℝ) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hdZ) (by positivity)
      have hmul := mul_le_mul_of_nonpos_right hkap_lo hdR
      have hc := le_divCeil (kapLo * dNum) hdDen_pos
      have := div_le_div_of_nonneg_right hc (le_of_lt hS)
      push_cast at this
      have heq : (kapLo : ℝ) / (S : ℝ) * ((dNum : ℝ) / (dDen : ℝ)) =
          (kapLo : ℝ) * (dNum : ℝ) / (dDen : ℝ) / (S : ℝ) := by ring
      linarith
  let fHi : ℤ := divCeil ((p0N : ℤ) * hqHi) 2000 + divCeil ((q0N : ℤ) * hpHi) (q0D : ℤ)
  have hf_le : fJanzer p0 q0 ≤ (fHi : ℝ) / (S : ℝ) := by
    dsimp [fJanzer]; rw [hq0_eq]
    have hm1 : p0 * H ((q0N : ℝ) / (q0D : ℝ)) ≤
        ((divCeil ((p0N : ℤ) * hqHi) 2000 : ℤ) : ℝ) / (S : ℝ) := by
      have hc := le_divCeil ((p0N : ℤ) * hqHi) (by norm_num : (0 : ℤ) < 2000)
      have := div_le_div_of_nonneg_right hc (le_of_lt hS)
      have hmul := mul_le_mul_of_nonneg_left h4hi (show (0 : ℝ) ≤ p0 by dsimp [p0]; positivity)
      push_cast at this
      have heq : p0 * ((hqHi : ℝ) / (S : ℝ)) = (p0N : ℝ) * (hqHi : ℝ) / 2000 / (S : ℝ) := by
        dsimp [p0]; ring
      linarith
    have hm2 : ((q0N : ℝ) / (q0D : ℝ)) * H p0 ≤
        ((divCeil ((q0N : ℤ) * hpHi) (q0D : ℤ) : ℤ) : ℝ) / (S : ℝ) := by
      have hc := le_divCeil ((q0N : ℤ) * hpHi) (by exact_mod_cast hq0D_pos : (0 : ℤ) < (q0D : ℤ))
      have := div_le_div_of_nonneg_right hc (le_of_lt hS)
      have hmul := mul_le_mul_of_nonneg_left h3hi
        (show (0 : ℝ) ≤ (q0N : ℝ) / (q0D : ℝ) by positivity)
      push_cast at this
      have heq : (q0N : ℝ) / (q0D : ℝ) * ((hpHi : ℝ) / (S : ℝ)) =
          (q0N : ℝ) * (hpHi : ℝ) / (q0D : ℝ) / (S : ℝ) := by ring
      linarith
    dsimp [fHi]; push_cast; rw [add_div]; linarith
  have htotZ : (fHi : ℝ) / (S : ℝ) + (kdHi : ℝ) / (S : ℝ) ≤ (lr1Lo : ℝ) / (S : ℝ) := by
    rw [← add_div]
    have hI : (fHi : ℝ) + (kdHi : ℝ) ≤ (lr1Lo : ℝ) := by
      rw [← Int.cast_add]; exact Int.cast_le.mpr hopt
    exact div_le_div_of_nonneg_right hI (le_of_lt hS)
  linarith

private lemma checkJStep_sound (st : JStep) (hok : checkJStep st = true) :
    let r1 : ℝ := (st.r1N : ℝ) / 1000000
    let r2 : ℝ := (st.r2N : ℝ) / 1000000
    let γ : ℝ := (st.gN : ℝ) / 5000
    let p0 : ℝ := (st.p0N : ℝ) / 2000
    let q0 : ℝ := 1 / (γ * p0)
    let κ : ℝ := (1 / γ) * (gLog p0 - gLog q0) / (q0 - p0)
    2000 ≤ st.L1 ∧ st.L1 ≤ st.L2 ∧ 1 < r1 ∧ max (9 / 4) r1 ≤ γ ∧
    1 / γ < p0 ∧ p0 < q0 ∧
    fJanzer p0 q0 + κ * (p0 + q0 - 2 * (1 - (1000 : ℝ) / (st.L1 : ℝ))) ≤ Real.log r1 ∧
    (st.L1 < st.L2 →
      (st.L1 : ℝ) * Real.log r1 + ((st.L2 : ℝ) - (st.L1 : ℝ)) * Real.log γ ≤
        (st.L2 : ℝ) * Real.log r2) := by
  unfold checkJStep at hok
  dsimp only at hok
  have hbad1 : ¬((decide (st.L1 < 2000) || decide (st.L2 < st.L1) || decide (st.r1N ≤ 1000000) ||
      decide (st.gN * 4 < 9 * 5000) || decide (st.r1N * 5000 > st.gN * 1000000) ||
      (st.p0N == 0) || decide (st.p0N ≥ 2000)) = true) := by
    intro h; simp only [h, ite_true] at hok; cases hok
  simp only [hbad1] at hok
  set q0N := 5000 * 2000
  set q0D := st.gN * st.p0N
  have hbad2 : ¬((!(decide (st.p0N * q0D < q0N * 2000) && decide (q0N < q0D))) = true) := by
    intro h; simp only [h, ite_true] at hok; cases hok
  simp only [hbad2] at hok
  have hbad3 : ¬((!((lnFastBounds (2000 - st.p0N) 2000).2.2 &&
      (lnFastBounds (q0D - q0N) q0D).2.2 &&
      (hFastBounds st.p0N 2000).2.2 &&
      (hFastBounds q0N q0D).2.2 &&
      (lnFastBounds st.r1N 1000000).2.2 &&
      (lnFastBounds st.r2N 1000000).2.2 &&
      (lnFastBounds st.gN 5000).2.2)) = true) := by
    intro h; simp only [h, ite_true] at hok; cases hok
  simp only [hbad3] at hok
  have hL1 : 2000 ≤ st.L1 := by
    by_contra h; push Not at h
    have : (decide (st.L1 < 2000) || decide (st.L2 < st.L1) || decide (st.r1N ≤ 1000000) ||
        decide (st.gN * 4 < 9 * 5000) || decide (st.r1N * 5000 > st.gN * 1000000) ||
        (st.p0N == 0) || decide (st.p0N ≥ 2000)) = true := by simp [h]
    exact hbad1 this
  have hL2 : st.L1 ≤ st.L2 := by
    by_contra h; push Not at h
    have : (decide (st.L1 < 2000) || decide (st.L2 < st.L1) || decide (st.r1N ≤ 1000000) ||
        decide (st.gN * 4 < 9 * 5000) || decide (st.r1N * 5000 > st.gN * 1000000) ||
        (st.p0N == 0) || decide (st.p0N ≥ 2000)) = true := by simp [h]
    exact hbad1 this
  have hr1N : 1000000 < st.r1N := by
    by_contra h; push Not at h
    have : (decide (st.L1 < 2000) || decide (st.L2 < st.L1) || decide (st.r1N ≤ 1000000) ||
        decide (st.gN * 4 < 9 * 5000) || decide (st.r1N * 5000 > st.gN * 1000000) ||
        (st.p0N == 0) || decide (st.p0N ≥ 2000)) = true := by simp [h]
    exact hbad1 this
  have hgN94 : 9 * 5000 ≤ st.gN * 4 := by
    by_contra h; push Not at h
    have : (decide (st.L1 < 2000) || decide (st.L2 < st.L1) || decide (st.r1N ≤ 1000000) ||
        decide (st.gN * 4 < 9 * 5000) || decide (st.r1N * 5000 > st.gN * 1000000) ||
        (st.p0N == 0) || decide (st.p0N ≥ 2000)) = true := by simp [h]
    exact hbad1 this
  have hr1_gN : st.r1N * 5000 ≤ st.gN * 1000000 := by
    by_contra h; push Not at h
    have : (decide (st.L1 < 2000) || decide (st.L2 < st.L1) || decide (st.r1N ≤ 1000000) ||
        decide (st.gN * 4 < 9 * 5000) || decide (st.r1N * 5000 > st.gN * 1000000) ||
        (st.p0N == 0) || decide (st.p0N ≥ 2000)) = true := by simp [h]
    exact hbad1 this
  have hp0_posN : 0 < st.p0N := by
    by_contra h; push Not at h
    have hp0z : st.p0N = 0 := by omega
    have : (decide (st.L1 < 2000) || decide (st.L2 < st.L1) || decide (st.r1N ≤ 1000000) ||
        decide (st.gN * 4 < 9 * 5000) || decide (st.r1N * 5000 > st.gN * 1000000) ||
        (st.p0N == 0) || decide (st.p0N ≥ 2000)) = true := by simp [hp0z]
    exact hbad1 this
  have hp0_ltN : st.p0N < 2000 := by
    by_contra h; push Not at h
    have : (decide (st.L1 < 2000) || decide (st.L2 < st.L1) || decide (st.r1N ≤ 1000000) ||
        decide (st.gN * 4 < 9 * 5000) || decide (st.r1N * 5000 > st.gN * 1000000) ||
        (st.p0N == 0) || decide (st.p0N ≥ 2000)) = true := by simp [h]
    exact hbad1 this
  have hq_cond : st.p0N * q0D < q0N * 2000 ∧ q0N < q0D := by
    have h' : (decide (st.p0N * q0D < q0N * 2000) && decide (q0N < q0D)) = true := by
      cases h : (decide (st.p0N * q0D < q0N * 2000) && decide (q0N < q0D))
      · exfalso; exact hbad2 (by simp [h])
      · rfl
    simpa [Bool.and_eq_true] using h'
  have hoks : (lnFastBounds (2000 - st.p0N) 2000).2.2 = true ∧
      (lnFastBounds (q0D - q0N) q0D).2.2 = true ∧
      (hFastBounds st.p0N 2000).2.2 = true ∧
      (hFastBounds q0N q0D).2.2 = true ∧
      (lnFastBounds st.r1N 1000000).2.2 = true ∧
      (lnFastBounds st.r2N 1000000).2.2 = true ∧
      (lnFastBounds st.gN 5000).2.2 = true := by
    have h' : ((lnFastBounds (2000 - st.p0N) 2000).2.2 &&
        (lnFastBounds (q0D - q0N) q0D).2.2 &&
        (hFastBounds st.p0N 2000).2.2 &&
        (hFastBounds q0N q0D).2.2 &&
        (lnFastBounds st.r1N 1000000).2.2 &&
        (lnFastBounds st.r2N 1000000).2.2 &&
        (lnFastBounds st.gN 5000).2.2) = true := by
      cases h : ((lnFastBounds (2000 - st.p0N) 2000).2.2 &&
          (lnFastBounds (q0D - q0N) q0D).2.2 &&
          (hFastBounds st.p0N 2000).2.2 &&
          (hFastBounds q0N q0D).2.2 &&
          (lnFastBounds st.r1N 1000000).2.2 &&
          (lnFastBounds st.r2N 1000000).2.2 &&
          (lnFastBounds st.gN 5000).2.2)
      · exfalso; exact hbad3 (by simp [h])
      · rfl
    simp only [Bool.and_eq_true] at h'
    exact ⟨h'.1.1.1.1.1.1, h'.1.1.1.1.1.2, h'.1.1.1.1.2, h'.1.1.1.2, h'.1.1.2, h'.1.2, h'.2⟩
  have h1 := lnFastBounds_sound (2000 - st.p0N) 2000 hoks.1
  have h2 := lnFastBounds_sound (q0D - q0N) q0D hoks.2.1
  have h3 := hFastBounds_sound st.p0N 2000 hoks.2.2.1
  have h4 := hFastBounds_sound q0N q0D hoks.2.2.2.1
  have h5 := lnFastBounds_sound st.r1N 1000000 hoks.2.2.2.2.1
  have h6 := lnFastBounds_sound st.r2N 1000000 hoks.2.2.2.2.2.1
  have h7 := lnFastBounds_sound st.gN 5000 hoks.2.2.2.2.2.2
  have hboth := (Bool.and_eq_true _ _).mp hok
  have hoptB := hboth.1
  have hstepB := hboth.2
  set r1 : ℝ := (st.r1N : ℝ) / 1000000
  set r2 : ℝ := (st.r2N : ℝ) / 1000000
  set γ : ℝ := (st.gN : ℝ) / 5000
  set p0 : ℝ := (st.p0N : ℝ) / 2000
  set q0 : ℝ := 1 / (γ * p0)
  have hgN_pos : 0 < st.gN := by omega
  have hq0D_pos : 0 < q0D := Nat.mul_pos hgN_pos hp0_posN
  have hq0_eq : q0 = (q0N : ℝ) / (q0D : ℝ) := by
    dsimp [q0, γ, p0, q0N, q0D]; push_cast
    field_simp [ne_of_gt (show (0 : ℝ) < (st.gN : ℝ) by exact_mod_cast hgN_pos),
      ne_of_gt (show (0 : ℝ) < (st.p0N : ℝ) by exact_mod_cast hp0_posN)]
    norm_num
  have hr1_gt1 : 1 < r1 := by
    dsimp [r1]; rw [one_lt_div (by norm_num)]; exact_mod_cast hr1N
  have hγ_ge : max (9 / 4) r1 ≤ γ := by
    refine max_le ?_ ?_
    · dsimp [γ]; rw [div_le_div_iff₀ (by norm_num) (by norm_num)]; exact_mod_cast hgN94
    · dsimp [r1, γ]; rw [div_le_div_iff₀ (by norm_num) (by norm_num)]; exact_mod_cast hr1_gN
  have hp0_lo : 1 / γ < p0 := by
    dsimp [γ, p0]
    rw [one_div_div, div_lt_div_iff₀ (by exact_mod_cast hgN_pos) (by norm_num)]
    have hq2 : 5000 * 2000 < st.gN * st.p0N := hq_cond.2
    have hq2' : 5000 * 2000 < st.p0N * st.gN := mul_comm st.gN st.p0N ▸ hq2
    exact_mod_cast hq2'
  have hp0_lt : p0 < q0 := by
    rw [hq0_eq]; dsimp [p0]
    rw [div_lt_div_iff₀ (by norm_num) (by exact_mod_cast hq0D_pos)]
    exact_mod_cast hq_cond.1
  refine ⟨hL1, hL2, hr1_gt1, hγ_ge, hp0_lo, hp0_lt, ?_, ?_⟩
  · exact checkJStep_opt_sound hL1 hgN_pos hp0_posN hp0_ltN hq_cond.1 hq_cond.2
      (by rw [← Nat.cast_ofNat (n := 2000)]; exact h1.2.2.1)
      (by rw [← Nat.cast_ofNat (n := 2000)]; exact h1.2.2.2)
      h2.2.2.1 h2.2.2.2
      (by rw [← Nat.cast_ofNat (n := 2000)]; exact h3.2.2.2)
      h4.2.2.2
      (by rw [← Nat.cast_ofNat (n := 1000000)]; exact h5.2.2.1)
      hoptB
  · intro hlt
    have hne : (st.L2 == st.L1) = false := beq_false_of_ne (Nat.ne_of_gt hlt)
    rw [hne] at hstepB
    have hstepZ := of_decide_eq_true hstepB
    have hS : (0 : ℝ) < (S : ℝ) := by dsimp [S]; norm_num
    have hR : (st.L1 : ℝ) * (((lnFastBounds st.r1N 1000000).2.1 : ℝ) / (S : ℝ)) +
        ((st.L2 : ℝ) - (st.L1 : ℝ)) * (((lnFastBounds st.gN 5000).2.1 : ℝ) / (S : ℝ)) ≤
        (st.L2 : ℝ) * (((lnFastBounds st.r2N 1000000).1 : ℝ) / (S : ℝ)) := by
      have hI : ((st.L1 : ℤ) * (lnFastBounds st.r1N 1000000).2.1 +
          ((st.L2 : ℤ) - (st.L1 : ℤ)) * (lnFastBounds st.gN 5000).2.1 : ℝ) ≤
          ((st.L2 : ℤ) * (lnFastBounds st.r2N 1000000).1 : ℝ) := by
        have := Int.cast_le (R := ℝ).mpr hstepZ
        simpa only [Int.cast_add, Int.cast_mul, Int.cast_sub, Int.cast_natCast] using this
      have hd := div_le_div_of_nonneg_right hI (le_of_lt hS)
      rw [add_div, mul_div_assoc, mul_div_assoc, mul_div_assoc] at hd
      exact hd
    have hdiff_nn : (0 : ℝ) ≤ (st.L2 : ℝ) - (st.L1 : ℝ) := by
      have : (st.L1 : ℝ) ≤ (st.L2 : ℝ) := by exact_mod_cast hL2
      linarith
    have h5' : Real.log r1 ≤ ((lnFastBounds st.r1N 1000000).2.1 : ℝ) / (S : ℝ) := by
      dsimp only [r1]; rw [← Nat.cast_ofNat (n := 1000000)]; exact h5.2.2.2
    have h7' : Real.log γ ≤ ((lnFastBounds st.gN 5000).2.1 : ℝ) / (S : ℝ) := by
      dsimp only [γ]; rw [← Nat.cast_ofNat (n := 5000)]; exact h7.2.2.2
    have h6' : ((lnFastBounds st.r2N 1000000).1 : ℝ) / (S : ℝ) ≤ Real.log r2 := by
      dsimp only [r2]; rw [← Nat.cast_ofNat (n := 1000000)]; exact h6.2.2.1
    have m1 := mul_le_mul_of_nonneg_left h5' (by positivity : (0 : ℝ) ≤ (st.L1 : ℝ))
    have m2 := mul_le_mul_of_nonneg_left h7' hdiff_nn
    have m3 := mul_le_mul_of_nonneg_left h6' (by positivity : (0 : ℝ) ≤ (st.L2 : ℝ))
    linarith

private def janzerSteps : List JStep := [
  ⟨2000, 2010, 20001, 2000000, 2006911, 993⟩,
  ⟨2010, 2019, 19804, 2006911, 2013005, 996⟩,
  ⟨2019, 2029, 19630, 2013005, 2019645, 1002⟩,
  ⟨2029, 2038, 19442, 2019645, 2025498, 1005⟩,
  ⟨2038, 2048, 19278, 2025498, 2031876, 1005⟩,
  ⟨2048, 2058, 19102, 2031876, 2038122, 1003⟩,
  ⟨2058, 2067, 18928, 2038122, 2043626, 1005⟩,
  ⟨2067, 2077, 18778, 2043626, 2049625, 1004⟩,
  ⟨2077, 2086, 18614, 2049625, 2054911, 1005⟩,
  ⟨2086, 2096, 18471, 2054911, 2060672, 1004⟩,
  ⟨2096, 2105, 18315, 2060672, 2065749, 1005⟩,
  ⟨2105, 2115, 18177, 2065749, 2071279, 1006⟩,
  ⟨2115, 2125, 18030, 2071279, 2076693, 1005⟩,
  ⟨2125, 2134, 17886, 2076693, 2081464, 1005⟩,
  ⟨2134, 2144, 17759, 2081464, 2086661, 1005⟩,
  ⟨2144, 2153, 17621, 2086661, 2091240, 1005⟩,
  ⟨2153, 2163, 17498, 2091240, 2096226, 1006⟩,
  ⟨2163, 2172, 17366, 2096226, 2100618, 1007⟩,
  ⟨2172, 2182, 17251, 2100618, 2105402, 1006⟩,
  ⟨2182, 2192, 17124, 2105402, 2110082, 1007⟩,
  ⟨2192, 2201, 17002, 2110082, 2114206, 1007⟩,
  ⟨2201, 2211, 16893, 2114206, 2118695, 1007⟩,
  ⟨2211, 2220, 16776, 2118695, 2122650, 1007⟩,
  ⟨2220, 2230, 16672, 2122650, 2126956, 1007⟩,
  ⟨2230, 2240, 16558, 2126956, 2131166, 1008⟩,
  ⟨2240, 2249, 16448, 2131166, 2134874, 1008⟩,
  ⟨2249, 2259, 16350, 2134874, 2138910, 1008⟩,
  ⟨2259, 2268, 16243, 2138910, 2142462, 1009⟩,
  ⟨2268, 2278, 16150, 2142462, 2146329, 1009⟩,
  ⟨2278, 2288, 16047, 2146329, 2150109, 1010⟩,
  ⟨2288, 2297, 15947, 2150109, 2153436, 1010⟩,
  ⟨2297, 2307, 15858, 2153436, 2157056, 1010⟩,
  ⟨2307, 2316, 15761, 2157056, 2160240, 1011⟩,
  ⟨2316, 2326, 15676, 2160240, 2163704, 1011⟩,
  ⟨2326, 2335, 15584, 2163704, 2166753, 1011⟩,
  ⟨2335, 2345, 15500, 2166753, 2170067, 1012⟩,
  ⟨2345, 2355, 15410, 2170067, 2173304, 1013⟩,
  ⟨2355, 2364, 15323, 2173304, 2176152, 1013⟩,
  ⟨2364, 2374, 15244, 2176152, 2179247, 1014⟩,
  ⟨2374, 2383, 15159, 2179247, 2181968, 1014⟩,
  ⟨2383, 2393, 15085, 2181968, 2184927, 1014⟩,
  ⟨2393, 2402, 15002, 2184927, 2187527, 1015⟩,
  ⟨2402, 2412, 14929, 2187527, 2190352, 1016⟩,
  ⟨2412, 2422, 14851, 2190352, 2193111, 1016⟩,
  ⟨2422, 2431, 14771, 2193111, 2195533, 1017⟩,
  ⟨2431, 2441, 14702, 2195533, 2198164, 1017⟩,
  ⟨2441, 2450, 14627, 2198164, 2200475, 1017⟩,
  ⟨2450, 2460, 14560, 2200475, 2202985, 1018⟩,
  ⟨2460, 2470, 14487, 2202985, 2205433, 1018⟩,
  ⟨2470, 2479, 14415, 2205433, 2207582, 1019⟩,
  ⟨2479, 2489, 14351, 2207582, 2209914, 1020⟩,
  ⟨2489, 2498, 14281, 2209914, 2211960, 1020⟩,
  ⟨2498, 2508, 14219, 2211960, 2214180, 1021⟩,
  ⟨2508, 2518, 14151, 2214180, 2216342, 1021⟩,
  ⟨2518, 2527, 14084, 2216342, 2218238, 1022⟩,
  ⟨2527, 2537, 14024, 2218238, 2220292, 1023⟩,
  ⟨2537, 2546, 13960, 2220292, 2222094, 1023⟩,
  ⟨2546, 2556, 13903, 2222094, 2224047, 1024⟩,
  ⟨2556, 2565, 13839, 2224047, 2225757, 1025⟩,
  ⟨2565, 2575, 13782, 2225757, 2227608, 1026⟩,
  ⟨2575, 2585, 13722, 2227608, 2229409, 1026⟩,
  ⟨2585, 2594, 13662, 2229409, 2230986, 1027⟩,
  ⟨2594, 2604, 13607, 2230986, 2232691, 1028⟩,
  ⟨2604, 2613, 13548, 2232691, 2234182, 1028⟩,
  ⟨2613, 2623, 13496, 2234182, 2235795, 1029⟩,
  ⟨2623, 2632, 13439, 2235795, 2237205, 1030⟩,
  ⟨2632, 2642, 13388, 2237205, 2238729, 1030⟩,
  ⟨2642, 2652, 13332, 2238729, 2240207, 1031⟩,
  ⟨2652, 2661, 13278, 2240207, 2241499, 1032⟩,
  ⟨2661, 2671, 13229, 2241499, 2242894, 1032⟩,
  ⟨2671, 2680, 13176, 2242894, 2244111, 1033⟩,
  ⟨2680, 2690, 13128, 2244111, 2245424, 1034⟩,
  ⟨2690, 2700, 13076, 2245424, 2246695, 1034⟩,
  ⟨2700, 2709, 13024, 2246695, 2247802, 1035⟩,
  ⟨2709, 2719, 12977, 2247802, 2248993, 1036⟩,
  ⟨2719, 2728, 12928, 2248993, 2250031, 1037⟩,
  ⟨2728, 2738, 12883, 2250031, 2251148, 1038⟩,
  ⟨2738, 2748, 12834, 2251148, 2252226, 1039⟩,
  ⟨2748, 2757, 12785, 2252226, 2253162, 1039⟩,
  ⟨2757, 2767, 12741, 2253162, 2254166, 1040⟩,
  ⟨2767, 2776, 12694, 2254166, 2255038, 1041⟩,
  ⟨2776, 2786, 12651, 2255038, 2255972, 1042⟩,
  ⟨2786, 2795, 12605, 2255972, 2256781, 1043⟩,
  ⟨2795, 2805, 12565, 2256781, 2257649, 1043⟩,
  ⟨2805, 2815, 12519, 2257649, 2258482, 1045⟩,
  ⟨2815, 2824, 12474, 2258482, 2259201, 1046⟩,
  ⟨2824, 2834, 12435, 2259201, 2259969, 1046⟩,
  ⟨2834, 2843, 12390, 2259969, 2260630, 1047⟩,
  ⟨2843, 2853, 12352, 2260630, 2261336, 1048⟩,
  ⟨2853, 2862, 12309, 2261336, 2261943, 1049⟩,
  ⟨2862, 2872, 12271, 2261943, 2262588, 1050⟩,
  ⟨2872, 2882, 12229, 2262588, 2263202, 1051⟩,
  ⟨2882, 2891, 12187, 2263202, 2263727, 1052⟩,
  ⟨2891, 2901, 12150, 2263727, 2264283, 1053⟩,
  ⟨2901, 2910, 12109, 2264283, 2264756, 1054⟩,
  ⟨2910, 2920, 12074, 2264756, 2265256, 1054⟩,
  ⟨2920, 2930, 12034, 2265256, 2265727, 1055⟩,
  ⟨2930, 2939, 11994, 2265727, 2266125, 1057⟩,
  ⟨2939, 2949, 11960, 2266125, 2266543, 1057⟩,
  ⟨2949, 2958, 11921, 2266543, 2266895, 1058⟩,
  ⟨2958, 2968, 11887, 2266895, 2267261, 1059⟩,
  ⟨2968, 2978, 11848, 2267261, 2267599, 1060⟩,
  ⟨2978, 2987, 11811, 2267599, 2267881, 1061⟩,
  ⟨2987, 2997, 11778, 2267881, 2268171, 1062⟩,
  ⟨2997, 3006, 11741, 2268171, 2268409, 1063⟩,
  ⟨3006, 3016, 11709, 2268409, 2268651, 1064⟩,
  ⟨3016, 3025, 11673, 2268651, 2268847, 1065⟩,
  ⟨3025, 3035, 11641, 2268847, 2269043, 1066⟩,
  ⟨3035, 3045, 11604, 2269043, 2269213, 1068⟩,
  ⟨3045, 3054, 11571, 2269213, 2269347, 1068⟩,
  ⟨3054, 3064, 11539, 2269347, 2269474, 1069⟩,
  ⟨3064, 3073, 11504, 2269474, 2269567, 1071⟩,
  ⟨3073, 3083, 11475, 2269567, 2269652, 1071⟩,
  ⟨3083, 3092, 11440, 2269652, 2269707, 1073⟩,
  ⟨3092, 3102, 11411, 2269707, 2269750, 1073⟩,
  ⟨3102, 3112, 11377, 2269750, 2269800, 1075⟩
]

private def janzerTail : JStep := ⟨3112, 3112, 11349, 2269800, 2269800, 1074⟩

private def checkChain (Lcur rcur : ℕ) : List JStep → Bool
  | [] => decide (Lcur = 3112 ∧ rcur = 2269800)
  | st :: rest =>
      decide (st.L1 = Lcur ∧ st.r1N = rcur ∧ st.L1 < st.L2 ∧ st.r1N ≤ st.r2N) &&
      checkJStep st && checkChain st.L2 st.r2N rest

private lemma janzer_chain_ok : checkChain 2000 2000000 janzerSteps = true := by decide
private lemma janzer_tail_ok : checkJStep janzerTail = true := by decide

private lemma janzer_chain_run (q : ℕ) (hq : 1 ≤ q) :
    ∀ (steps : List JStep) (Lcur rcur : ℕ),
      checkChain Lcur rcur steps = true →
      (∀ n, n ≤ Lcur * q → ∀ (𝒜 ℬ : Finset (Finset (Fin n))),
        Cancellative 𝒜 ℬ → Uniform (1000 * q) 𝒜 ℬ →
        ((𝒜.card * ℬ.card : ℕ) : ℝ) ≤ ((rcur : ℝ) / 1000000) ^ n) →
      ∀ n, n ≤ 3112 * q → ∀ (𝒜 ℬ : Finset (Finset (Fin n))),
        Cancellative 𝒜 ℬ → Uniform (1000 * q) 𝒜 ℬ →
        ((𝒜.card * ℬ.card : ℕ) : ℝ) ≤ ((2269800 : ℝ) / 1000000) ^ n := by
  intro steps
  induction steps with
  | nil =>
    intro Lcur rcur hok hbase n hn 𝒜 ℬ hcan hu
    have hEq := of_decide_eq_true hok
    rw [hEq.1, hEq.2] at hbase
    exact hbase n hn 𝒜 ℬ hcan hu
  | cons st rest ih =>
    intro Lcur rcur hok hbase
    simp only [checkChain, Bool.and_eq_true] at hok
    have hlink := of_decide_eq_true hok.1.1
    have hst := checkJStep_sound st hok.1.2
    have hL1eq : st.L1 = Lcur := hlink.1
    have hr1eq : st.r1N = rcur := hlink.2.1
    have hL1lt : st.L1 < st.L2 := hlink.2.2.1
    have hr1le : st.r1N ≤ st.r2N := hlink.2.2.2
    refine ih st.L2 st.r2N hok.2 ?_
    intro n hn 𝒜 ℬ hcan hu
    by_cases hle1 : n ≤ st.L1 * q
    · have hb := hbase n (by rwa [← hL1eq]) 𝒜 ℬ hcan hu
      rw [← hr1eq] at hb
      have hrle : ((st.r1N : ℝ) / 1000000) ≤ ((st.r2N : ℝ) / 1000000) := by
        have : (st.r1N : ℝ) ≤ (st.r2N : ℝ) := by exact_mod_cast hr1le
        linarith
      exact le_trans hb (pow_le_pow_left₀ (by positivity) hrle n)
    · push Not at hle1
      -- Apply janzer_prop4 at n0 = st.L1 * q!
      have hprop := janzer_prop4 (k := 1000 * q) (n0 := st.L1 * q)
        (r1 := (st.r1N : ℝ) / 1000000) (γ := (st.gN : ℝ) / 5000) (p0 := (st.p0N : ℝ) / 2000)
        (by omega) (by nlinarith [hst.1]) hst.2.2.1 hst.2.2.2.1 hst.2.2.2.2.1 hst.2.2.2.2.2.1
        (fun 𝒜0 ℬ0 hc0 hu0 => by
          have := hbase (st.L1 * q) (by rw [hL1eq]) 𝒜0 ℬ0 hc0 hu0
          rwa [← hr1eq] at this)
        (by
          have hrat : ((1000 * q : ℕ) : ℝ) / ((st.L1 * q : ℕ) : ℝ) =
              (1000 : ℝ) / (st.L1 : ℝ) := by
            push_cast; field_simp [show (q : ℝ) ≠ 0 by positivity]
          rw [hrat]; exact hst.2.2.2.2.2.2.1)
        n (le_of_lt hle1) 𝒜 ℬ hcan hu
      -- Show r1 ^ (st.L1 * q) * γ ^ (n - st.L1 * q) ≤ r2 ^ n via Real.log!
      set r1 : ℝ := (st.r1N : ℝ) / 1000000
      set r2 : ℝ := (st.r2N : ℝ) / 1000000
      set γ : ℝ := (st.gN : ℝ) / 5000
      have hr1pos : 0 < r1 := by linarith [hst.2.2.1]
      have hr2pos : 0 < r2 := by
        have hr12 : r1 ≤ r2 := by
          dsimp [r1, r2]
          have hleR : (st.r1N : ℝ) ≤ (st.r2N : ℝ) := by exact_mod_cast hr1le
          linarith
        linarith
      have hr1_le_γ : r1 ≤ γ := le_trans (le_max_right _ _) hst.2.2.2.1
      have hγpos : 0 < γ := lt_of_lt_of_le hr1pos hr1_le_γ
      have hlog_step := hst.2.2.2.2.2.2.2 hL1lt
      have hlog_ineq : ((st.L1 * q : ℕ) : ℝ) * Real.log r1 +
          ((n - st.L1 * q : ℕ) : ℝ) * Real.log γ ≤ (n : ℝ) * Real.log r2 := by
        have hsub : ((n - st.L1 * q : ℕ) : ℝ) = (n : ℝ) - ((st.L1 * q : ℕ) : ℝ) :=
          Nat.cast_sub (le_of_lt hle1)
        rw [hsub]
        have hdiff_nn : 0 ≤ Real.log γ - Real.log r1 := by
          have := Real.log_le_log hr1pos hr1_le_γ; linarith
        have hnL2 : (n : ℝ) ≤ (st.L2 : ℝ) * (q : ℝ) := by exact_mod_cast hn
        have hL2pos : (0 : ℝ) < (st.L2 : ℝ) := by exact_mod_cast (show 0 < st.L2 by omega)
        have hfrac : (n : ℝ) * (st.L1 : ℝ) / (st.L2 : ℝ) ≤ ((st.L1 * q : ℕ) : ℝ) := by
          rw [div_le_iff₀ hL2pos, Nat.cast_mul]; nlinarith
        have h1 : ((st.L1 * q : ℕ) : ℝ) * Real.log r1 +
            ((n : ℝ) - ((st.L1 * q : ℕ) : ℝ)) * Real.log γ =
            (n : ℝ) * Real.log γ - ((st.L1 * q : ℕ) : ℝ) * (Real.log γ - Real.log r1) := by ring
        have h2 : (n : ℝ) * Real.log γ -
            ((n : ℝ) * (st.L1 : ℝ) / (st.L2 : ℝ)) * (Real.log γ - Real.log r1) =
            ((n : ℝ) / (st.L2 : ℝ)) *
              ((st.L1 : ℝ) * Real.log r1 + ((st.L2 : ℝ) - (st.L1 : ℝ)) * Real.log γ) := by
          field_simp [ne_of_gt hL2pos]; ring
        have h3 : ((n : ℝ) / (st.L2 : ℝ)) *
            ((st.L1 : ℝ) * Real.log r1 + ((st.L2 : ℝ) - (st.L1 : ℝ)) * Real.log γ) ≤
            ((n : ℝ) / (st.L2 : ℝ)) * ((st.L2 : ℝ) * Real.log r2) :=
          mul_le_mul_of_nonneg_left hlog_step (by positivity)
        have h4 : ((n : ℝ) / (st.L2 : ℝ)) * ((st.L2 : ℝ) * Real.log r2) =
            (n : ℝ) * Real.log r2 := by
          field_simp [ne_of_gt hL2pos]
        nlinarith [mul_le_mul_of_nonneg_right hfrac hdiff_nn]
      have hexp := Real.exp_le_exp.mpr hlog_ineq
      rw [Real.exp_add, Real.exp_nat_mul, Real.exp_nat_mul, Real.exp_nat_mul,
        Real.exp_log hr1pos, Real.exp_log hγpos, Real.exp_log hr2pos] at hexp
      exact le_trans hprop hexp

private lemma janzer_cancellative_bound (n : ℕ) (𝒜 ℬ : Finset (Finset (Fin n)))
    (hcan : Cancellative 𝒜 ℬ) :
    ((𝒜.card * ℬ.card : ℕ) : ℝ) ≤ (2269800 / 1000000 : ℝ) ^ n := by
  refine uniform_reduction (fun m A B => Cancellative A B)
    (fun h1 h2 => prodFam_cancellative h1 h2) (fun e _ _ h => mapFam_cancellative e h)
    (fun h => cancellative_symm h)
    (fun hA hB hc => ⟨fun A1 h1 A2 h2 B hB' => hc.1 A1 (hA h1) A2 (hA h2) B (hB hB'),
      fun B1 h1 B2 h2 A hA' => hc.2 B1 (hB h1) B2 (hB h2) A (hA hA')⟩)
    (M := 1000) (by omega) (by norm_num) ?_ n 𝒜 ℬ hcan
  intro m k 𝒜 ℬ hcan hu ⟨q, hkq⟩
  subst hkq
  rcases eq_or_ne q 0 with rfl | hq0
  · -- k = 0: every set is ∅, so |𝒜| ≤ 1, |ℬ| ≤ 1!
    have hA1 : 𝒜.card ≤ 1 := by
      have hsub : 𝒜 ⊆ {∅} := fun A hA => mem_singleton.mpr (card_eq_zero.mp (hu.1 A hA))
      exact le_trans (card_le_card hsub) (by simp)
    have hB1 : ℬ.card ≤ 1 := by
      have hsub : ℬ ⊆ {∅} := fun B hB => mem_singleton.mpr (card_eq_zero.mp (hu.2 B hB))
      exact le_trans (card_le_card hsub) (by simp)
    have hle : ((𝒜.card * ℬ.card : ℕ) : ℝ) ≤ 1 := by
      have : 𝒜.card * ℬ.card ≤ 1 := by nlinarith
      exact_mod_cast this
    exact le_trans hle (one_le_pow₀ (by norm_num))
  · have hq : 1 ≤ q := Nat.pos_of_ne_zero hq0
    -- Base: for n ≤ 2000 * q = 2 * (1000 * q), |𝒜| |ℬ| ≤ 2 ^ (2*(n - k)) ≤ 2^n!
    have hbase0 : ∀ n, n ≤ 2000 * q → ∀ (𝒜0 ℬ0 : Finset (Finset (Fin n))),
        Cancellative 𝒜0 ℬ0 → Uniform (1000 * q) 𝒜0 ℬ0 →
        ((𝒜0.card * ℬ0.card : ℕ) : ℝ) ≤ ((2000000 : ℝ) / 1000000) ^ n := by
      intro n hn 𝒜0 ℬ0 hc0 hu0
      have h1 := cancellative_uniform_le_pow hc0 hu0
      have h2 : 2 * (n - 1000 * q) ≤ n := by omega
      have h3 : 𝒜0.card * ℬ0.card ≤ 2 ^ n :=
        le_trans h1 (Nat.pow_le_pow_right (by norm_num) h2)
      have h4 : ((𝒜0.card * ℬ0.card : ℕ) : ℝ) ≤ (2 : ℝ) ^ n := by exact_mod_cast h3
      have h2eq : ((2000000 : ℝ) / 1000000) = 2 := by norm_num
      rwa [h2eq]
    have hup3112 := janzer_chain_run q hq janzerSteps 2000 2000000 janzer_chain_ok hbase0
    by_cases hm : m ≤ 3112 * q
    · exact hup3112 m hm 𝒜 ℬ hcan hu
    · push Not at hm
      -- Apply janzer_prop4 with janzerTail where γ = r1 = 2269800 / 1000000!
      have htail := checkJStep_sound janzerTail janzer_tail_ok
      dsimp [janzerTail] at htail
      have hγ_eq : ((11349 : ℝ) / 5000) = ((2269800 : ℝ) / 1000000) := by norm_num
      have hprop := janzer_prop4 (k := 1000 * q) (n0 := 3112 * q)
        (r1 := (2269800 : ℝ) / 1000000) (γ := (11349 : ℝ) / 5000) (p0 := (1074 : ℝ) / 2000)
        (by omega) (by omega) htail.2.2.1 htail.2.2.2.1 htail.2.2.2.2.1 htail.2.2.2.2.2.1
        (fun 𝒜0 ℬ0 hc0 hu0 => hup3112 (3112 * q) le_rfl 𝒜0 ℬ0 hc0 hu0)
        (by
          have hrat : ((1000 * q : ℕ) : ℝ) / ((3112 * q : ℕ) : ℝ) = (1000 : ℝ) / 3112 := by
            push_cast; field_simp [show (q : ℝ) ≠ 0 by positivity]
          rw [hrat]; exact htail.2.2.2.2.2.2.1)
        m (le_of_lt hm) 𝒜 ℬ hcan hu
      rw [hγ_eq, ← pow_add, Nat.add_sub_cancel' (le_of_lt hm)] at hprop
      exact hprop

/-! ### Part 5: MSV filtered pairs, 47-box bilinear optimization, and `Upper` -/

private def filterA {n : ℕ} (𝒜 : Finset (Finset (Fin n))) (C S P : Finset (Fin n)) :
    Finset (Finset (Fin n)) :=
  (𝒜.filter fun A => A ∩ S = P).image (· \ C)

private def filterB {n : ℕ} (ℬ : Finset (Finset (Fin n))) (C S : Finset (Fin n)) :
    Finset (Finset (Fin n)) :=
  (ℬ.filter fun B => C \ B = S).image (· \ C)

private lemma filter_sizes {n : ℕ} {𝒜 ℬ : Finset (Finset (Fin n))}
    (hcan : Cancellative 𝒜 ℬ) {C S P : Finset (Fin n)} (_hSC : S ⊆ C)
    {B0 : Finset (Fin n)} (hB0 : B0 ∈ ℬ) (hB0S : C \ B0 = S) :
    (filterA 𝒜 C S P).card = (𝒜.filter fun A => A ∩ S = P).card ∧
    (filterB ℬ C S).card = (ℬ.filter fun B => C \ B = S).card := by
  constructor
  · refine card_image_of_injOn fun A1 h1 A2 h2 heq => ?_
    rw [mem_coe, mem_filter] at h1 h2
    refine hcan.1 A1 h1.1 A2 h2.1 B0 hB0 ?_
    ext x
    simp only [mem_sdiff]
    by_cases hxC : x ∈ C
    · by_cases hxB : x ∈ B0
      · simp [hxB]
      · have hxS : x ∈ S := hB0S ▸ mem_sdiff.mpr ⟨hxC, hxB⟩
        have h12 : x ∈ A1 ∩ S ↔ x ∈ A2 ∩ S := by rw [h1.2, h2.2]
        simp only [mem_inter, hxS, and_true] at h12
        simp [hxB, h12]
    · have h12 : x ∈ A1 \ C ↔ x ∈ A2 \ C := by rw [heq]
      simp only [mem_sdiff, hxC, not_false_eq_true, and_true] at h12
      simp [h12]
  · refine card_image_of_injOn fun B1 h1 B2 h2 heq => ?_
    rw [mem_coe, mem_filter] at h1 h2
    ext x
    by_cases hxC : x ∈ C
    · have h12 : x ∈ C \ B1 ↔ x ∈ C \ B2 := by rw [h1.2, h2.2]
      simp only [mem_sdiff, hxC, true_and] at h12
      tauto
    · have h12 : x ∈ B1 \ C ↔ x ∈ B2 \ C := by rw [heq]
      simp only [mem_sdiff, hxC, not_false_eq_true, and_true] at h12
      exact h12

private lemma filter_cancellative_bound {n : ℕ} {𝒜 ℬ : Finset (Finset (Fin n))}
    (hrec : Recovering 𝒜 ℬ) {C S P : Finset (Fin n)} (_hPS : P ⊆ S) (_hSC : S ⊆ C)
    {B0 : Finset (Fin n)} (_hB0 : B0 ∈ ℬ) (_hB0S : C \ B0 = S) :
    (((filterA 𝒜 C S P).card * (filterB ℬ C S).card : ℕ) : ℝ) ≤
      (2269800 / 1000000 : ℝ) ^ (n - C.card) := by
  let R : Finset (Fin n) := univ \ C
  have hRcard : R.card = n - C.card := by
    rw [card_sdiff_of_subset (subset_univ C), card_univ, Fintype.card_fin]
  let emb := R.orderEmbOfFin hRcard
  let pull : Finset (Fin n) → Finset (Fin (n - C.card)) :=
    fun X => univ.filter fun j => emb j ∈ X
  let 𝒜' := (filterA 𝒜 C S P).image pull
  let ℬ' := (filterB ℬ C S).image pull
  have hpull_inj : ∀ X1 X2 : Finset (Fin n), X1 ⊆ R → X2 ⊆ R → pull X1 = pull X2 → X1 = X2 := by
    intro X1 X2 h1 h2 heq
    ext x
    by_cases hxR : x ∈ R
    · have hmem : x ∈ Set.range emb := by rw [Finset.range_orderEmbOfFin]; exact hxR
      obtain ⟨j, rfl⟩ := hmem
      have := Finset.ext_iff.mp heq j
      simpa [pull] using this
    · constructor
      · intro h; exact absurd (h1 h) hxR
      · intro h; exact absurd (h2 h) hxR
  have hpull_sdiff : ∀ X Y : Finset (Fin n), pull (X \ Y) = pull X \ pull Y := by
    intro X Y; ext j; simp [pull]
  have hsubA : ∀ X ∈ filterA 𝒜 C S P, X ⊆ R := by
    intro X hX x hx
    obtain ⟨A, _, rfl⟩ := mem_image.mp hX
    exact mem_sdiff.mpr ⟨mem_univ _, (mem_sdiff.mp hx).2⟩
  have hsubB : ∀ Y ∈ filterB ℬ C S, Y ⊆ R := by
    intro Y hY x hx
    obtain ⟨B, _, rfl⟩ := mem_image.mp hY
    exact mem_sdiff.mpr ⟨mem_univ _, (mem_sdiff.mp hx).2⟩
  have hcan_filt : Cancellative (filterA 𝒜 C S P) (filterB ℬ C S) := by
    constructor
    · intro A1' h1 A2' h2 B' hB' heq
      obtain ⟨A1, hA1, rfl⟩ := mem_image.mp h1
      obtain ⟨A2, hA2, rfl⟩ := mem_image.mp h2
      obtain ⟨B, hB, rfl⟩ := mem_image.mp hB'
      rw [mem_filter] at hA1 hA2 hB
      have hfull : A1 \ B = A2 \ B := by
        ext x; simp only [mem_sdiff]
        by_cases hxC : x ∈ C
        · by_cases hxB : x ∈ B
          · simp [hxB]
          · have hxS : x ∈ S := hB.2 ▸ mem_sdiff.mpr ⟨hxC, hxB⟩
            have h12 : x ∈ A1 ∩ S ↔ x ∈ A2 ∩ S := by rw [hA1.2, hA2.2]
            simp only [mem_inter, hxS, and_true] at h12
            simp [hxB, h12]
        · have h12 : x ∈ (A1 \ C) \ (B \ C) ↔ x ∈ (A2 \ C) \ (B \ C) := by rw [heq]
          simp only [mem_sdiff, hxC, not_false_eq_true, and_true] at h12
          exact h12
      rw [(hrec A1 hA1.1 A2 hA2.1 B hB.1 B hB.1).1 hfull]
    · intro B1' h1 B2' h2 A' hA' heq
      obtain ⟨B1, hB1, rfl⟩ := mem_image.mp h1
      obtain ⟨B2, hB2, rfl⟩ := mem_image.mp h2
      obtain ⟨A, hA, rfl⟩ := mem_image.mp hA'
      rw [mem_filter] at hB1 hB2 hA
      have hfull : B1 \ A = B2 \ A := by
        ext x; simp only [mem_sdiff]
        by_cases hxC : x ∈ C
        · have h12 : x ∈ C \ B1 ↔ x ∈ C \ B2 := by rw [hB1.2, hB2.2]
          simp only [mem_sdiff, hxC, true_and] at h12
          tauto
        · have h12 : x ∈ (B1 \ C) \ (A \ C) ↔ x ∈ (B2 \ C) \ (A \ C) := by rw [heq]
          simp only [mem_sdiff, hxC, not_false_eq_true, and_true] at h12
          exact h12
      rw [(hrec A hA.1 A hA.1 B1 hB1.1 B2 hB2.1).2 hfull]
  have hcan' : Cancellative 𝒜' ℬ' := by
    constructor
    · intro X1 h1 X2 h2 Y hY heq
      obtain ⟨A1, hA1, rfl⟩ := mem_image.mp h1
      obtain ⟨A2, hA2, rfl⟩ := mem_image.mp h2
      obtain ⟨B, hB, rfl⟩ := mem_image.mp hY
      rw [← hpull_sdiff, ← hpull_sdiff] at heq
      have hdiff := hpull_inj (A1 \ B) (A2 \ B)
        (subset_trans sdiff_subset (hsubA A1 hA1))
        (subset_trans sdiff_subset (hsubA A2 hA2)) heq
      rw [hcan_filt.1 A1 hA1 A2 hA2 B hB hdiff]
    · intro Y1 h1 Y2 h2 X hX heq
      obtain ⟨B1, hB1, rfl⟩ := mem_image.mp h1
      obtain ⟨B2, hB2, rfl⟩ := mem_image.mp h2
      obtain ⟨A, hA, rfl⟩ := mem_image.mp hX
      rw [← hpull_sdiff, ← hpull_sdiff] at heq
      have hdiff := hpull_inj (B1 \ A) (B2 \ A)
        (subset_trans sdiff_subset (hsubB B1 hB1))
        (subset_trans sdiff_subset (hsubB B2 hB2)) heq
      rw [hcan_filt.2 B1 hB1 B2 hB2 A hA hdiff]
  have hcA' : 𝒜'.card = (filterA 𝒜 C S P).card :=
    card_image_of_injOn fun X1 h1 X2 h2 heq => hpull_inj X1 X2 (hsubA X1 h1) (hsubA X2 h2) heq
  have hcB' : ℬ'.card = (filterB ℬ C S).card :=
    card_image_of_injOn fun Y1 h1 Y2 h2 heq => hpull_inj Y1 Y2 (hsubB Y1 h1) (hsubB Y2 h2) heq
  have hbound := janzer_cancellative_bound (n - C.card) 𝒜' ℬ' hcan'
  rwa [hcA', hcB'] at hbound

-- MSV Proposition 3.4: ∃ P ⊆ S, log(|𝒜_{C,S,P}|/|𝒜|) ≥ -∑_{i ∈ S} H(a_i)
private lemma msv_prop34 {n : ℕ} {𝒜 ℬ : Finset (Finset (Fin n))}
    (hcan : Cancellative 𝒜 ℬ) (hA : 𝒜.Nonempty)
    {C S : Finset (Fin n)} (hSC : S ⊆ C) {B0 : Finset (Fin n)} (hB0 : B0 ∈ ℬ) (hB0S : C \ B0 = S) :
    let a : Fin n → ℝ := fun i => ((𝒜.filter fun A => i ∈ A).card : ℝ) / (𝒜.card : ℝ)
    ∃ P : Finset (Fin n), P ⊆ S ∧ (filterA 𝒜 C S P).Nonempty ∧
      -∑ i ∈ S, H (a i) ≤ Real.log (((filterA 𝒜 C S P).card : ℝ) / (𝒜.card : ℝ)) := by
  intro a
  have hApos : (0 : ℝ) < (𝒜.card : ℝ) := by exact_mod_cast hA.card_pos
  -- Distribution w on Finset (Fin n) of A ∩ S for uniform A ∈ 𝒜
  let w : Finset (Fin n) → ℝ :=
    fun P => ((𝒜.filter fun A => A ∩ S = P).card : ℝ) / (𝒜.card : ℝ)
  have hw0 : ∀ P, 0 ≤ w P := fun P => by dsimp [w]; positivity
  have hwsum : ∑ P : Finset (Fin n), w P = 1 := by
    dsimp [w]; rw [← sum_div]
    have hcnt : ∑ P : Finset (Fin n), (𝒜.filter fun A => A ∩ S = P).card = 𝒜.card := by
      rw [← card_biUnion]
      · congr 1; ext A; simp
      · intro P1 _ P2 _ hne
        change Disjoint _ _
        rw [disjoint_left]; intro A h1 h2
        rw [mem_filter] at h1 h2; exact hne (h1.2.symm.trans h2.2)
    rw [← Nat.cast_sum, hcnt, div_self (ne_of_gt hApos)]
  -- Pick P0 maximizing w P over S.powerset
  have hpow_ne : S.powerset.Nonempty := ⟨∅, mem_powerset.mpr (empty_subset S)⟩
  obtain ⟨P0, hP0_mem, hP0_max⟩ := exists_max_image S.powerset w hpow_ne
  have hP0_sub : P0 ⊆ S := mem_powerset.mp hP0_mem
  have hmax_all : ∀ P : Finset (Fin n), w P ≤ w P0 := by
    intro P
    by_cases hP : P ⊆ S
    · exact hP0_max P (mem_powerset.mpr hP)
    · have h0 : (𝒜.filter fun A => A ∩ S = P) = ∅ := by
        rw [eq_empty_iff_forall_notMem]
        intro A hA'; rw [mem_filter] at hA'
        exact hP (hA'.2 ▸ inter_subset_right)
      have hwP : w P = 0 := by dsimp [w]; rw [h0]; simp
      rw [hwP]; exact hw0 P0
  have hwP0_pos : 0 < w P0 := by
    obtain ⟨A0, hA0⟩ := hA
    have h1 : 1 ≤ (𝒜.filter fun A => A ∩ S = A0 ∩ S).card :=
      card_pos.mpr ⟨A0, mem_filter.mpr ⟨hA0, rfl⟩⟩
    have hpos1 : 0 < w (A0 ∩ S) := by
      dsimp [w]; exact div_pos (by exact_mod_cast h1) hApos
    exact lt_of_lt_of_le hpos1 (hmax_all (A0 ∩ S))
  have hfilt_ne : (filterA 𝒜 C S P0).Nonempty := by
    have hsz := (filter_sizes hcan hSC hB0 hB0S (P := P0)).1
    rw [nonempty_iff_ne_empty]
    intro hemp
    rw [hemp, card_empty] at hsz
    have : w P0 = 0 := by dsimp [w]; rw [← hsz]; simp
    linarith
  have hsub := ent_subadd w hw0 hwsum
  have hmax_bd := ent_le_neg_log_max univ w (fun P _ => hw0 P) hwsum (fun P _ => hmax_all P)
  have hmarg : ∑ i : Fin n, H (∑ P : Finset (Fin n), if i ∈ P then w P else 0) =
      ∑ i ∈ S, H (a i) := by
    rw [← sum_subset (subset_univ S)]
    · refine sum_congr rfl fun i hiS => ?_
      congr 1
      dsimp [w, a]
      have hite : ∀ P : Finset (Fin n),
          (if i ∈ P then ((𝒜.filter fun A => A ∩ S = P).card : ℝ) / (𝒜.card : ℝ) else 0) =
          (if i ∈ P then ((𝒜.filter fun A => A ∩ S = P).card : ℝ) else 0) / (𝒜.card : ℝ) := by
        intro P; split_ifs <;> simp
      simp_rw [hite]; rw [← sum_div]
      have hcnt : ∑ P : Finset (Fin n),
          (if i ∈ P then ((𝒜.filter fun A => A ∩ S = P).card : ℝ) else 0) =
          ((𝒜.filter fun A => i ∈ A).card : ℝ) := by
        have hN : ∑ P : Finset (Fin n), (if i ∈ P then (𝒜.filter fun A => A ∩ S = P).card else 0) =
            (𝒜.filter fun A => i ∈ A).card := by
          rw [← sum_filter, ← card_biUnion]
          · congr 1; ext A; simp only [mem_biUnion, mem_filter, mem_univ, true_and]
            constructor
            · rintro ⟨P, hiP, hAm, rfl⟩; exact ⟨hAm, (mem_inter.mp hiP).1⟩
            · rintro ⟨hAm, hiA⟩; exact ⟨A ∩ S, mem_inter.mpr ⟨hiA, hiS⟩, hAm, rfl⟩
          · intro P1 _ P2 _ hne
            change Disjoint _ _
            rw [disjoint_left]; intro A h1 h2
            rw [mem_filter] at h1 h2; exact hne (h1.2.symm.trans h2.2)
        have hcast : ∑ P : Finset (Fin n),
            (if i ∈ P then ((𝒜.filter fun A => A ∩ S = P).card : ℝ) else 0) =
            ((∑ P : Finset (Fin n),
              if i ∈ P then (𝒜.filter fun A => A ∩ S = P).card else 0 : ℕ) : ℝ) := by
          rw [Nat.cast_sum]; refine sum_congr rfl fun P _ => by split_ifs <;> simp
        rw [hcast, hN]
      rw [hcnt]
    · intro i _ hiS
      have hm0 : (∑ P : Finset (Fin n), if i ∈ P then w P else 0) = 0 := by
        refine sum_eq_zero fun P _ => ?_
        split_ifs with hiP
        · dsimp [w]
          have h0 : (𝒜.filter fun A => A ∩ S = P) = ∅ := by
            rw [eq_empty_iff_forall_notMem]; intro A hA'
            rw [mem_filter] at hA'
            exact hiS (mem_inter.mp (hA'.2.symm ▸ hiP)).2
          rw [h0]; simp
        · rfl
      rw [hm0, H_zero]
  have hsz := (filter_sizes hcan hSC hB0 hB0S (P := P0)).1
  refine ⟨P0, hP0_sub, hfilt_ne, ?_⟩
  rw [hsz]
  change -∑ i ∈ S, H (a i) ≤ Real.log (w P0)
  linarith [hmax_bd, hsub, hmarg]

-- MSV Proposition 4.1 (one side)
private noncomputable def fMSV (x y θ : ℝ) : ℝ :=
  x * (1 - y) * H x + H (x * (1 - y)) - x * Real.log θ

private noncomputable def gMSV (x y θ : ℝ) : ℝ :=
  fMSV x y θ + fMSV y x θ

private lemma msv_prop41 {n k : ℕ} {𝒜 ℬ : Finset (Finset (Fin n))} {θ : ℝ}
    (hrec : Recovering 𝒜 ℬ) (hu : Uniform k 𝒜 ℬ) (hA : 𝒜.Nonempty) (hB : ℬ.Nonempty) (_hθ : 0 < θ)
    (hfilt : ∀ A ∈ 𝒜, ∀ B ∈ ℬ, ∀ P : Finset (Fin n), P ⊆ A \ B →
      (((filterA 𝒜 A (A \ B) P).card * (filterB ℬ A (A \ B)).card : ℕ) : ℝ) ≤
        θ⁻¹ ^ k * ((𝒜.card * ℬ.card : ℕ) : ℝ)) :
    let a : Fin n → ℝ := fun i => ((𝒜.filter fun A => i ∈ A).card : ℝ) / (𝒜.card : ℝ)
    let b : Fin n → ℝ := fun i => ((ℬ.filter fun B => i ∈ B).card : ℝ) / (ℬ.card : ℝ)
    Real.log (𝒜.card : ℝ) ≤ ∑ i : Fin n, fMSV (a i) (b i) θ := by
  intro a b
  have hcan := recovering_cancellative hrec
  have hApos : (0 : ℝ) < (𝒜.card : ℝ) := by exact_mod_cast hA.card_pos
  have hBpos : (0 : ℝ) < (ℬ.card : ℝ) := by exact_mod_cast hB.card_pos
  -- Distribution w of A \ B on Finset (Fin n) for uniform independent (A, B) ∈ 𝒜 × ℬ
  let w : Finset (Fin n) → ℝ :=
    fun X => (((𝒜 ×ˢ ℬ).filter fun p => p.1 \ p.2 = X).card : ℝ) / ((𝒜.card * ℬ.card : ℕ) : ℝ)
  have hw0 : ∀ X, 0 ≤ w X := fun X => by dsimp [w]; positivity
  have hwsum : ∑ X : Finset (Fin n), w X = 1 := by
    dsimp [w]; rw [← sum_div]
    have hcnt : ∑ X : Finset (Fin n), ((𝒜 ×ˢ ℬ).filter fun p => p.1 \ p.2 = X).card =
        𝒜.card * ℬ.card := by
      rw [← card_biUnion]
      · rw [← card_product]; congr 1; ext p; simp
      · intro X1 _ X2 _ hne
        change Disjoint _ _
        rw [disjoint_left]; intro p h1 h2
        rw [mem_filter] at h1 h2; exact hne (h1.2.symm.trans h2.2)
    rw [← Nat.cast_sum, hcnt, div_self (by positivity)]
  -- For EVERY A ∈ 𝒜, B ∈ ℬ:
  -- log |𝒜| ≤ ∑_{i ∈ A \ B} H(a_i) - log w(A \ B) - k * log θ
  have hpoint : ∀ A ∈ 𝒜, ∀ B ∈ ℬ,
      Real.log (𝒜.card : ℝ) ≤
        (∑ i ∈ A \ B, H (a i)) - Real.log (w (A \ B)) - (k : ℝ) * Real.log θ := by
    intro A hAm B hBm
    -- Recovering property: {(A', B') ∈ 𝒜 × ℬ | A' \ B' = A \ B} has same card as filterB!
    have hrec_cnt : ((𝒜 ×ˢ ℬ).filter fun p => p.1 \ p.2 = A \ B).card =
        (filterB ℬ A (A \ B)).card := by
      rw [(filter_sizes hcan sdiff_subset hBm rfl (P := ∅)).2]
      refine card_bij (fun p _ => p.2) ?_ ?_ ?_
      · intro p hp
        rw [mem_filter, mem_product] at hp
        have hAeq : p.1 = A := (hrec p.1 hp.1.1 A hAm p.2 hp.1.2 B hBm).1 hp.2
        exact mem_filter.mpr ⟨hp.1.2, by rw [hAeq] at hp; exact hp.2⟩
      · intro p1 hp1 p2 hp2 h2eq
        rw [mem_filter, mem_product] at hp1 hp2
        have h1 : p1.1 = A := (hrec p1.1 hp1.1.1 A hAm p1.2 hp1.1.2 B hBm).1 hp1.2
        have h2 : p2.1 = A := (hrec p2.1 hp2.1.1 A hAm p2.2 hp2.1.2 B hBm).1 hp2.2
        exact Prod.ext (h1.trans h2.symm) h2eq
      · intro B' hB'
        rw [mem_filter] at hB'
        exact ⟨(A, B'), mem_filter.mpr ⟨mem_product.mpr ⟨hAm, hB'.1⟩, hB'.2⟩, rfl⟩
    have hBfilt_pos : (0 : ℝ) < ((filterB ℬ A (A \ B)).card : ℝ) := by
      have : 1 ≤ ((𝒜 ×ˢ ℬ).filter fun p => p.1 \ p.2 = A \ B).card :=
        card_pos.mpr ⟨(A, B), mem_filter.mpr ⟨mem_product.mpr ⟨hAm, hBm⟩, rfl⟩⟩
      rw [hrec_cnt] at this; exact_mod_cast this
    have hw_eq : w (A \ B) = ((filterB ℬ A (A \ B)).card : ℝ) / ((𝒜.card : ℝ) * (ℬ.card : ℝ)) := by
      dsimp [w]; rw [hrec_cnt, Nat.cast_mul]
    have hlogA : Real.log (𝒜.card : ℝ) =
        Real.log (((filterB ℬ A (A \ B)).card : ℝ) / (ℬ.card : ℝ)) - Real.log (w (A \ B)) := by
      rw [hw_eq, Real.log_div (ne_of_gt hBfilt_pos) (ne_of_gt hBpos),
        Real.log_div (ne_of_gt hBfilt_pos) (mul_pos hApos hBpos |> ne_of_gt),
        Real.log_mul (ne_of_gt hApos) (ne_of_gt hBpos)]
      ring
    obtain ⟨P, hPsub, hAne_P, hlogP⟩ := msv_prop34 hcan hA sdiff_subset hBm rfl
    have hAfilt_pos : (0 : ℝ) < ((filterA 𝒜 A (A \ B) P).card : ℝ) := by
      exact_mod_cast hAne_P.card_pos
    have hfc := hfilt A hAm B hBm P hPsub
    have hlog_fc : Real.log (((filterA 𝒜 A (A \ B) P).card : ℝ) / (𝒜.card : ℝ)) +
        Real.log (((filterB ℬ A (A \ B)).card : ℝ) / (ℬ.card : ℝ)) ≤ -(k : ℝ) * Real.log θ := by
      have hdiv : (((filterA 𝒜 A (A \ B) P).card : ℝ) / (𝒜.card : ℝ)) *
          (((filterB ℬ A (A \ B)).card : ℝ) / (ℬ.card : ℝ)) ≤ θ⁻¹ ^ k := by
        rw [div_mul_div_comm, div_le_iff₀ (mul_pos hApos hBpos)]
        push_cast at hfc; exact hfc
      have hlg := Real.log_le_log
        (mul_pos (div_pos hAfilt_pos hApos) (div_pos hBfilt_pos hBpos)) hdiv
      rw [Real.log_mul (ne_of_gt (div_pos hAfilt_pos hApos)) (ne_of_gt (div_pos hBfilt_pos hBpos)),
        Real.log_pow, Real.log_inv] at hlg
      linarith
    linarith
  -- Average hpoint over all (A, B) ∈ 𝒜 × ℬ!
  have hsum_pt : ∑ p ∈ 𝒜 ×ˢ ℬ, Real.log (𝒜.card : ℝ) ≤
      ∑ p ∈ 𝒜 ×ˢ ℬ, ((∑ i ∈ p.1 \ p.2, H (a i)) - Real.log (w (p.1 \ p.2)) -
        (k : ℝ) * Real.log θ) :=
    sum_le_sum fun p hp => hpoint p.1 (mem_product.mp hp).1 p.2 (mem_product.mp hp).2
  rw [sum_const, card_product, nsmul_eq_mul, Nat.cast_mul] at hsum_pt
  rw [sum_sub_distrib, sum_sub_distrib, sum_const, card_product, nsmul_eq_mul,
    Nat.cast_mul] at hsum_pt
  -- Term 1: ∑_{p ∈ 𝒜 × ℬ} ∑_{i ∈ p.1 \ p.2} H(a i) = |𝒜|*|ℬ| * ∑_i a_i*(1 - b_i)*H(a_i)
  have ht1 : (∑ p ∈ 𝒜 ×ˢ ℬ, ∑ i ∈ p.1 \ p.2, H (a i)) =
      (𝒜.card : ℝ) * (ℬ.card : ℝ) * ∑ i : Fin n, a i * (1 - b i) * H (a i) := by
    have h1 : (∑ p ∈ 𝒜 ×ˢ ℬ, ∑ i ∈ p.1 \ p.2, H (a i)) =
        ∑ i : Fin n, (((𝒜.filter fun A => i ∈ A).card : ℝ) *
          ((ℬ.filter fun B => i ∉ B).card : ℝ)) * H (a i) := by
      have hr : ∀ p : Finset (Fin n) × Finset (Fin n),
          (∑ i ∈ p.1 \ p.2, H (a i)) = ∑ i : Fin n, if i ∈ p.1 ∧ i ∉ p.2 then H (a i) else 0 := by
        intro p; rw [← sum_filter]; congr 1; ext i; simp [mem_sdiff]
      simp_rw [hr]; rw [sum_comm]
      refine sum_congr rfl fun i _ => ?_
      rw [← sum_filter, sum_const, nsmul_eq_mul]
      have hflt : ((𝒜 ×ˢ ℬ).filter fun p => i ∈ p.1 ∧ i ∉ p.2) =
          (𝒜.filter fun A => i ∈ A) ×ˢ (ℬ.filter fun B => i ∉ B) := by
        ext ⟨A, B⟩; simp [mem_filter, mem_product]; tauto
      rw [hflt, card_product, Nat.cast_mul]
    rw [h1, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    have hb_comp : 1 - b i = ((ℬ.filter fun B => i ∉ B).card : ℝ) / (ℬ.card : ℝ) := by
      have hc := card_filter_add_card_filter_not (s := ℬ) (fun B => i ∈ B)
      have hR : ((ℬ.filter fun B => i ∈ B).card : ℝ) +
          ((ℬ.filter fun B => i ∉ B).card : ℝ) = (ℬ.card : ℝ) := by exact_mod_cast hc
      dsimp [b]; field_simp [ne_of_gt hBpos]; linarith
    rw [hb_comp]; dsimp [a]; field_simp [ne_of_gt hApos, ne_of_gt hBpos]
  -- Term 2: -∑_{p ∈ 𝒜 × ℬ} log(w(p.1 \ p.2)) = |𝒜|*|ℬ| * ent univ w
  have ht2 : -(∑ p ∈ 𝒜 ×ˢ ℬ, Real.log (w (p.1 \ p.2))) =
      (𝒜.card : ℝ) * (ℬ.card : ℝ) * ent univ w := by
    have hfib : (∑ p ∈ 𝒜 ×ˢ ℬ, Real.log (w (p.1 \ p.2))) =
        ∑ X : Finset (Fin n), (((𝒜 ×ˢ ℬ).filter fun p => p.1 \ p.2 = X).card : ℝ) *
          Real.log (w X) := by
      rw [← sum_fiberwise_of_maps_to (g := fun p : Finset (Fin n) × Finset (Fin n) => p.1 \ p.2)
        (t := univ) (fun _ _ => mem_univ _)]
      refine sum_congr rfl fun X _ => ?_
      have hconst : ∀ p ∈ (𝒜 ×ˢ ℬ).filter (fun p => p.1 \ p.2 = X),
          Real.log (w (p.1 \ p.2)) = Real.log (w X) := fun p hp => by rw [(mem_filter.mp hp).2]
      rw [sum_congr rfl hconst, sum_const, nsmul_eq_mul]
    rw [hfib]; dsimp [ent, w]
    rw [mul_neg, mul_sum]
    congr 1
    refine sum_congr rfl fun X _ => ?_
    rw [Nat.cast_mul]; field_simp [ne_of_gt hApos, ne_of_gt hBpos]
  -- Term 2 upper bound via ent_subadd: ent univ w ≤ ∑ i, H(a_i * (1 - b_i))
  have ht2_ub : ent univ w ≤ ∑ i : Fin n, H (a i * (1 - b i)) := by
    refine le_trans (ent_subadd w hw0 hwsum) (le_of_eq (sum_congr rfl fun i _ => ?_))
    congr 1
    dsimp [w]
    have hite : ∀ X : Finset (Fin n),
        (if i ∈ X then (((𝒜 ×ˢ ℬ).filter fun p => p.1 \ p.2 = X).card : ℝ) /
            ((𝒜.card * ℬ.card : ℕ) : ℝ) else 0) =
        (if i ∈ X then (((𝒜 ×ˢ ℬ).filter fun p => p.1 \ p.2 = X).card : ℝ) else 0) /
          ((𝒜.card * ℬ.card : ℕ) : ℝ) := by
      intro X; split_ifs <;> simp
    simp_rw [hite]; rw [← sum_div]
    have hcnt : (∑ X : Finset (Fin n),
        if i ∈ X then (((𝒜 ×ˢ ℬ).filter fun p => p.1 \ p.2 = X).card : ℝ) else 0) =
        ((𝒜.filter fun A => i ∈ A).card : ℝ) * ((ℬ.filter fun B => i ∉ B).card : ℝ) := by
      have hN : (∑ X : Finset (Fin n),
          if i ∈ X then ((𝒜 ×ˢ ℬ).filter fun p => p.1 \ p.2 = X).card else 0) =
          (𝒜.filter fun A => i ∈ A).card * (ℬ.filter fun B => i ∉ B).card := by
        rw [← sum_filter, ← card_biUnion, ← card_product]
        · congr 1; ext ⟨A, B⟩
          simp only [mem_biUnion, mem_filter, mem_univ, true_and, mem_product]
          constructor
          · rintro ⟨X, hiX, ⟨hAm, hBm⟩, rfl⟩
            exact ⟨⟨hAm, (mem_sdiff.mp hiX).1⟩, ⟨hBm, (mem_sdiff.mp hiX).2⟩⟩
          · rintro ⟨⟨hAm, hiA⟩, ⟨hBm, hiB⟩⟩
            exact ⟨A \ B, mem_sdiff.mpr ⟨hiA, hiB⟩, ⟨hAm, hBm⟩, rfl⟩
        · intro X1 _ X2 _ hne
          change Disjoint _ _
          rw [disjoint_left]; intro p h1 h2
          rw [mem_filter] at h1 h2; exact hne (h1.2.symm.trans h2.2)
      have hcast : (∑ X : Finset (Fin n),
          if i ∈ X then (((𝒜 ×ˢ ℬ).filter fun p => p.1 \ p.2 = X).card : ℝ) else 0) =
          ((∑ X : Finset (Fin n),
            if i ∈ X then ((𝒜 ×ˢ ℬ).filter fun p => p.1 \ p.2 = X).card else 0 : ℕ) : ℝ) := by
        rw [Nat.cast_sum]; refine sum_congr rfl fun X _ => by split_ifs <;> simp
      rw [hcast, hN, Nat.cast_mul]
    rw [hcnt, Nat.cast_mul]
    have hb_comp : 1 - b i = ((ℬ.filter fun B => i ∉ B).card : ℝ) / (ℬ.card : ℝ) := by
      have hc := card_filter_add_card_filter_not (s := ℬ) (fun B => i ∈ B)
      have hR : ((ℬ.filter fun B => i ∈ B).card : ℝ) +
          ((ℬ.filter fun B => i ∉ B).card : ℝ) = (ℬ.card : ℝ) := by exact_mod_cast hc
      dsimp [b]; field_simp [ne_of_gt hBpos]; linarith
    rw [hb_comp]; dsimp [a]; field_simp [ne_of_gt hApos, ne_of_gt hBpos]
  -- Sum of a_i = k
  have hsum_a : ∑ i : Fin n, a i = (k : ℝ) := by
    dsimp [a]; rw [← sum_div]
    have hcnt : ∑ i : Fin n, (𝒜.filter fun A => i ∈ A).card = 𝒜.card * k := by
      have : ∑ i : Fin n, (𝒜.filter fun A => i ∈ A).card = ∑ A ∈ 𝒜, A.card := by
        simp_rw [card_filter]; rw [sum_comm]
        refine sum_congr rfl fun A _ => by simp
      rw [this, sum_congr rfl (fun A hA => hu.1 A hA), sum_const, smul_eq_mul]
    rw [← Nat.cast_sum, hcnt, Nat.cast_mul]; field_simp [ne_of_gt hApos]
  have htot : (𝒜.card : ℝ) * (ℬ.card : ℝ) * Real.log (𝒜.card : ℝ) ≤
      (𝒜.card : ℝ) * (ℬ.card : ℝ) * ∑ i : Fin n, fMSV (a i) (b i) θ := by
    have hfsum : ∑ i : Fin n, fMSV (a i) (b i) θ =
        (∑ i : Fin n, a i * (1 - b i) * H (a i)) +
        (∑ i : Fin n, H (a i * (1 - b i))) - (k : ℝ) * Real.log θ := by
      dsimp [fMSV]; rw [sum_sub_distrib, sum_add_distrib, ← sum_mul, hsum_a]
    rw [hfsum]
    have hmul_ub := mul_le_mul_of_nonneg_left ht2_ub (le_of_lt (mul_pos hApos hBpos))
    linarith [hsum_pt, ht1, ht2, hmul_ub]
  exact le_of_mul_le_mul_left htot (mul_pos hApos hBpos)

-- 47-leaf Bilinear QuadTree certifying gMSV x y (2214/1000) ≤ Real.log (22543/10000) on [0,1]^2!
private inductive QTree where
  | skip
  | leaf
  | split (q00 q01 q10 q11 : QTree)

private def lnTargetLo : ℤ := (lnFastBounds 22543 10000).1
private def lnThetaLo : ℤ := (lnFastBounds 2214 1000).1

private def boxCertCorner (x0 x1 y0 y1 : ℕ)
    (AxHi BxHi AyHi ByHi AuHi BuHi AvHi BvHi xi yi : ℤ) : Bool :=
  let DZ : ℤ := 64; let D2 : ℤ := DZ * DZ
  let Px := if BxHi ≥ 0 then (-BxHi * (x0 : ℤ) * (x1 : ℤ)) * 4
            else -BxHi * ((x0 : ℤ) + (x1 : ℤ)) * ((x0 : ℤ) + (x1 : ℤ))
  let Qx := BxHi * ((x0 : ℤ) + (x1 : ℤ))
  let Py := if ByHi ≥ 0 then (-ByHi * (y0 : ℤ) * (y1 : ℤ)) * 4
            else -ByHi * ((y0 : ℤ) + (y1 : ℤ)) * ((y0 : ℤ) + (y1 : ℤ))
  let Qy := ByHi * ((y0 : ℤ) + (y1 : ℤ))
  let rhs := lnTargetLo * (4 * DZ * D2)
  let t1 := (DZ - yi) * (Px + (AxHi * DZ + Qx) * 4 * xi)
  let t2 := (DZ - xi) * (Py + (AyHi * DZ + Qy) * 4 * yi)
  let t3 := AuHi * 4 * DZ * D2 + BuHi * 4 * DZ * xi * (DZ - yi)
  let t4 := AvHi * 4 * DZ * D2 + BvHi * 4 * DZ * yi * (DZ - xi)
  let t5 := -lnThetaLo * 4 * D2 * (xi + yi)
  decide (t1 + t2 + t3 + t4 + t5 ≤ rhs)

private def boxCertOk (x0 x1 y0 y1 : ℕ) : Bool :=
  if !(x0 < x1 && x1 ≤ 64 && y0 < y1 && y1 ≤ 64) then false
  else
    let cxN := x0 + x1; let cxD := 2 * 64
    let cyN := y0 + y1; let cyD := 2 * 64
    let cuN := cxN * (cyD - cyN); let cuD := cxD * cyD
    let cvN := cyN * (cxD - cxN); let cvD := cxD * cyD
    let b1 := lnFastBounds cxD (cxD - cxN)
    let b2 := lnFastBounds (cxD - cxN) cxN
    let b3 := lnFastBounds cyD (cyD - cyN)
    let b4 := lnFastBounds (cyD - cyN) cyN
    let b5 := lnFastBounds cuD (cuD - cuN)
    let b6 := lnFastBounds (cuD - cuN) cuN
    let b7 := lnFastBounds cvD (cvD - cvN)
    let b8 := lnFastBounds (cvD - cvN) cvN
    if !(b1.2.2 && b2.2.2 && b3.2.2 && b4.2.2 && b5.2.2 && b6.2.2 && b7.2.2 && b8.2.2) then false
    else
      boxCertCorner x0 x1 y0 y1 b1.2.1 b2.2.1 b3.2.1 b4.2.1 b5.2.1 b6.2.1 b7.2.1 b8.2.1 x0 y0 &&
      boxCertCorner x0 x1 y0 y1 b1.2.1 b2.2.1 b3.2.1 b4.2.1 b5.2.1 b6.2.1 b7.2.1 b8.2.1 x0 y1 &&
      boxCertCorner x0 x1 y0 y1 b1.2.1 b2.2.1 b3.2.1 b4.2.1 b5.2.1 b6.2.1 b7.2.1 b8.2.1 x1 y0 &&
      boxCertCorner x0 x1 y0 y1 b1.2.1 b2.2.1 b3.2.1 b4.2.1 b5.2.1 b6.2.1 b7.2.1 b8.2.1 x1 y1

private def checkQTree : QTree → ℕ → ℕ → ℕ → ℕ → Bool
  | .skip, x0, _, _, y1 => decide (y1 ≤ x0)
  | .leaf, x0, x1, y0, y1 => boxCertOk x0 x1 y0 y1
  | .split q00 q01 q10 q11, x0, x1, y0, y1 =>
      let xm := (x0 + x1) / 2
      let ym := (y0 + y1) / 2
      decide (x0 < xm ∧ xm < x1 ∧ y0 < ym ∧ ym < y1) &&
      checkQTree q00 x0 xm y0 ym &&
      checkQTree q01 x0 xm ym y1 &&
      checkQTree q10 xm x1 y0 ym &&
      checkQTree q11 xm x1 ym y1

private def msvQTree : QTree :=
  .split
    (.split
      (.split .leaf .leaf .skip .leaf)
      (.split .leaf .leaf (.split .leaf .leaf .leaf .leaf) (.split .leaf .leaf .leaf .leaf))
      .skip
      (.split
        (.split .leaf (.split .leaf .leaf .leaf (.split .leaf .leaf .leaf .leaf)) .skip
          (.split (.split .leaf .leaf .skip .leaf) (.split .leaf .leaf .leaf .leaf) .skip .leaf))
        (.split (.split .leaf .leaf .leaf .leaf) .leaf .leaf .leaf)
        .skip .leaf))
    (.split (.split .leaf .leaf .leaf .leaf) .leaf .leaf .leaf)
    .skip
    (.split .leaf .leaf .skip .leaf)

private lemma msv_qtree_ok : checkQTree msvQTree 0 64 0 64 = true := by decide
private lemma ln_target_ok : (lnFastBounds 22543 10000).2.2 = true := by decide
private lemma ln_theta_ok : (lnFastBounds 2214 1000).2.2 = true := by decide

private lemma bilinear_le_corners {x0 x1 y0 y1 x y c0 c1 c2 c3 M : ℝ}
    (hx0 : x0 ≤ x) (hx1 : x ≤ x1) (hy0 : y0 ≤ y) (hy1 : y ≤ y1)
    (h00 : c0 + c1 * x0 + c2 * y0 + c3 * x0 * y0 ≤ M)
    (h01 : c0 + c1 * x0 + c2 * y1 + c3 * x0 * y1 ≤ M)
    (h10 : c0 + c1 * x1 + c2 * y0 + c3 * x1 * y0 ≤ M)
    (h11 : c0 + c1 * x1 + c2 * y1 + c3 * x1 * y1 ≤ M) :
    c0 + c1 * x + c2 * y + c3 * x * y ≤ M := by
  have hx01 : 0 ≤ x1 - x0 := by linarith
  have hy01 : 0 ≤ y1 - y0 := by linarith
  rcases eq_or_lt_of_le hx01 with hxe | hxp
  · have hxeq : x = x0 := by linarith
    subst hxeq
    rcases eq_or_lt_of_le hy01 with hye | hyp
    · have hyeq : y = y0 := by linarith
      subst hyeq; exact h00
    · let t := (y - y0) / (y1 - y0)
      have ht0 : 0 ≤ t := div_nonneg (by linarith) (le_of_lt hyp)
      have ht1 : 0 ≤ 1 - t := by dsimp [t]; rw [sub_nonneg, div_le_one hyp]; linarith
      have hy_eq : y = (1 - t) * y0 + t * y1 := by dsimp [t]; field_simp [ne_of_gt hyp]; ring
      rw [hy_eq]; nlinarith
  · rcases eq_or_lt_of_le hy01 with hye | hyp
    · have hyeq : y = y0 := by linarith
      subst hyeq
      let s := (x - x0) / (x1 - x0)
      have hs0 : 0 ≤ s := div_nonneg (by linarith) (le_of_lt hxp)
      have hs1 : 0 ≤ 1 - s := by dsimp [s]; rw [sub_nonneg, div_le_one hxp]; linarith
      have hx_eq : x = (1 - s) * x0 + s * x1 := by dsimp [s]; field_simp [ne_of_gt hxp]; ring
      rw [hx_eq]; nlinarith
    · let s := (x - x0) / (x1 - x0)
      let t := (y - y0) / (y1 - y0)
      have hs0 : 0 ≤ s := div_nonneg (by linarith) (le_of_lt hxp)
      have hs1 : 0 ≤ 1 - s := by dsimp [s]; rw [sub_nonneg, div_le_one hxp]; linarith
      have ht0 : 0 ≤ t := div_nonneg (by linarith) (le_of_lt hyp)
      have ht1 : 0 ≤ 1 - t := by dsimp [t]; rw [sub_nonneg, div_le_one hyp]; linarith
      have hx_eq : x = (1 - s) * x0 + s * x1 := by dsimp [s]; field_simp [ne_of_gt hxp]; ring
      have hy_eq : y = (1 - t) * y0 + t * y1 := by dsimp [t]; field_simp [ne_of_gt hyp]; ring
      have hid : c0 + c1 * x + c2 * y + c3 * x * y =
          (1 - s) * (1 - t) * (c0 + c1 * x0 + c2 * y0 + c3 * x0 * y0) +
          (1 - s) * t * (c0 + c1 * x0 + c2 * y1 + c3 * x0 * y1) +
          s * (1 - t) * (c0 + c1 * x1 + c2 * y0 + c3 * x1 * y0) +
          s * t * (c0 + c1 * x1 + c2 * y1 + c3 * x1 * y1) := by
        rw [hx_eq, hy_eq]; ring
      rw [hid]
      have h1 : (1 - s) * (1 - t) * (c0 + c1 * x0 + c2 * y0 + c3 * x0 * y0) ≤
          (1 - s) * (1 - t) * M := mul_le_mul_of_nonneg_left h00 (mul_nonneg hs1 ht1)
      have h2 : (1 - s) * t * (c0 + c1 * x0 + c2 * y1 + c3 * x0 * y1) ≤
          (1 - s) * t * M := mul_le_mul_of_nonneg_left h01 (mul_nonneg hs1 ht0)
      have h3 : s * (1 - t) * (c0 + c1 * x1 + c2 * y0 + c3 * x1 * y0) ≤
          s * (1 - t) * M := mul_le_mul_of_nonneg_left h10 (mul_nonneg hs0 ht1)
      have h4 : s * t * (c0 + c1 * x1 + c2 * y1 + c3 * x1 * y1) ≤
          s * t * M := mul_le_mul_of_nonneg_left h11 (mul_nonneg hs0 ht0)
      linarith

private lemma boxCertOk_sound {x0 x1 y0 y1 : ℕ} (hok : boxCertOk x0 x1 y0 y1 = true)
    {x y : ℝ} (hx0 : (x0 : ℝ) / 64 ≤ x) (hx1 : x ≤ (x1 : ℝ) / 64)
    (hy0 : (y0 : ℝ) / 64 ≤ y) (hy1 : y ≤ (y1 : ℝ) / 64) :
    gMSV x y (2214 / 1000) ≤ Real.log (22543 / 10000) := by
  unfold boxCertOk at hok
  dsimp only at hok
  have hbad1 : ¬((!(decide (x0 < x1) && decide (x1 ≤ 64) && decide (y0 < y1) &&
      decide (y1 ≤ 64))) = true) := by
    intro h; simp only [h, ite_true] at hok; cases hok
  rw [ite_eq_right (fun h => absurd h hbad1)] at hok
  let cxN := x0 + x1; let cxD := 2 * 64
  let cyN := y0 + y1; let cyD := 2 * 64
  let cuN := cxN * (cyD - cyN); let cuD := cxD * cyD
  let cvN := cyN * (cxD - cxN); let cvD := cxD * cyD
  have hbad2 : ¬((!((lnFastBounds cxD (cxD - cxN)).2.2 &&
      (lnFastBounds (cxD - cxN) cxN).2.2 &&
      (lnFastBounds cyD (cyD - cyN)).2.2 &&
      (lnFastBounds (cyD - cyN) cyN).2.2 &&
      (lnFastBounds cuD (cuD - cuN)).2.2 &&
      (lnFastBounds (cuD - cuN) cuN).2.2 &&
      (lnFastBounds cvD (cvD - cvN)).2.2 &&
      (lnFastBounds (cvD - cvN) cvN).2.2)) = true) := by
    intro h
    dsimp only [cxN, cxD, cyN, cyD, cuN, cuD, cvN, cvD] at h
    simp only [h, ite_true] at hok; cases hok
  have hbad2' := hbad2
  dsimp only [cxN, cxD, cyN, cyD, cuN, cuD, cvN, cvD] at hbad2'
  rw [ite_eq_right (fun h => absurd h hbad2')] at hok
  · have hrange : x0 < x1 ∧ x1 ≤ 64 ∧ y0 < y1 ∧ y1 ≤ 64 := by
      have h' : (decide (x0 < x1) && decide (x1 ≤ 64) &&
          decide (y0 < y1) && decide (y1 ≤ 64)) = true := by
        cases h : (decide (x0 < x1) && decide (x1 ≤ 64) && decide (y0 < y1) && decide (y1 ≤ 64))
        · exfalso; exact hbad1 (by simp [h])
        · rfl
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h'
      exact ⟨h'.1.1.1, h'.1.1.2, h'.1.2, h'.2⟩
    have hoks : (lnFastBounds cxD (cxD - cxN)).2.2 = true ∧
        (lnFastBounds (cxD - cxN) cxN).2.2 = true ∧
        (lnFastBounds cyD (cyD - cyN)).2.2 = true ∧
        (lnFastBounds (cyD - cyN) cyN).2.2 = true ∧
        (lnFastBounds cuD (cuD - cuN)).2.2 = true ∧
        (lnFastBounds (cuD - cuN) cuN).2.2 = true ∧
        (lnFastBounds cvD (cvD - cvN)).2.2 = true ∧
        (lnFastBounds (cvD - cvN) cvN).2.2 = true := by
      have h' : ((lnFastBounds cxD (cxD - cxN)).2.2 &&
          (lnFastBounds (cxD - cxN) cxN).2.2 &&
          (lnFastBounds cyD (cyD - cyN)).2.2 &&
          (lnFastBounds (cyD - cyN) cyN).2.2 &&
          (lnFastBounds cuD (cuD - cuN)).2.2 &&
          (lnFastBounds (cuD - cuN) cuN).2.2 &&
          (lnFastBounds cvD (cvD - cvN)).2.2 &&
          (lnFastBounds (cvD - cvN) cvN).2.2) = true := by
        cases h : ((lnFastBounds cxD (cxD - cxN)).2.2 &&
            (lnFastBounds (cxD - cxN) cxN).2.2 &&
            (lnFastBounds cyD (cyD - cyN)).2.2 &&
            (lnFastBounds (cyD - cyN) cyN).2.2 &&
            (lnFastBounds cuD (cuD - cuN)).2.2 &&
            (lnFastBounds (cuD - cuN) cuN).2.2 &&
            (lnFastBounds cvD (cvD - cvN)).2.2 &&
            (lnFastBounds (cvD - cvN) cvN).2.2)
        · exfalso; exact hbad2 (by simp [h])
        · rfl
      simp only [Bool.and_eq_true] at h'
      exact ⟨h'.1.1.1.1.1.1.1, h'.1.1.1.1.1.1.2, h'.1.1.1.1.1.2, h'.1.1.1.1.2,
        h'.1.1.1.2, h'.1.1.2, h'.1.2, h'.2⟩
    have hS : (0 : ℝ) < (S : ℝ) := by dsimp [S]; norm_num
    -- Helper: for any 0 < cn < cd and z ∈ [0, 1], H z ≤ Ahi/S + (Bhi/S) * z
    have htan : ∀ (cn cd : ℕ) (h1 : (lnFastBounds cd (cd - cn)).2.2 = true)
        (h2 : (lnFastBounds (cd - cn) cn).2.2 = true) (hcn : 0 < cn) (hlt : cn < cd)
        {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z ≤ 1),
        H z ≤ ((lnFastBounds cd (cd - cn)).2.1 : ℝ) / (S : ℝ) +
          (((lnFastBounds (cd - cn) cn).2.1 : ℝ) / (S : ℝ)) * z := by
      intro cn cd h1 h2 hcn hlt z hz0 hz1
      have hs1 := lnFastBounds_sound cd (cd - cn) h1
      have hs2 := lnFastBounds_sound (cd - cn) cn h2
      have hcd : 0 < cd := lt_trans hcn hlt
      have hcnR : (0 : ℝ) < (cn : ℝ) := by exact_mod_cast hcn
      have hcdR : (0 : ℝ) < (cd : ℝ) := by exact_mod_cast hcd
      set c : ℝ := (cn : ℝ) / (cd : ℝ)
      have hc0 : 0 < c := div_pos hcnR hcdR
      have hc1 : c < 1 := by dsimp [c]; rw [div_lt_one hcdR]; exact_mod_cast hlt
      have ht := H_le_tangent hz0 hz1 hc0 hc1
      have hA : -Real.log (1 - c) = Real.log ((cd : ℝ) / ((cd - cn : ℕ) : ℝ)) := by
        have h1c : 1 - c = ((cd - cn : ℕ) : ℝ) / (cd : ℝ) := by
          dsimp [c]; rw [Nat.cast_sub (le_of_lt hlt)]
          field_simp [ne_of_gt hcdR]
        rw [h1c, ← Real.log_inv, inv_div]
      have hB : Real.log ((1 - c) / c) = Real.log (((cd - cn : ℕ) : ℝ) / (cn : ℝ)) := by
        have h1c : (1 - c) / c = ((cd - cn : ℕ) : ℝ) / (cn : ℝ) := by
          dsimp [c]; rw [Nat.cast_sub (le_of_lt hlt)]
          field_simp [ne_of_gt hcdR, ne_of_gt hcnR]
        rw [h1c]
      rw [hA, hB] at ht
      have hmul := mul_le_mul_of_nonneg_right hs2.2.2.2 hz0
      linarith [hs1.2.2.2]
    have hx_01 : 0 ≤ x ∧ x ≤ 1 := ⟨le_trans (by positivity) hx0,
      le_trans hx1 (by rw [div_le_one (by norm_num)]; exact_mod_cast hrange.2.1)⟩
    have hy_01 : 0 ≤ y ∧ y ≤ 1 := ⟨le_trans (by positivity) hy0,
      le_trans hy1 (by rw [div_le_one (by norm_num)]; exact_mod_cast hrange.2.2.2)⟩
    have hu_01 : 0 ≤ x * (1 - y) ∧ x * (1 - y) ≤ 1 :=
      ⟨mul_nonneg hx_01.1 (by linarith [hy_01.2]),
        by nlinarith [hx_01.1, hx_01.2, hy_01.1, hy_01.2]⟩
    have hv_01 : 0 ≤ y * (1 - x) ∧ y * (1 - x) ≤ 1 :=
      ⟨mul_nonneg hy_01.1 (by linarith [hx_01.2]),
        by nlinarith [hx_01.1, hx_01.2, hy_01.1, hy_01.2]⟩
    have hcx_lt : 0 < cxN ∧ cxN < cxD := by dsimp [cxN, cxD]; omega
    have hcy_lt : 0 < cyN ∧ cyN < cyD := by dsimp [cyN, cyD]; omega
    have hcu_lt : 0 < cuN ∧ cuN < cuD := by
      dsimp [cuN, cuD]
      have h1 : 0 < cyD - cyN := by omega
      have h2 : cyD - cyN < cyD := by omega
      exact ⟨Nat.mul_pos hcx_lt.1 h1, Nat.mul_lt_mul_of_lt_of_lt hcx_lt.2 h2⟩
    have hcv_lt : 0 < cvN ∧ cvN < cvD := by
      dsimp [cvN, cvD]
      have h1 : 0 < cxD - cxN := by omega
      have h2 : cxD - cxN < cxD := by omega
      exact ⟨Nat.mul_pos hcy_lt.1 h1, Nat.mul_lt_mul_of_lt_of_lt hcy_lt.2 h2⟩
    set AxHi := (lnFastBounds cxD (cxD - cxN)).2.1
    set BxHi := (lnFastBounds (cxD - cxN) cxN).2.1
    set AyHi := (lnFastBounds cyD (cyD - cyN)).2.1
    set ByHi := (lnFastBounds (cyD - cyN) cyN).2.1
    set AuHi := (lnFastBounds cuD (cuD - cuN)).2.1
    set BuHi := (lnFastBounds (cuD - cuN) cuN).2.1
    set AvHi := (lnFastBounds cvD (cvD - cvN)).2.1
    set BvHi := (lnFastBounds (cvD - cvN) cvN).2.1
    have hHx := htan cxN cxD hoks.1 hoks.2.1 hcx_lt.1 hcx_lt.2 hx_01.1 hx_01.2
    have hHy := htan cyN cyD hoks.2.2.1 hoks.2.2.2.1 hcy_lt.1 hcy_lt.2 hy_01.1 hy_01.2
    have hHu := htan cuN cuD hoks.2.2.2.2.1 hoks.2.2.2.2.2.1 hcu_lt.1 hcu_lt.2 hu_01.1 hu_01.2
    have hHv := htan cvN cvD hoks.2.2.2.2.2.2.1 hoks.2.2.2.2.2.2.2 hcv_lt.1 hcv_lt.2 hv_01.1 hv_01.2
    -- Quadratic bound on BxHi * x^2 and ByHi * y^2
    set Px : ℤ := if BxHi ≥ 0 then (-BxHi * (x0 : ℤ) * (x1 : ℤ)) * 4
                  else -BxHi * ((x0 : ℤ) + (x1 : ℤ)) * ((x0 : ℤ) + (x1 : ℤ))
    set Qx : ℤ := BxHi * ((x0 : ℤ) + (x1 : ℤ))
    set Py : ℤ := if ByHi ≥ 0 then (-ByHi * (y0 : ℤ) * (y1 : ℤ)) * 4
                  else -ByHi * ((y0 : ℤ) + (y1 : ℤ)) * ((y0 : ℤ) + (y1 : ℤ))
    set Qy : ℤ := ByHi * ((y0 : ℤ) + (y1 : ℤ))
    have hquad : ∀ (B : ℤ) (a0 a1 : ℕ) (z : ℝ), (a0 : ℝ) / 64 ≤ z → z ≤ (a1 : ℝ) / 64 →
        ((B : ℝ) / (S : ℝ)) * z ^ 2 ≤
        ((if B ≥ 0 then (-B * (a0 : ℤ) * (a1 : ℤ)) * 4
          else -B * ((a0 : ℤ) + (a1 : ℤ)) * ((a0 : ℤ) + (a1 : ℤ)) : ℤ) : ℝ) /
            (4 * 64 ^ 2 * (S : ℝ)) +
        (((B * ((a0 : ℤ) + (a1 : ℤ)) : ℤ) : ℝ) / (64 * (S : ℝ))) * z := by
      intro B a0 a1 z hz0 hz1
      split_ifs with hB
      · have hBR : (0 : ℝ) ≤ (B : ℝ) / (S : ℝ) := div_nonneg (by exact_mod_cast hB) (le_of_lt hS)
        have hsec : z ^ 2 ≤ ((a0 : ℝ) + (a1 : ℝ)) / 64 * z - ((a0 : ℝ) * (a1 : ℝ)) / 64 ^ 2 := by
          have : (z - (a0 : ℝ) / 64) * ((a1 : ℝ) / 64 - z) ≥ 0 :=
            mul_nonneg (by linarith) (by linarith)
          nlinarith
        have hmul := mul_le_mul_of_nonneg_left hsec hBR
        have heq : (B : ℝ) / (S : ℝ) *
            (((a0 : ℝ) + (a1 : ℝ)) / 64 * z - (a0 : ℝ) * (a1 : ℝ) / 64 ^ 2) =
            (((-B * (a0 : ℤ) * (a1 : ℤ)) * 4 : ℤ) : ℝ) / (4 * 64 ^ 2 * (S : ℝ)) +
            (((B * ((a0 : ℤ) + (a1 : ℤ)) : ℤ) : ℝ) / (64 * (S : ℝ))) * z := by
          push_cast; ring
        linarith
      · have hBZ : B ≤ 0 := by omega
        have hBR : (B : ℝ) / (S : ℝ) ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hBZ) (le_of_lt hS)
        let zm := ((a0 : ℝ) + (a1 : ℝ)) / 128
        have htan2 : 2 * zm * z - zm ^ 2 ≤ z ^ 2 := by nlinarith [sq_nonneg (z - zm)]
        have hmul := mul_le_mul_of_nonpos_left htan2 hBR
        have heq : (B : ℝ) / (S : ℝ) * (2 * zm * z - zm ^ 2) =
            ((-B * ((a0 : ℤ) + (a1 : ℤ)) * ((a0 : ℤ) + (a1 : ℤ)) : ℤ) : ℝ) /
              (4 * 64 ^ 2 * (S : ℝ)) +
            (((B * ((a0 : ℤ) + (a1 : ℤ)) : ℤ) : ℝ) / (64 * (S : ℝ))) * z := by
          dsimp [zm]; push_cast; ring
        linarith
    have hqx := hquad BxHi x0 x1 x hx0 hx1
    have hqy := hquad ByHi y0 y1 y hy0 hy1
    -- Bilinear upper bound on gMSV x y (2214/1000)
    have hth := lnFastBounds_sound 2214 1000 ln_theta_ok
    have htg := lnFastBounds_sound 22543 10000 ln_target_ok
    let PxR : ℝ := (Px : ℝ) / (4 * 64 ^ 2 * (S : ℝ))
    let QxR : ℝ := (Qx : ℝ) / (64 * (S : ℝ))
    let PyR : ℝ := (Py : ℝ) / (4 * 64 ^ 2 * (S : ℝ))
    let QyR : ℝ := (Qy : ℝ) / (64 * (S : ℝ))
    let AxR : ℝ := (AxHi : ℝ) / (S : ℝ)
    let AyR : ℝ := (AyHi : ℝ) / (S : ℝ)
    let AuR : ℝ := (AuHi : ℝ) / (S : ℝ)
    let BuR : ℝ := (BuHi : ℝ) / (S : ℝ)
    let AvR : ℝ := (AvHi : ℝ) / (S : ℝ)
    let BvR : ℝ := (BvHi : ℝ) / (S : ℝ)
    let LthR : ℝ := (lnThetaLo : ℝ) / (S : ℝ)
    let LtgR : ℝ := (lnTargetLo : ℝ) / (S : ℝ)
    have hterm_x : x * (1 - y) * H x ≤ (1 - y) * (PxR + (AxR + QxR) * x) := by
      have h1 : x * (1 - y) * H x ≤ x * (1 - y) * (AxR + ((BxHi : ℝ) / (S : ℝ)) * x) :=
        mul_le_mul_of_nonneg_left hHx hu_01.1
      have h2 : x * (1 - y) * (AxR + ((BxHi : ℝ) / (S : ℝ)) * x) =
          (1 - y) * (AxR * x + ((BxHi : ℝ) / (S : ℝ)) * x ^ 2) := by ring
      have hqx' : ((BxHi : ℝ) / (S : ℝ)) * x ^ 2 ≤ PxR + QxR * x := hqx
      have h3 : (1 - y) * (AxR * x + ((BxHi : ℝ) / (S : ℝ)) * x ^ 2) ≤
          (1 - y) * (AxR * x + (PxR + QxR * x)) :=
        mul_le_mul_of_nonneg_left (by linarith) (by linarith [hy_01.2])
      have h4 : (1 - y) * (AxR * x + (PxR + QxR * x)) = (1 - y) * (PxR + (AxR + QxR) * x) := by
        ring
      linarith
    have hterm_y : y * (1 - x) * H y ≤ (1 - x) * (PyR + (AyR + QyR) * y) := by
      have h1 : y * (1 - x) * H y ≤ y * (1 - x) * (AyR + ((ByHi : ℝ) / (S : ℝ)) * y) :=
        mul_le_mul_of_nonneg_left hHy hv_01.1
      have h2 : y * (1 - x) * (AyR + ((ByHi : ℝ) / (S : ℝ)) * y) =
          (1 - x) * (AyR * y + ((ByHi : ℝ) / (S : ℝ)) * y ^ 2) := by ring
      have hqy' : ((ByHi : ℝ) / (S : ℝ)) * y ^ 2 ≤ PyR + QyR * y := hqy
      have h3 : (1 - x) * (AyR * y + ((ByHi : ℝ) / (S : ℝ)) * y ^ 2) ≤
          (1 - x) * (AyR * y + (PyR + QyR * y)) :=
        mul_le_mul_of_nonneg_left (by linarith) (by linarith [hx_01.2])
      have h4 : (1 - x) * (AyR * y + (PyR + QyR * y)) = (1 - x) * (PyR + (AyR + QyR) * y) := by
        ring
      linarith
    have hterm_th : -(x + y) * Real.log (2214 / 1000) ≤ -(x + y) * LthR := by
      have := mul_le_mul_of_nonneg_left hth.2.2.1 (by linarith [hx_01.1, hy_01.1] : 0 ≤ x + y)
      dsimp [LthR, lnThetaLo]; norm_num at this ⊢; linarith
    have hHu' : H (x * (1 - y)) ≤ AuR + BuR * (x * (1 - y)) := hHu
    have hHv' : H (y * (1 - x)) ≤ AvR + BvR * (y * (1 - x)) := hHv
    have hg_le : gMSV x y (2214 / 1000) ≤
        (1 - y) * (PxR + (AxR + QxR) * x) + (1 - x) * (PyR + (AyR + QyR) * y) +
        (AuR + BuR * (x * (1 - y))) + (AvR + BvR * (y * (1 - x))) - (x + y) * LthR := by
      dsimp [gMSV, fMSV]; linarith [hterm_x, hterm_y, hHu', hHv', hterm_th]
    -- Convert 4 integer corner checks to real bilinear corner inequalities
    simp only [Bool.and_eq_true] at hok
    have hcorner_real : ∀ (xi yi : ℕ),
        boxCertCorner x0 x1 y0 y1 AxHi BxHi AyHi ByHi AuHi BuHi AvHi BvHi xi yi = true →
        let xr : ℝ := (xi : ℝ) / 64
        let yr : ℝ := (yi : ℝ) / 64
        (1 - yr) * (PxR + (AxR + QxR) * xr) + (1 - xr) * (PyR + (AyR + QyR) * yr) +
        (AuR + BuR * (xr * (1 - yr))) + (AvR + BvR * (yr * (1 - xr))) -
        (xr + yr) * LthR ≤ LtgR := by
      intro xi yi hB
      have hZ := of_decide_eq_true hB
      have hZ' : ((64 : ℤ) - (yi : ℤ)) * (Px + (AxHi * 64 + Qx) * 4 * (xi : ℤ)) +
          ((64 : ℤ) - (xi : ℤ)) * (Py + (AyHi * 64 + Qy) * 4 * (yi : ℤ)) +
          (AuHi * 4 * 64 * (64 * 64) + BuHi * 4 * 64 * (xi : ℤ) * (64 - (yi : ℤ))) +
          (AvHi * 4 * 64 * (64 * 64) + BvHi * 4 * 64 * (yi : ℤ) * (64 - (xi : ℤ))) +
          (-lnThetaLo * 4 * (64 * 64) * ((xi : ℤ) + (yi : ℤ))) ≤
          lnTargetLo * (4 * 64 * (64 * 64)) := hZ
      have hR : (((64 : ℤ) - (yi : ℤ)) * (Px + (AxHi * 64 + Qx) * 4 * (xi : ℤ)) +
          ((64 : ℤ) - (xi : ℤ)) * (Py + (AyHi * 64 + Qy) * 4 * (yi : ℤ)) +
          (AuHi * 4 * 64 * (64 * 64) + BuHi * 4 * 64 * (xi : ℤ) * (64 - (yi : ℤ))) +
          (AvHi * 4 * 64 * (64 * 64) + BvHi * 4 * 64 * (yi : ℤ) * (64 - (xi : ℤ))) +
          (-lnThetaLo * 4 * (64 * 64) * ((xi : ℤ) + (yi : ℤ))) : ℝ) ≤
          ((lnTargetLo * (4 * 64 * (64 * 64)) : ℤ) : ℝ) := by
        have := Int.cast_le (R := ℝ).mpr hZ'
        simpa only [Int.cast_add, Int.cast_mul, Int.cast_sub, Int.cast_neg,
          Int.cast_ofNat] using this
      have hden : (0 : ℝ) < 4 * 64 ^ 3 * (S : ℝ) := by positivity
      have hdiv := div_le_div_of_nonneg_right hR (le_of_lt hden)
      dsimp [PxR, QxR, PyR, QyR, AxR, AyR, AuR, BuR, AvR, BvR, LthR, LtgR]
      push_cast at hdiv
      have heq1 : ((64 - (yi : ℝ)) * ((Px : ℝ) + ((AxHi : ℝ) * 64 + (Qx : ℝ)) * 4 * (xi : ℝ)) +
          (64 - (xi : ℝ)) * ((Py : ℝ) + ((AyHi : ℝ) * 64 + (Qy : ℝ)) * 4 * (yi : ℝ)) +
          ((AuHi : ℝ) * 4 * 64 * (64 * 64) + (BuHi : ℝ) * 4 * 64 * (xi : ℝ) * (64 - (yi : ℝ))) +
          ((AvHi : ℝ) * 4 * 64 * (64 * 64) + (BvHi : ℝ) * 4 * 64 * (yi : ℝ) * (64 - (xi : ℝ))) +
          (-(lnThetaLo : ℝ) * 4 * (64 * 64) * ((xi : ℝ) + (yi : ℝ)))) / (4 * 64 ^ 3 * (S : ℝ)) =
          (1 - (yi : ℝ) / 64) * ((Px : ℝ) / (4 * 64 ^ 2 * (S : ℝ)) +
            ((AxHi : ℝ) / (S : ℝ) + (Qx : ℝ) / (64 * (S : ℝ))) * ((xi : ℝ) / 64)) +
          (1 - (xi : ℝ) / 64) * ((Py : ℝ) / (4 * 64 ^ 2 * (S : ℝ)) +
            ((AyHi : ℝ) / (S : ℝ) + (Qy : ℝ) / (64 * (S : ℝ))) * ((yi : ℝ) / 64)) +
          ((AuHi : ℝ) / (S : ℝ) + (BuHi : ℝ) / (S : ℝ) * ((xi : ℝ) / 64 * (1 - (yi : ℝ) / 64))) +
          ((AvHi : ℝ) / (S : ℝ) + (BvHi : ℝ) / (S : ℝ) * ((yi : ℝ) / 64 * (1 - (xi : ℝ) / 64))) -
          ((xi : ℝ) / 64 + (yi : ℝ) / 64) * ((lnThetaLo : ℝ) / (S : ℝ)) := by
        field_simp [ne_of_gt hS]; ring
      have heq2 : ((lnTargetLo : ℝ) * (4 * 64 * (64 * 64))) / (4 * 64 ^ 3 * (S : ℝ)) =
          (lnTargetLo : ℝ) / (S : ℝ) := by
        field_simp [ne_of_gt hS]
      linarith
    -- Rewrite the bilinear expression as c0 + c1*x + c2*y + c3*x*y and apply bilinear_le_corners!
    let c0 := PxR + PyR + AuR + AvR
    let c1 := (AxR + QxR) - PyR + BuR - LthR
    let c2 := -PxR + (AyR + QyR) + BvR - LthR
    let c3 := -(AxR + QxR) - (AyR + QyR) - BuR - BvR
    have hbil_eq : ∀ u v : ℝ,
        (1 - v) * (PxR + (AxR + QxR) * u) + (1 - u) * (PyR + (AyR + QyR) * v) +
        (AuR + BuR * (u * (1 - v))) + (AvR + BvR * (v * (1 - u))) - (u + v) * LthR =
        c0 + c1 * u + c2 * v + c3 * u * v := by
      intro u v; dsimp [c0, c1, c2, c3]; ring
    have h00 := hcorner_real x0 y0 hok.1.1.1
    have h01 := hcorner_real x0 y1 hok.1.1.2
    have h10 := hcorner_real x1 y0 hok.1.2
    have h11 := hcorner_real x1 y1 hok.2
    dsimp only at h00 h01 h10 h11
    rw [hbil_eq] at h00 h01 h10 h11
    have hmid := bilinear_le_corners hx0 hx1 hy0 hy1 h00 h01 h10 h11
    rw [← hbil_eq] at hmid
    have htg_le : LtgR ≤ Real.log (22543 / 10000) := by
      dsimp [LtgR, lnTargetLo]; have := htg.2.2.1; norm_num at this ⊢; exact this
    linarith

private lemma checkQTree_sound_lt (t : QTree) :
    ∀ (x0 x1 y0 y1 : ℕ), checkQTree t x0 x1 y0 y1 = true →
      ∀ {x y : ℝ}, (x0 : ℝ) / 64 ≤ x → x ≤ (x1 : ℝ) / 64 →
        (y0 : ℝ) / 64 ≤ y → y ≤ (y1 : ℝ) / 64 → x < y →
        gMSV x y (2214 / 1000) ≤ Real.log (22543 / 10000) := by
  induction t with
  | skip =>
    intro x0 x1 y0 y1 hok x y hx0 _ _ hy1 hxy
    have hle : y1 ≤ x0 := of_decide_eq_true hok
    have hR : (y1 : ℝ) / 64 ≤ (x0 : ℝ) / 64 := by
      have : (y1 : ℝ) ≤ (x0 : ℝ) := by exact_mod_cast hle
      linarith
    linarith
  | leaf =>
    intro x0 x1 y0 y1 hok x y hx0 hx1 hy0 hy1 _
    exact boxCertOk_sound hok hx0 hx1 hy0 hy1
  | split q00 q01 q10 q11 ih00 ih01 ih10 ih11 =>
    intro x0 x1 y0 y1 hok x y hx0 hx1 hy0 hy1 hxy
    simp only [checkQTree, Bool.and_eq_true, decide_eq_true_eq] at hok
    set xm := (x0 + x1) / 2
    set ym := (y0 + y1) / 2
    by_cases hx : x ≤ (xm : ℝ) / 64
    · by_cases hy : y ≤ (ym : ℝ) / 64
      · exact ih00 x0 xm y0 ym hok.1.1.1.2 hx0 hx hy0 hy hxy
      · exact ih01 x0 xm ym y1 hok.1.1.2 hx0 hx (le_of_not_ge hy) hy1 hxy
    · by_cases hy : y ≤ (ym : ℝ) / 64
      · exact ih10 xm x1 y0 ym hok.1.2 (le_of_not_ge hx) hx1 hy0 hy hxy
      · exact ih11 xm x1 ym y1 hok.2 (le_of_not_ge hx) hx1 (le_of_not_ge hy) hy1 hxy

private lemma gMSV_continuous (θ : ℝ) : Continuous (fun p : ℝ × ℝ => gMSV p.1 p.2 θ) := by
  have hH : Continuous H := by
    have h1 : Continuous (fun x : ℝ => x * Real.log x) := Real.continuous_mul_log
    have h2 : Continuous (fun x : ℝ => (1 - x) * Real.log (1 - x)) :=
      h1.comp (continuous_const.sub continuous_id)
    have heq : H = fun x => -(x * Real.log x) - (1 - x) * Real.log (1 - x) := by
      funext x; dsimp [H]; ring
    rw [heq]; exact h1.neg.sub h2
  have hf : ∀ (u v : ℝ × ℝ → ℝ), Continuous u → Continuous v →
      Continuous (fun p => fMSV (u p) (v p) θ) := by
    intro u v hu hv
    dsimp [fMSV]
    have huv : Continuous (fun p => u p * (1 - v p)) := hu.mul (continuous_const.sub hv)
    exact ((huv.mul (hH.comp hu)).add (hH.comp huv)).sub (hu.mul continuous_const)
  show Continuous (fun p : ℝ × ℝ => fMSV p.1 p.2 θ + fMSV p.2 p.1 θ)
  exact (hf _ _ continuous_fst continuous_snd).add (hf _ _ continuous_snd continuous_fst)

private lemma msv_g_bound {x y : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    gMSV x y (2214 / 1000) ≤ Real.log (22543 / 10000) := by
  have hlt_case : ∀ u v : ℝ, 0 ≤ u → u < v → v ≤ 1 →
      gMSV u v (2214 / 1000) ≤ Real.log (22543 / 10000) := by
    intro u v hu0 huv hv1
    exact checkQTree_sound_lt msvQTree 0 64 0 64 msv_qtree_ok
      (by norm_num; exact hu0) (by norm_num; linarith)
      (by norm_num; linarith) (by norm_num; exact hv1) huv
  rcases lt_trichotomy x y with hlt | rfl | hgt
  · exact hlt_case x y hx0 hlt hy1
  · -- x = y: if x = 1, direct; if x < 1, limit of (x, x + 1/(m+1))!
    by_cases h1 : x = 1
    · subst h1
      dsimp [gMSV, fMSV]
      simp only [sub_self, mul_zero, H_zero, zero_mul, add_zero, zero_sub]
      have h1' : 0 ≤ Real.log (2214 / 1000) := Real.log_nonneg (by norm_num)
      have h2' : 0 ≤ Real.log (22543 / 10000) := Real.log_nonneg (by norm_num)
      linarith
    · have hxl : x < 1 := lt_of_le_of_ne hx1 h1
      let seq : ℕ → ℝ × ℝ := fun m => (x, x + (1 - x) / ((m + 2 : ℕ) : ℝ))
      have htend : Filter.Tendsto seq Filter.atTop (nhds (x, x)) := by
        refine (tendsto_const_nhds (x := x)).prodMk_nhds ?_
        have hzero : Filter.Tendsto (fun m : ℕ => (1 - x) / ((m + 2 : ℕ) : ℝ))
            Filter.atTop (nhds 0) := by
          have := tendsto_const_div_atTop_nhds_zero_nat (1 - x)
          exact this.comp (Filter.tendsto_add_atTop_nat 2)
        simpa using (tendsto_const_nhds (x := x)).add hzero
      have hcomp := ((gMSV_continuous (2214 / 1000)).tendsto (x, x)).comp htend
      refine le_of_tendsto hcomp (Filter.Eventually.of_forall fun m => ?_)
      refine hlt_case x (x + (1 - x) / ((m + 2 : ℕ) : ℝ)) hx0 ?_ ?_
      · have : 0 < (1 - x) / ((m + 2 : ℕ) : ℝ) := div_pos (by linarith) (by positivity)
        linarith
      · have h2 : (1 : ℝ) ≤ ((m + 2 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ m + 2 by omega)
        have : (1 - x) / ((m + 2 : ℕ) : ℝ) ≤ 1 - x :=
          div_le_self (by linarith) h2
        linarith
  · have hsym : gMSV x y (2214 / 1000) = gMSV y x (2214 / 1000) := by dsimp [gMSV]; ring
    rw [hsym]; exact hlt_case y x hy0 hgt hx1

-- Final check: 2781 * ln(2214/1000) + 7219 * ln(2269800/1000000) ≤ 10000 * ln(22543/10000)
private def finalCombCheck : Bool :=
  let (_, lthHi, ok1) := lnFastBounds 2214 1000
  let (_, lmuHi, ok2) := lnFastBounds 2269800 1000000
  let (ltgLo, _, ok3) := lnFastBounds 22543 10000
  ok1 && ok2 && ok3 && decide (2781 * lthHi + 7219 * lmuHi ≤ 10000 * ltgLo)

private lemma finalCombCheck_true : finalCombCheck = true := by decide

private lemma final_comb_ineq :
    (2781 / 10000 : ℝ) * Real.log (2214 / 1000) +
    (1 - 2781 / 10000 : ℝ) * Real.log (2269800 / 1000000) ≤
    Real.log (22543 / 10000) := by
  have hc := finalCombCheck_true
  dsimp [finalCombCheck] at hc
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
  have h1 := lnFastBounds_sound 2214 1000 hc.1.1.1
  have h2 := lnFastBounds_sound 2269800 1000000 hc.1.1.2
  have h3 := lnFastBounds_sound 22543 10000 hc.1.2
  have hS : (0 : ℝ) < (S : ℝ) := by dsimp [S]; norm_num
  have hR : (2781 : ℝ) * (((lnFastBounds 2214 1000).2.1 : ℝ) / (S : ℝ)) +
      (7219 : ℝ) * (((lnFastBounds 2269800 1000000).2.1 : ℝ) / (S : ℝ)) ≤
      (10000 : ℝ) * (((lnFastBounds 22543 10000).1 : ℝ) / (S : ℝ)) := by
    have hI : ((2781 * (lnFastBounds 2214 1000).2.1 +
        7219 * (lnFastBounds 2269800 1000000).2.1 : ℤ) : ℝ) ≤
        ((10000 * (lnFastBounds 22543 10000).1 : ℤ) : ℝ) := by exact_mod_cast hc.2
    have hd := div_le_div_of_nonneg_right hI (le_of_lt hS)
    push_cast at hd
    rw [add_div, mul_div_assoc, mul_div_assoc, mul_div_assoc] at hd
    exact hd
  have hn1 := h1.2.2.2
  have hn2 := h2.2.2.2
  have hn3 := h3.2.2.1
  norm_num at hn1 hn2 hn3 ⊢
  linarith

-- Main induction on n for k-uniform recovering pairs (MSV Section 5)
private lemma msv_uniform_bound :
    ∀ (n k : ℕ) (𝒜 ℬ : Finset (Finset (Fin n))),
      Recovering 𝒜 ℬ → Uniform k 𝒜 ℬ →
      ((𝒜.card * ℬ.card : ℕ) : ℝ) ≤ (22543 / 10000 : ℝ) ^ n := by
  intro n
  induction n with
  | zero =>
    intro k 𝒜 ℬ _ _
    have hA1 : 𝒜.card ≤ 1 := le_trans (card_le_card (subset_univ _)) (by decide)
    have hB1 : ℬ.card ≤ 1 := le_trans (card_le_card (subset_univ _)) (by decide)
    have : 𝒜.card * ℬ.card ≤ 1 := by nlinarith
    simpa using (show ((𝒜.card * ℬ.card : ℕ) : ℝ) ≤ 1 by exact_mod_cast this)
  | succ n ih =>
    intro k 𝒜 ℬ hrec hu
    by_cases hA : 𝒜 = ∅
    · subst hA; simp; positivity
    by_cases hB : ℬ = ∅
    · subst hB; simp; positivity
    have hAne : 𝒜.Nonempty := nonempty_iff_ne_empty.mpr hA
    have hBne : ℬ.Nonempty := nonempty_iff_ne_empty.mpr hB
    have hApos : (0 : ℝ) < (𝒜.card : ℝ) := by exact_mod_cast hAne.card_pos
    have hBpos : (0 : ℝ) < (ℬ.card : ℝ) := by exact_mod_cast hBne.card_pos
    set μ : ℝ := 22543 / 10000
    set α : ℝ := 2781 / 10000
    set θ : ℝ := 2214 / 1000
    set μcan : ℝ := 2269800 / 1000000
    -- Case 1: k ≤ α * (n + 1) -> find coordinate i with a_i + b_i ≤ 2α, restrict to Fin n!
    by_cases hk_le : (k : ℝ) ≤ α * ((n + 1 : ℕ) : ℝ)
    · let a : Fin (n + 1) → ℝ := fun i => ((𝒜.filter fun A => i ∈ A).card : ℝ) / (𝒜.card : ℝ)
      let b : Fin (n + 1) → ℝ := fun i => ((ℬ.filter fun B => i ∈ B).card : ℝ) / (ℬ.card : ℝ)
      have hsum_a : ∑ i : Fin (n + 1), a i = (k : ℝ) := by
        dsimp [a]; rw [← sum_div]
        have hcnt : ∑ i : Fin (n + 1), (𝒜.filter fun A => i ∈ A).card = 𝒜.card * k := by
          have : ∑ i : Fin (n + 1), (𝒜.filter fun A => i ∈ A).card = ∑ A ∈ 𝒜, A.card := by
            simp_rw [card_filter]; rw [sum_comm]
            refine sum_congr rfl fun A _ => by simp
          rw [this, sum_congr rfl (fun A hA => hu.1 A hA), sum_const, smul_eq_mul]
        rw [← Nat.cast_sum, hcnt, Nat.cast_mul]; field_simp [ne_of_gt hApos]
      have hsum_b : ∑ i : Fin (n + 1), b i = (k : ℝ) := by
        dsimp [b]; rw [← sum_div]
        have hcnt : ∑ i : Fin (n + 1), (ℬ.filter fun B => i ∈ B).card = ℬ.card * k := by
          have : ∑ i : Fin (n + 1), (ℬ.filter fun B => i ∈ B).card = ∑ B ∈ ℬ, B.card := by
            simp_rw [card_filter]; rw [sum_comm]
            refine sum_congr rfl fun B _ => by simp
          rw [this, sum_congr rfl (fun B hB => hu.2 B hB), sum_const, smul_eq_mul]
        rw [← Nat.cast_sum, hcnt, Nat.cast_mul]; field_simp [ne_of_gt hBpos]
      have hex_i : ∃ i : Fin (n + 1), a i + b i ≤ 2 * α := by
        by_contra hall; push Not at hall
        have hlt : ∑ _i : Fin (n + 1), (2 * α) < ∑ i : Fin (n + 1), (a i + b i) :=
          sum_lt_sum_of_nonempty univ_nonempty (fun i _ => hall i)
        rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, sum_add_distrib,
          hsum_a, hsum_b] at hlt
        linarith
      obtain ⟨i, hi⟩ := hex_i
      -- Delete coordinate i on {A ∈ 𝒜 | i ∉ A} and {B ∈ ℬ | i ∉ B}
      let del : Finset (Fin (n + 1)) → Finset (Fin n) :=
        fun X => univ.filter fun j => i.succAbove j ∈ X
      let 𝒜' := (𝒜.filter fun A => i ∉ A).image del
      let ℬ' := (ℬ.filter fun B => i ∉ B).image del
      have hdel_inj : ∀ X1 X2 : Finset (Fin (n + 1)), i ∉ X1 → i ∉ X2 → del X1 = del X2 →
          X1 = X2 := by
        intro X1 X2 h1 h2 heq; ext x
        by_cases hxi : x = i
        · subst hxi; simp [h1, h2]
        · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hxi
          simpa [del] using Finset.ext_iff.mp heq j
      have hdel_sdiff : ∀ X Y : Finset (Fin (n + 1)), del (X \ Y) = del X \ del Y := by
        intro X Y; ext j; simp [del]
      have hdel_card : ∀ X : Finset (Fin (n + 1)), i ∉ X → (del X).card = X.card := by
        intro X hX
        refine card_bij (fun j _ => i.succAbove j) (fun j hj => (mem_filter.mp hj).2)
          (fun _ _ _ _ h => Fin.succAbove_right_injective h) ?_
        intro x hx
        have hne : x ≠ i := fun h => hX (h ▸ hx)
        obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hne
        exact ⟨j, mem_filter.mpr ⟨mem_univ _, hx⟩, rfl⟩
      have hrec' : Recovering 𝒜' ℬ' := by
        intro X1 hX1 X2 hX2 Y1 hY1 Y2 hY2
        obtain ⟨A1, hA1, rfl⟩ := mem_image.mp hX1
        obtain ⟨A2, hA2, rfl⟩ := mem_image.mp hX2
        obtain ⟨B1, hB1, rfl⟩ := mem_image.mp hY1
        obtain ⟨B2, hB2, rfl⟩ := mem_image.mp hY2
        rw [mem_filter] at hA1 hA2 hB1 hB2
        constructor
        · intro heq
          rw [← hdel_sdiff, ← hdel_sdiff] at heq
          have h1 := hdel_inj (A1 \ B1) (A2 \ B2) (fun h => hA1.2 (mem_sdiff.mp h).1)
            (fun h => hA2.2 (mem_sdiff.mp h).1) heq
          rw [(hrec A1 hA1.1 A2 hA2.1 B1 hB1.1 B2 hB2.1).1 h1]
        · intro heq
          rw [← hdel_sdiff, ← hdel_sdiff] at heq
          have h1 := hdel_inj (B1 \ A1) (B2 \ A2) (fun h => hB1.2 (mem_sdiff.mp h).1)
            (fun h => hB2.2 (mem_sdiff.mp h).1) heq
          rw [(hrec A1 hA1.1 A2 hA2.1 B1 hB1.1 B2 hB2.1).2 h1]
      have hu' : Uniform k 𝒜' ℬ' := by
        constructor
        · intro X hX; obtain ⟨A, hA, rfl⟩ := mem_image.mp hX
          rw [mem_filter] at hA; rw [hdel_card A hA.2, hu.1 A hA.1]
        · intro Y hY; obtain ⟨B, hB, rfl⟩ := mem_image.mp hY
          rw [mem_filter] at hB; rw [hdel_card B hB.2, hu.2 B hB.1]
      have hcA' : 𝒜'.card = (𝒜.filter fun A => i ∉ A).card :=
        card_image_of_injOn fun A1 h1 A2 h2 heq =>
          hdel_inj A1 A2 (mem_filter.mp h1).2 (mem_filter.mp h2).2 heq
      have hcB' : ℬ'.card = (ℬ.filter fun B => i ∉ B).card :=
        card_image_of_injOn fun B1 h1 B2 h2 heq =>
          hdel_inj B1 B2 (mem_filter.mp h1).2 (mem_filter.mp h2).2 heq
      have ha1 : 1 - a i = (𝒜'.card : ℝ) / (𝒜.card : ℝ) := by
        have hc := card_filter_add_card_filter_not (s := 𝒜) (fun A => i ∈ A)
        have hR : ((𝒜.filter fun A => i ∈ A).card : ℝ) +
            ((𝒜.filter fun A => i ∉ A).card : ℝ) = (𝒜.card : ℝ) := by exact_mod_cast hc
        rw [hcA']; dsimp [a]; field_simp [ne_of_gt hApos]; linarith
      have hb1 : 1 - b i = (ℬ'.card : ℝ) / (ℬ.card : ℝ) := by
        have hc := card_filter_add_card_filter_not (s := ℬ) (fun B => i ∈ B)
        have hR : ((ℬ.filter fun B => i ∈ B).card : ℝ) +
            ((ℬ.filter fun B => i ∉ B).card : ℝ) = (ℬ.card : ℝ) := by exact_mod_cast hc
        rw [hcB']; dsimp [b]; field_simp [ne_of_gt hBpos]; linarith
      have ha_nn : 0 ≤ a i := by dsimp [a]; positivity
      have hb_nn : 0 ≤ b i := by dsimp [b]; positivity
      have hprod_ge : 1 - 2 * α ≤ (1 - a i) * (1 - b i) := by nlinarith
      have h12α_pos : 0 < 1 - 2 * α := by dsimp [α]; norm_num
      have hinv_le : 1 / (1 - 2 * α) ≤ μ := by dsimp [α, μ]; norm_num
      have hih := ih k 𝒜' ℬ' hrec' hu'
      have hrel : ((1 - a i) * (1 - b i)) * ((𝒜.card * ℬ.card : ℕ) : ℝ) =
          ((𝒜'.card * ℬ'.card : ℕ) : ℝ) := by
        rw [ha1, hb1]; push_cast; field_simp [ne_of_gt hApos, ne_of_gt hBpos]
      have hmul : (1 - 2 * α) * ((𝒜.card * ℬ.card : ℕ) : ℝ) ≤ μ ^ n := by
        have := mul_le_mul_of_nonneg_right hprod_ge
          (by positivity : (0 : ℝ) ≤ ((𝒜.card * ℬ.card : ℕ) : ℝ))
        linarith
      rw [pow_succ']
      have hμ_ge : 1 ≤ (1 - 2 * α) * μ := by dsimp [α, μ]; norm_num
      nlinarith [pow_nonneg (show (0 : ℝ) ≤ μ by dsimp [μ]; norm_num) n]
    · -- Case 2: k > α * (n + 1)!
      push Not at hk_le
      -- Subcase 2a: some filtered pair (on either side) has size > θ⁻¹^k * |𝒜| |ℬ|!
      by_cases hbig :
          (∃ A ∈ 𝒜, ∃ B ∈ ℬ, ∃ P : Finset (Fin (n + 1)), P ⊆ A \ B ∧
            θ⁻¹ ^ k * ((𝒜.card * ℬ.card : ℕ) : ℝ) <
              (((filterA 𝒜 A (A \ B) P).card * (filterB ℬ A (A \ B)).card : ℕ) : ℝ)) ∨
          (∃ B ∈ ℬ, ∃ A ∈ 𝒜, ∃ P : Finset (Fin (n + 1)), P ⊆ B \ A ∧
            θ⁻¹ ^ k * ((ℬ.card * 𝒜.card : ℕ) : ℝ) <
              (((filterA ℬ B (B \ A) P).card * (filterB 𝒜 B (B \ A)).card : ℕ) : ℝ))
      · have hθ_pos : 0 < θ := by dsimp [θ]; norm_num
        have hμcan_pos : 0 < μcan := by dsimp [μcan]; norm_num
        have hμ_pos : 0 < μ := by dsimp [μ]; norm_num
        have hmain : ((𝒜.card * ℬ.card : ℕ) : ℝ) ≤ θ ^ k * μcan ^ (n + 1 - k) := by
          rcases hbig with ⟨A, hAm, B, hBm, P, hPsub, hgt⟩ | ⟨B, hBm, A, hAm, P, hPsub, hgt⟩
          · have hfb := filter_cancellative_bound hrec hPsub sdiff_subset hBm rfl
            rw [hu.1 A hAm] at hfb
            have hlt : θ⁻¹ ^ k * ((𝒜.card * ℬ.card : ℕ) : ℝ) ≤ μcan ^ (n + 1 - k) :=
              le_trans (le_of_lt hgt) hfb
            have hmul := mul_le_mul_of_nonneg_left hlt (pow_nonneg (le_of_lt hθ_pos) k)
            rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ (ne_of_gt hθ_pos), one_pow, one_mul] at hmul
            exact hmul
          · have hfb := filter_cancellative_bound (recovering_symm hrec) hPsub sdiff_subset hAm rfl
            rw [hu.2 B hBm] at hfb
            have hlt : θ⁻¹ ^ k * ((ℬ.card * 𝒜.card : ℕ) : ℝ) ≤ μcan ^ (n + 1 - k) :=
              le_trans (le_of_lt hgt) hfb
            have hmul := mul_le_mul_of_nonneg_left hlt (pow_nonneg (le_of_lt hθ_pos) k)
            rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ (ne_of_gt hθ_pos), one_pow, one_mul] at hmul
            rwa [mul_comm ℬ.card 𝒜.card] at hmul
        -- Show θ^k * μcan^(n+1-k) ≤ μ^(n+1) using k > α*(n+1) and final_comb_ineq!
        have hk_le_n : k ≤ n + 1 := by
          obtain ⟨A0, hA0⟩ := hAne
          rw [← hu.1 A0 hA0]
          exact le_trans (card_le_card (subset_univ A0)) (by simp)
        have hlog_ineq : (k : ℝ) * Real.log θ + ((n + 1 - k : ℕ) : ℝ) * Real.log μcan ≤
            ((n + 1 : ℕ) : ℝ) * Real.log μ := by
          rw [Nat.cast_sub hk_le_n]
          have hdiff : 0 ≤ Real.log μcan - Real.log θ := by
            have : θ ≤ μcan := by dsimp [θ, μcan]; norm_num
            have := Real.log_le_log hθ_pos this; linarith
          have hcomb : α * Real.log θ + (1 - α) * Real.log μcan ≤ Real.log μ := final_comb_ineq
          have hn1pos : (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by positivity
          have h1 : (k : ℝ) * Real.log θ + (((n + 1 : ℕ) : ℝ) - (k : ℝ)) * Real.log μcan =
              ((n + 1 : ℕ) : ℝ) * Real.log μcan - (k : ℝ) * (Real.log μcan - Real.log θ) := by ring
          have h2 : ((n + 1 : ℕ) : ℝ) * Real.log μcan -
              (α * ((n + 1 : ℕ) : ℝ)) * (Real.log μcan - Real.log θ) =
              ((n + 1 : ℕ) : ℝ) * (α * Real.log θ + (1 - α) * Real.log μcan) := by ring
          have h3 := mul_le_mul_of_nonneg_left hcomb hn1pos
          have h4 := mul_le_mul_of_nonneg_right (le_of_lt hk_le) hdiff
          linarith
        have hexp := Real.exp_le_exp.mpr hlog_ineq
        rw [Real.exp_add, Real.exp_nat_mul, Real.exp_nat_mul, Real.exp_nat_mul,
          Real.exp_log hθ_pos, Real.exp_log hμcan_pos, Real.exp_log hμ_pos] at hexp
        exact le_trans hmain hexp
      · -- Subcase 2b: all filtered pairs on both sides are ≤ θ⁻¹^k * |𝒜||ℬ| -> Cor 4.2 + 47 boxes!
        push Not at hbig
        have hθ_pos : 0 < θ := by dsimp [θ]; norm_num
        have hμ_pos : 0 < μ := by dsimp [μ]; norm_num
        have h1 := msv_prop41 hrec hu hAne hBne hθ_pos hbig.1
        have h2 := msv_prop41 (recovering_symm hrec) ⟨hu.2, hu.1⟩ hBne hAne hθ_pos hbig.2
        let a : Fin (n + 1) → ℝ := fun i => ((𝒜.filter fun A => i ∈ A).card : ℝ) / (𝒜.card : ℝ)
        let b : Fin (n + 1) → ℝ := fun i => ((ℬ.filter fun B => i ∈ B).card : ℝ) / (ℬ.card : ℝ)
        have hlogAB : Real.log ((𝒜.card * ℬ.card : ℕ) : ℝ) ≤
            ∑ i : Fin (n + 1), gMSV (a i) (b i) θ := by
          rw [Nat.cast_mul, Real.log_mul (ne_of_gt hApos) (ne_of_gt hBpos)]
          have h1' : Real.log (𝒜.card : ℝ) ≤ ∑ i : Fin (n + 1), fMSV (a i) (b i) θ := h1
          have h2' : Real.log (ℬ.card : ℝ) ≤ ∑ i : Fin (n + 1), fMSV (b i) (a i) θ := h2
          dsimp only [gMSV]; rw [sum_add_distrib]; linarith
        have hterm : ∀ i : Fin (n + 1), gMSV (a i) (b i) θ ≤ Real.log μ := fun i =>
          msv_g_bound (by dsimp [a]; positivity)
            (by dsimp [a]; rw [div_le_one hApos]; exact_mod_cast card_le_card (filter_subset _ _))
            (by dsimp [b]; positivity)
            (by dsimp [b]; rw [div_le_one hBpos]; exact_mod_cast card_le_card (filter_subset _ _))
        have hsum_ub : ∑ i : Fin (n + 1), gMSV (a i) (b i) θ ≤
            ((n + 1 : ℕ) : ℝ) * Real.log μ := by
          calc ∑ i : Fin (n + 1), gMSV (a i) (b i) θ
              ≤ ∑ _i : Fin (n + 1), Real.log μ := sum_le_sum fun i _ => hterm i
            _ = ((n + 1 : ℕ) : ℝ) * Real.log μ := by
                rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        have hexp := Real.exp_le_exp.mpr (le_trans hlogAB hsum_ub)
        rw [Real.exp_log (by positivity), Real.exp_nat_mul, Real.exp_log hμ_pos] at hexp
        exact hexp

private lemma simonyi_upper_proof : Upper :=
  uniform_reduction (fun m A B => Recovering A B)
    (fun h1 h2 => prodFam_recovering h1 h2) (fun e _ _ h => mapFam_recovering e h)
    (fun h => recovering_symm h)
    (fun hA hB hr A1 h1 A2 h2 B1 h3 B2 h4 => hr A1 (hA h1) A2 (hA h2) B1 (hB h3) B2 (hB h4))
    (M := 1) (by omega) (by norm_num)
    (fun m k 𝒜 ℬ hrec hu _ => msv_uniform_bound m k 𝒜 ℬ hrec hu)

end MathCoComb0097Upper

theorem BR.solution : Boundless.Problems.Curated.SimonyiSandglass.Upper :=
  MathCoComb0097Upper.simonyi_upper_proof
