import Boundless.Problems.Curated.FrameStewart
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Sort
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

namespace CsHKr0002FourPegs

open Boundless.Problems.Curated.FrameStewart
open Finset

/-!
Proof of `FrameStewart.FourPegs` (optimality of the Frame-Stewart algorithm for 4 pegs).

The theorem and its proof are due to Thierry Bousch, "La quatrième tour de Hanoï", Bull. Belg.
Math. Soc. Simon Stevin 21 (2014), 895-912. This file is adapted from the Coq formalization of that
proof by Laurent Théry, "Proof Pearl: Playing with the Tower of Hanoi Formally", ITP 2021, LIPIcs
193, 31:1-31:16 (preprint hal-02903548; github.com/thery/hanoi, files triangular.v, phi.v, psi.v,
rhanoi4.v and ghanoi4.v). That repository is distributed under the following licence.

MIT License

Copyright (c) 2017 Yves Bertot

Permission is hereby granted, free of charge, to any person obtaining a copy of this software and
associated documentation files (the "Software"), to deal in the Software without restriction,
including without limitation the rights to use, copy, modify, merge, publish, distribute,
sublicense, and/or sell copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all copies or
substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR IMPLIED, INCLUDING BUT
NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY, FITNESS FOR A PARTICULAR PURPOSE AND
NONINFRINGEMENT. IN NO EVENT SHALL THE AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM,
DAMAGES OR OTHER LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM, OUT
OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE SOFTWARE.
-/

/-! ### Part 1: Triangular numbers, `troot`, `tmod`, and `phi` -/

private def tri (n : ℕ) : ℕ := n * (n + 1) / 2

private lemma tri_zero : tri 0 = 0 := rfl

private lemma tri_succ (n : ℕ) : tri (n + 1) = tri n + (n + 1) := by
  unfold tri
  have h : (n + 1) * (n + 1 + 1) = n * (n + 1) + 2 * (n + 1) := by ring
  rw [h, Nat.add_mul_div_left _ _ (by norm_num : 0 < 2)]

private lemma tri_mono {m n : ℕ} (h : m ≤ n) : tri m ≤ tri n := by
  induction h with
  | refl => exact le_refl _
  | @step k _ ih => rw [tri_succ]; omega

private lemma tri_lt_of_lt {m n : ℕ} (h : m < n) : tri m < tri n := by
  have h1 : m + 1 ≤ n := h
  calc tri m < tri (m + 1) := by rw [tri_succ]; omega
    _ ≤ tri n := tri_mono h1

private lemma le_tri (n : ℕ) : n ≤ tri n := by
  induction n with
  | zero => simp [tri]
  | succ n ih => rw [tri_succ]; omega

private lemma lt_tri_succ (n : ℕ) : n < tri (n + 1) := by
  rw [tri_succ]
  have := le_tri n
  omega

private def trootLoop (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => if tri (k + 1) ≤ n then k + 1 else trootLoop n k

private lemma trootLoop_spec (n k : ℕ) :
    tri (trootLoop n k) ≤ n ∧ ∀ r ≤ k, tri r ≤ n → r ≤ trootLoop n k := by
  induction k with
  | zero =>
    refine ⟨by simp [trootLoop, tri], fun r hr _ => by simp [trootLoop]; omega⟩
  | succ k ih =>
    simp only [trootLoop]
    split_ifs with hle
    · exact ⟨hle, fun r hr _ => hr⟩
    · refine ⟨ih.1, fun r hr htr => ?_⟩
      rcases Nat.eq_or_lt_of_le hr with rfl | hlt
      · exact absurd htr hle
      · exact ih.2 r (by omega) htr

private def troot (n : ℕ) : ℕ := trootLoop n n

private lemma tri_troot_le (n : ℕ) : tri (troot n) ≤ n := (trootLoop_spec n n).1

private lemma lt_tri_troot_succ (n : ℕ) : n < tri (troot n + 1) := by
  by_contra h
  push Not at h
  have hle : troot n + 1 ≤ n := le_trans (le_tri _) h
  have hge := (trootLoop_spec n n).2 (troot n + 1) hle h
  change troot n + 1 ≤ troot n at hge
  omega

private lemma le_troot_iff (r n : ℕ) : r ≤ troot n ↔ tri r ≤ n := by
  constructor
  · intro h; exact le_trans (tri_mono h) (tri_troot_le n)
  · intro h
    by_contra hlt
    push Not at hlt
    have : tri (troot n + 1) ≤ tri r := tri_mono hlt
    have := lt_tri_troot_succ n
    omega

private lemma troot_lt_iff (n r : ℕ) : troot n < r ↔ n < tri r := by
  rw [← not_le, ← not_le, le_troot_iff]

private lemma troot_eq_iff (n r : ℕ) : troot n = r ↔ tri r ≤ n ∧ n < tri (r + 1) := by
  constructor
  · rintro rfl; exact ⟨tri_troot_le n, lt_tri_troot_succ n⟩
  · rintro ⟨h1, h2⟩
    have ha : r ≤ troot n := (le_troot_iff r n).mpr h1
    have hb : troot n < r + 1 := (troot_lt_iff n (r + 1)).mpr h2
    omega

private lemma troot_mono {m n : ℕ} (h : m ≤ n) : troot m ≤ troot n :=
  (le_troot_iff _ _).mpr (le_trans (tri_troot_le m) h)

private lemma troot_tri (r : ℕ) : troot (tri r) = r :=
  (troot_eq_iff _ _).mpr ⟨le_refl _, by rw [tri_succ]; omega⟩

private lemma troot_zero : troot 0 = 0 := by simpa [tri_zero] using troot_tri 0

private lemma troot_pos {n : ℕ} (h : 0 < n) : 0 < troot n := by
  have : 1 ≤ troot n := (le_troot_iff 1 n).mpr (by simp [tri]; omega)
  omega

private lemma troot_le_self (n : ℕ) : troot n ≤ n :=
  le_trans (le_tri _) (tri_troot_le n)

private def tmod (n : ℕ) : ℕ := n - tri (troot n)

private lemma tri_troot_add_tmod (n : ℕ) : tri (troot n) + tmod n = n :=
  Nat.add_sub_of_le (tri_troot_le n)

private lemma tmod_le_troot (n : ℕ) : tmod n ≤ troot n := by
  have h1 := tri_troot_add_tmod n
  have h2 := lt_tri_troot_succ n
  rw [tri_succ] at h2
  omega

private lemma tmod_tri (r : ℕ) : tmod (tri r) = 0 := by
  simp [tmod, troot_tri]

private lemma troot_tri_add {r p : ℕ} (hp : p ≤ r) : troot (tri r + p) = r := by
  rw [troot_eq_iff, tri_succ]
  omega

private lemma tmod_tri_add {r p : ℕ} (hp : p ≤ r) : tmod (tri r + p) = p := by
  simp [tmod, troot_tri_add hp]

private lemma troot_succ_cases (n : ℕ) :
    (tmod n < troot n ∧ troot (n + 1) = troot n ∧ tmod (n + 1) = tmod n + 1) ∨
    (tmod n = troot n ∧ troot (n + 1) = troot n + 1 ∧ tmod (n + 1) = 0) := by
  have hsum := tri_troot_add_tmod n
  have hle := tmod_le_troot n
  rcases Nat.eq_or_lt_of_le hle with heq | hlt
  · right
    have h1 : n + 1 = tri (troot n + 1) := by rw [tri_succ]; omega
    exact ⟨heq, by rw [h1, troot_tri], by rw [h1, tmod_tri]⟩
  · left
    have h1 : n + 1 = tri (troot n) + (tmod n + 1) := by omega
    exact ⟨hlt, by rw [h1, troot_tri_add (by omega)], by rw [h1, tmod_tri_add (by omega)]⟩

private def phi (n : ℕ) : ℕ := ∑ i ∈ range n, 2 ^ troot i

private lemma phi_zero : phi 0 = 0 := by simp [phi]

private lemma phi_succ (n : ℕ) : phi (n + 1) = phi n + 2 ^ troot n := by
  simp [phi, sum_range_succ]

private lemma phi_one : phi 1 = 1 := by simp [phi_succ, phi_zero, troot_zero]

private lemma fin_le_strictMono {N : ℕ} (e : Fin N → ℕ) (he : StrictMono e) (k : Fin N) :
    k.val ≤ e k := by
  induction hk : k.val generalizing k with
  | zero => exact Nat.zero_le _
  | succ m ih =>
    have hlt : (⟨m, by omega⟩ : Fin N) < k := by change m < k.val; omega
    have h1 : m ≤ e ⟨m, by omega⟩ := ih ⟨m, by omega⟩ rfl
    have h2 : e ⟨m, by omega⟩ < e k := he hlt
    omega

private lemma phi_mono {m n : ℕ} (h : m ≤ n) : phi m ≤ phi n := by
  induction h with
  | refl => exact le_refl _
  | @step k _ ih => rw [phi_succ]; exact le_trans ih (Nat.le_add_right _ _)

private lemma phi_pos {n : ℕ} (h : 0 < n) : 0 < phi n := by
  have h1 : 1 ≤ n := h
  calc 0 < phi 1 := by simp [phi_one]
    _ ≤ phi n := phi_mono h1

private lemma phi_tri_add (r p : ℕ) (hp : p ≤ r + 1) :
    phi (tri r + p) + 2 ^ r = 1 + (r + p) * 2 ^ r := by
  induction r generalizing p with
  | zero =>
    have hp' : p = 0 ∨ p = 1 := by omega
    rcases hp' with rfl | rfl
    · simp [tri_zero, phi_zero]
    · simp [tri_zero, phi_one]
  | succ r ihr =>
    induction p with
    | zero =>
      have htri : tri (r + 1) + 0 = tri r + (r + 1) := by rw [tri_succ]; omega
      rw [htri]
      have h0 := ihr (r + 1) (le_refl _)
      have hpow : 2 ^ (r + 1) = 2 * 2 ^ r := by ring
      rw [hpow]
      nlinarith
    | succ p ihp =>
      have hstep : tri (r + 1) + (p + 1) = (tri (r + 1) + p) + 1 := by omega
      rw [hstep, phi_succ, troot_tri_add (by omega)]
      have hprev := ihp (by omega)
      nlinarith

private lemma phi_mod_eq (n : ℕ) :
    phi n + 2 ^ troot n = 1 + (troot n + tmod n) * 2 ^ troot n := by
  have h := phi_tri_add (troot n) (tmod n) (by have := tmod_le_troot n; omega)
  rwa [tri_troot_add_tmod] at h

private lemma phi_succ_mod_eq (n : ℕ) :
    phi (n + 1) = 1 + (troot n + tmod n) * 2 ^ troot n := by
  rw [phi_succ, phi_mod_eq]

private def gmin (n : ℕ) : ℕ := tri (troot n - 1) + tmod n

private lemma gmin_add_troot {n : ℕ} (hn : 1 ≤ n) : gmin n + troot n = n := by
  have hr : 1 ≤ troot n := troot_pos hn
  have h1 : tri (troot n) = tri (troot n - 1) + troot n := by
    have := tri_succ (troot n - 1)
    rwa [Nat.sub_add_cancel hr] at this
  have h2 := tri_troot_add_tmod n
  dsimp [gmin]
  omega

private lemma gmin_lt {n : ℕ} (hn : 1 ≤ n) : gmin n < n := by
  have h1 := gmin_add_troot hn
  have h2 := troot_pos hn
  omega

private lemma troot_gmin_lt {m n : ℕ} (h : m < gmin n) : troot m < troot n := by
  have hn : 1 ≤ n := by
    by_contra h0; push Not at h0
    have hn0 : n = 0 := by omega
    subst hn0; simp [gmin, troot_zero, tri_zero, tmod] at h
  have hr : 1 ≤ troot n := troot_pos hn
  have htm := tmod_le_troot n
  rcases Nat.eq_or_lt_of_le htm with heq | hlt
  · have hg : gmin n = tri (troot n) := by
      dsimp [gmin]
      have htri := tri_succ (troot n - 1)
      rw [Nat.sub_add_cancel hr] at htri
      omega
    rw [hg] at h
    exact (troot_lt_iff m (troot n)).mpr h
  · have hg : gmin n < tri (troot n) := by
      dsimp [gmin]
      have htri := tri_succ (troot n - 1)
      rw [Nat.sub_add_cancel hr] at htri
      omega
    exact (troot_lt_iff m (troot n)).mpr (lt_trans h hg)

private lemma phi_gmin {n : ℕ} (hn : 1 ≤ n) :
    phi n = 2 * phi (gmin n) + (2 ^ (n - gmin n) - 1) := by
  have hr : 1 ≤ troot n := troot_pos hn
  have hsub : n - gmin n = troot n := by have := gmin_add_troot hn; omega
  rw [hsub]
  have htm := tmod_le_troot n
  have h1 := phi_tri_add (troot n - 1) (tmod n) (by omega)
  have h2 := phi_mod_eq n
  have hpow : 2 ^ troot n = 2 * 2 ^ (troot n - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hr]
    rw [pow_succ, mul_comm]
  have hmul : (troot n + tmod n) * 2 ^ troot n =
      2 * ((troot n - 1 + tmod n) * 2 ^ (troot n - 1)) + 2 ^ troot n := by
    have h1' : troot n = (troot n - 1) + 1 := (Nat.sub_add_cancel hr).symm
    calc (troot n + tmod n) * 2 ^ troot n
        = (troot n - 1 + 1 + tmod n) * (2 * 2 ^ (troot n - 1)) := by
            conv_lhs => rw [hpow]
            rw [← h1']
      _ = 2 * ((troot n - 1 + tmod n) * 2 ^ (troot n - 1)) + 2 * 2 ^ (troot n - 1) := by ring
      _ = 2 * ((troot n - 1 + tmod n) * 2 ^ (troot n - 1)) + 2 ^ troot n := by rw [← hpow]
  have hpow_pos : 1 ≤ 2 ^ troot n := Nat.one_le_pow _ _ (by norm_num)
  dsimp [gmin] at h1 ⊢
  omega

private def fsSplit (n m : ℕ) : ℕ := 2 * phi m + (2 ^ (n - m) - 1)

private lemma fsSplit_step {n m : ℕ} (h : m + 1 < n) :
    fsSplit n (m + 1) + 2 ^ (n - (m + 1)) = fsSplit n m + 2 ^ (troot m + 1) := by
  dsimp [fsSplit]
  rw [phi_succ]
  have hnm : n - m = (n - (m + 1)) + 1 := by omega
  have hp1 : 1 ≤ 2 ^ (n - (m + 1)) := Nat.one_le_pow _ _ (by norm_num)
  have hp2 : 2 ^ (n - m) = 2 * 2 ^ (n - (m + 1)) := by rw [hnm]; ring
  have hp3 : 2 ^ (troot m + 1) = 2 * 2 ^ troot m := by ring
  omega

private lemma fsSplit_decr {n m : ℕ} (h : m < gmin n) :
    fsSplit n (m + 1) ≤ fsSplit n m := by
  have hn : 1 ≤ n := by
    by_contra h0; push Not at h0
    have hn0 : n = 0 := by omega
    subst hn0; simp [gmin, troot_zero, tri_zero, tmod] at h
  have hmn : m + 1 < n := by have := gmin_lt hn; omega
  have htr : troot m < troot n := troot_gmin_lt h
  have hsum : troot m + 1 ≤ n - (m + 1) := by
    have := gmin_add_troot hn; omega
  have hpow : 2 ^ (troot m + 1) ≤ 2 ^ (n - (m + 1)) :=
    Nat.pow_le_pow_right (by norm_num) hsum
  have hst := fsSplit_step hmn
  omega

private lemma fsSplit_incr {n m : ℕ} (h1 : gmin n ≤ m) (h2 : m + 1 < n) :
    fsSplit n m ≤ fsSplit n (m + 1) := by
  have hn : 1 ≤ n := by omega
  have htr : troot n ≤ troot m + 1 := by
    have htm := tmod_le_troot n
    have hr : 1 ≤ troot n := troot_pos hn
    have htri : tri (troot n - 1) ≤ gmin n := by dsimp [gmin]; omega
    have hle : troot n - 1 ≤ troot m := (le_troot_iff _ _).mpr (le_trans htri h1)
    omega
  have hsum : n - (m + 1) ≤ troot m + 1 := by
    have := gmin_add_troot hn; omega
  have hpow : 2 ^ (n - (m + 1)) ≤ 2 ^ (troot m + 1) :=
    Nat.pow_le_pow_right (by norm_num) hsum
  have hst := fsSplit_step h2
  omega

private lemma fsSplit_min {n m : ℕ} (h : m < n) :
    fsSplit n (gmin n) ≤ fsSplit n m := by
  rcases le_total (gmin n) m with hle | hle
  · have hup : ∀ d, gmin n + d < n → fsSplit n (gmin n) ≤ fsSplit n (gmin n + d) := by
      intro d
      induction d with
      | zero => intro _; simp
      | succ d ih =>
        intro hlt
        exact le_trans (ih (by omega)) (fsSplit_incr (by omega) (by omega))
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
    exact hup d h
  · have hdn : ∀ d k, k + d = gmin n → fsSplit n (gmin n) ≤ fsSplit n k := by
      intro d
      induction d with
      | zero =>
        intro k hk
        have hkeq : k = gmin n := by omega
        rw [hkeq]
      | succ d ih =>
        intro k hk
        exact le_trans (ih (k + 1) (by omega)) (fsSplit_decr (by omega))
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hle
    exact hdn d m hd.symm

private lemma phi_le_split (a b : ℕ) : phi (a + b) ≤ 2 * phi a + (2 ^ b - 1) := by
  cases b with
  | zero => simp; omega
  | succ b =>
    have hn : 1 ≤ a + (b + 1) := by omega
    rw [phi_gmin hn]
    have h := fsSplit_min (n := a + (b + 1)) (m := a) (by omega)
    simpa [fsSplit] using h

/-! ### Part 2: Bousch's `psi` function on finite sets of natural numbers -/

private def psiAux (l : ℕ) (E : Finset ℕ) : ℤ :=
  ((2 ^ l - 1 : ℕ) : ℤ) + (∑ i ∈ E, ((2 ^ min (troot i) l : ℕ) : ℤ)) - ((l * 2 ^ l : ℕ) : ℤ)

private lemma psiAux_zero (E : Finset ℕ) : psiAux 0 E = (E.card : ℤ) := by
  simp [psiAux]

private lemma psiAux_mono_set {l : ℕ} {E1 E2 : Finset ℕ} (h : E1 ⊆ E2) :
    psiAux l E1 ≤ psiAux l E2 := by
  unfold psiAux
  have hs : (∑ i ∈ E1, ((2 ^ min (troot i) l : ℕ) : ℤ)) ≤
      ∑ i ∈ E2, ((2 ^ min (troot i) l : ℕ) : ℤ) :=
    sum_le_sum_of_subset_of_nonneg h fun i _ _ => Nat.cast_nonneg _
  linarith

private lemma psiAux_step (l : ℕ) (E : Finset ℕ) :
    psiAux (l + 1) E - psiAux l E =
      ((2 ^ l : ℕ) : ℤ) *
        (((E.filter (fun i => l + 1 ≤ troot i)).card : ℤ) - ((l + 1 : ℕ) : ℤ)) := by
  unfold psiAux
  have hsum : (∑ i ∈ E, ((2 ^ min (troot i) (l + 1) : ℕ) : ℤ)) -
      (∑ i ∈ E, ((2 ^ min (troot i) l : ℕ) : ℤ)) =
      ((2 ^ l : ℕ) : ℤ) * ((E.filter (fun i => l + 1 ≤ troot i)).card : ℤ) := by
    rw [← sum_sub_distrib]
    have hterm : ∀ i ∈ E, ((2 ^ min (troot i) (l + 1) : ℕ) : ℤ) -
        ((2 ^ min (troot i) l : ℕ) : ℤ) =
        if l + 1 ≤ troot i then ((2 ^ l : ℕ) : ℤ) else 0 := fun i _ => by
      split_ifs with hi
      · have h1 : min (troot i) (l + 1) = l + 1 := min_eq_right hi
        have h2 : min (troot i) l = l := min_eq_right (by omega)
        rw [h1, h2]
        have hp : 2 ^ (l + 1) = 2 * 2 ^ l := by ring
        rw [hp]; push_cast; ring
      · have hle : troot i ≤ l := by omega
        have h1 : min (troot i) (l + 1) = troot i := min_eq_left (by omega)
        have h2 : min (troot i) l = troot i := min_eq_left hle
        rw [h1, h2, sub_self]
    rw [sum_congr rfl hterm, sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul, mul_comm]
  have hp1 : 1 ≤ 2 ^ l := Nat.one_le_pow _ _ (by norm_num)
  have hp2 : 1 ≤ 2 ^ (l + 1) := Nat.one_le_pow _ _ (by norm_num)
  have hpow : (2 ^ (l + 1) : ℕ) = 2 * 2 ^ l := by ring
  have hc1 : ((2 ^ (l + 1) - 1 : ℕ) : ℤ) = 2 * ((2 ^ l : ℕ) : ℤ) - 1 := by
    rw [Nat.cast_sub hp2, hpow]; push_cast; ring
  have hc2 : ((2 ^ l - 1 : ℕ) : ℤ) = ((2 ^ l : ℕ) : ℤ) - 1 := by
    rw [Nat.cast_sub hp1]; push_cast; ring
  have hc3 : (((l + 1) * 2 ^ (l + 1) : ℕ) : ℤ) =
      2 * (((l : ℤ) + 1) * ((2 ^ l : ℕ) : ℤ)) := by
    rw [hpow]; push_cast; ring
  have hc4 : ((l * 2 ^ l : ℕ) : ℤ) = (l : ℤ) * ((2 ^ l : ℕ) : ℤ) := by push_cast; ring
  have hc5 : ((l + 1 : ℕ) : ℤ) = (l : ℤ) + 1 := by push_cast; ring
  rw [hc1, hc2, hc3, hc4, hc5]
  linarith

private lemma psiAux_nonpos_of_ge {l : ℕ} {E : Finset ℕ} (hl : E.card + 1 ≤ l) :
    psiAux l E ≤ 0 := by
  unfold psiAux
  have hsum : (∑ i ∈ E, ((2 ^ min (troot i) l : ℕ) : ℤ)) ≤
      (E.card : ℤ) * ((2 ^ l : ℕ) : ℤ) := by
    calc (∑ i ∈ E, ((2 ^ min (troot i) l : ℕ) : ℤ))
        ≤ ∑ _i ∈ E, ((2 ^ l : ℕ) : ℤ) := sum_le_sum fun i _ => by
          exact_mod_cast Nat.pow_le_pow_right (by norm_num) (min_le_right _ _)
      _ = (E.card : ℤ) * ((2 ^ l : ℕ) : ℤ) := by rw [sum_const, nsmul_eq_mul]
  have hp1 : 1 ≤ 2 ^ l := Nat.one_le_pow _ _ (by norm_num)
  have hc1 : ((2 ^ l - 1 : ℕ) : ℤ) = ((2 ^ l : ℕ) : ℤ) - 1 := by
    rw [Nat.cast_sub hp1]; push_cast; ring
  have hc2 : ((l * 2 ^ l : ℕ) : ℤ) = (l : ℤ) * ((2 ^ l : ℕ) : ℤ) := by push_cast; ring
  have hlZ : (E.card : ℤ) + 1 ≤ (l : ℤ) := by exact_mod_cast hl
  have h2l : (0 : ℤ) ≤ ((2 ^ l : ℕ) : ℤ) := Nat.cast_nonneg _
  rw [hc1, hc2]
  nlinarith

private def psi (E : Finset ℕ) : ℕ :=
  (range (E.card + 1)).sup (fun l => (psiAux l E).toNat)

private lemma psi_ge_psiAux (E : Finset ℕ) (l : ℕ) : psiAux l E ≤ (psi E : ℤ) := by
  by_cases hl : l < E.card + 1
  · have h1 : (psiAux l E).toNat ≤ psi E :=
      le_sup (f := fun k => (psiAux k E).toNat) (mem_range.mpr hl)
    have h2 : psiAux l E ≤ ((psiAux l E).toNat : ℤ) := Int.self_le_toNat _
    exact le_trans h2 (by exact_mod_cast h1)
  · have hle0 : psiAux l E ≤ 0 := psiAux_nonpos_of_ge (by omega)
    exact le_trans hle0 (Nat.cast_nonneg _)

private lemma exists_psi_eq (E : Finset ℕ) : ∃ l, (psi E : ℤ) = psiAux l E := by
  have hne : (range (E.card + 1)).Nonempty := ⟨0, mem_range.mpr (by omega)⟩
  obtain ⟨l, _, hlmax⟩ := exists_max_image (range (E.card + 1)) (fun k => (psiAux k E).toNat) hne
  have hsup : psi E = (psiAux l E).toNat := by
    apply le_antisymm
    · exact Finset.sup_le fun k hk => hlmax k hk
    · exact le_sup (f := fun k => (psiAux k E).toNat) (by assumption)
  by_cases hpos : 0 ≤ psiAux l E
  · refine ⟨l, ?_⟩
    rw [hsup, Int.toNat_of_nonneg hpos]
  · refine ⟨0, ?_⟩
    have h0 : psi E = 0 := by
      rw [hsup]
      exact Int.toNat_eq_zero.mpr (le_of_not_ge hpos)
    have hge := psi_ge_psiAux E 0
    rw [h0, psiAux_zero] at hge ⊢
    omega

private lemma psi_le_of_psiAux_le {E1 E2 : Finset ℕ}
    (h : ∀ l, psiAux l E1 ≤ psiAux l E2) : psi E1 ≤ psi E2 := by
  obtain ⟨l, hl⟩ := exists_psi_eq E1
  have hZ : (psi E1 : ℤ) ≤ (psi E2 : ℤ) := by
    rw [hl]
    exact le_trans (h l) (psi_ge_psiAux E2 l)
  exact_mod_cast hZ

private lemma psi_mono {E1 E2 : Finset ℕ} (h : E1 ⊆ E2) : psi E1 ≤ psi E2 :=
  psi_le_of_psiAux_le fun _ => psiAux_mono_set h

private lemma psi_empty : psi ∅ = 0 := by
  obtain ⟨l, hl⟩ := exists_psi_eq ∅
  have hle : psiAux l ∅ ≤ 0 := by
    cases l with
    | zero => simp [psiAux]
    | succ l => exact psiAux_nonpos_of_ge (by simp)
  have hZ : (psi ∅ : ℤ) ≤ 0 := by linarith
  omega

private lemma psiAux_range_step (n l : ℕ) :
    psiAux (l + 1) (range n) - psiAux l (range n) =
      ((2 ^ l : ℕ) : ℤ) * (((n - tri (l + 1) : ℕ) : ℤ) - ((l + 1 : ℕ) : ℤ)) := by
  rw [psiAux_step]
  congr 2
  have hfilt : (range n).filter (fun i => l + 1 ≤ troot i) =
      (range n).filter (fun i => tri (l + 1) ≤ i) := by
    ext i; simp only [mem_filter, mem_range, le_troot_iff]
  rw [hfilt]
  have hcard : ((range n).filter (fun i => tri (l + 1) ≤ i)).card = n - tri (l + 1) := by
    have heq : (range n).filter (fun i => tri (l + 1) ≤ i) = range n \ range (tri (l + 1)) := by
      ext i; simp only [mem_filter, mem_sdiff, mem_range, not_lt]
    rw [heq]
    by_cases hle : tri (l + 1) ≤ n
    · rw [card_sdiff_of_subset (range_mono hle), card_range, card_range]
    · have hsub : range n ⊆ range (tri (l + 1)) := range_mono (by omega)
      rw [sdiff_eq_empty_iff_subset.mpr hsub, card_empty]
      omega
  rw [hcard]

private lemma psi_range_eq_psiAux (n : ℕ) :
    (psi (range n) : ℤ) = psiAux (troot n - 1) (range n) := by
  apply le_antisymm
  · obtain ⟨l, hl⟩ := exists_psi_eq (range n)
    rw [hl]
    rcases le_total (troot n - 1) l with hle | hle
    · have hup : ∀ d, psiAux (troot n - 1 + d) (range n) ≤ psiAux (troot n - 1) (range n) := by
        intro d
        induction d with
        | zero => simp
        | succ d ih =>
          have hstep := psiAux_range_step n (troot n - 1 + d)
          have hlt : n < tri ((troot n - 1 + d) + 2) := by
            have : troot n + 1 ≤ troot n - 1 + d + 2 := by omega
            exact lt_of_lt_of_le (lt_tri_troot_succ n) (tri_mono this)
          have htri : tri ((troot n - 1 + d) + 2) =
              tri ((troot n - 1 + d) + 1) + ((troot n - 1 + d) + 1) + 1 := by
            rw [tri_succ]; omega
          have hdiff : (((n - tri ((troot n - 1 + d) + 1) : ℕ) : ℤ) -
              (((troot n - 1 + d) + 1 : ℕ) : ℤ)) ≤ 0 := by omega
          have hnonpos : psiAux (troot n - 1 + d + 1) (range n) ≤
              psiAux (troot n - 1 + d) (range n) := by
            have h2 : (0 : ℤ) ≤ ((2 ^ (troot n - 1 + d) : ℕ) : ℤ) := Nat.cast_nonneg _
            nlinarith
          exact le_trans hnonpos ih
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
      exact hup d
    · have hdn : ∀ d k, k + d = troot n - 1 →
          psiAux k (range n) ≤ psiAux (troot n - 1) (range n) := by
        intro d
        induction d with
        | zero =>
          intro k hk
          have hkeq : k = troot n - 1 := by omega
          rw [hkeq]
        | succ d ih =>
          intro k hk
          have hstep := psiAux_range_step n k
          have hge : tri (k + 2) ≤ n := (le_troot_iff _ _).mp (by omega)
          have htri : tri (k + 2) = tri (k + 1) + (k + 1) + 1 := by rw [tri_succ]; omega
          have hdiff : (0 : ℤ) ≤ (((n - tri (k + 1) : ℕ) : ℤ) - ((k + 1 : ℕ) : ℤ)) := by omega
          have hnonneg : psiAux k (range n) ≤ psiAux (k + 1) (range n) := by
            have h2 : (0 : ℤ) ≤ ((2 ^ k : ℕ) : ℤ) := Nat.cast_nonneg _
            nlinarith
          exact le_trans hnonneg (ih (k + 1) (by omega))
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hle
      exact hdn d l hd.symm
  · exact psi_ge_psiAux (range n) (troot n - 1)

private lemma psi_range_phi (n : ℕ) : 2 * psi (range n) = phi (n + 1) - 1 := by
  cases n with
  | zero => simp [psi_empty, phi_one]
  | succ n =>
    have hn : 1 ≤ n + 1 := by omega
    have hr : 1 ≤ troot (n + 1) := troot_pos hn
    set r := troot (n + 1)
    set l := r - 1
    have hrl : l + 1 = r := Nat.sub_add_cancel hr
    have hsplit : ∑ i ∈ range (n + 1), ((2 ^ min (troot i) l : ℕ) : ℤ) =
        (phi (tri r) : ℤ) + ((tmod (n + 1) : ℕ) : ℤ) * ((2 ^ l : ℕ) : ℤ) := by
      have hle : tri r ≤ n + 1 := tri_troot_le (n + 1)
      have hunion : range (n + 1) = range (tri r) ∪ (range (n + 1) \ range (tri r)) := by
        ext i; simp only [mem_union, mem_range, mem_sdiff]; omega
      have hdisj : Disjoint (range (tri r)) (range (n + 1) \ range (tri r)) :=
        disjoint_sdiff
      rw [hunion, sum_union hdisj]
      have h1 : ∑ i ∈ range (tri r), ((2 ^ min (troot i) l : ℕ) : ℤ) = (phi (tri r) : ℤ) := by
        unfold phi
        rw [Nat.cast_sum]
        refine sum_congr rfl fun i hi => ?_
        have hlt : troot i < r := (troot_lt_iff i r).mpr (mem_range.mp hi)
        rw [min_eq_left (by omega)]
      have h2 : ∑ i ∈ range (n + 1) \ range (tri r), ((2 ^ min (troot i) l : ℕ) : ℤ) =
          ((tmod (n + 1) : ℕ) : ℤ) * ((2 ^ l : ℕ) : ℤ) := by
        have hterm : ∀ i ∈ range (n + 1) \ range (tri r),
            ((2 ^ min (troot i) l : ℕ) : ℤ) = ((2 ^ l : ℕ) : ℤ) := fun i hi => by
          rw [mem_sdiff, mem_range, mem_range, not_lt] at hi
          have hge : r ≤ troot i := (le_troot_iff r i).mpr hi.2
          rw [min_eq_right (by omega)]
        rw [sum_congr rfl hterm, sum_const, card_sdiff_of_subset (range_mono hle), card_range,
          card_range, nsmul_eq_mul]
        rfl
      rw [h1, h2]
    have hpsi := psi_range_eq_psiAux (n + 1)
    change (psi (range (n + 1)) : ℤ) = psiAux l (range (n + 1)) at hpsi
    unfold psiAux at hpsi
    rw [hsplit] at hpsi
    have hphi_tri := phi_tri_add r 0 (by omega)
    simp only [add_zero] at hphi_tri
    have hphi_succ := phi_succ_mod_eq (n + 1)
    have hpow : 2 ^ r = 2 * 2 ^ l := by rw [← hrl]; ring
    have hp1 : 1 ≤ 2 ^ l := Nat.one_le_pow _ _ (by norm_num)
    have hphi_pos : 1 ≤ phi (n + 2) := phi_pos (by omega)
    have hZ : (2 * psi (range (n + 1)) : ℤ) = ((phi (n + 2) - 1 : ℕ) : ℤ) := by
      have h1 : ((2 ^ l - 1 : ℕ) : ℤ) = ((2 ^ l : ℕ) : ℤ) - 1 := by
        rw [Nat.cast_sub hp1]; push_cast; ring
      have h2 : (phi (tri r) : ℤ) + ((2 ^ r : ℕ) : ℤ) = 1 + (r : ℤ) * ((2 ^ r : ℕ) : ℤ) := by
        exact_mod_cast hphi_tri
      have h3 : (phi (n + 2) : ℤ) = 1 + ((r : ℤ) + (tmod (n + 1) : ℤ)) * ((2 ^ r : ℕ) : ℤ) := by
        exact_mod_cast hphi_succ
      have h4 : ((2 ^ r : ℕ) : ℤ) = 2 * ((2 ^ l : ℕ) : ℤ) := by exact_mod_cast hpow
      have h5 : ((l * 2 ^ l : ℕ) : ℤ) = ((r : ℤ) - 1) * ((2 ^ l : ℕ) : ℤ) := by
        have hlr : (l : ℤ) = (r : ℤ) - 1 := by omega
        push_cast; rw [hlr]
      rw [Nat.cast_sub hphi_pos, Nat.cast_one, hpsi, h1, h5]
      rw [h4] at h2 h3
      linear_combination 2 * h2 - h3
    exact_mod_cast hZ

private lemma psi_range_succ (n : ℕ) :
    psi (range (n + 1)) = psi (range n) + 2 ^ (troot (n + 1) - 1) := by
  have h1 := psi_range_phi (n + 1)
  have h2 := psi_range_phi n
  have h3 := phi_succ (n + 1)
  have hr : 1 ≤ troot (n + 1) := troot_pos (by omega)
  have hpow : 2 ^ troot (n + 1) = 2 * 2 ^ (troot (n + 1) - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hr]
    rw [pow_succ, mul_comm]
  have hp : 1 ≤ phi (n + 1) := phi_pos (by omega)
  omega

private lemma psi_range_le_add (a b : ℕ) :
    psi (range (a + b)) ≤ 2 * psi (range a) + 2 ^ (b - 1) := by
  cases b with
  | zero => simp; omega
  | succ b =>
    have h1 := psi_range_phi (a + (b + 1))
    have h2 := psi_range_phi a
    have h3 := phi_le_split (a + 1) (b + 1)
    have hsum : (a + 1) + (b + 1) = a + (b + 1) + 1 := by omega
    rw [hsum] at h3
    have hpow : 2 ^ (b + 1) = 2 * 2 ^ b := by ring
    have hp1 : 1 ≤ phi (a + 1) := phi_pos (by omega)
    have hp2 : 1 ≤ 2 ^ (b + 1) := Nat.one_le_pow _ _ (by norm_num)
    simp only [Nat.add_sub_cancel]
    omega

private lemma psi_range_add_two_ge (n : ℕ) : 2 ^ (troot n + 1) ≤ psi (range (n + 2)) := by
  have h1 := psi_range_phi (n + 2)
  have h2 : phi (tri (troot n) + 3) ≤ phi (n + 3) :=
    phi_mono (by have := tri_troot_le n; omega)
  have ht1 : troot 1 = 1 := (troot_eq_iff 1 1).mpr ⟨by simp [tri], by simp [tri]⟩
  have ht2 : troot 2 = 1 := (troot_eq_iff 2 1).mpr ⟨by simp [tri], by simp [tri]⟩
  have ht3 : troot 3 = 2 := (troot_eq_iff 3 2).mpr ⟨by simp [tri], by simp [tri]⟩
  have h3 : 2 ^ (troot n + 2) + 1 ≤ phi (tri (troot n) + 3) := by
    rcases (show troot n = 0 ∨ troot n = 1 ∨ 2 ≤ troot n by omega) with h | h | h
    · rw [h, tri_zero]
      have hphi3 : phi 3 = 5 := by
        rw [show (3 : ℕ) = 2 + 1 from rfl, phi_succ, show (2 : ℕ) = 1 + 1 from rfl, phi_succ,
          phi_one, ht1, ht2]
        norm_num
      simpa only [zero_add, hphi3] using (show 2 ^ (0 + 2) + 1 ≤ 5 by norm_num)
    · rw [h]
      have htri1 : tri 1 = 1 := rfl
      rw [htri1]
      have hphi4 : phi 4 = 9 := by
        rw [show (4 : ℕ) = 3 + 1 from rfl, phi_succ, show (3 : ℕ) = 2 + 1 from rfl, phi_succ,
          show (2 : ℕ) = 1 + 1 from rfl, phi_succ, phi_one, ht1, ht2, ht3]
        norm_num
      simpa only [show 1 + 3 = 4 from rfl, hphi4] using (show 2 ^ (1 + 2) + 1 ≤ 9 by norm_num)
    · have htri : tri (troot n) + 3 = (tri (troot n) + 2) + 1 := by omega
      rw [htri, phi_succ_mod_eq, troot_tri_add h, tmod_tri_add h]
      have hpow : 2 ^ (troot n + 2) = 4 * 2 ^ troot n := by ring
      nlinarith [Nat.one_le_pow (troot n) 2 (by norm_num)]
  have hpow : 2 ^ (troot n + 2) = 2 * 2 ^ (troot n + 1) := by ring
  have hadd : n + 2 + 1 = n + 3 := by omega
  rw [hadd] at h1
  have hp : 1 ≤ phi (n + 3) := phi_pos (by omega)
  omega

private lemma psi_card_le (E : Finset ℕ) : psi (range E.card) ≤ psi E := by
  apply psi_le_of_psiAux_le
  intro l
  unfold psiAux
  have hsum : (∑ i ∈ range E.card, ((2 ^ min (troot i) l : ℕ) : ℤ)) ≤
      ∑ i ∈ E, ((2 ^ min (troot i) l : ℕ) : ℤ) := by
    let e := E.orderEmbOfFin rfl
    have hcomp : ∑ i ∈ E, ((2 ^ min (troot i) l : ℕ) : ℤ) =
        ∑ k : Fin E.card, ((2 ^ min (troot (e k)) l : ℕ) : ℤ) := by
      symm
      refine sum_nbij (fun k : Fin E.card => e k) (fun k _ => Finset.orderEmbOfFin_mem E rfl k)
        (fun _ _ _ _ h => e.injective h) ?_ (fun _ _ => rfl)
      intro x hx
      have hmem : x ∈ Set.range e := by
        rw [Finset.range_orderEmbOfFin]
        exact hx
      obtain ⟨k, rfl⟩ := hmem
      exact ⟨k, mem_univ k, rfl⟩
    rw [hcomp, ← Fin.sum_univ_eq_sum_range]
    refine sum_le_sum fun k _ => ?_
    have hk_le : k.val ≤ e k := fin_le_strictMono e e.strictMono k
    have htr : troot k.val ≤ troot (e k) := troot_mono hk_le
    exact_mod_cast Nat.pow_le_pow_right (by norm_num) (min_le_min_right l htr)
  linarith

private lemma linear_mul_pow_le (m l : ℕ) : (1 + m - l) * 2 ^ l ≤ 2 ^ m := by
  by_cases hlm : m < l
  · have : 1 + m - l = 0 := by omega
    rw [this, zero_mul]; exact Nat.zero_le _
  · push Not at hlm
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hlm
    have hsub : 1 + (l + d) - l = d + 1 := by omega
    rw [hsub, pow_add, mul_comm (2 ^ l)]
    have hle : d + 1 ≤ 2 ^ d := by
      induction d with
      | zero => norm_num
      | succ d ih => rw [pow_succ]; omega
    exact Nat.mul_le_mul_right _ hle

private lemma psi_le_exp (E : Finset ℕ) : psi E ≤ 2 ^ E.card - 1 := by
  obtain ⟨l, hl⟩ := exists_psi_eq E
  have hbound : psiAux l E ≤ ((2 ^ E.card - 1 : ℕ) : ℤ) := by
    unfold psiAux
    have hsum : (∑ i ∈ E, ((2 ^ min (troot i) l : ℕ) : ℤ)) ≤
        (E.card : ℤ) * ((2 ^ l : ℕ) : ℤ) := by
      calc (∑ i ∈ E, ((2 ^ min (troot i) l : ℕ) : ℤ))
          ≤ ∑ _i ∈ E, ((2 ^ l : ℕ) : ℤ) := sum_le_sum fun i _ => by
            exact_mod_cast Nat.pow_le_pow_right (by norm_num) (min_le_right _ _)
        _ = (E.card : ℤ) * ((2 ^ l : ℕ) : ℤ) := by rw [sum_const, nsmul_eq_mul]
    have hp1 : 1 ≤ 2 ^ l := Nat.one_le_pow _ _ (by norm_num)
    have hp2 : 1 ≤ 2 ^ E.card := Nat.one_le_pow _ _ (by norm_num)
    have hc1 : ((2 ^ l - 1 : ℕ) : ℤ) = ((2 ^ l : ℕ) : ℤ) - 1 := by
      rw [Nat.cast_sub hp1]; push_cast; ring
    have hc2 : ((2 ^ E.card - 1 : ℕ) : ℤ) = ((2 ^ E.card : ℕ) : ℤ) - 1 := by
      rw [Nat.cast_sub hp2]; push_cast; ring
    have hc3 : ((l * 2 ^ l : ℕ) : ℤ) = (l : ℤ) * ((2 ^ l : ℕ) : ℤ) := by push_cast; ring
    rw [hc1, hc2, hc3]
    by_cases hle : l ≤ 1 + E.card
    · have hlin := linear_mul_pow_le E.card l
      have hlinZ : ((1 + (E.card : ℤ) - (l : ℤ)) * ((2 ^ l : ℕ) : ℤ)) ≤ ((2 ^ E.card : ℕ) : ℤ) := by
        have hsub : ((1 + E.card - l : ℕ) : ℤ) = 1 + (E.card : ℤ) - (l : ℤ) := by omega
        rw [← hsub]; exact_mod_cast hlin
      linarith
    · have h2l : (0 : ℤ) ≤ ((2 ^ l : ℕ) : ℤ) := Nat.cast_nonneg _
      have h2m : (0 : ℤ) ≤ ((2 ^ E.card : ℕ) : ℤ) := Nat.cast_nonneg _
      nlinarith
  have hZ : (psi E : ℤ) ≤ ((2 ^ E.card - 1 : ℕ) : ℤ) := by linarith
  exact_mod_cast hZ

private lemma psi_delta {E : Finset ℕ} {s a : ℕ}
    (hcard : (E \ range (tri s)).card ≤ s) (ha : a ∈ E) :
    psi E - psi (E.erase a) ≤ 2 ^ (s - 1) := by
  obtain ⟨l, hl⟩ := exists_psi_eq E
  have hdecr : ∀ k, s ≤ k + 1 → psiAux (k + 1) E ≤ psiAux k E := fun k hk => by
    have hstep := psiAux_step k E
    have hsub : E.filter (fun i => k + 1 ≤ troot i) ⊆ E \ range (tri s) := by
      intro i hi
      rw [mem_filter] at hi
      rw [mem_sdiff, mem_range, not_lt]
      refine ⟨hi.1, le_trans (tri_mono hk) ((le_troot_iff _ _).mp hi.2)⟩
    have hc : (E.filter (fun i => k + 1 ≤ troot i)).card ≤ k + 1 :=
      le_trans (card_le_card hsub) (le_trans hcard hk)
    have h2 : (0 : ℤ) ≤ ((2 ^ k : ℕ) : ℤ) := Nat.cast_nonneg _
    have hdiff : (((E.filter (fun i => k + 1 ≤ troot i)).card : ℤ) - ((k + 1 : ℕ) : ℤ)) ≤ 0 := by
      omega
    nlinarith
  let l1 := min l (s - 1)
  have hl1_eq : (psi E : ℤ) = psiAux l1 E := by
    apply le_antisymm
    · rw [hl]
      by_cases hls : l ≤ s - 1
      · simp [l1, min_eq_left hls]
      · have hmin : l1 = s - 1 := min_eq_right (by omega)
        rw [hmin]
        have hdn : ∀ d, psiAux (s - 1 + d) E ≤ psiAux (s - 1) E := by
          intro d
          induction d with
          | zero => simp
          | succ d ih =>
            have hs1 : s ≤ (s - 1 + d) + 1 := by omega
            exact le_trans (hdecr (s - 1 + d) hs1) ih
        obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (show s - 1 ≤ l by omega)
        rw [hd]
        exact hdn d
    · exact psi_ge_psiAux E l1
  have hdiff_eq : psiAux l1 E - psiAux l1 (E.erase a) = ((2 ^ min (troot a) l1 : ℕ) : ℤ) := by
    unfold psiAux
    rw [← add_sum_erase _ _ ha]
    ring
  have hbound : ((2 ^ min (troot a) l1 : ℕ) : ℤ) ≤ ((2 ^ (s - 1) : ℕ) : ℤ) := by
    have hle : min (troot a) l1 ≤ s - 1 := le_trans (min_le_right _ _) (min_le_right _ _)
    exact_mod_cast Nat.pow_le_pow_right (by norm_num) hle
  have hge := psi_ge_psiAux (E.erase a) l1
  have hZ : (psi E : ℤ) ≤ (psi (E.erase a) : ℤ) + ((2 ^ (s - 1) : ℕ) : ℤ) := by linarith
  have hN : psi E ≤ psi (E.erase a) + 2 ^ (s - 1) := by exact_mod_cast hZ
  exact Nat.sub_le_of_le_add (by rw [add_comm]; exact hN)

private lemma psi_add {n s : ℕ} {E1 E2 : Finset ℕ}
    (h1 : E1 ⊆ range n) (h2 : tri (s - 1) ≤ n) (h3 : E2.card ≤ s) :
    psi (E1 ∪ E2) - psi E1 ≤ psi (range (n + s)) - psi (range n) := by
  induction s generalizing E2 with
  | zero =>
    have hE2 : E2 = ∅ := card_eq_zero.mp (by omega)
    subst hE2; simp
  | succ s ih =>
    by_cases hE2 : E2 = ∅
    · subst hE2; simp
    · obtain ⟨x, hx⟩ := nonempty_iff_ne_empty.mpr hE2
      let E3 := E2.erase x
      have hE3_card : E3.card ≤ s := by
        have := card_erase_of_mem hx
        dsimp [E3]; omega
      have h2' : tri (s - 1) ≤ n := le_trans (tri_mono (by omega)) h2
      have hih := ih h2' hE3_card
      have hstep : psi (E1 ∪ E2) - psi (E1 ∪ E3) ≤ 2 ^ (troot (n + s + 1) - 1) := by
        by_cases hx1 : x ∈ E1
        · have heq : E1 ∪ E2 = E1 ∪ E3 := by
            ext i; simp only [mem_union, E3, mem_erase]
            by_cases hix : i = x
            · subst hix; simp [hx1]
            · simp [hix]
          rw [heq, Nat.sub_self]; exact Nat.zero_le _
        · have heq : (E1 ∪ E2).erase x = E1 ∪ E3 := by
            ext i; simp only [mem_erase, mem_union, E3]
            by_cases hix : i = x
            · subst hix; simp [hx1]
            · simp [hix]
          rw [← heq]
          apply psi_delta _ (mem_union_right _ hx)
          set g := troot (n + s + 1)
          have hsub : (E1 ∪ E2) \ range (tri g) ⊆ E2 ∪ (range n \ range (tri g)) := by
            intro i hi
            rw [mem_sdiff, mem_union] at hi
            rw [mem_union, mem_sdiff]
            rcases hi.1 with hi1 | hi2
            · exact Or.inr ⟨h1 hi1, hi.2⟩
            · exact Or.inl hi2
          have hc1 : ((E1 ∪ E2) \ range (tri g)).card ≤
              E2.card + (range n \ range (tri g)).card :=
            le_trans (card_le_card hsub) (card_union_le _ _)
          have hc2 : (range n \ range (tri g)).card = n - tri g := by
            by_cases hgn : tri g ≤ n
            · rw [card_sdiff_of_subset (range_mono hgn), card_range, card_range]
            · rw [sdiff_eq_empty_iff_subset.mpr (range_mono (by omega)), card_empty]; omega
          have hlt : n + s + 1 < tri (g + 1) := lt_tri_troot_succ (n + s + 1)
          rw [tri_succ] at hlt
          have hgs : s + 1 ≤ g := by
            have h2s : tri s ≤ n := by simpa only [Nat.add_sub_cancel] using h2
            have htri_s : tri (s + 1) ≤ n + s + 1 := by rw [tri_succ]; omega
            exact (le_troot_iff _ _).mpr htri_s
          omega
      have hsucc : psi (range (n + (s + 1))) =
          psi (range (n + s)) + 2 ^ (troot (n + s + 1) - 1) := by
        have heq : n + (s + 1) = (n + s) + 1 := by omega
        rw [heq, psi_range_succ]
      have hmono : psi (range n) ≤ psi (range (n + s)) := psi_mono (range_mono (by omega))
      omega

private lemma psi_union_bound (E1 E2 : Finset ℕ) :
    phi ((E1 ∪ E2).card + 3) ≤ 4 * (psi E1 + psi E2) + 5 := by
  set N := (E1 ∪ E2).card
  set m := troot (N + 3)
  set p := tmod (N + 3)
  set l := m - 2
  have hm2 : 2 ≤ m := (le_troot_iff 2 (N + 3)).mpr (by simp [tri])
  have hml : l + 2 = m := Nat.sub_add_cancel hm2
  have hN_ge : tri l ≤ N := by
    have hsum : tri m + p = N + 3 := tri_troot_add_tmod (N + 3)
    have ht1 := tri_succ l
    have ht2 := tri_succ (l + 1)
    rw [show l + 1 + 1 = m by omega] at ht2
    omega
  have hsum_ineq : psiAux l ∅ + psiAux l (range N) ≤ psiAux l E1 + psiAux l E2 := by
    have hiu : psiAux l (E1 ∩ E2) + psiAux l (E1 ∪ E2) = psiAux l E1 + psiAux l E2 := by
      unfold psiAux
      have h := sum_union_inter (s₁ := E1) (s₂ := E2)
        (f := fun i => ((2 ^ min (troot i) l : ℕ) : ℤ))
      linarith
    have h1 : psiAux l ∅ ≤ psiAux l (E1 ∩ E2) := psiAux_mono_set (empty_subset _)
    have h2 : psiAux l (range N) ≤ psiAux l (E1 ∪ E2) := by
      unfold psiAux
      have hcard_eq : (E1 ∪ E2).card = N := rfl
      let e := (E1 ∪ E2).orderEmbOfFin hcard_eq
      have hcomp : ∑ i ∈ E1 ∪ E2, ((2 ^ min (troot i) l : ℕ) : ℤ) =
          ∑ k : Fin N, ((2 ^ min (troot (e k)) l : ℕ) : ℤ) := by
        symm
        refine sum_nbij (fun k : Fin N => e k)
          (fun k _ => Finset.orderEmbOfFin_mem (E1 ∪ E2) hcard_eq k)
          (fun _ _ _ _ h => e.injective h) ?_ (fun _ _ => rfl)
        intro x hx
        have hmem : x ∈ Set.range e := by rw [Finset.range_orderEmbOfFin]; exact hx
        obtain ⟨k, rfl⟩ := hmem
        exact ⟨k, mem_univ k, rfl⟩
      have hsum_le : (∑ i ∈ range N, ((2 ^ min (troot i) l : ℕ) : ℤ)) ≤
          ∑ i ∈ E1 ∪ E2, ((2 ^ min (troot i) l : ℕ) : ℤ) := by
        rw [hcomp, ← Fin.sum_univ_eq_sum_range]
        refine sum_le_sum fun k _ => ?_
        have hk_le : k.val ≤ e k := fin_le_strictMono e e.strictMono k
        exact_mod_cast Nat.pow_le_pow_right (by norm_num) (min_le_min_right l (troot_mono hk_le))
      linarith
    linarith
  have h1 := psi_ge_psiAux E1 l
  have h2 := psi_ge_psiAux E2 l
  -- Compute 4 * (psiAux l ∅ + psiAux l (range N)) + 5 = phi (N + 3)
  have hsplit : ∑ i ∈ range N, ((2 ^ min (troot i) l : ℕ) : ℤ) =
      (phi (tri l) : ℤ) + ((N - tri l : ℕ) : ℤ) * ((2 ^ l : ℕ) : ℤ) := by
    have hunion : range N = range (tri l) ∪ (range N \ range (tri l)) := by
      ext i; simp only [mem_union, mem_range, mem_sdiff]; omega
    rw [hunion, sum_union disjoint_sdiff]
    have ha : ∑ i ∈ range (tri l), ((2 ^ min (troot i) l : ℕ) : ℤ) = (phi (tri l) : ℤ) := by
      unfold phi; rw [Nat.cast_sum]
      refine sum_congr rfl fun i hi => ?_
      have hlt : troot i < l := (troot_lt_iff i l).mpr (mem_range.mp hi)
      rw [min_eq_left (by omega)]
    have hb : ∑ i ∈ range N \ range (tri l), ((2 ^ min (troot i) l : ℕ) : ℤ) =
        ((N - tri l : ℕ) : ℤ) * ((2 ^ l : ℕ) : ℤ) := by
      have hterm : ∀ i ∈ range N \ range (tri l),
          ((2 ^ min (troot i) l : ℕ) : ℤ) = ((2 ^ l : ℕ) : ℤ) := fun i hi => by
        rw [mem_sdiff, mem_range, mem_range, not_lt] at hi
        rw [min_eq_right ((le_troot_iff l i).mpr hi.2)]
      rw [sum_congr rfl hterm, sum_const, card_sdiff_of_subset (range_mono hN_ge), card_range,
        card_range, nsmul_eq_mul]
    rw [ha, hb]
  have hphi_l := phi_tri_add l 0 (by omega)
  simp only [add_zero] at hphi_l
  have hphi_N3 := phi_mod_eq (N + 3)
  have hpow : 2 ^ m = 4 * 2 ^ l := by rw [← hml]; ring
  have hp1 : 1 ≤ 2 ^ l := Nat.one_le_pow _ _ (by norm_num)
  have hN_sub : N - tri l = 2 * l + p := by
    have hsum : tri m + p = N + 3 := tri_troot_add_tmod (N + 3)
    have ht1 := tri_succ l
    have ht2 := tri_succ (l + 1)
    rw [show l + 1 + 1 = m by omega] at ht2
    omega
  have hexact : (phi (N + 3) : ℤ) = 4 * (psiAux l ∅ + psiAux l (range N)) + 5 := by
    unfold psiAux
    rw [sum_empty, hsplit, hN_sub]
    have hc1 : ((2 ^ l - 1 : ℕ) : ℤ) = ((2 ^ l : ℕ) : ℤ) - 1 := by
      rw [Nat.cast_sub hp1]; push_cast; ring
    have hc2 : (phi (tri l) : ℤ) + ((2 ^ l : ℕ) : ℤ) = 1 + (l : ℤ) * ((2 ^ l : ℕ) : ℤ) := by
      exact_mod_cast hphi_l
    have hc3 : (phi (N + 3) : ℤ) + ((2 ^ m : ℕ) : ℤ) =
        1 + ((m : ℤ) + (p : ℤ)) * ((2 ^ m : ℕ) : ℤ) := by
      exact_mod_cast hphi_N3
    have hc4 : ((2 ^ m : ℕ) : ℤ) = 4 * ((2 ^ l : ℕ) : ℤ) := by exact_mod_cast hpow
    have hc5 : ((l * 2 ^ l : ℕ) : ℤ) = (l : ℤ) * ((2 ^ l : ℕ) : ℤ) := by push_cast; ring
    have hc6 : (m : ℤ) = (l : ℤ) + 2 := by omega
    have hc7 : ((2 * l + p : ℕ) : ℤ) = 2 * (l : ℤ) + (p : ℤ) := by push_cast; ring
    rw [hc1, hc5, hc7]
    rw [hc4, hc6] at hc3
    linear_combination hc3 - 4 * hc2
  have hZ : (phi (N + 3) : ℤ) ≤ 4 * ((psi E1 : ℤ) + (psi E2 : ℤ)) + 5 := by linarith
  exact_mod_cast hZ

/-! ### Part 3: Paths, restrictions, disjoint step counting, and 3-peg bounds -/

private def Valid (p n : ℕ) (s : Fin n → ℕ) : Prop := ∀ e, s e < p

private def Path (p n m : ℕ) (u v : Fin n → ℕ) : Prop :=
  ∃ f : Fin (m + 1) → (Fin n → ℕ), f 0 = u ∧ f (Fin.last m) = v ∧
    ∀ i : Fin m, Move p n (f i.castSucc) (f i.succ)

private lemma move_symm {p n : ℕ} {s t : Fin n → ℕ} (hs : Valid p n s) (h : Move p n s t) :
    Move p n t s := by
  rcases h with ⟨_, d, hne, hother, htop⟩
  refine ⟨hs, d, hne.symm, fun e he => (hother e he).symm, fun e hed => ?_⟩
  have heq : t e = s e := hother e (ne_of_lt hed)
  rw [heq]
  exact ⟨(htop e hed).2, (htop e hed).1⟩

private lemma path_valid {p n m : ℕ} {f : Fin (m + 1) → (Fin n → ℕ)}
    (hu : Valid p n (f 0)) (hf : ∀ i : Fin m, Move p n (f i.castSucc) (f i.succ)) :
    ∀ t : Fin (m + 1), Valid p n (f t) := by
  intro t
  rcases t with ⟨k, hk⟩
  cases k with
  | zero => exact hu
  | succ k => exact (hf ⟨k, by omega⟩).1

private lemma path_refl {p n : ℕ} (u : Fin n → ℕ) : Path p n 0 u u :=
  ⟨fun _ => u, rfl, rfl, fun i => Fin.elim0 i⟩

private lemma path_single {p n : ℕ} {u v : Fin n → ℕ} (h : Move p n u v) : Path p n 1 u v := by
  refine ⟨fun t => if t.val = 0 then u else v, by simp, by simp, fun i => ?_⟩
  have hi : i = 0 := Fin.ext (by omega)
  subst hi
  simpa using h

private lemma path_symm {p n m : ℕ} {u v : Fin n → ℕ} (hu : Valid p n u)
    (h : Path p n m u v) : Path p n m v u := by
  rcases h with ⟨f, h0, hlast, hf⟩
  have hval : ∀ t : Fin (m + 1), Valid p n (f t) := path_valid (by rwa [h0]) hf
  refine ⟨fun t => f t.rev, by simp [hlast], by simp [h0], fun i => ?_⟩
  dsimp only
  let j : Fin m := ⟨m - 1 - i.val, by omega⟩
  have h1 : i.castSucc.rev = j.succ := Fin.ext (by simp [Fin.rev, j]; omega)
  have h2 : i.succ.rev = j.castSucc := Fin.ext (by simp [Fin.rev, j]; omega)
  rw [h1, h2]
  exact move_symm (hval j.castSucc) (hf j)

private lemma path_trans {p n m1 m2 : ℕ} {u w v : Fin n → ℕ}
    (h1 : Path p n m1 u w) (h2 : Path p n m2 w v) : Path p n (m1 + m2) u v := by
  rcases h1 with ⟨f1, h10, h1l, hf1⟩
  rcases h2 with ⟨f2, h20, h2l, hf2⟩
  let f : Fin (m1 + m2 + 1) → (Fin n → ℕ) := fun t =>
    if ht : t.val ≤ m1 then f1 ⟨t.val, by omega⟩ else f2 ⟨t.val - m1, by omega⟩
  refine ⟨f, by simp [f, h10], ?_, fun i => ?_⟩
  · dsimp [f]
    split_ifs with hle
    · have hm2 : m2 = 0 := by omega
      subst hm2
      rw [show (⟨m1 + 0, by omega⟩ : Fin (m1 + 1)) = Fin.last m1 from Fin.ext (by simp),
        h1l, ← h20]
      exact h2l
    · rw [show (⟨m1 + m2 - m1, by omega⟩ : Fin (m2 + 1)) = Fin.last m2 from
        Fin.ext (by simp)]
      exact h2l
  · dsimp [f]
    by_cases hi1 : i.val + 1 ≤ m1
    · have hi0 : i.val ≤ m1 := by omega
      simp only [hi0, hi1, dite_true]
      exact hf1 ⟨i.val, by omega⟩
    · by_cases hi0 : i.val ≤ m1
      · have heq : i.val = m1 := by omega
        simp only [hi0, hi1, dite_true, dite_false]
        have hleft : f1 ⟨i.val, by omega⟩ = f2 0 := by
          have : (⟨i.val, by omega⟩ : Fin (m1 + 1)) = Fin.last m1 := Fin.ext heq
          rw [this, h1l, h20]
        rw [hleft]
        have hright : (⟨i.val + 1 - m1, by omega⟩ : Fin (m2 + 1)) =
            (⟨0, by omega⟩ : Fin m2).succ := Fin.ext (by simp; omega)
        rw [hright]
        exact hf2 ⟨0, by omega⟩
      · simp only [hi0, hi1, dite_false]
        have hlt : i.val - m1 < m2 := by omega
        have h1' : (⟨i.val - m1, by omega⟩ : Fin (m2 + 1)) =
            (⟨i.val - m1, hlt⟩ : Fin m2).castSucc := Fin.ext rfl
        have h2' : (⟨i.val + 1 - m1, by omega⟩ : Fin (m2 + 1)) =
            (⟨i.val - m1, hlt⟩ : Fin m2).succ := Fin.ext (by simp; omega)
        rw [h1', h2']
        exact hf2 ⟨i.val - m1, hlt⟩

private noncomputable def movedDisk {p n m : ℕ} {f : Fin (m + 1) → (Fin n → ℕ)}
    (hf : ∀ i : Fin m, Move p n (f i.castSucc) (f i.succ)) (i : Fin m) : Fin n :=
  Classical.choose (hf i).2

private lemma movedDisk_spec {p n m : ℕ} {f : Fin (m + 1) → (Fin n → ℕ)}
    (hf : ∀ i : Fin m, Move p n (f i.castSucc) (f i.succ)) (i : Fin m) :
    let d := movedDisk hf i
    f i.succ d ≠ f i.castSucc d ∧
    (∀ e, e ≠ d → f i.succ e = f i.castSucc e) ∧
    (∀ e, e < d → f i.castSucc e ≠ f i.castSucc d ∧ f i.castSucc e ≠ f i.succ d) :=
  Classical.choose_spec (hf i).2

private lemma movedDisk_eq_of_ne {p n m : ℕ} {f : Fin (m + 1) → (Fin n → ℕ)}
    (hf : ∀ i : Fin m, Move p n (f i.castSucc) (f i.succ)) (i : Fin m) {d : Fin n}
    (hne : f i.succ d ≠ f i.castSucc d) : movedDisk hf i = d := by
  by_contra h
  exact hne ((movedDisk_spec hf i).2.1 d (Ne.symm h))

private lemma move_avoids_below {p n : ℕ} {s t : Fin n → ℕ} {d : Fin n}
    (h : Move p n s t) (hne : t d ≠ s d) {e : Fin n} (hed : e < d) :
    s e ≠ s d ∧ s e ≠ t d ∧ t e ≠ s d ∧ t e ≠ t d := by
  rcases h with ⟨_, d', hne', hother, htop⟩
  have hdd' : d = d' := by
    by_contra hne0
    exact hne (hother d hne0)
  subst hdd'
  have hte : t e = s e := hother e (ne_of_lt hed)
  have ht := htop e hed
  exact ⟨ht.1, ht.2, by rw [hte]; exact ht.1, by rw [hte]; exact ht.2⟩

private noncomputable def activeSteps {p n m : ℕ} {f : Fin (m + 1) → (Fin n → ℕ)}
    (hf : ∀ i : Fin m, Move p n (f i.castSucc) (f i.succ)) (S : Finset (Fin n)) :
    Finset (Fin m) :=
  univ.filter fun i : Fin m => movedDisk hf i ∈ S

private lemma path_restrict_emb_relabel {p q n r m : ℕ}
    {f : Fin (m + 1) → (Fin n → ℕ)}
    (hf : ∀ i : Fin m, Move p n (f i.castSucc) (f i.succ))
    (g : Fin r → Fin n) (hg : StrictMono g)
    (relabel : ℕ → ℕ)
    (hrel_lt : ∀ t : Fin (m + 1), ∀ j : Fin r, relabel (f t (g j)) < q)
    (hrel_inj : ∀ t1 t2 : Fin (m + 1), ∀ j1 j2 : Fin r,
      relabel (f t1 (g j1)) = relabel (f t2 (g j2)) → f t1 (g j1) = f t2 (g j2)) :
    Path q r (activeSteps hf (univ.image g)).card
      (fun j => relabel (f 0 (g j))) (fun j => relabel (f (Fin.last m) (g j))) := by
  induction m with
  | zero =>
    have h0 : (activeSteps hf (univ.image g)).card = 0 := by simp [activeSteps]
    rw [h0]
    exact path_refl _
  | succ m ih =>
    let f' : Fin (m + 1) → (Fin n → ℕ) := fun t => f t.castSucc
    have hf' : ∀ i : Fin m, Move p n (f' i.castSucc) (f' i.succ) := fun i => hf i.castSucc
    have hih := ih hf' (fun t j => hrel_lt t.castSucc j)
      (fun t1 t2 j1 j2 h => hrel_inj t1.castSucc t2.castSucc j1 j2 h)
    have hmd_eq : ∀ i : Fin m, movedDisk hf' i = movedDisk hf i.castSucc := fun i =>
      movedDisk_eq_of_ne hf' i (movedDisk_spec hf i.castSucc).1 |>.symm
    let A := activeSteps hf (univ.image g)
    let A' := activeSteps hf' (univ.image g)
    have hsplit : A = A'.map Fin.castSuccEmb ∪
        if movedDisk hf (Fin.last m) ∈ univ.image g then {Fin.last m} else ∅ := by
      ext i
      simp only [A, A', activeSteps, mem_union, mem_map, mem_filter, mem_univ, true_and,
        Fin.coe_castSuccEmb]
      by_cases hi : i = Fin.last m
      · subst hi
        split_ifs with hmem
        · simp [hmem]
        · simp [hmem]
      · have hilt : i.val < m := lt_of_le_of_ne (Nat.lt_succ_iff.mp i.isLt)
          (fun h => hi (Fin.ext h))
        let j : Fin m := ⟨i.val, hilt⟩
        have hij : i = j.castSucc := Fin.ext rfl
        rw [hij]
        split_ifs with hmem
        · simp [Fin.castSucc_ne_last, hmd_eq]
        · simp [hmd_eq]
    by_cases hlast : movedDisk hf (Fin.last m) ∈ univ.image g
    · have hdisj : Disjoint (A'.map Fin.castSuccEmb) {Fin.last m} := by
        rw [disjoint_singleton_right, mem_map]
        rintro ⟨j, _, hj⟩
        exact Fin.castSucc_ne_last j hj
      have hcard : A.card = A'.card + 1 := by
        rw [hsplit]
        simp only [hlast, ite_true]
        rw [card_union_of_disjoint hdisj, card_map, card_singleton]
      rw [hcard]
      refine path_trans hih (path_single ?_)
      obtain ⟨j, _, hj⟩ := mem_image.mp hlast
      have hspec := movedDisk_spec hf (Fin.last m)
      rw [← hj] at hspec
      refine ⟨fun e => hrel_lt (Fin.last (m + 1)) e, j, ?_, ?_, ?_⟩
      · intro heq
        exact hspec.1 (hrel_inj (Fin.last (m + 1)) (Fin.last m).castSucc j j heq)
      · intro e he
        have hne : g e ≠ g j := fun h => he (hg.injective h)
        exact congrArg relabel (hspec.2.1 (g e) hne)
      · intro e hej
        have hlt : g e < g j := hg hej
        have htop := hspec.2.2 (g e) hlt
        exact ⟨fun h => htop.1 (hrel_inj (Fin.last m).castSucc (Fin.last m).castSucc e j h),
          fun h => htop.2 (hrel_inj (Fin.last m).castSucc (Fin.last (m + 1)) e j h)⟩
    · have hcard : A.card = A'.card := by
        rw [hsplit]
        simp only [hlast, ite_false, union_empty, card_map]
      rw [hcard]
      have hsame : (fun j => relabel (f (Fin.last (m + 1)) (g j))) =
          (fun j => relabel (f' (Fin.last m) (g j))) := by
        funext j
        have hne : g j ≠ movedDisk hf (Fin.last m) :=
          fun h => hlast (mem_image.mpr ⟨j, mem_univ j, h⟩)
        exact congrArg relabel ((movedDisk_spec hf (Fin.last m)).2.1 (g j) hne)
      rw [hsame]
      exact hih

private lemma path_restrict_emb {p n r m : ℕ} {f : Fin (m + 1) → (Fin n → ℕ)}
    (hu : Valid p n (f 0))
    (hf : ∀ i : Fin m, Move p n (f i.castSucc) (f i.succ))
    (g : Fin r → Fin n) (hg : StrictMono g) :
    Path p r (activeSteps hf (univ.image g)).card (fun j => f 0 (g j))
      (fun j => f (Fin.last m) (g j)) :=
  path_restrict_emb_relabel hf g hg id (fun t j => path_valid hu hf t (g j)) (fun _ _ _ _ h => h)

private lemma path_restrict_3peg {n r m : ℕ} {f : Fin (m + 1) → (Fin n → ℕ)}
    (hu : Valid 4 n (f 0))
    (hf : ∀ i : Fin m, Move 4 n (f i.castSucc) (f i.succ))
    (g : Fin r → Fin n) (hg : StrictMono g) (forb : ℕ) (hforb : forb < 4)
    (havoid : ∀ t : Fin (m + 1), ∀ j : Fin r, f t (g j) ≠ forb) :
    let relabel : ℕ → ℕ := fun x => if x < forb then x else x - 1
    Path 3 r (activeSteps hf (univ.image g)).card
      (fun j => relabel (f 0 (g j))) (fun j => relabel (f (Fin.last m) (g j))) := by
  intro relabel
  have hval := path_valid hu hf
  refine path_restrict_emb_relabel hf g hg relabel ?_ ?_
  · intro t j
    have hlt := hval t (g j)
    have hne := havoid t j
    dsimp [relabel]; split_ifs <;> omega
  · intro t1 t2 j1 j2 heq
    have h1 := havoid t1 j1
    have h2 := havoid t2 j2
    dsimp [relabel] at heq
    split_ifs at heq <;> omega

private def slicePath {n m : ℕ} (f : Fin (m + 1) → (Fin n → ℕ)) (a b : ℕ)
    (hab : a ≤ b) (hb : b ≤ m) :
    Fin (b - a + 1) → (Fin n → ℕ) :=
  fun t => f ⟨a + t.val, by omega⟩

private lemma slicePath_moves {p n m : ℕ} {f : Fin (m + 1) → (Fin n → ℕ)}
    (hf : ∀ i : Fin m, Move p n (f i.castSucc) (f i.succ))
    {a b : ℕ} (hab : a ≤ b) (hb : b ≤ m) :
    ∀ i : Fin (b - a),
      Move p n (slicePath f a b hab hb i.castSucc) (slicePath f a b hab hb i.succ) := by
  intro i
  dsimp only [slicePath, Fin.val_castSucc, Fin.val_succ]
  have h1 : (⟨a + i.val, by omega⟩ : Fin (m + 1)) =
      (⟨a + i.val, by omega⟩ : Fin m).castSucc := Fin.ext rfl
  have h2 : (⟨a + (i.val + 1), by omega⟩ : Fin (m + 1)) =
      (⟨a + i.val, by omega⟩ : Fin m).succ := Fin.ext (by simp; omega)
  rw [h1, h2]
  exact hf ⟨a + i.val, by omega⟩

private lemma activeSteps_slice_add_le {p n m : ℕ} {f : Fin (m + 1) → (Fin n → ℕ)}
    (hf : ∀ i : Fin m, Move p n (f i.castSucc) (f i.succ))
    {a b c d : ℕ} (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) (hd : d ≤ m)
    (S : Finset (Fin n)) :
    (activeSteps (slicePath_moves hf hab (le_trans hbc (le_trans hcd hd))) S).card +
      (activeSteps (slicePath_moves hf hcd hd) S).card ≤
      (activeSteps hf S).card := by
  let g1 : Fin (b - a) ↪ Fin m := ⟨fun i => ⟨a + i.val, by omega⟩, fun i j h => by
    have := congrArg Fin.val h; exact Fin.ext (by dsimp at this; omega)⟩
  let g2 : Fin (d - c) ↪ Fin m := ⟨fun i => ⟨c + i.val, by omega⟩, fun i j h => by
    have := congrArg Fin.val h; exact Fin.ext (by dsimp at this; omega)⟩
  let hf1 := slicePath_moves hf hab (le_trans hbc (le_trans hcd hd))
  let hf2 := slicePath_moves hf hcd hd
  let A1 := activeSteps hf1 S
  let A2 := activeSteps hf2 S
  have hsub1 : A1.map g1 ⊆ activeSteps hf S := by
    intro idx hidx
    obtain ⟨i, hi, rfl⟩ := mem_map.mp hidx
    dsimp [A1, activeSteps] at hi ⊢
    rw [mem_filter] at hi ⊢
    refine ⟨mem_univ _, ?_⟩
    have hmd : movedDisk hf (g1 i) = movedDisk hf1 i := by
      apply movedDisk_eq_of_ne
      have h1 : f (g1 i).succ = slicePath f a b hab (le_trans hbc (le_trans hcd hd)) i.succ := by
        dsimp [slicePath, g1]; congr 1
      have h2 : f (g1 i).castSucc =
          slicePath f a b hab (le_trans hbc (le_trans hcd hd)) i.castSucc := by
        dsimp [slicePath, g1]; congr 1
      rw [h1, h2]; exact (movedDisk_spec hf1 i).1
    rw [hmd]; exact hi.2
  have hsub2 : A2.map g2 ⊆ activeSteps hf S := by
    intro idx hidx
    obtain ⟨i, hi, rfl⟩ := mem_map.mp hidx
    dsimp [A2, activeSteps] at hi ⊢
    rw [mem_filter] at hi ⊢
    refine ⟨mem_univ _, ?_⟩
    have hmd : movedDisk hf (g2 i) = movedDisk hf2 i := by
      apply movedDisk_eq_of_ne
      have h1 : f (g2 i).succ = slicePath f c d hcd hd i.succ := by
        dsimp [slicePath, g2]; congr 1
      have h2 : f (g2 i).castSucc = slicePath f c d hcd hd i.castSucc := by
        dsimp [slicePath, g2]; congr 1
      rw [h1, h2]; exact (movedDisk_spec hf2 i).1
    rw [hmd]; exact hi.2
  have hdisj : Disjoint (A1.map g1) (A2.map g2) := by
    rw [disjoint_left]
    intro idx h1 h2
    obtain ⟨i1, _, rfl⟩ := mem_map.mp h1
    obtain ⟨i2, _, heq⟩ := mem_map.mp h2
    have hv := congrArg Fin.val heq
    have hi1 := i1.isLt
    change c + i2.val = a + i1.val at hv
    omega
  calc A1.card + A2.card = (A1.map g1).card + (A2.map g2).card := by rw [card_map, card_map]
    _ = (A1.map g1 ∪ A2.map g2).card := (card_union_of_disjoint hdisj).symm
    _ ≤ (activeSteps hf S).card := card_le_card (union_subset hsub1 hsub2)

private lemma activeSteps_disjoint {p n m : ℕ} {f : Fin (m + 1) → (Fin n → ℕ)}
    (hf : ∀ i : Fin m, Move p n (f i.castSucc) (f i.succ)) {S1 S2 : Finset (Fin n)}
    (h : Disjoint S1 S2) : Disjoint (activeSteps hf S1) (activeSteps hf S2) := by
  rw [disjoint_left]
  intro i hi1 hi2
  dsimp [activeSteps] at hi1 hi2
  rw [mem_filter] at hi1 hi2
  exact disjoint_left.mp h hi1.2 hi2.2

private lemma activeSteps_le_len {p n m : ℕ} {f : Fin (m + 1) → (Fin n → ℕ)}
    (hf : ∀ i : Fin m, Move p n (f i.castSucc) (f i.succ)) (S : Finset (Fin n)) :
    (activeSteps hf S).card ≤ m := by
  calc (activeSteps hf S).card ≤ (univ : Finset (Fin m)).card := card_le_card (subset_univ _)
    _ = m := by simp

private lemma activeSteps_mono {p n m : ℕ} {f : Fin (m + 1) → (Fin n → ℕ)}
    (hf : ∀ i : Fin m, Move p n (f i.castSucc) (f i.succ)) {S1 S2 : Finset (Fin n)}
    (h : S1 ⊆ S2) : activeSteps hf S1 ⊆ activeSteps hf S2 := fun _ hi => by
  dsimp [activeSteps] at hi ⊢
  rw [mem_filter] at hi ⊢
  exact ⟨mem_univ _, h hi.2⟩

/-! ### Classical 3-peg Tower of Hanoi exact bounds -/

private lemma exists_first_exit {n m : ℕ} (f : Fin (m + 1) → (Fin n → ℕ))
    (d : Fin n) (p0 : ℕ) (h0 : f 0 d = p0) (hlast : f (Fin.last m) d ≠ p0) :
    ∃ t : Fin m, (∀ k : Fin (m + 1), k.val ≤ t.val → f k d = p0) ∧ f t.succ d ≠ p0 := by
  have hex : ∃ k : ℕ, ∃ hk : k < m + 1, f ⟨k, hk⟩ d ≠ p0 := ⟨m, by omega, hlast⟩
  classical
  let k0 := Nat.find hex
  have hk0_spec := Nat.find_spec hex
  obtain ⟨hk0_lt, hk0_ne⟩ := hk0_spec
  have hk0_pos : 0 < k0 := by
    by_contra h
    have hz : k0 = 0 := by omega
    have : f 0 d ≠ p0 := by convert hk0_ne using 2; exact Fin.ext hz.symm
    exact this h0
  refine ⟨⟨k0 - 1, by omega⟩, fun k hk => ?_, ?_⟩
  · by_contra hne
    have hlt : k.val < k0 := by dsimp at hk; omega
    exact Nat.find_min hex hlt ⟨k.isLt, hne⟩
  · have heq : (⟨k0 - 1, by omega⟩ : Fin m).succ = ⟨k0, hk0_lt⟩ := Fin.ext (by simp; omega)
    rw [heq]
    exact hk0_ne

private lemma exists_last_not {n m : ℕ} (f : Fin (m + 1) → (Fin n → ℕ))
    (d : Fin n) (p2 : ℕ) (h0 : f 0 d ≠ p2) (hlast : f (Fin.last m) d = p2) :
    ∃ t : Fin m, f t.castSucc d ≠ p2 ∧ ∀ k : Fin (m + 1), t.val + 1 ≤ k.val → f k d = p2 := by
  let g : Fin (m + 1) → (Fin n → ℕ) := fun k => f k.rev
  obtain ⟨t', ht'1, ht'2⟩ := exists_first_exit g d p2 (by simp [g, hlast]) (by simp [g, h0])
  refine ⟨⟨m - 1 - t'.val, by omega⟩, ?_, ?_⟩
  · have heq : (⟨m - 1 - t'.val, by omega⟩ : Fin m).castSucc = t'.succ.rev :=
      Fin.ext (by have := t'.isLt; simp [Fin.rev]; omega)
    rw [heq]
    exact ht'2
  · intro k hk
    have hle : k.rev.val ≤ t'.val := by
      have := k.isLt; have := t'.isLt; dsimp at hk; simp [Fin.rev]; omega
    have h := ht'1 k.rev hle
    simpa [g] using h

private lemma path3_lower (n : ℕ) :
    ∀ {m : ℕ} {a b : ℕ}, a < 3 → b < 3 → a ≠ b →
      Path 3 n m (fun _ => a) (fun _ => b) → 2 ^ n - 1 ≤ m := by
  induction n with
  | zero => intro m _ _ _ _ _ _; simp
  | succ n ih =>
    intro m a b ha hb hab ⟨f, h0, hlast, hf⟩
    let N : Fin (n + 1) := Fin.last n
    have hN0 : f 0 N = a := by rw [h0]
    have hNl : f (Fin.last m) N = b := by rw [hlast]
    obtain ⟨t0, ht0_all, ht0_ne⟩ := exists_first_exit f N a hN0 (by rw [hNl]; exact hab.symm)
    obtain ⟨t1, ht1_ne, ht1_all⟩ := exists_last_not f N b (by rw [hN0]; exact hab) hNl
    have ht0_le_t1 : t0.val ≤ t1.val := by
      by_contra hgt; push Not at hgt
      have h1 := ht1_all t0.castSucc (by simp; omega)
      have h2 := ht0_all t0.castSucc (le_refl _)
      omega
    have hu : Valid 3 (n + 1) (f 0) := fun _ => by rw [h0]; exact ha
    have hval := path_valid hu hf
    -- At t0, N moves from a to f t0.succ N ≠ a; all disks < N lie on the 3rd peg c0 ≠ a
    have ht0_a : f t0.castSucc N = a := ht0_all t0.castSucc (le_refl _)
    let c0 := 3 - a - f t0.succ N
    have hc0_lt : c0 < 3 := by have := hval t0.succ N; dsimp [c0]; omega
    have hc0_ne_a : c0 ≠ a := by have := hval t0.succ N; dsimp [c0]; omega
    have hbelow0 : ∀ j : Fin n, f t0.castSucc j.castSucc = c0 := by
      intro j
      have hav := move_avoids_below (hf t0) (by rw [ht0_a]; exact ht0_ne) (Fin.castSucc_lt_last j)
      rw [ht0_a] at hav
      have hlt := hval t0.castSucc j.castSucc
      have hltN := hval t0.succ N
      dsimp [c0, N] at *; omega
    -- Slice [0 .. t0] restricted to Fin n
    have hf0 := slicePath_moves hf (Nat.zero_le t0.val) (le_of_lt t0.isLt)
    have hp0 := path_restrict_emb (hu := by rw [slicePath]; exact hu) hf0 Fin.castSucc
      (fun _ _ h => h)
    have h0_eq : (fun j : Fin n =>
        slicePath f 0 t0.val (Nat.zero_le t0.val) (le_of_lt t0.isLt) 0 j.castSucc) =
        fun _ => a := by funext j; simp [slicePath, h0]
    have h0_end : (fun j : Fin n =>
        slicePath f 0 t0.val (Nat.zero_le t0.val) (le_of_lt t0.isLt)
          (Fin.last (t0.val - 0)) j.castSucc) =
        fun _ => c0 := by
      funext j; simp only [slicePath, Fin.val_last, zero_add, Nat.sub_zero]
      exact hbelow0 j
    rw [h0_eq, h0_end] at hp0
    have hlb0 : 2 ^ n - 1 ≤ t0.val :=
      le_trans (ih ha hc0_lt hc0_ne_a.symm hp0)
        (le_trans (activeSteps_le_len hf0 _) (by omega))
    -- At t1, N moves from f t1.castSucc N ≠ b to b; all disks < N lie on the 3rd peg c1 ≠ b
    have ht1_b : f t1.succ N = b := ht1_all t1.succ (le_refl _)
    let c1 := 3 - b - f t1.castSucc N
    have hc1_lt : c1 < 3 := by have := hval t1.castSucc N; dsimp [c1]; omega
    have hc1_ne_b : c1 ≠ b := by have := hval t1.castSucc N; dsimp [c1]; omega
    have hbelow1 : ∀ j : Fin n, f t1.succ j.castSucc = c1 := by
      intro j
      have hav := move_avoids_below (hf t1) (by rw [ht1_b]; exact ht1_ne.symm)
        (Fin.castSucc_lt_last j)
      rw [ht1_b] at hav
      have hlt := hval t1.succ j.castSucc
      have hltN := hval t1.castSucc N
      dsimp [c1, N] at *; omega
    -- Slice [t1 + 1 .. m] restricted to Fin n
    have hf1 := slicePath_moves hf (show t1.val + 1 ≤ m by omega) (le_refl m)
    have hu1 : Valid 3 (n + 1)
        (slicePath f (t1.val + 1) m (show t1.val + 1 ≤ m by omega) (le_refl m) 0) :=
      hval ⟨t1.val + 1, by omega⟩
    have hp1 := path_restrict_emb (hu := hu1) hf1 Fin.castSucc (fun _ _ h => h)
    have h1_start : (fun j : Fin n =>
        slicePath f (t1.val + 1) m (show t1.val + 1 ≤ m by omega) (le_refl m) 0 j.castSucc) =
        fun _ => c1 := by
      funext j; simp only [slicePath, Fin.val_zero, add_zero]
      exact hbelow1 j
    have h1_end : (fun j : Fin n =>
        slicePath f (t1.val + 1) m (show t1.val + 1 ≤ m by omega) (le_refl m)
          (Fin.last (m - (t1.val + 1))) j.castSucc) =
        fun _ => b := by
      funext j; simp only [slicePath, Fin.val_last]
      have heq : (⟨t1.val + 1 + (m - (t1.val + 1)), by omega⟩ : Fin (m + 1)) = Fin.last m :=
        Fin.ext (by simp)
      rw [heq, hlast]
    rw [h1_start, h1_end] at hp1
    have hlb1 : 2 ^ n - 1 ≤ m - (t1.val + 1) :=
      le_trans (ih hc1_lt hb hc1_ne_b hp1) (activeSteps_le_len hf1 _)
    have hp_pos : 1 ≤ 2 ^ n := Nat.one_le_pow _ _ (by norm_num)
    have hpow : 2 ^ (n + 1) = 2 * 2 ^ n := by ring
    omega

/-! ### Upper-bound constructions (3-peg and 4-peg Frame-Stewart) -/

private lemma path_embed_top {p k n m : ℕ} {u v : Fin k → ℕ} (hk : k ≤ n) (fixed : Fin n → ℕ)
    (hfixed_val : ∀ e : Fin n, fixed e < p)
    (hpath : Path p k m u v) :
    Path p n m
      (fun e => if h : e.val < k then u ⟨e.val, h⟩ else fixed e)
      (fun e => if h : e.val < k then v ⟨e.val, h⟩ else fixed e) := by
  rcases hpath with ⟨f, h0, hlast, hf⟩
  refine ⟨fun t e => if h : e.val < k then f t ⟨e.val, h⟩ else fixed e, ?_, ?_, fun i => ?_⟩
  · funext e; dsimp only; split_ifs with h1
    · rw [h0]
    · rfl
  · funext e; dsimp only; split_ifs with h1
    · rw [hlast]
    · rfl
  · rcases hf i with ⟨hval, d, hne, hother, htop⟩
    refine ⟨fun e => by dsimp only; split_ifs; exact hval _; exact hfixed_val e,
      ⟨d.val, by omega⟩, ?_, ?_, ?_⟩
    · simp [d.isLt, hne]
    · intro e he
      dsimp only
      split_ifs with hek
      · exact hother ⟨e.val, hek⟩ (fun h => he (Fin.ext (by simpa using congrArg Fin.val h)))
      · rfl
    · intro e hed
      have hek : e.val < k := lt_trans hed d.isLt
      dsimp only
      simp only [hek, d.isLt, dite_true]
      exact htop ⟨e.val, hek⟩ hed

private lemma path3_upper (n : ℕ) :
    ∀ {a b : ℕ}, a < 3 → b < 3 → a ≠ b →
      Path 3 n (2 ^ n - 1) (fun _ => a) (fun _ => b) := by
  induction n with
  | zero =>
    intro a b _ _ _
    have heq : (fun _ : Fin 0 => a) = (fun _ : Fin 0 => b) := funext fun i => Fin.elim0 i
    rw [heq]; exact path_refl _
  | succ n ih =>
    intro a b ha hb hab
    let c := 3 - a - b
    have hc : c < 3 := by omega
    have hac : a ≠ c := by omega
    have hcb : c ≠ b := by omega
    have h1 := path_embed_top (n := n + 1) (k := n) (by omega) (fun _ => a) (fun _ => ha)
      (ih ha hc hac)
    have h2 : Move 3 (n + 1)
        (fun e => if e.val < n then c else a)
        (fun e => if e.val < n then c else b) := by
      refine ⟨fun e => by dsimp only; split_ifs <;> assumption, Fin.last n, ?_, ?_, ?_⟩
      · simp [hab.symm]
      · intro e he
        have hlt : e.val < n := lt_of_le_of_ne (Nat.lt_succ_iff.mp e.isLt)
          (fun h => he (Fin.ext h))
        simp [hlt]
      · intro e hed
        have hlt : e.val < n := hed
        simp [hlt, hac.symm, hcb]
    have h3 := path_embed_top (n := n + 1) (k := n) (by omega) (fun _ => b) (fun _ => hb)
      (ih hc hb hcb)
    have htot := path_trans (path_trans h1 (path_single h2)) h3
    have hlen : (2 ^ n - 1) + 1 + (2 ^ n - 1) = 2 ^ (n + 1) - 1 := by
      have hp : 1 ≤ 2 ^ n := Nat.one_le_pow _ _ (by norm_num)
      have hpow : 2 ^ (n + 1) = 2 * 2 ^ n := by ring
      omega
    rw [hlen] at htot
    have hstart : (fun e : Fin (n + 1) => if _ : e.val < n then a else a) = fun _ => a := by
      funext e; simp
    have hend : (fun e : Fin (n + 1) => if _ : e.val < n then b else b) = fun _ => b := by
      funext e; simp
    simpa [hstart, hend] using htot

private lemma path4_move_bottom_3peg {k n : ℕ} (hk : k ≤ n) {a b c : ℕ}
    (ha : a < 4) (hb : b < 4) (hc : c < 4) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    Path 4 n (2 ^ (n - k) - 1)
      (fun e => if e.val < k then c else a)
      (fun e => if e.val < k then c else b) := by
  let d := 6 - a - b - c
  have hd : d < 4 := by omega
  have hda : d ≠ a := by omega
  have hdb : d ≠ b := by omega
  have hdc : d ≠ c := by omega
  let φ : ℕ → ℕ := fun x => if x = 0 then a else if x = 1 then b else d
  have hφ_lt : ∀ x < 3, φ x < 4 := fun x hx => by dsimp [φ]; split_ifs <;> omega
  have hφ_inj : ∀ x < 3, ∀ y < 3, φ x = φ y → x = y := fun x hx y hy heq => by
    dsimp [φ] at heq; split_ifs at heq <;> omega
  have hφ_ne_c : ∀ x < 3, φ x ≠ c := fun x hx => by dsimp [φ]; split_ifs <;> omega
  have hp3 := path3_upper (n - k) (a := 0) (b := 1) (by omega) (by omega) (by omega)
  rcases hp3 with ⟨f, h0, hlast, hf⟩
  have hval := path_valid (by rw [h0]; intro _; dsimp only; omega) hf
  refine ⟨fun t e => if h : e.val < k then c else φ (f t ⟨e.val - k, by have := e.isLt; omega⟩),
    ?_, ?_, fun i => ?_⟩
  · funext e; dsimp only; split_ifs with he
    · rfl
    · simp [h0, φ]
  · funext e; dsimp only; split_ifs with he
    · rfl
    · simp [hlast, φ]
  · rcases hf i with ⟨hvt, idx, hne, hother, htop⟩
    refine ⟨fun e => by dsimp only; split_ifs; exact hc; exact hφ_lt _ (hvt _),
      ⟨k + idx.val, by omega⟩, ?_, ?_, ?_⟩
    · have hnot : ¬ (k + idx.val < k) := by omega
      dsimp only
      simp only [hnot, dite_false]
      have hsub : (⟨k + idx.val - k, by omega⟩ : Fin (n - k)) = idx := Fin.ext (by simp)
      rw [hsub]
      intro heq
      exact hne (hφ_inj _ (hvt idx) _ (hval i.castSucc idx) heq)
    · intro e he
      dsimp only
      split_ifs with hek
      · rfl
      · have hne' : (⟨e.val - k, by have := e.isLt; omega⟩ : Fin (n - k)) ≠ idx := fun h => by
          apply he; apply Fin.ext; dsimp only
          have hv := congrArg Fin.val h; dsimp at hv; omega
        exact congrArg φ (hother _ hne')
    · intro e hed
      have hnot : ¬ (k + idx.val < k) := by omega
      dsimp only
      simp only [hnot, dite_false]
      have hsub : (⟨k + idx.val - k, by omega⟩ : Fin (n - k)) = idx := Fin.ext (by simp)
      rw [hsub]
      split_ifs with hek
      · exact ⟨(hφ_ne_c _ (hval i.castSucc idx)).symm, (hφ_ne_c _ (hvt idx)).symm⟩
      · have hlt' : (⟨e.val - k, by have := e.isLt; omega⟩ : Fin (n - k)) < idx := by
          change e.val - k < idx.val; change e.val < k + idx.val at hed; omega
        have ht := htop _ hlt'
        exact ⟨fun h => ht.1 (hφ_inj _ (hval i.castSucc _) _ (hval i.castSucc idx) h),
          fun h => ht.2 (hφ_inj _ (hval i.castSucc _) _ (hvt idx) h)⟩

private lemma path4_upper :
    ∀ n {a b : ℕ}, a < 4 → b < 4 → a ≠ b → Path 4 n (phi n) (fun _ => a) (fun _ => b) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro a b ha hb hab
    cases n with
    | zero =>
      rw [phi_zero]
      have heq : (fun _ : Fin 0 => a) = (fun _ : Fin 0 => b) := funext fun i => Fin.elim0 i
      rw [heq]; exact path_refl _
    | succ n =>
      let k := gmin (n + 1)
      have hk_lt : k < n + 1 := gmin_lt (by omega)
      have hk_le : k ≤ n + 1 := le_of_lt hk_lt
      let c := if 0 ≠ a ∧ 0 ≠ b then 0 else if 1 ≠ a ∧ 1 ≠ b then 1 else 2
      have hc : c < 4 := by dsimp [c]; split_ifs <;> omega
      have hac : a ≠ c := by dsimp [c]; split_ifs <;> omega
      have hbc : b ≠ c := by dsimp [c]; split_ifs <;> omega
      have h1 := path_embed_top hk_le (fun _ => a) (fun _ => ha) (ih k hk_lt ha hc hac)
      have h2 := path4_move_bottom_3peg hk_le ha hb hc hab hac hbc
      have h3 := path_embed_top hk_le (fun _ => b) (fun _ => hb) (ih k hk_lt hc hb hbc.symm)
      have htot := path_trans (path_trans h1 h2) h3
      have hlen : phi k + (2 ^ (n + 1 - k) - 1) + phi k = phi (n + 1) := by
        rw [phi_gmin (n := n + 1) (by omega)]; dsimp [k]; omega
      rw [hlen] at htot
      have hstart : (fun e : Fin (n + 1) => if _ : e.val < k then a else a) = fun _ => a := by
        funext e; simp
      have hend : (fun e : Fin (n + 1) => if _ : e.val < k then b else b) = fun _ => b := by
        funext e; simp
      simpa [hstart, hend] using htot

/-! ### Part 4: Bousch's Theorem 2.9 (`dist_ge_psi`) -/

private lemma exists_other_two {a b : ℕ} (ha : a < 4) (hb : b < 4) (hab : a ≠ b) :
    ∃ p2 p3 : ℕ, p2 < 4 ∧ p3 < 4 ∧ p2 ≠ p3 ∧ p2 ≠ a ∧ p2 ≠ b ∧ p3 ≠ a ∧ p3 ≠ b ∧
      ∀ x < 4, x = a ∨ x = b ∨ x = p2 ∨ x = p3 := by
  have ha' : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by omega
  have hb' : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 := by omega
  rcases ha' with rfl | rfl | rfl | rfl <;> rcases hb' with rfl | rfl | rfl | rfl
  · exact absurd rfl hab
  · exact ⟨2, 3, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      fun x hx => by omega⟩
  · exact ⟨1, 3, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      fun x hx => by omega⟩
  · exact ⟨1, 2, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      fun x hx => by omega⟩
  · exact ⟨2, 3, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      fun x hx => by omega⟩
  · exact absurd rfl hab
  · exact ⟨0, 3, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      fun x hx => by omega⟩
  · exact ⟨0, 2, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      fun x hx => by omega⟩
  · exact ⟨1, 3, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      fun x hx => by omega⟩
  · exact ⟨0, 3, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      fun x hx => by omega⟩
  · exact absurd rfl hab
  · exact ⟨0, 1, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      fun x hx => by omega⟩
  · exact ⟨1, 2, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      fun x hx => by omega⟩
  · exact ⟨0, 2, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      fun x hx => by omega⟩
  · exact ⟨0, 1, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      fun x hx => by omega⟩
  · exact absurd rfl hab

private lemma exists_fourth {a b c : ℕ} (ha : a < 4) (hb : b < 4) (hc : c < 4)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ∃ d : ℕ, d < 4 ∧ d ≠ a ∧ d ≠ b ∧ d ≠ c ∧ ∀ x < 4, x = a ∨ x = b ∨ x = c ∨ x = d := by
  refine ⟨6 - a - b - c, by omega, by omega, by omega, by omega, fun x hx => by omega⟩

private lemma choose_ab_caseB {p0 np2 np3 c : ℕ}
    (hp0 : p0 < 4) (h2 : np2 < 4) (h3 : np3 < 4) (hc : c < 4)
    (h20 : np2 ≠ p0) (h30 : np3 ≠ p0) (h32 : np3 ≠ np2) (hc2 : c ≠ np2) :
    ∃ p1 a b, p1 < 4 ∧ p1 ≠ p0 ∧ p1 ≠ np2 ∧ p1 ≠ np3 ∧
      a < 4 ∧ b < 4 ∧ a ≠ b ∧ a ≠ c ∧ a ≠ np2 ∧ b ≠ c ∧ b ≠ np2 ∧
      (a = p0 ∨ a = np3) ∧ (b = p0 ∨ b = p1) ∧
      ∀ x < 4, x = c ∨ x = np2 ∨ x = a ∨ x = b := by
  let p1 := 6 - p0 - np2 - np3
  by_cases hc0 : c = p0
  · exact ⟨p1, np3, p1, by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega, by omega, Or.inr rfl, Or.inr rfl,
      fun x hx => by omega⟩
  · by_cases hc3 : c = np3
    · exact ⟨p1, p0, p1, by omega, by omega, by omega, by omega, by omega, by omega,
        by omega, by omega, by omega, by omega, by omega, Or.inl rfl, Or.inr rfl,
        fun x hx => by omega⟩
    · exact ⟨p1, np3, p0, by omega, by omega, by omega, by omega, by omega, by omega,
        by omega, by omega, by omega, by omega, by omega, Or.inr rfl, Or.inl rfl,
        fun x hx => by omega⟩

private lemma choose_ab_caseC {p0 np2 np3 c d : ℕ}
    (hp0 : p0 < 4) (h2 : np2 < 4) (h3 : np3 < 4) (hc : c < 4) (hd : d < 4)
    (h20 : np2 ≠ p0) (h30 : np3 ≠ p0) (h32 : np3 ≠ np2)
    (hc2 : c ≠ np2) (hc3 : c ≠ np3) (hd3 : d ≠ np3) :
    ∃ p1 a b, p1 < 4 ∧ p1 ≠ p0 ∧ p1 ≠ np2 ∧ p1 ≠ np3 ∧
      a < 4 ∧ b < 4 ∧ a ≠ b ∧ a ≠ d ∧ a ≠ np3 ∧ b ≠ d ∧ b ≠ np3 ∧
      (a = np2 ∨ a = c) ∧ (b = p0 ∨ b = p1) ∧
      ∀ x < 4, x = d ∨ x = np3 ∨ x = a ∨ x = b := by
  let p1 := 6 - p0 - np2 - np3
  by_cases hd2 : d = np2
  · by_cases hc0 : c = p0
    · exact ⟨p1, c, p1, by omega, by omega, by omega, by omega, by omega, by omega,
        by omega, by omega, by omega, by omega, by omega, Or.inr rfl, Or.inr rfl,
        fun x hx => by omega⟩
    · exact ⟨p1, c, p0, by omega, by omega, by omega, by omega, by omega, by omega,
        by omega, by omega, by omega, by omega, by omega, Or.inr rfl, Or.inl rfl,
        fun x hx => by omega⟩
  · by_cases hd0 : d = p0
    · exact ⟨p1, np2, p1, by omega, by omega, by omega, by omega, by omega, by omega,
        by omega, by omega, by omega, by omega, by omega, Or.inl rfl, Or.inr rfl,
        fun x hx => by omega⟩
    · exact ⟨p1, np2, p0, by omega, by omega, by omega, by omega, by omega, by omega,
        by omega, by omega, by omega, by omega, by omega, Or.inl rfl, Or.inl rfl,
        fun x hx => by omega⟩

private lemma choose_b_caseD {p0 np2 np3 c : ℕ}
    (hp0 : p0 < 4) (h2 : np2 < 4) (h3 : np3 < 4) (hc : c < 4)
    (h20 : np2 ≠ p0) (h30 : np3 ≠ p0) (h32 : np3 ≠ np2) (hc2 : c ≠ np2) (hc3 : c ≠ np3) :
    ∃ b, b < 4 ∧ b ≠ np3 ∧ b ≠ np2 ∧ b ≠ c ∧
      ∀ x < 4, x = np3 ∨ x = np2 ∨ x = c ∨ x = b := by
  let p1 := 6 - p0 - np2 - np3
  by_cases hc0 : c = p0
  · exact ⟨p1, by omega, by omega, by omega, by omega, fun x hx => by omega⟩
  · exact ⟨p0, by omega, by omega, by omega, by omega, fun x hx => by omega⟩

private lemma bousch_case_subpath_3peg {n m : ℕ} {f : Fin (m + 1) → (Fin n → ℕ)}
    (hu : Valid 4 n (f 0))
    (hf : ∀ i : Fin m, Move 4 n (f i.castSucc) (f i.succ))
    (S : Finset (Fin n)) (a b forb : ℕ)
    (ha : a < 4) (hb : b < 4) (hforb : forb < 4) (hab : a ≠ b) (haf : a ≠ forb) (hbf : b ≠ forb)
    (hstart : ∀ i ∈ S, f 0 i = a)
    (hend : ∀ i ∈ S, f (Fin.last m) i = b)
    (havoid : ∀ t : Fin (m + 1), ∀ i ∈ S, f t i ≠ forb) :
    2 ^ S.card - 1 ≤ (activeSteps hf S).card := by
  let emb := S.orderEmbOfFin rfl
  have himg : univ.image (fun j : Fin S.card => emb j) = S := by
    ext i
    simp only [mem_image, mem_univ, true_and]
    constructor
    · rintro ⟨j, rfl⟩; exact Finset.orderEmbOfFin_mem S rfl j
    · intro hi
      have : i ∈ Set.range emb := by rw [Finset.range_orderEmbOfFin]; exact hi
      exact this
  have hp3 := path_restrict_3peg hu hf emb emb.strictMono forb hforb (fun t j =>
    havoid t (emb j) (Finset.orderEmbOfFin_mem S rfl j))
  dsimp only at hp3
  rw [himg] at hp3
  let relabel : ℕ → ℕ := fun x => if x < forb then x else x - 1
  have hst : (fun j : Fin S.card => relabel (f 0 (emb j))) = fun _ => relabel a := by
    funext j; rw [hstart (emb j) (Finset.orderEmbOfFin_mem S rfl j)]
  have hen : (fun j : Fin S.card => relabel (f (Fin.last m) (emb j))) = fun _ => relabel b := by
    funext j; rw [hend (emb j) (Finset.orderEmbOfFin_mem S rfl j)]
  rw [hst, hen] at hp3
  have hra : relabel a < 3 := by dsimp [relabel]; split_ifs <;> omega
  have hrb : relabel b < 3 := by dsimp [relabel]; split_ifs <;> omega
  have hrab : relabel a ≠ relabel b := by dsimp [relabel]; split_ifs <;> omega
  exact path3_lower S.card hra hrb hrab hp3

private lemma dist_ge_psi_caseB {n m : ℕ} {v : Fin (n + 1) → ℕ} {p0 np2 np3 : ℕ}
    (ih : ∀ k < n + 1, ∀ {m' : ℕ} {u' v' : Fin k → ℕ} {q0 q2 q3 : ℕ},
      Valid 4 k u' → q0 < 4 → q2 < 4 → q3 < 4 → q3 ≠ q2 → q3 ≠ q0 → q2 ≠ q0 →
      (∀ i : Fin k, v' i = q2 ∨ v' i = q3) → Path 4 k m' u' v' →
      psi ((univ.filter fun i : Fin k => u' i = q0).image Fin.val) ≤ m')
    {f : Fin (m + 1) → (Fin (n + 1) → ℕ)}
    (hlast : f (Fin.last m) = v)
    (hf : ∀ i : Fin m, Move 4 (n + 1) (f i.castSucc) (f i.succ))
    (hval : ∀ t : Fin (m + 1), Valid 4 (n + 1) (f t))
    (hp0 : p0 < 4) (hnp2_lt : np2 < 4) (hnp3_lt : np3 < 4)
    (hnp32 : np3 ≠ np2) (hnp30 : np3 ≠ p0) (hnp20 : np2 ≠ p0)
    (hv' : ∀ i : Fin (n + 1), v i = np2 ∨ v i = np3)
    {t_z0 t_z2 t_x3 : Fin m}
    (hz0_all : ∀ k : Fin (m + 1), k.val ≤ t_z0.val → f k (Fin.last n) = p0)
    (hz0_ne : f t_z0.succ (Fin.last n) ≠ p0)
    (hz2_ne : f t_z2.castSucc (Fin.last n) ≠ np2)
    (hz2_all : ∀ k : Fin (m + 1), t_z2.val + 1 ≤ k.val → f k (Fin.last n) = np2)
    (htz0_le_tz2 : t_z0.val ≤ t_z2.val)
    (htz0_le_tx3 : t_z0.val ≤ t_x3.val)
    (htx3_lt_tz2 : t_x3.val < t_z2.val)
    (hx3_eq : f t_x3.succ (Fin.last n) = np3)
    (hx3_ne : f t_x3.castSucc (Fin.last n) ≠ np3)
    {E_nat : Finset ℕ}
    (h33 : psi (E_nat.erase n) ≤ t_z0.val)
    (h37 : psi E_nat - psi (E_nat.erase n) ≤ 2 ^ (troot (n + 1) - 1)) :
    psi E_nat ≤ m := by
  let N : Fin (n + 1) := Fin.last n
  let s := troot (n + 1)
  let c := f t_z2.castSucc N
  have hc_lt : c < 4 := hval t_z2.castSucc N
  have hc_ne_2 : c ≠ np2 := hz2_ne
  obtain ⟨p1, a, b, hp1_lt, hp1_0, hp1_2, hp1_3, ha_lt, hb_lt, hab, hac, ha2, hbc, hb2,
    ha_in, hb_in, hcov_ab⟩ :=
    choose_ab_caseB hp0 hnp2_lt hnp3_lt hc_lt hnp20 hnp30 hnp32 hc_ne_2
  let A : Finset (Fin n) := univ.filter fun j => f t_z2.succ j.castSucc = a
  let B : Finset (Fin n) := univ.filter fun j => f t_z2.succ j.castSucc = b
  have hAB_cover : A ∪ B = univ := by
    ext j; simp only [A, B, mem_union, mem_filter, mem_univ, true_and, iff_true]
    have hzt2 : f t_z2.succ N = np2 := hz2_all t_z2.succ (le_refl _)
    have hav := move_avoids_below (hf t_z2) (by rw [hzt2]; exact hz2_ne.symm)
      (Fin.castSucc_lt_last j)
    rcases hcov_ab _ (hval t_z2.succ j.castSucc) with h | h | h | h
    · exact absurd h hav.2.2.1
    · exact absurd (h.trans hzt2.symm) hav.2.2.2
    · exact Or.inl h
    · exact Or.inr h
  have hAB_img : (A.image Fin.val ∪ B.image Fin.val).card = n := by
    rw [← image_union, hAB_cover, card_image_of_injective _ Fin.val_injective]
    simp
  have hAB_psi : 2 ^ (s - 1) ≤ psi (A.image Fin.val) + psi (B.image Fin.val) + 1 := by
    have hub := psi_union_bound (A.image Fin.val) (B.image Fin.val)
    rw [hAB_img] at hub
    have hphi_eq : phi (n + 3) = 2 * psi (range (n + 2)) + 1 := by
      have := psi_range_phi (n + 2)
      rw [show n + 2 + 1 = n + 3 by omega] at this
      have hp : 1 ≤ phi (n + 3) := phi_pos (by omega)
      omega
    have hstep2 : psi (range (n + 2)) =
        psi (range n) + 2 ^ (s - 1) + 2 ^ (troot (n + 2) - 1) := by
      rw [psi_range_succ (n + 1), psi_range_succ n]
    have hmono_t : 2 ^ (s - 1) ≤ 2 ^ (troot (n + 2) - 1) :=
      Nat.pow_le_pow_right (by norm_num)
        (by have := troot_mono (show n + 1 ≤ n + 2 by omega); dsimp [s]; omega)
    omega
  have hA_le : psi (A.image Fin.val) + 2 ≤ t_z2.val + 1 - t_z0.val := by
    have hsub_A : psi (A.image Fin.val) ≤
        (activeSteps (slicePath_moves hf (show t_z0.val ≤ t_z2.val + 1 by omega)
          (show t_z2.val + 1 ≤ m by omega)) (univ.image Fin.castSucc)).card := by
      let k_xa := if a = p0 then t_z0.val else t_x3.val + 1
      have hk_xa_ge : t_z0.val ≤ k_xa := by
        dsimp [k_xa]; split_ifs
        · exact le_refl _
        · omega
      have hk_xa_le : k_xa ≤ t_z2.val + 1 := by
        dsimp [k_xa]; split_ifs <;> omega
      have hf_xa := slicePath_moves hf hk_xa_le (show t_z2.val + 1 ≤ m by omega)
      have hp_xa := path_restrict_emb (hval ⟨k_xa, by omega⟩) hf_xa
        Fin.castSucc (fun _ _ h => h)
      have hp_rev := path_symm (fun j => hval ⟨k_xa, by omega⟩ j.castSucc) hp_xa
      have hstart_rev : (fun j : Fin n =>
          slicePath f k_xa (t_z2.val + 1) hk_xa_le (by omega)
            (Fin.last (t_z2.val + 1 - k_xa)) j.castSucc) =
          fun j => f t_z2.succ j.castSucc := by
        funext j; simp only [slicePath, Fin.val_last]
        congr 1; apply Fin.ext; simp; omega
      rw [hstart_rev] at hp_rev
      change Path 4 n (activeSteps hf_xa (univ.image Fin.castSucc)).card
        (fun j => f t_z2.succ j.castSucc) (fun j => f ⟨k_xa, by omega⟩ j.castSucc) at hp_rev
      have hex_pegs : ∃ q2 q3 : ℕ, q2 < 4 ∧ q3 < 4 ∧ q2 ≠ q3 ∧ q2 ≠ a ∧ q3 ≠ a ∧
          ∀ j : Fin n, f ⟨k_xa, by omega⟩ j.castSucc = q2 ∨
            f ⟨k_xa, by omega⟩ j.castSucc = q3 := by
        rcases ha_in with ha0 | ha3
        · have hk_eq : k_xa = t_z0.val := by simp [k_xa, ha0]
          have hz0_p0 : f t_z0.castSucc N = p0 := hz0_all t_z0.castSucc (le_refl _)
          obtain ⟨q2, q3, hq2, hq3, hq23, hq20, hq2s, hq30, hq3s, hcovq⟩ :=
            exists_other_two hp0 (hval t_z0.succ N) (Ne.symm hz0_ne)
          refine ⟨q2, q3, hq2, hq3, hq23, by rw [ha0]; exact hq20, by rw [ha0]; exact hq30,
            fun j => ?_⟩
          have hidx : (⟨k_xa, by omega⟩ : Fin (m + 1)) = t_z0.castSucc := Fin.ext hk_eq
          rw [hidx]
          have hav := move_avoids_below (hf t_z0) (by rw [hz0_p0]; exact hz0_ne)
            (Fin.castSucc_lt_last j)
          rcases hcovq _ (hval t_z0.castSucc j.castSucc) with h | h | h | h
          · exact absurd (h.trans hz0_p0.symm) hav.1
          · exact absurd h hav.2.1
          · exact Or.inl h
          · exact Or.inr h
        · have hk_eq : k_xa = t_x3.val + 1 := by simp [k_xa, ha3, hnp30]
          obtain ⟨q2, q3, hq2, hq3, hq23, hq23', hq2p, hq33', hq3p, hcovq⟩ :=
            exists_other_two hnp3_lt (hval t_x3.castSucc N) hx3_ne.symm
          refine ⟨q2, q3, hq2, hq3, hq23, by rw [ha3]; exact hq23', by rw [ha3]; exact hq33',
            fun j => ?_⟩
          have hidx : (⟨k_xa, by omega⟩ : Fin (m + 1)) = t_x3.succ := Fin.ext hk_eq
          rw [hidx]
          have hav := move_avoids_below (hf t_x3)
            (by rw [hx3_eq]; exact hx3_ne.symm) (Fin.castSucc_lt_last j)
          rcases hcovq _ (hval t_x3.succ j.castSucc) with h | h | h | h
          · exact absurd (h.trans hx3_eq.symm) hav.2.2.2
          · exact absurd h hav.2.2.1
          · exact Or.inl h
          · exact Or.inr h
      obtain ⟨q2, q3, hq2, hq3, hq23, hq2a, hq3a, hq_in⟩ := hex_pegs
      have hih_A := ih n (Nat.lt_succ_self n) (fun j => hval t_z2.succ j.castSucc)
        ha_lt hq2 hq3 hq23.symm hq3a hq2a hq_in hp_rev
      let g_emb : Fin (t_z2.val + 1 - k_xa) ↪ Fin (t_z2.val + 1 - t_z0.val) :=
        ⟨fun i => ⟨(k_xa - t_z0.val) + i.val, by omega⟩, fun i j h => by
          have := congrArg Fin.val h; exact Fin.ext (by dsimp at this; omega)⟩
      have hcard_le : (activeSteps hf_xa (univ.image Fin.castSucc)).card ≤
          (activeSteps (slicePath_moves hf (show t_z0.val ≤ t_z2.val + 1 by omega)
            (show t_z2.val + 1 ≤ m by omega)) (univ.image Fin.castSucc)).card := by
        rw [← card_map g_emb]
        refine card_le_card fun idx hidx => ?_
        obtain ⟨i, hi, rfl⟩ := mem_map.mp hidx
        dsimp [activeSteps] at hi ⊢; rw [mem_filter] at hi ⊢
        refine ⟨mem_univ _, ?_⟩
        have hmd : movedDisk (slicePath_moves hf (show t_z0.val ≤ t_z2.val + 1 by omega)
              (show t_z2.val + 1 ≤ m by omega)) (g_emb i) = movedDisk hf_xa i := by
          apply movedDisk_eq_of_ne
          have h1 : slicePath f t_z0.val (t_z2.val + 1) (by omega) (by omega) (g_emb i).succ =
              slicePath f k_xa (t_z2.val + 1) hk_xa_le (by omega) i.succ := by
            dsimp [slicePath, g_emb]; congr 1; apply Fin.ext
            change t_z0.val + ((k_xa - t_z0.val + i.val) + 1) = k_xa + (i.val + 1)
            omega
          have h2 : slicePath f t_z0.val (t_z2.val + 1) (by omega) (by omega)
              (g_emb i).castSucc =
              slicePath f k_xa (t_z2.val + 1) hk_xa_le (by omega) i.castSucc := by
            dsimp [slicePath, g_emb]; congr 1; apply Fin.ext
            change t_z0.val + (k_xa - t_z0.val + i.val) = k_xa + i.val
            omega
          rw [h1, h2]; exact (movedDisk_spec hf_xa i).1
        rw [hmd]; exact hi.2
      exact le_trans hih_A hcard_le
    let hfs := slicePath_moves hf (show t_z0.val ≤ t_z2.val + 1 by omega)
      (show t_z2.val + 1 ≤ m by omega)
    let idx1 : Fin (t_z2.val + 1 - t_z0.val) := ⟨t_x3.val - t_z0.val, by omega⟩
    let idx2 : Fin (t_z2.val + 1 - t_z0.val) := ⟨t_z2.val - t_z0.val, by omega⟩
    have hidx_ne : idx1 ≠ idx2 := fun h => by
      have := congrArg Fin.val h; dsimp [idx1, idx2] at this; omega
    have hidx1_mem : idx1 ∈ activeSteps hfs {N} := by
      dsimp [activeSteps]; rw [mem_filter]
      refine ⟨mem_univ _, mem_singleton.mpr (movedDisk_eq_of_ne hfs idx1 ?_)⟩
      dsimp [slicePath, idx1]
      have he1 : (⟨t_z0.val + (t_x3.val - t_z0.val + 1), by omega⟩ : Fin (m + 1)) =
          t_x3.succ := Fin.ext (by simp only [Fin.val_succ]; omega)
      have he2 : (⟨t_z0.val + (t_x3.val - t_z0.val), by omega⟩ : Fin (m + 1)) =
          t_x3.castSucc := Fin.ext (by simp only [Fin.val_castSucc]; omega)
      rw [he1, he2, hx3_eq]
      exact hx3_ne.symm
    have hidx2_mem : idx2 ∈ activeSteps hfs {N} := by
      dsimp [activeSteps]; rw [mem_filter]
      refine ⟨mem_univ _, mem_singleton.mpr (movedDisk_eq_of_ne hfs idx2 ?_)⟩
      dsimp [slicePath, idx2]
      have he1 : (⟨t_z0.val + (t_z2.val - t_z0.val + 1), by omega⟩ : Fin (m + 1)) =
          t_z2.succ := Fin.ext (by simp only [Fin.val_succ]; omega)
      have he2 : (⟨t_z0.val + (t_z2.val - t_z0.val), by omega⟩ : Fin (m + 1)) =
          t_z2.castSucc := Fin.ext (by simp only [Fin.val_castSucc]; omega)
      rw [he1, he2, hz2_all t_z2.succ (le_refl _)]
      exact hz2_ne.symm
    have hN_ge2 : 2 ≤ (activeSteps hfs {N}).card := by
      have hsub : ({idx1, idx2} : Finset _) ⊆ activeSteps hfs {N} := by
        intro x hx; simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      calc 2 = ({idx1, idx2} : Finset _).card := (card_pair hidx_ne).symm
        _ ≤ (activeSteps hfs {N}).card := card_le_card hsub
    have hdisj : Disjoint (univ.image (Fin.castSucc : Fin n → Fin (n + 1))) {N} := by
      rw [disjoint_singleton_right, mem_image]
      rintro ⟨j, _, hj⟩
      exact Fin.castSucc_ne_last j hj
    have hsum_le : (activeSteps hfs (univ.image Fin.castSucc)).card +
        (activeSteps hfs {N}).card ≤ t_z2.val + 1 - t_z0.val := by
      rw [← card_union_of_disjoint (activeSteps_disjoint hfs hdisj)]
      calc (activeSteps hfs (univ.image Fin.castSucc) ∪ activeSteps hfs {N}).card
          ≤ (univ : Finset (Fin (t_z2.val + 1 - t_z0.val))).card :=
            card_le_card (subset_univ _)
        _ = t_z2.val + 1 - t_z0.val := by simp
    omega
  have hB_le : psi (B.image Fin.val) ≤ m - (t_z2.val + 1) := by
    have hfz2 := slicePath_moves hf (show t_z2.val + 1 ≤ m by omega) (le_refl m)
    have hp_B := path_restrict_emb (hval ⟨t_z2.val + 1, by omega⟩) hfz2
      Fin.castSucc (fun _ _ h => h)
    have hst_B : (fun j : Fin n =>
        slicePath f (t_z2.val + 1) m (show t_z2.val + 1 ≤ m by omega) (le_refl m)
          0 j.castSucc) = fun j => f t_z2.succ j.castSucc := by
      funext j; simp only [slicePath, Fin.val_zero, add_zero]; rfl
    have hen_B : (fun j : Fin n =>
        slicePath f (t_z2.val + 1) m (show t_z2.val + 1 ≤ m by omega) (le_refl m)
          (Fin.last (m - (t_z2.val + 1))) j.castSucc) = fun j => v j.castSucc := by
      funext j; simp only [slicePath, Fin.val_last]
      have heq : (⟨t_z2.val + 1 + (m - (t_z2.val + 1)), by omega⟩ : Fin (m + 1)) =
          Fin.last m := Fin.ext (by simp)
      rw [heq, hlast]
    rw [hst_B, hen_B] at hp_B
    have hb_ne_3 : b ≠ np3 := by rcases hb_in with rfl | rfl; exact hnp30.symm; exact hp1_3
    have hih_B := ih n (Nat.lt_succ_self n) (fun j => hval t_z2.succ j.castSucc)
      hb_lt hnp2_lt hnp3_lt hnp32 hb_ne_3.symm hb2.symm (fun j => hv' j.castSucc) hp_B
    exact le_trans hih_B (activeSteps_le_len hfz2 _)
  change psi E_nat - psi (E_nat.erase n) ≤ 2 ^ (s - 1) at h37
  omega

private lemma dist_ge_psi_caseC {n m : ℕ} {v : Fin (n + 1) → ℕ} {p0 np2 np3 : ℕ}
    (ih : ∀ k < n + 1, ∀ {m' : ℕ} {u' v' : Fin k → ℕ} {q0 q2 q3 : ℕ},
      Valid 4 k u' → q0 < 4 → q2 < 4 → q3 < 4 → q3 ≠ q2 → q3 ≠ q0 → q2 ≠ q0 →
      (∀ i : Fin k, v' i = q2 ∨ v' i = q3) → Path 4 k m' u' v' →
      psi ((univ.filter fun i : Fin k => u' i = q0).image Fin.val) ≤ m')
    {f : Fin (m + 1) → (Fin (n + 1) → ℕ)}
    (hlast : f (Fin.last m) = v)
    (hf : ∀ i : Fin m, Move 4 (n + 1) (f i.castSucc) (f i.succ))
    (hval : ∀ t : Fin (m + 1), Valid 4 (n + 1) (f t))
    (hp0 : p0 < 4) (hnp2_lt : np2 < 4) (hnp3_lt : np3 < 4)
    (hnp32 : np3 ≠ np2) (hnp30 : np3 ≠ p0) (hnp20 : np2 ≠ p0)
    (hv' : ∀ i : Fin (n + 1), v i = np2 ∨ v i = np3)
    {T : Fin (n + 1)} {K : ℕ} (hTN : T < Fin.last n) (hK_pos : 0 < K) (hTK : tri K ≤ T.val)
    {t_z0 t_z2 t_x3 : Fin m}
    (hz2_ne : f t_z2.castSucc (Fin.last n) ≠ np2)
    (hz2_all : ∀ k : Fin (m + 1), t_z2.val + 1 ≤ k.val → f k (Fin.last n) = np2)
    (hc_ne_3 : f t_z2.castSucc (Fin.last n) ≠ np3)
    (htz0_le_tz2 : t_z0.val ≤ t_z2.val)
    (htz2_lt_tx3 : t_z2.val < t_x3.val)
    (hx3_eq : f t_x3.succ T = np3) (hx3_ne : f t_x3.castSucc T ≠ np3)
    {E_nat : Finset ℕ}
    (h33 : psi (E_nat.erase n) ≤ t_z0.val)
    (h37 : psi E_nat - psi (E_nat.erase n) ≤ 2 ^ (troot (T.val + K + 1) - 1)) :
    psi E_nat ≤ m := by
  let N : Fin (n + 1) := Fin.last n
  let s := troot (T.val + K + 1)
  have hs_pos : 1 ≤ s := troot_pos (by omega)
  let c := f t_z2.castSucc N
  have hc_lt : c < 4 := hval t_z2.castSucc N
  have hc_ne_2 : c ≠ np2 := hz2_ne
  let embT : Fin T.val → Fin (n + 1) := fun j => ⟨j.val, lt_trans j.isLt T.isLt⟩
  have hembT_mono : StrictMono embT := fun _ _ h => h
  let d := f t_x3.castSucc T
  have hd_lt : d < 4 := hval t_x3.castSucc T
  have hd_ne_3 : d ≠ np3 := hx3_ne
  obtain ⟨p1, a, b, hp1_lt, hp1_0, hp1_2, hp1_3, ha_lt, hb_lt, hab, had, ha3, hbd, hb3,
    ha_in, hb_in, hcov_d3⟩ :=
    choose_ab_caseC hp0 hnp2_lt hnp3_lt hc_lt hd_lt hnp20 hnp30 hnp32 hc_ne_2 hc_ne_3 hd_ne_3
  let A : Finset (Fin T.val) := univ.filter fun j => f t_x3.succ (embT j) = a
  let B : Finset (Fin T.val) := univ.filter fun j => f t_x3.succ (embT j) = b
  have hAB_cover : A ∪ B = univ := by
    ext j; simp only [A, B, mem_union, mem_filter, mem_univ, true_and, iff_true]
    have hav := move_avoids_below (hf t_x3) (by rw [hx3_eq]; exact hx3_ne.symm)
      (show embT j < T from j.isLt)
    rcases hcov_d3 _ (hval t_x3.succ (embT j)) with h | h | h | h
    · exact absurd h hav.2.2.1
    · exact absurd (h.trans hx3_eq.symm) hav.2.2.2
    · exact Or.inl h
    · exact Or.inr h
  have hAB_img : (A.image Fin.val ∪ B.image Fin.val).card = T.val := by
    rw [← image_union, hAB_cover, card_image_of_injective _ Fin.val_injective]; simp
  have hA_le : psi (A.image Fin.val) ≤ t_x3.val - t_z2.val := by
    have hf1 := slicePath_moves hf (show t_z2.val + 1 ≤ t_x3.val + 1 by omega)
      (show t_x3.val + 1 ≤ m by omega)
    have hp1 := path_restrict_emb (hval ⟨t_z2.val + 1, by omega⟩) hf1 embT hembT_mono
    have hp1_rev := path_symm (fun j => hval ⟨t_z2.val + 1, by omega⟩ (embT j)) hp1
    have hst1 : (fun j : Fin T.val =>
        slicePath f (t_z2.val + 1) (t_x3.val + 1) (by omega) (by omega)
          (Fin.last (t_x3.val + 1 - (t_z2.val + 1))) (embT j)) =
        fun j => f t_x3.succ (embT j) := by
      funext j; simp only [slicePath, Fin.val_last]
      congr 1; apply Fin.ext; simp; omega
    rw [hst1] at hp1_rev
    change Path 4 T.val (activeSteps hf1 (univ.image embT)).card
      (fun j => f t_x3.succ (embT j)) (fun j => f t_z2.succ (embT j)) at hp1_rev
    obtain ⟨q2, q3, hq2, hq3, hq23, hq2c, hq22, hq3c, hq32, hcovq⟩ :=
      exists_other_two hc_lt hnp2_lt hc_ne_2
    have hq_in : ∀ j : Fin T.val,
        f t_z2.succ (embT j) = q2 ∨ f t_z2.succ (embT j) = q3 := by
      intro j
      have hzt2 : f t_z2.succ N = np2 := hz2_all t_z2.succ (le_refl _)
      have hav := move_avoids_below (hf t_z2) (by rw [hzt2]; exact hz2_ne.symm)
        (lt_trans (show embT j < T from j.isLt) hTN)
      rcases hcovq _ (hval t_z2.succ (embT j)) with h | h | h | h
      · exact absurd h hav.2.2.1
      · exact absurd (h.trans hzt2.symm) hav.2.2.2
      · exact Or.inl h
      · exact Or.inr h
    have hq2a : q2 ≠ a := by rcases ha_in with rfl | rfl; exact hq22; exact hq2c
    have hq3a : q3 ≠ a := by rcases ha_in with rfl | rfl; exact hq32; exact hq3c
    have hih1 := ih T.val T.isLt (fun j => hval t_x3.succ (embT j))
      ha_lt hq2 hq3 hq23.symm hq3a hq2a hq_in hp1_rev
    exact le_trans hih1 (le_trans (activeSteps_le_len hf1 _) (by omega))
  have hB_le : psi (B.image Fin.val) ≤ m - (t_x3.val + 1) := by
    have hf2 := slicePath_moves hf (show t_x3.val + 1 ≤ m by omega) (le_refl m)
    have hp2 := path_restrict_emb (hval ⟨t_x3.val + 1, by omega⟩) hf2 embT hembT_mono
    have hst2 : (fun j : Fin T.val =>
        slicePath f (t_x3.val + 1) m (by omega) (le_refl m) 0 (embT j)) =
        fun j => f t_x3.succ (embT j) := by
      funext j; simp only [slicePath, Fin.val_zero, add_zero]; rfl
    have hen2 : (fun j : Fin T.val =>
        slicePath f (t_x3.val + 1) m (by omega) (le_refl m)
          (Fin.last (m - (t_x3.val + 1))) (embT j)) = fun j => v (embT j) := by
      funext j; simp only [slicePath, Fin.val_last]
      have heq : (⟨t_x3.val + 1 + (m - (t_x3.val + 1)), by omega⟩ : Fin (m + 1)) =
          Fin.last m := Fin.ext (by simp)
      rw [heq, hlast]
    rw [hst2, hen2] at hp2
    have hb2 : b ≠ np2 := by rcases hb_in with rfl | rfl; exact hnp20.symm; exact hp1_2
    have hih2 := ih T.val T.isLt (fun j => hval t_x3.succ (embT j))
      hb_lt hnp2_lt hnp3_lt hnp32 hb3.symm hb2.symm (fun j => hv' (embT j)) hp2
    exact le_trans hih2 (activeSteps_le_len hf2 _)
  have hAB_psi : 2 ^ (s - 1) ≤ psi (A.image Fin.val) + psi (B.image Fin.val) + 1 := by
    have hub := psi_union_bound (A.image Fin.val) (B.image Fin.val)
    rw [hAB_img] at hub
    have hphi_eq : phi (T.val + 3) = 2 * psi (range (T.val + 2)) + 1 := by
      have := psi_range_phi (T.val + 2)
      rw [show T.val + 2 + 1 = T.val + 3 by omega] at this
      have hp : 1 ≤ phi (T.val + 3) := phi_pos (by omega)
      omega
    have hge2 := psi_range_add_two_ge T.val
    have hs_le : s ≤ troot T.val + 1 := by
      have hK1_le_s : K + 1 ≤ s := by
        refine (le_troot_iff (K + 1) (T.val + K + 1)).mpr ?_
        rw [tri_succ]; omega
      have htri_sm1 : tri (s - 1) ≤ T.val := by
        have hts := tri_succ (s - 1)
        rw [Nat.sub_add_cancel hs_pos] at hts
        have hts_le := tri_troot_le (T.val + K + 1)
        change tri s ≤ T.val + K + 1 at hts_le
        omega
      have := (le_troot_iff (s - 1) T.val).mpr htri_sm1
      omega
    have hpow1 : 2 ^ s ≤ 2 ^ (troot T.val + 1) := Nat.pow_le_pow_right (by norm_num) hs_le
    have hpow2 : 2 ^ s = 2 * 2 ^ (s - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hs_pos]
      ring
    omega
  change psi E_nat - psi (E_nat.erase n) ≤ 2 ^ (s - 1) at h37
  omega

private lemma dist_ge_psi_caseD {n m : ℕ} {u v : Fin (n + 1) → ℕ} {p0 np2 np3 : ℕ}
    (ih : ∀ k < n + 1, ∀ {m' : ℕ} {u' v' : Fin k → ℕ} {q0 q2 q3 : ℕ},
      Valid 4 k u' → q0 < 4 → q2 < 4 → q3 < 4 → q3 ≠ q2 → q3 ≠ q0 → q2 ≠ q0 →
      (∀ i : Fin k, v' i = q2 ∨ v' i = q3) → Path 4 k m' u' v' →
      psi ((univ.filter fun i : Fin k => u' i = q0).image Fin.val) ≤ m')
    {f : Fin (m + 1) → (Fin (n + 1) → ℕ)}
    (hu : Valid 4 (n + 1) u) (h0 : f 0 = u) (hlast : f (Fin.last m) = v)
    (hf : ∀ i : Fin m, Move 4 (n + 1) (f i.castSucc) (f i.succ))
    (hval : ∀ t : Fin (m + 1), Valid 4 (n + 1) (f t))
    (hp0 : p0 < 4) (hnp2_lt : np2 < 4) (hnp3_lt : np3 < 4)
    (hnp32 : np3 ≠ np2) (hnp30 : np3 ≠ p0) (hnp20 : np2 ≠ p0)
    (hv' : ∀ i : Fin (n + 1), v i = np2 ∨ v i = np3)
    {T : Fin (n + 1)} (huT : u T = p0) (hTN : T < Fin.last n)
    (hNE : Fin.last n ∈ univ.filter fun i : Fin (n + 1) => u i = p0)
    (hTK : tri ((univ.filter fun i : Fin (n + 1) => u i = p0).filter fun i => T < i).card ≤ T.val)
    (hE''_avoid : ∀ t : Fin (m + 1), ∀ i ∈
      ((univ.filter fun i : Fin (n + 1) => u i = p0).filter fun i => T < i), f t i ≠ np3)
    {t_x0 t_z0 t_z2 t_x3 : Fin m}
    (hx0_all : ∀ k : Fin (m + 1), k.val ≤ t_x0.val → f k T = p0)
    (hx0_ne : f t_x0.succ T ≠ p0)
    (hz0_all : ∀ k : Fin (m + 1), k.val ≤ t_z0.val → f k (Fin.last n) = p0)
    (hz0_ne : f t_z0.succ (Fin.last n) ≠ p0)
    (hz2_ne : f t_z2.castSucc (Fin.last n) ≠ np2)
    (hz2_all : ∀ k : Fin (m + 1), t_z2.val + 1 ≤ k.val → f k (Fin.last n) = np2)
    (htz0_le_tz2 : t_z0.val ≤ t_z2.val)
    (hx3_eq : f t_x3.succ T = np3) (hx3_ne : f t_x3.castSucc T ≠ np3)
    (htx0_le_tx3 : t_x0.val ≤ t_x3.val) (htx3_lt_tz2 : t_x3.val < t_z2.val) :
    psi ((univ.filter fun i : Fin (n + 1) => u i = p0).image Fin.val) ≤ m := by
  let N : Fin (n + 1) := Fin.last n
  let E : Finset (Fin (n + 1)) := univ.filter fun i => u i = p0
  let E_nat : Finset ℕ := E.image Fin.val
  let E'' : Finset (Fin (n + 1)) := E.filter fun i => T < i
  let K := E''.card
  change psi E_nat ≤ m
  have hNE'' : N ∈ E'' := mem_filter.mpr ⟨hNE, hTN⟩
  have hK_pos : 0 < K := card_pos.mpr ⟨N, hNE''⟩
  let c := f t_z2.castSucc N
  have hc_lt : c < 4 := hval t_z2.castSucc N
  have hc_ne_2 : c ≠ np2 := hz2_ne
  have hc_ne_3 : c ≠ np3 := hE''_avoid t_z2.castSucc N hNE''
  let embT : Fin T.val → Fin (n + 1) := fun j => ⟨j.val, lt_trans j.isLt T.isLt⟩
  have hembT_mono : StrictMono embT := fun _ _ h => h
  have htx0_lt_tz0 : t_x0.val < t_z0.val := by
    by_contra hge; push Not at hge
    have h1 := hx0_all t_z0.castSucc hge
    have h2 := hz0_all t_z0.castSucc (le_refl _)
    have hav := move_avoids_below (hf t_z0) (by rw [h2]; exact hz0_ne) hTN
    exact hav.1 (h1.trans h2.symm)
  obtain ⟨b, hb_lt, hb3, hb2, hbc, hcov_b⟩ :=
    choose_b_caseD hp0 hnp2_lt hnp3_lt hc_lt hnp20 hnp30 hnp32 hc_ne_2 hc_ne_3
  have hz2_in : ∀ j : Fin n,
      f t_z2.succ j.castSucc = np3 ∨ f t_z2.succ j.castSucc = b := by
    intro j
    have hzt2 : f t_z2.succ N = np2 := hz2_all t_z2.succ (le_refl _)
    have hav := move_avoids_below (hf t_z2) (by rw [hzt2]; exact hz2_ne.symm)
      (Fin.castSucc_lt_last j)
    rcases hcov_b _ (hval t_z2.succ j.castSucc) with h | h | h | h
    · exact Or.inl h
    · exact absurd (h.trans hzt2.symm) hav.2.2.2
    · exact absurd h hav.2.2.1
    · exact Or.inr h
  let A : Finset (Fin T.val) := univ.filter fun j => f t_z2.succ (embT j) = np3
  let B : Finset (Fin n) := univ.filter fun j => f t_z2.succ j.castSucc = b
  have hAB_card : T.val + K - 1 ≤ (A.image Fin.val ∪ B.image Fin.val).card := by
    let R1 := range T.val
    let R2 := (E''.erase N).image Fin.val
    have hsub : R1 ∪ R2 ⊆ A.image Fin.val ∪ B.image Fin.val := by
      intro x hx
      rw [mem_union] at hx ⊢
      rcases hx with hx1 | hx2
      · have hxt : x < T.val := mem_range.mp hx1
        have hxn : x < n := lt_trans hxt hTN
        rcases hz2_in ⟨x, hxn⟩ with h3 | hb'
        · exact Or.inl (mem_image.mpr ⟨⟨x, hxt⟩, mem_filter.mpr ⟨mem_univ _, h3⟩, rfl⟩)
        · exact Or.inr (mem_image.mpr ⟨⟨x, hxn⟩, mem_filter.mpr ⟨mem_univ _, hb'⟩, rfl⟩)
      · obtain ⟨i, hi, rfl⟩ := mem_image.mp hx2
        have hi_ne : i ≠ N := ne_of_mem_erase hi
        have hxn : i.val < n := lt_of_le_of_ne (Nat.lt_succ_iff.mp i.isLt)
          (fun h => hi_ne (Fin.ext h))
        have hiE'' : i ∈ E'' := mem_of_mem_erase hi
        rcases hz2_in ⟨i.val, hxn⟩ with h3 | hb'
        · exact absurd h3 (hE''_avoid t_z2.succ i hiE'')
        · exact Or.inr (mem_image.mpr ⟨⟨i.val, hxn⟩, mem_filter.mpr ⟨mem_univ _, hb'⟩, rfl⟩)
    have hdisj : Disjoint R1 R2 := by
      rw [disjoint_left]; intro x hx1 hx2
      have hxt : x < T.val := mem_range.mp hx1
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hx2
      have hiT : T.val < i.val := (mem_filter.mp (mem_of_mem_erase hi)).2
      omega
    have hcR : (R1 ∪ R2).card = T.val + (K - 1) := by
      rw [card_union_of_disjoint hdisj, card_range,
        card_image_of_injective _ Fin.val_injective, card_erase_of_mem hNE'']
    calc T.val + K - 1 = T.val + (K - 1) := by omega
      _ = (R1 ∪ R2).card := hcR.symm
      _ ≤ (A.image Fin.val ∪ B.image Fin.val).card := card_le_card hsub
  have hAB_psi : psi (range (T.val + K + 1)) ≤
      2 * (psi (A.image Fin.val) + psi (B.image Fin.val) + 1) := by
    have hub := psi_union_bound (A.image Fin.val) (B.image Fin.val)
    have hphi_le : phi (T.val + K + 2) ≤ phi ((A.image Fin.val ∪ B.image Fin.val).card + 3) :=
      phi_mono (by omega)
    have hphi_eq : phi (T.val + K + 2) = 2 * psi (range (T.val + K + 1)) + 1 := by
      have := psi_range_phi (T.val + K + 1)
      rw [show T.val + K + 1 + 1 = T.val + K + 2 by omega] at this
      have hp : 1 ≤ phi (T.val + K + 2) := phi_pos (by omega)
      omega
    omega
  let hf_pre := slicePath_moves hf (Nat.zero_le (t_z2.val + 1))
    (show t_z2.val + 1 ≤ m by omega)
  let S_lo : Finset (Fin (n + 1)) := univ.image embT
  let S_T : Finset (Fin (n + 1)) := {T}
  let S_mid : Finset (Fin (n + 1)) := E''.erase N
  let S_N : Finset (Fin (n + 1)) := {N}
  have hSlo_1 : psi (E_nat ∩ range T.val) ≤
      (activeSteps (slicePath_moves hf (Nat.zero_le t_x0.val)
        (le_of_lt t_x0.isLt)) S_lo).card := by
    have hfx0 := slicePath_moves hf (Nat.zero_le t_x0.val) (le_of_lt t_x0.isLt)
    have hpx0 := path_restrict_emb (by rw [slicePath]; exact hval 0) hfx0 embT hembT_mono
    have hst : (fun j : Fin T.val =>
        slicePath f 0 t_x0.val (Nat.zero_le _) (le_of_lt t_x0.isLt) 0 (embT j)) =
        fun j => u (embT j) := by
      funext j; simp [slicePath, h0]
    rw [hst] at hpx0
    have htx0_p0 : f t_x0.castSucc T = p0 := hx0_all t_x0.castSucc (le_refl _)
    obtain ⟨q2, q3, hq2, hq3, hq23, hq20, hq2s, hq30, hq3s, hcovq⟩ :=
      exists_other_two hp0 (hval t_x0.succ T) (Ne.symm hx0_ne)
    have hend_in : ∀ j : Fin T.val,
        slicePath f 0 t_x0.val (Nat.zero_le _) (le_of_lt t_x0.isLt)
          (Fin.last (t_x0.val - 0)) (embT j) = q2 ∨
        slicePath f 0 t_x0.val (Nat.zero_le _) (le_of_lt t_x0.isLt)
          (Fin.last (t_x0.val - 0)) (embT j) = q3 := by
      intro j
      simp only [slicePath, Fin.val_last, zero_add, Nat.sub_zero]
      have hav := move_avoids_below (hf t_x0) (by rw [htx0_p0]; exact hx0_ne)
        (show embT j < T from j.isLt)
      rcases hcovq _ (hval t_x0.castSucc (embT j)) with h | h | h | h
      · exact absurd (h.trans htx0_p0.symm) hav.1
      · exact absurd h hav.2.1
      · exact Or.inl h
      · exact Or.inr h
    have hih1 := ih T.val T.isLt (fun j => hu (embT j))
      hp0 hq2 hq3 hq23.symm hq30 hq20 hend_in hpx0
    have hEq : E_nat ∩ range T.val =
        (univ.filter fun j : Fin T.val => u (embT j) = p0).image Fin.val := by
      ext x
      simp only [E_nat, E, mem_inter, mem_image, mem_filter, mem_univ, true_and, mem_range]
      constructor
      · rintro ⟨⟨i, hi, rfl⟩, hxt⟩
        exact ⟨⟨i.val, hxt⟩, hi, rfl⟩
      · rintro ⟨j, hj, rfl⟩
        exact ⟨⟨embT j, hj, rfl⟩, j.isLt⟩
    rw [hEq]
    exact hih1
  have hSlo_2 : psi (A.image Fin.val) ≤
      (activeSteps (slicePath_moves hf (show t_x3.val + 1 ≤ t_z2.val + 1 by omega)
        (show t_z2.val + 1 ≤ m by omega)) S_lo).card := by
    have hf2 := slicePath_moves hf (show t_x3.val + 1 ≤ t_z2.val + 1 by omega)
      (show t_z2.val + 1 ≤ m by omega)
    have hp2 := path_restrict_emb (hval ⟨t_x3.val + 1, by omega⟩) hf2 embT hembT_mono
    have hp2_rev := path_symm (fun j => hval ⟨t_x3.val + 1, by omega⟩ (embT j)) hp2
    have hst2 : (fun j : Fin T.val =>
        slicePath f (t_x3.val + 1) (t_z2.val + 1) (by omega) (by omega)
          (Fin.last (t_z2.val + 1 - (t_x3.val + 1))) (embT j)) =
        fun j => f t_z2.succ (embT j) := by
      funext j; simp only [slicePath, Fin.val_last]
      congr 1; apply Fin.ext; simp; omega
    rw [hst2] at hp2_rev
    change Path 4 T.val (activeSteps hf2 S_lo).card
      (fun j => f t_z2.succ (embT j)) (fun j => f t_x3.succ (embT j)) at hp2_rev
    obtain ⟨q2, q3, hq2, hq3, hq23, hq23', hq2p, hq33', hq3p, hcovq⟩ :=
      exists_other_two hnp3_lt (hval t_x3.castSucc T) hx3_ne.symm
    have hq_in : ∀ j : Fin T.val,
        f t_x3.succ (embT j) = q2 ∨ f t_x3.succ (embT j) = q3 := by
      intro j
      have hav := move_avoids_below (hf t_x3) (by rw [hx3_eq]; exact hx3_ne.symm)
        (show embT j < T from j.isLt)
      rcases hcovq _ (hval t_x3.succ (embT j)) with h | h | h | h
      · exact absurd (h.trans hx3_eq.symm) hav.2.2.2
      · exact absurd h hav.2.2.1
      · exact Or.inl h
      · exact Or.inr h
    exact ih T.val T.isLt (fun j => hval t_z2.succ (embT j))
      hnp3_lt hq2 hq3 hq23.symm hq33' hq23' hq_in hp2_rev
  have hSlo_tot : psi (E_nat ∩ range T.val) + psi (A.image Fin.val) ≤
      (activeSteps hf_pre S_lo).card := by
    have hadd := activeSteps_slice_add_le (hf := hf_pre)
      (a := 0) (b := t_x0.val) (c := t_x3.val + 1) (d := t_z2.val + 1)
      (Nat.zero_le _) (by omega) (by omega) (le_refl _) S_lo
    have h1eq : (activeSteps
          (slicePath_moves hf_pre (Nat.zero_le t_x0.val) (by omega)) S_lo).card =
        (activeSteps
          (slicePath_moves hf (Nat.zero_le t_x0.val) (le_of_lt t_x0.isLt)) S_lo).card := by
      congr 1; ext i; simp only [activeSteps, mem_filter, mem_univ, true_and]
      have hmd : movedDisk (slicePath_moves hf_pre (Nat.zero_le t_x0.val) (by omega)) i =
          movedDisk (slicePath_moves hf (Nat.zero_le t_x0.val) (le_of_lt t_x0.isLt)) i := by
        apply movedDisk_eq_of_ne
        have h1 : slicePath (slicePath f 0 (t_z2.val + 1) (Nat.zero_le _) (by omega)) 0
            t_x0.val (Nat.zero_le _) (by omega) i.succ =
            slicePath f 0 t_x0.val (Nat.zero_le _) (le_of_lt t_x0.isLt) i.succ := by
          dsimp [slicePath]; congr 1; apply Fin.ext; simp
        have h2 : slicePath (slicePath f 0 (t_z2.val + 1) (Nat.zero_le _) (by omega)) 0
            t_x0.val (Nat.zero_le _) (by omega) i.castSucc =
            slicePath f 0 t_x0.val (Nat.zero_le _) (le_of_lt t_x0.isLt) i.castSucc := by
          dsimp [slicePath]; congr 1; apply Fin.ext; simp
        rw [h1, h2]
        exact (movedDisk_spec (slicePath_moves hf (Nat.zero_le t_x0.val)
          (le_of_lt t_x0.isLt)) i).1
      rw [hmd]
    have h2eq : (activeSteps
          (slicePath_moves hf_pre (show t_x3.val + 1 ≤ t_z2.val + 1 by omega)
            (le_refl _)) S_lo).card =
        (activeSteps (slicePath_moves hf (show t_x3.val + 1 ≤ t_z2.val + 1 by omega)
          (show t_z2.val + 1 ≤ m by omega)) S_lo).card := by
      congr 1; ext i; simp only [activeSteps, mem_filter, mem_univ, true_and]
      have hmd : movedDisk (slicePath_moves hf_pre (show t_x3.val + 1 ≤ t_z2.val + 1 by omega)
            (le_refl _)) i =
          movedDisk (slicePath_moves hf (show t_x3.val + 1 ≤ t_z2.val + 1 by omega)
            (show t_z2.val + 1 ≤ m by omega)) i := by
        apply movedDisk_eq_of_ne
        have h1 : slicePath (slicePath f 0 (t_z2.val + 1) (Nat.zero_le _) (by omega))
            (t_x3.val + 1) (t_z2.val + 1) (by omega) (le_refl _) i.succ =
            slicePath f (t_x3.val + 1) (t_z2.val + 1) (by omega) (by omega) i.succ := by
          dsimp [slicePath]; congr 1; apply Fin.ext; simp
        have h2 : slicePath (slicePath f 0 (t_z2.val + 1) (Nat.zero_le _) (by omega))
            (t_x3.val + 1) (t_z2.val + 1) (by omega) (le_refl _) i.castSucc =
            slicePath f (t_x3.val + 1) (t_z2.val + 1) (by omega) (by omega) i.castSucc := by
          dsimp [slicePath]; congr 1; apply Fin.ext; simp
        rw [h1, h2]
        exact (movedDisk_spec (slicePath_moves hf (show t_x3.val + 1 ≤ t_z2.val + 1 by omega)
          (show t_z2.val + 1 ≤ m by omega)) i).1
      rw [hmd]
    omega
  have hST_ge1 : 1 ≤ (activeSteps hf_pre S_T).card := by
    refine card_pos.mpr ⟨⟨t_x3.val, by omega⟩, ?_⟩
    dsimp [activeSteps]; rw [mem_filter]
    refine ⟨mem_univ _, mem_singleton.mpr (movedDisk_eq_of_ne hf_pre ⟨t_x3.val, by omega⟩ ?_)⟩
    dsimp [slicePath]
    have he1 : (⟨0 + (t_x3.val + 1), by omega⟩ : Fin (m + 1)) = t_x3.succ :=
      Fin.ext (by simp)
    have he2 : (⟨0 + t_x3.val, by omega⟩ : Fin (m + 1)) = t_x3.castSucc :=
      Fin.ext (by simp)
    rw [he1, he2, hx3_eq]; exact hx3_ne.symm
  have hSN_ge1 : 1 ≤ (activeSteps hf_pre S_N).card := by
    refine card_pos.mpr ⟨⟨t_z2.val, by omega⟩, ?_⟩
    dsimp [activeSteps]; rw [mem_filter]
    refine ⟨mem_univ _, mem_singleton.mpr (movedDisk_eq_of_ne hf_pre ⟨t_z2.val, by omega⟩ ?_)⟩
    dsimp [slicePath]
    have he1 : (⟨0 + (t_z2.val + 1), by omega⟩ : Fin (m + 1)) = t_z2.succ :=
      Fin.ext (by simp)
    have he2 : (⟨0 + t_z2.val, by omega⟩ : Fin (m + 1)) = t_z2.castSucc :=
      Fin.ext (by simp)
    rw [he1, he2, hz2_all t_z2.succ (le_refl _)]; exact hz2_ne.symm
  have hSmid_ge : 2 ^ (K - 1) - 1 ≤ (activeSteps hf_pre S_mid).card := by
    have hfz0 := slicePath_moves hf (Nat.zero_le t_z0.val) (le_of_lt t_z0.isLt)
    have hz0s_ne_np3 : f t_z0.succ N ≠ np3 := hE''_avoid t_z0.succ N hNE''
    obtain ⟨np1, hnp1_lt, hnp1_0, hnp1_s, hnp1_3, hcov_z0⟩ :=
      exists_fourth hp0 (hval t_z0.succ N) hnp3_lt (Ne.symm hz0_ne) hnp30.symm hz0s_ne_np3
    have hst_m : ∀ i ∈ S_mid,
        slicePath f 0 t_z0.val (Nat.zero_le _) (le_of_lt t_z0.isLt) 0 i = p0 := fun i hi => by
      change f 0 i = p0
      rw [h0]
      exact (mem_filter.mp (mem_filter.mp (mem_of_mem_erase hi)).1).2
    have hen_m : ∀ i ∈ S_mid,
        slicePath f 0 t_z0.val (Nat.zero_le _) (le_of_lt t_z0.isLt)
          (Fin.last (t_z0.val - 0)) i = np1 := by
      intro i hi
      simp only [slicePath, Fin.val_last, zero_add, Nat.sub_zero]
      have hi_ne : i ≠ N := ne_of_mem_erase hi
      have hi_lt : i < N := show i.val < n from
        lt_of_le_of_ne (Nat.lt_succ_iff.mp i.isLt) (fun h => hi_ne (Fin.ext h))
      have hzt0 : f t_z0.castSucc N = p0 := hz0_all t_z0.castSucc (le_refl _)
      have hav := move_avoids_below (hf t_z0) (by rw [hzt0]; exact hz0_ne) hi_lt
      have hnot3 : f t_z0.castSucc i ≠ np3 :=
        hE''_avoid t_z0.castSucc i (mem_of_mem_erase hi)
      rcases hcov_z0 _ (hval t_z0.castSucc i) with h | h | h | h
      · exact absurd (h.trans hzt0.symm) hav.1
      · exact absurd h hav.2.1
      · exact absurd h hnot3
      · exact h
    have hav_m : ∀ t : Fin (t_z0.val - 0 + 1), ∀ i ∈ S_mid,
        slicePath f 0 t_z0.val (Nat.zero_le _) (le_of_lt t_z0.isLt) t i ≠ np3 :=
      fun t i hi => hE''_avoid ⟨0 + t.val, by omega⟩ i (mem_of_mem_erase hi)
    have hlb_m := bousch_case_subpath_3peg (by rw [slicePath]; exact hval 0) hfz0 S_mid
      p0 np1 np3 hp0 hnp1_lt hnp3_lt hnp1_0.symm hnp30.symm hnp1_3 hst_m hen_m hav_m
    rw [card_erase_of_mem hNE''] at hlb_m
    let g_emb : Fin (t_z0.val - 0) ↪ Fin (t_z2.val + 1 - 0) :=
      ⟨fun i => ⟨i.val, by omega⟩,
        fun i j h => Fin.ext (by simpa using congrArg Fin.val h)⟩
    have hle_pre : (activeSteps hfz0 S_mid).card ≤ (activeSteps hf_pre S_mid).card := by
      rw [← card_map g_emb]
      refine card_le_card fun idx hidx => ?_
      obtain ⟨i, hi, rfl⟩ := mem_map.mp hidx
      dsimp [activeSteps] at hi ⊢; rw [mem_filter] at hi ⊢
      refine ⟨mem_univ _, ?_⟩
      have hmd : movedDisk hf_pre (g_emb i) = movedDisk hfz0 i :=
        movedDisk_eq_of_ne hf_pre (g_emb i) (movedDisk_spec hfz0 i).1
      rw [hmd]; exact hi.2
    exact le_trans hlb_m hle_pre
  have hdisj_lo_T : Disjoint S_lo S_T := by
    rw [disjoint_singleton_right, mem_image]
    rintro ⟨j, _, hj⟩
    have hv := congrArg Fin.val hj; dsimp [embT] at hv; exact ne_of_lt j.isLt hv
  have hdisj_lo_mid : Disjoint S_lo S_mid := by
    rw [disjoint_left]; intro x hx1 hx2
    obtain ⟨j, _, rfl⟩ := mem_image.mp hx1
    have hTlt : T.val < j.val := (mem_filter.mp (mem_of_mem_erase hx2)).2
    exact not_lt_of_gt j.isLt hTlt
  have hdisj_lo_N : Disjoint S_lo S_N := by
    rw [disjoint_singleton_right, mem_image]
    rintro ⟨j, _, hj⟩
    have hv := congrArg Fin.val hj; dsimp [embT] at hv
    have := lt_trans j.isLt hTN; omega
  have hdisj_T_mid : Disjoint S_T S_mid := by
    rw [disjoint_singleton_left]
    intro h; exact lt_irrefl T (mem_filter.mp (mem_of_mem_erase h)).2
  have hdisj_T_N : Disjoint S_T S_N := disjoint_singleton.mpr (ne_of_lt hTN)
  have hdisj_mid_N : Disjoint S_mid S_N :=
    disjoint_singleton_right.mpr (notMem_erase N E'')
  have hpre_tot : (activeSteps hf_pre S_lo).card + (activeSteps hf_pre S_T).card +
      (activeSteps hf_pre S_mid).card + (activeSteps hf_pre S_N).card ≤ t_z2.val + 1 := by
    have hd1 := activeSteps_disjoint hf_pre hdisj_lo_T
    have hd2 := activeSteps_disjoint hf_pre
      (disjoint_union_left.mpr ⟨hdisj_lo_mid, hdisj_T_mid⟩)
    have hd3 := activeSteps_disjoint hf_pre
      (disjoint_union_left.mpr ⟨disjoint_union_left.mpr ⟨hdisj_lo_N, hdisj_T_N⟩, hdisj_mid_N⟩)
    have hstep1 : activeSteps hf_pre S_lo ∪ activeSteps hf_pre S_T =
        activeSteps hf_pre (S_lo ∪ S_T) := by
      ext i; simp only [activeSteps, mem_union, mem_filter, mem_univ, true_and]
    have hstep2 : activeSteps hf_pre (S_lo ∪ S_T) ∪ activeSteps hf_pre S_mid =
        activeSteps hf_pre (S_lo ∪ S_T ∪ S_mid) := by
      ext i; simp only [activeSteps, mem_union, mem_filter, mem_univ, true_and]
    have hstep3 : activeSteps hf_pre (S_lo ∪ S_T ∪ S_mid) ∪ activeSteps hf_pre S_N =
        activeSteps hf_pre (S_lo ∪ S_T ∪ S_mid ∪ S_N) := by
      ext i; simp only [activeSteps, mem_union, mem_filter, mem_univ, true_and]
    rw [← card_union_of_disjoint hd1, hstep1, ← card_union_of_disjoint hd2, hstep2,
      ← card_union_of_disjoint hd3, hstep3]
    exact le_trans (activeSteps_le_len hf_pre _) (by omega)
  have hB_le : psi (B.image Fin.val) ≤ m - (t_z2.val + 1) := by
    have hfz2 := slicePath_moves hf (show t_z2.val + 1 ≤ m by omega) (le_refl m)
    have hp_B := path_restrict_emb (hval ⟨t_z2.val + 1, by omega⟩) hfz2
      Fin.castSucc (fun _ _ h => h)
    have hst_B : (fun j : Fin n =>
        slicePath f (t_z2.val + 1) m (show t_z2.val + 1 ≤ m by omega) (le_refl m)
          0 j.castSucc) = fun j => f t_z2.succ j.castSucc := by
      funext j; simp only [slicePath, Fin.val_zero, add_zero]; rfl
    have hen_B : (fun j : Fin n =>
        slicePath f (t_z2.val + 1) m (show t_z2.val + 1 ≤ m by omega) (le_refl m)
          (Fin.last (m - (t_z2.val + 1))) j.castSucc) = fun j => v j.castSucc := by
      funext j; simp only [slicePath, Fin.val_last]
      have heq : (⟨t_z2.val + 1 + (m - (t_z2.val + 1)), by omega⟩ : Fin (m + 1)) =
          Fin.last m := Fin.ext (by simp)
      rw [heq, hlast]
    rw [hst_B, hen_B] at hp_B
    have hih_B := ih n (Nat.lt_succ_self n) (fun j => hval t_z2.succ j.castSucc)
      hb_lt hnp2_lt hnp3_lt hnp32 hb3.symm hb2.symm (fun j => hv' j.castSucc) hp_B
    exact le_trans hih_B (activeSteps_le_len hfz2 _)
  have hpsi_add_bd : psi E_nat - psi (E_nat ∩ range T.val) ≤
      psi (range (T.val + (K + 1))) - psi (range T.val) := by
    have hEq : E_nat = (E_nat ∩ range T.val) ∪ (insert T E'').image Fin.val := by
      ext x
      simp only [E_nat, E, E'', mem_union, mem_inter, mem_range, mem_image, mem_insert,
        mem_filter, mem_univ, true_and]
      constructor
      · rintro ⟨i, hi, rfl⟩
        rcases lt_trichotomy i.val T.val with hlt | heq | hgt
        · exact Or.inl ⟨⟨i, hi, rfl⟩, hlt⟩
        · exact Or.inr ⟨T, Or.inl rfl, heq.symm⟩
        · exact Or.inr ⟨i, Or.inr ⟨hi, hgt⟩, rfl⟩
      · rintro (⟨⟨i, hi, rfl⟩, _⟩ | ⟨i, hi, rfl⟩)
        · exact ⟨i, hi, rfl⟩
        · rcases hi with hiT | ⟨hi', _⟩
          · exact ⟨i, by rw [hiT]; exact huT, rfl⟩
          · exact ⟨i, hi', rfl⟩
    have hEq_sub : psi E_nat - psi (E_nat ∩ range T.val) =
        psi ((E_nat ∩ range T.val) ∪ (insert T E'').image Fin.val) -
          psi (E_nat ∩ range T.val) := by rw [← hEq]
    rw [hEq_sub]
    apply psi_add (s := K + 1) inter_subset_right
      (by simpa only [Nat.add_sub_cancel] using hTK)
    rw [card_image_of_injective _ Fin.val_injective]
    have hTnot : T ∉ E'' := fun h => lt_irrefl T (mem_filter.mp h).2
    rw [card_insert_of_notMem hTnot]
  have hrange_le : psi (range (T.val + (K + 1))) ≤
      2 * psi (range T.val) + 2 ^ K := by
    simpa using psi_range_le_add T.val (K + 1)
  have hrange_eq : T.val + (K + 1) = T.val + K + 1 := by omega
  rw [hrange_eq] at hpsi_add_bd hrange_le
  have hp_pos : 1 ≤ 2 ^ (K - 1) := Nat.one_le_pow _ _ (by norm_num)
  have hpow_K : 2 ^ K = 2 * 2 ^ (K - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hK_pos]
    ring
  have hmono_T : psi (range T.val) ≤ psi (range (T.val + K + 1)) :=
    psi_mono (range_mono (by omega))
  omega

private lemma dist_ge_psi :
    ∀ n {m : ℕ} {u v : Fin n → ℕ} {p0 p2 p3 : ℕ},
      Valid 4 n u →
      p0 < 4 → p2 < 4 → p3 < 4 → p3 ≠ p2 → p3 ≠ p0 → p2 ≠ p0 →
      (∀ i : Fin n, v i = p2 ∨ v i = p3) →
      Path 4 n m u v →
      psi ((univ.filter fun i : Fin n => u i = p0).image Fin.val) ≤ m := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro m u v p0 p2 p3 hu hp0 hp2 hp3 hp32 hp30 hp20 hv hpath
    cases n with
    | zero =>
      have hemp : (univ.filter fun i : Fin 0 => u i = p0).image Fin.val = ∅ := by simp
      rw [hemp, psi_empty]; exact Nat.zero_le _
    | succ n =>
      rcases hpath with ⟨f, h0, hlast, hf⟩
      have hval := path_valid (by rwa [h0]) hf
      let N : Fin (n + 1) := Fin.last n
      let E : Finset (Fin (n + 1)) := univ.filter fun i => u i = p0
      let E_nat : Finset ℕ := E.image Fin.val
      -- Case 0: N ∉ E
      by_cases hNE : N ∈ E
      swap
      · have hp_sub := path_restrict_emb (by rwa [h0]) hf Fin.castSucc (fun _ _ h => h)
        have hih := ih n (Nat.lt_succ_self n) (fun j => hu j.castSucc) hp0 hp2 hp3 hp32 hp30 hp20
          (fun j => hv j.castSucc) (by simpa [h0, hlast] using hp_sub)
        have hEq : E_nat = (univ.filter fun j : Fin n => u j.castSucc = p0).image Fin.val := by
          ext x
          simp only [E_nat, E, mem_image, mem_filter, mem_univ, true_and]
          constructor
          · rintro ⟨i, hi, rfl⟩
            have hiN : i ≠ N := fun h => hNE (by rw [← h]; exact mem_filter.mpr ⟨mem_univ _, hi⟩)
            have hilt : i.val < n := lt_of_le_of_ne (Nat.lt_succ_iff.mp i.isLt)
              (fun h => hiN (Fin.ext h))
            exact ⟨⟨i.val, hilt⟩, hi, rfl⟩
          · rintro ⟨j, hj, rfl⟩
            exact ⟨j.castSucc, hj, rfl⟩
        change psi E_nat ≤ m
        rw [hEq]
        exact le_trans hih (activeSteps_le_len hf _)
      -- Case 1: N ∈ E, so u N = p0
      change psi E_nat ≤ m
      have huN : u N = p0 := (mem_filter.mp hNE).2
      let np2 := v N
      let np3 := if np2 = p2 then p3 else p2
      have hnp2_cases : np2 = p2 ∨ np2 = p3 := hv N
      have hnp2_lt : np2 < 4 := by rcases hnp2_cases with h | h <;> rw [h] <;> assumption
      have hnp3_lt : np3 < 4 := by dsimp [np3]; split_ifs <;> assumption
      have hnp20 : np2 ≠ p0 := by rcases hnp2_cases with h | h <;> rw [h] <;> assumption
      have hnp30 : np3 ≠ p0 := by dsimp [np3]; split_ifs <;> assumption
      have hnp32 : np3 ≠ np2 := by
        dsimp [np3]; rcases hnp2_cases with h | h <;> simp [h, hp32, hp32.symm]
      have hv' : ∀ i : Fin (n + 1), v i = np2 ∨ v i = np3 := fun i => by
        rcases hv i with hi | hi <;> rcases hnp2_cases with h2 | h2 <;>
          simp [np3, hi, h2, hp32, hp32.symm]
      -- E' = disks in E that ever visit np3
      let E' : Finset (Fin (n + 1)) := E.filter fun i => ∃ t : Fin (m + 1), f t i = np3
      -- Subcase 1a: E' = ∅
      by_cases hE' : E' = ∅
      · have havoid : ∀ t : Fin (m + 1), ∀ i ∈ E, f t i ≠ np3 := fun t i hi hEq => by
          have : i ∈ E' := mem_filter.mpr ⟨hi, t, hEq⟩
          rw [hE'] at this; exact notMem_empty _ this
        have hstart : ∀ i ∈ E, f 0 i = p0 := fun i hi => by rw [h0]; exact (mem_filter.mp hi).2
        have hend : ∀ i ∈ E, f (Fin.last m) i = np2 := fun i hi => by
          rw [hlast]
          rcases hv' i with h | h
          · exact h
          · exfalso; exact havoid (Fin.last m) i hi (by rw [hlast]; exact h)
        have hlb := bousch_case_subpath_3peg (by rwa [h0]) hf E p0 np2 np3
          hp0 hnp2_lt hnp3_lt hnp20.symm hnp30.symm hnp32.symm hstart hend havoid
        have hcard_eq : E_nat.card = E.card := card_image_of_injective E Fin.val_injective
        calc psi E_nat ≤ 2 ^ E_nat.card - 1 := psi_le_exp E_nat
          _ = 2 ^ E.card - 1 := by rw [hcard_eq]
          _ ≤ (activeSteps hf E).card := hlb
          _ ≤ m := activeSteps_le_len hf E
      -- Subcase 1b: E' is nonempty
      have hE'_ne : E'.Nonempty := nonempty_iff_ne_empty.mpr hE'
      let T : Fin (n + 1) := E'.max' hE'_ne
      have hT_mem' : T ∈ E' := max'_mem E' hE'_ne
      have hT_mem : T ∈ E := (mem_filter.mp hT_mem').1
      have huT : u T = p0 := (mem_filter.mp hT_mem).2
      obtain ⟨t_hit, ht_hit⟩ := (mem_filter.mp hT_mem').2
      let E'' : Finset (Fin (n + 1)) := E.filter fun i => T < i
      let K := E''.card
      have hE''_avoid : ∀ t : Fin (m + 1), ∀ i ∈ E'', f t i ≠ np3 := fun t i hi heq => by
        rw [mem_filter] at hi
        have hi' : i ∈ E' := mem_filter.mpr ⟨hi.1, t, heq⟩
        have hle : i ≤ T := le_max' E' i hi'
        exact not_lt_of_ge hle hi.2
      have hTK_le : T.val + K ≤ n := by
        let lo : Finset (Fin (n + 1)) := univ.filter fun i => i.val ≤ T.val
        have hdisj : Disjoint lo E'' := by
          rw [disjoint_left]; intro i hi1 hi2
          rw [mem_filter] at hi1 hi2
          have : T.val < i.val := hi2.2
          omega
        have hlo_card : lo.card = T.val + 1 := by
          have heq : lo.image Fin.val = range (T.val + 1) := by
            ext x; simp only [lo, mem_image, mem_filter, mem_univ, true_and, mem_range]
            constructor
            · rintro ⟨i, hi, rfl⟩; omega
            · intro hx; exact ⟨⟨x, by have := T.isLt; omega⟩, by dsimp only; omega, rfl⟩
          rw [← card_image_of_injective lo Fin.val_injective, heq, card_range]
        have hun : (lo ∪ E'').card ≤ n + 1 := by
          calc (lo ∪ E'').card ≤ (univ : Finset (Fin (n + 1))).card := card_le_card (subset_univ _)
            _ = n + 1 := by simp
        rw [card_union_of_disjoint hdisj, hlo_card] at hun
        omega
      -- Key timestamps t_x0, t_x3, t_z0, t_z2
      have hvT_ne : f (Fin.last m) T ≠ p0 := by
        rw [hlast]; rcases hv' T with h | h <;> rw [h] <;> assumption
      have hvN_eq : f (Fin.last m) N = np2 := by rw [hlast]
      obtain ⟨t_x0, hx0_all, hx0_ne⟩ := exists_first_exit f T p0 (by rw [h0]; exact huT) hvT_ne
      obtain ⟨t_z0, hz0_all, hz0_ne⟩ := exists_first_exit f N p0 (by rw [h0]; exact huN)
        (by rw [hvN_eq]; exact hnp20)
      obtain ⟨t_z2, hz2_ne, hz2_all⟩ := exists_last_not f N np2
        (by rw [h0, huN]; exact hnp20.symm) hvN_eq
      have htz0_le_tz2 : t_z0.val ≤ t_z2.val := by
        by_contra hgt; push Not at hgt
        have h1 := hz2_all t_z0.castSucc (by simp only [Fin.val_castSucc]; omega)
        have h2 := hz0_all t_z0.castSucc (le_refl _)
        exact hnp20 (h1.symm.trans h2)
      -- t_x3: first step where T reaches np3 (after t_x0)
      have hhit_gt : t_x0.val < t_hit.val := by
        by_contra hle; push Not at hle
        have h1 := hx0_all t_hit hle
        exact hnp30 (ht_hit.symm.trans h1)
      have hex_x3 : ∃ k : ℕ, ∃ hk : k < m + 1, f ⟨k, hk⟩ T = np3 := ⟨t_hit.val, t_hit.isLt, ht_hit⟩
      let k_x3 := Nat.find hex_x3
      obtain ⟨hk_x3_lt, hk_x3_eq⟩ := Nat.find_spec hex_x3
      have hk_x3_gt : t_x0.val < k_x3 := by
        by_contra hle; push Not at hle
        have h1 := hx0_all ⟨k_x3, hk_x3_lt⟩ hle
        exact hnp30 (hk_x3_eq.symm.trans h1)
      let t_x3 : Fin m := ⟨k_x3 - 1, by omega⟩
      have hx3_eq : f t_x3.succ T = np3 := by
        have heq : t_x3.succ = ⟨k_x3, hk_x3_lt⟩ := Fin.ext (by simp [t_x3]; omega)
        rw [heq]; exact hk_x3_eq
      have hx3_ne : f t_x3.castSucc T ≠ np3 := by
        intro h
        exact Nat.find_min hex_x3 (show t_x3.val < k_x3 by dsimp [t_x3]; omega) ⟨by omega, h⟩
      have htx0_le_tx3 : t_x0.val ≤ t_x3.val := by dsimp [t_x3]; omega
      -- Bound (3.3): psi (E_nat.erase n) ≤ t_z0.val
      have h33 : psi (E_nat.erase n) ≤ t_z0.val := by
        have htz0_p0 : f t_z0.castSucc N = p0 := hz0_all t_z0.castSucc (le_refl _)
        obtain ⟨pp2, pp3, hpp2, hpp3, hpp23, hpp2_0, hpp2_s, hpp3_0, hpp3_s, hcov⟩ :=
          exists_other_two hp0 (hval t_z0.succ N) (Ne.symm hz0_ne)
        have hfz0 := slicePath_moves hf (Nat.zero_le t_z0.val) (le_of_lt t_z0.isLt)
        have hpz0 := path_restrict_emb (by rw [slicePath]; exact hval 0) hfz0
          Fin.castSucc (fun _ _ h => h)
        have hstart : (fun j : Fin n =>
            slicePath f 0 t_z0.val (Nat.zero_le _) (le_of_lt t_z0.isLt) 0 j.castSucc) =
            fun j => u j.castSucc := by funext j; simp [slicePath, h0]
        rw [hstart] at hpz0
        have hend_in : ∀ j : Fin n,
            slicePath f 0 t_z0.val (Nat.zero_le _) (le_of_lt t_z0.isLt)
              (Fin.last (t_z0.val - 0)) j.castSucc = pp2 ∨
            slicePath f 0 t_z0.val (Nat.zero_le _) (le_of_lt t_z0.isLt)
              (Fin.last (t_z0.val - 0)) j.castSucc = pp3 := by
          intro j
          simp only [slicePath, Fin.val_last, zero_add, Nat.sub_zero]
          have hav := move_avoids_below (hf t_z0) (by rw [htz0_p0]; exact hz0_ne)
            (Fin.castSucc_lt_last j)
          rcases hcov _ (hval t_z0.castSucc j.castSucc) with h | h | h | h
          · exact absurd (h.trans htz0_p0.symm) hav.1
          · exact absurd h hav.2.1
          · exact Or.inl h
          · exact Or.inr h
        have hih := ih n (Nat.lt_succ_self n) (fun j => hu j.castSucc)
          hp0 hpp2 hpp3 hpp23.symm hpp3_0 hpp2_0 hend_in hpz0
        have hEq : E_nat.erase n =
            (univ.filter fun j : Fin n => u j.castSucc = p0).image Fin.val := by
          ext x; simp only [E_nat, E, mem_erase, mem_image, mem_filter, mem_univ, true_and]
          constructor
          · rintro ⟨hxn, i, hi, rfl⟩
            exact ⟨⟨i.val, lt_of_le_of_ne (Nat.lt_succ_iff.mp i.isLt) hxn⟩, hi, rfl⟩
          · rintro ⟨j, hj, rfl⟩
            exact ⟨ne_of_lt j.isLt, j.castSucc, hj, rfl⟩
        rw [hEq]
        exact le_trans hih (le_trans (activeSteps_le_len hfz0 _) (by omega))
      -- Subcase A: T.val < tri K
      by_cases hTK : T.val < tri K
      · have hK_pos : 0 < K := by
          by_contra h0'; push Not at h0'
          have hK0 : K = 0 := by omega
          rw [hK0, tri_zero] at hTK; omega
        have hTN : T < N := by change T.val < n; omega
        have hNE'' : N ∈ E'' := mem_filter.mpr ⟨hNE, hTN⟩
        -- (3.5): psi E_nat - psi (E_nat.erase n) ≤ 2 ^ (K - 1)
        have h35 : psi E_nat - psi (E_nat.erase n) ≤ 2 ^ (K - 1) := by
          apply psi_delta _ (mem_image.mpr ⟨N, hNE, rfl⟩)
          have hsub : E_nat \ range (tri K) ⊆ E''.image Fin.val := by
            intro x hx
            rw [mem_sdiff, mem_range, not_lt] at hx
            obtain ⟨i, hi, rfl⟩ := mem_image.mp hx.1
            exact mem_image.mpr ⟨i, mem_filter.mpr ⟨hi, show T.val < i.val by omega⟩, rfl⟩
          calc (E_nat \ range (tri K)).card ≤ (E''.image Fin.val).card := card_le_card hsub
            _ = K := card_image_of_injective E'' Fin.val_injective
        -- On [t_z2 + 1 .. m], restrict to E'' \ {N} on 3 pegs avoiding np3
        have hz2p_ne_np3 : f t_z2.castSucc N ≠ np3 := hE''_avoid t_z2.castSucc N hNE''
        obtain ⟨p1, hp1_lt, hp1_z, hp1_2, hp1_3, hcov4⟩ :=
          exists_fourth (hval t_z2.castSucc N) hnp2_lt hnp3_lt hz2_ne hz2p_ne_np3 hnp32.symm
        let S := E''.erase N
        have hS_card : S.card = K - 1 := card_erase_of_mem hNE''
        have hfz2 := slicePath_moves hf (show t_z2.val + 1 ≤ m by omega) (le_refl m)
        have hstart_S : ∀ i ∈ S,
            slicePath f (t_z2.val + 1) m (show t_z2.val + 1 ≤ m by omega) (le_refl m) 0 i = p1 := by
          intro i hi
          simp only [slicePath, Fin.val_zero, add_zero]
          have hi_ne : i ≠ N := ne_of_mem_erase hi
          have hi_lt : i < N := show i.val < n from
            lt_of_le_of_ne (Nat.lt_succ_iff.mp i.isLt) (fun h => hi_ne (Fin.ext h))
          have hiE'' : i ∈ E'' := mem_of_mem_erase hi
          have hzt2 : f t_z2.succ N = np2 := hz2_all t_z2.succ (le_refl _)
          have hav := move_avoids_below (hf t_z2) (by rw [hzt2]; exact hz2_ne.symm) hi_lt
          have hnot3 : f t_z2.succ i ≠ np3 := hE''_avoid t_z2.succ i hiE''
          rcases hcov4 _ (hval t_z2.succ i) with h | h | h | h
          · exact absurd h hav.2.2.1
          · exact absurd (h.trans hzt2.symm) hav.2.2.2
          · exact absurd h hnot3
          · exact h
        have hend_S : ∀ i ∈ S,
            slicePath f (t_z2.val + 1) m (show t_z2.val + 1 ≤ m by omega) (le_refl m)
              (Fin.last (m - (t_z2.val + 1))) i = np2 := by
          intro i hi
          simp only [slicePath, Fin.val_last]
          have heq : (⟨t_z2.val + 1 + (m - (t_z2.val + 1)), by omega⟩ : Fin (m + 1)) =
              Fin.last m := Fin.ext (by simp)
          rw [heq, hlast]
          rcases hv' i with h | h
          · exact h
          · exfalso
            exact hE''_avoid (Fin.last m) i (mem_of_mem_erase hi) (by rw [hlast]; exact h)
        have havoid_S : ∀ t : Fin (m - (t_z2.val + 1) + 1), ∀ i ∈ S,
            slicePath f (t_z2.val + 1) m (show t_z2.val + 1 ≤ m by omega) (le_refl m) t i ≠ np3 :=
          fun t i hi => hE''_avoid ⟨t_z2.val + 1 + t.val, by omega⟩ i (mem_of_mem_erase hi)
        have hlb_S := bousch_case_subpath_3peg (hval ⟨t_z2.val + 1, by omega⟩) hfz2 S p1 np2 np3
          hp1_lt hnp2_lt hnp3_lt hp1_2 hp1_3 hnp32.symm hstart_S hend_S havoid_S
        have htail : 2 ^ (K - 1) - 1 ≤ m - (t_z2.val + 1) := by
          rw [hS_card] at hlb_S
          exact le_trans hlb_S (activeSteps_le_len hfz2 S)
        have hp_pos : 1 ≤ 2 ^ (K - 1) := Nat.one_le_pow _ _ (by norm_num)
        omega
      -- Now assume tri K ≤ T.val
      push Not at hTK
      let s := troot (T.val + K + 1)
      have hs_pos : 1 ≤ s := troot_pos (by omega)
      -- (3.7): psi E_nat - psi (E_nat.erase n) ≤ 2 ^ (s - 1)
      have h37 : psi E_nat - psi (E_nat.erase n) ≤ 2 ^ (s - 1) := by
        apply psi_delta _ (mem_image.mpr ⟨N, hNE, rfl⟩)
        have hsub : E_nat \ range (tri s) ⊆
            E''.image Fin.val ∪ (range (T.val + 1) \ range (tri s)) := by
          intro x hx
          rw [mem_sdiff, mem_range, not_lt] at hx
          obtain ⟨i, hi, rfl⟩ := mem_image.mp hx.1
          rw [mem_union]
          by_cases hit : T.val < i.val
          · exact Or.inl (mem_image.mpr ⟨i, mem_filter.mpr ⟨hi, hit⟩, rfl⟩)
          · exact Or.inr (mem_sdiff.mpr ⟨mem_range.mpr (by omega), by rw [mem_range]; omega⟩)
        have hc1 : (E_nat \ range (tri s)).card ≤
            K + (range (T.val + 1) \ range (tri s)).card := by
          have := le_trans (card_le_card hsub) (card_union_le _ _)
          rwa [card_image_of_injective E'' Fin.val_injective] at this
        have hc2 : (range (T.val + 1) \ range (tri s)).card = T.val + 1 - tri s := by
          by_cases hle : tri s ≤ T.val + 1
          · rw [card_sdiff_of_subset (range_mono hle), card_range, card_range]
          · rw [sdiff_eq_empty_iff_subset.mpr (range_mono (by omega)), card_empty]; omega
        have hK_le_s : K ≤ s := by
          have : K ≤ troot T.val := (le_troot_iff K T.val).mpr hTK
          exact le_trans this (troot_mono (by omega))
        have hlt : T.val + K + 1 < tri (s + 1) := lt_tri_troot_succ (T.val + K + 1)
        rw [tri_succ] at hlt
        change (E_nat \ range (tri s)).card ≤ s
        omega
      -- Subcase B: K = 0
      by_cases hK0 : K = 0
      · have hE''_empty : E'' = ∅ := card_eq_zero.mp hK0
        have hTN : T = N := by
          apply Fin.ext
          by_contra hne
          have hlt : T < N := show T.val < n from
            lt_of_le_of_ne (Nat.lt_succ_iff.mp T.isLt) hne
          have hmem : N ∈ E'' := mem_filter.mpr ⟨hNE, hlt⟩
          rw [hE''_empty] at hmem; exact notMem_empty _ hmem
        have htx0_eq : t_x0 = t_z0 := by
          apply Fin.ext
          rcases lt_trichotomy t_x0.val t_z0.val with hlt | heq | hgt
          · exfalso
            exact hx0_ne
              (by rw [hTN]; exact hz0_all t_x0.succ (by simp only [Fin.val_succ]; omega))
          · exact heq
          · exfalso
            exact hz0_ne
              (by rw [← hTN]; exact hx0_all t_z0.succ (by simp only [Fin.val_succ]; omega))
        have htz0_le_tx3 : t_z0.val ≤ t_x3.val := by rw [← htx0_eq]; exact htx0_le_tx3
        have htx3_lt_tz2 : t_x3.val < t_z2.val := by
          by_contra hge; push Not at hge
          have h1 := hz2_all t_x3.succ (by simp only [Fin.val_succ]; omega)
          rw [← hTN] at h1
          exact hnp32 (hx3_eq.symm.trans h1)
        have hs_eq : s = troot (n + 1) := by dsimp [s]; rw [hK0, hTN]; rfl
        rw [hs_eq] at h37
        exact dist_ge_psi_caseB ih hlast hf hval hp0 hnp2_lt hnp3_lt hnp32 hnp30 hnp20 hv'
          hz0_all hz0_ne hz2_ne hz2_all htz0_le_tz2 htz0_le_tx3 htx3_lt_tz2
          (by change f t_x3.succ N = np3; rwa [← hTN])
          (by change f t_x3.castSucc N ≠ np3; rwa [← hTN]) h33 h37
      -- Now K > 0 and tri K ≤ T.val
      have hK_pos : 0 < K := Nat.pos_of_ne_zero hK0
      have hTN : T < N := by change T.val < n; omega
      have hNE'' : N ∈ E'' := mem_filter.mpr ⟨hNE, hTN⟩
      have htx3_ne_tz2 : t_x3 ≠ t_z2 := by
        intro heq
        have h1 : movedDisk hf t_x3 = T :=
          movedDisk_eq_of_ne hf t_x3 (by rw [hx3_eq]; exact hx3_ne.symm)
        have h2 : movedDisk hf t_z2 = N :=
          movedDisk_eq_of_ne hf t_z2 (by rw [hz2_all t_z2.succ (le_refl _)]; exact hz2_ne.symm)
        rw [heq] at h1
        exact ne_of_lt hTN (h1.symm.trans h2)
      -- Split into Subcase C (t_z2 < t_x3) vs Subcase D (t_x3 < t_z2)
      rcases lt_or_gt_of_ne (fun h => htx3_ne_tz2 (Fin.ext h)) with htx3_lt_tz2 | htz2_lt_tx3
      swap
      · -- Subcase C: t_z2.val < t_x3.val
        exact dist_ge_psi_caseC ih hlast hf hval hp0 hnp2_lt hnp3_lt hnp32 hnp30 hnp20 hv'
          hTN hK_pos hTK hz2_ne hz2_all (hE''_avoid t_z2.castSucc N hNE'')
          htz0_le_tz2 htz2_lt_tx3 hx3_eq hx3_ne h33 h37
      · -- Subcase D: t_x3.val < t_z2.val
        exact dist_ge_psi_caseD ih hu h0 hlast hf hval hp0 hnp2_lt hnp3_lt hnp32 hnp30 hnp20 hv'
          huT hTN hNE hTK hE''_avoid hx0_all hx0_ne hz0_all hz0_ne hz2_ne hz2_all htz0_le_tz2
          hx3_eq hx3_ne htx0_le_tx3 htx3_lt_tz2

/-! ### Part 5: Exact optimality for 4 pegs (`FourPegs`) -/

private lemma solves4_ge_phi {n m : ℕ} (hn : 1 ≤ n) (h : Solves 4 n m) : phi n ≤ m := by
  cases n with
  | zero => omega
  | succ n =>
    rcases h with ⟨f, h0, hlast, hf⟩
    have hu : Valid 4 (n + 1) (f 0) := fun _ => by rw [h0]; norm_num
    have hval := path_valid hu hf
    let N : Fin (n + 1) := Fin.last n
    obtain ⟨t0, ht0_all, ht0_ne⟩ := exists_first_exit f N 0 (by rw [h0]) (by rw [hlast]; norm_num)
    obtain ⟨t1, ht1_ne, ht1_all⟩ := exists_last_not f N 1 (by rw [h0]; norm_num) (by rw [hlast])
    have ht0_le_t1 : t0.val ≤ t1.val := by
      by_contra hgt; push Not at hgt
      have h1 := ht1_all t0.castSucc (by simp only [Fin.val_castSucc]; omega)
      have h2 := ht0_all t0.castSucc (le_refl _)
      omega
    -- [0 .. t0] restricted to Fin n gives psi (range n) ≤ t0
    have hf0 := slicePath_moves hf (Nat.zero_le t0.val) (le_of_lt t0.isLt)
    have hp0 := path_restrict_emb (by change Valid 4 (n + 1) (f 0); exact hu) hf0
      Fin.castSucc (fun _ _ h => h)
    have hst0 : (fun j : Fin n =>
        slicePath f 0 t0.val (Nat.zero_le _) (le_of_lt t0.isLt) 0 j.castSucc) =
        fun _ => 0 := by funext j; simp [slicePath, h0]
    rw [hst0] at hp0
    have hzt0 : f t0.castSucc N = 0 := ht0_all t0.castSucc (le_refl _)
    obtain ⟨q2, q3, hq2, hq3, hq23, hq20, hq2s, hq30, hq3s, hcov0⟩ :=
      exists_other_two (by omega : (0 : ℕ) < 4) (hval t0.succ N) (Ne.symm ht0_ne)
    have hend0 : ∀ j : Fin n,
        slicePath f 0 t0.val (Nat.zero_le _) (le_of_lt t0.isLt)
          (Fin.last (t0.val - 0)) j.castSucc = q2 ∨
        slicePath f 0 t0.val (Nat.zero_le _) (le_of_lt t0.isLt)
          (Fin.last (t0.val - 0)) j.castSucc = q3 := by
      intro j
      simp only [slicePath, Fin.val_last, zero_add, Nat.sub_zero]
      have hav := move_avoids_below (hf t0) (by rw [hzt0]; exact ht0_ne) (Fin.castSucc_lt_last j)
      rcases hcov0 _ (hval t0.castSucc j.castSucc) with h | h | h | h
      · exact absurd (h.trans hzt0.symm) hav.1
      · exact absurd h hav.2.1
      · exact Or.inl h
      · exact Or.inr h
    have hlb0 := dist_ge_psi n (fun _ => by omega) (by omega) hq2 hq3 hq23.symm hq30 hq20 hend0 hp0
    have himg0 : (univ.filter fun _ : Fin n => (0 : ℕ) = 0).image Fin.val = range n := by
      ext x; simp only [mem_image, mem_filter, mem_univ, true_and, mem_range]
      exact ⟨fun ⟨j, hj⟩ => hj ▸ j.isLt, fun hx => ⟨⟨x, hx⟩, rfl⟩⟩
    rw [himg0] at hlb0
    have ht0_ge : psi (range n) ≤ t0.val :=
      le_trans hlb0 (le_trans (activeSteps_le_len hf0 _) (by omega))
    -- [t1 + 1 .. m] reversed restricted to Fin n gives psi (range n) ≤ m - (t1 + 1)
    have hf1 := slicePath_moves hf (show t1.val + 1 ≤ m by omega) (le_refl m)
    have hp1 := path_restrict_emb (hval ⟨t1.val + 1, by omega⟩) hf1 Fin.castSucc
      (fun _ _ h => h)
    have hp1_rev := path_symm (fun j => hval ⟨t1.val + 1, by omega⟩ j.castSucc) hp1
    have hst1 : (fun j : Fin n =>
        slicePath f (t1.val + 1) m (show t1.val + 1 ≤ m by omega) (le_refl m)
          (Fin.last (m - (t1.val + 1))) j.castSucc) = fun _ => 1 := by
      funext j; simp only [slicePath, Fin.val_last]
      have heq : (⟨t1.val + 1 + (m - (t1.val + 1)), by omega⟩ : Fin (m + 1)) = Fin.last m :=
        Fin.ext (by simp)
      rw [heq, hlast]
    rw [hst1] at hp1_rev
    change Path 4 n (activeSteps hf1 (univ.image Fin.castSucc)).card
      (fun _ => 1) (fun j => f t1.succ j.castSucc) at hp1_rev
    have hzt1 : f t1.succ N = 1 := ht1_all t1.succ (le_refl _)
    obtain ⟨r2, r3, hr2, hr3, hr23, hr21, hr2p, hr31, hr3p, hcov1⟩ :=
      exists_other_two (by omega : (1 : ℕ) < 4) (hval t1.castSucc N) ht1_ne.symm
    have hend1 : ∀ j : Fin n, f t1.succ j.castSucc = r2 ∨ f t1.succ j.castSucc = r3 := by
      intro j
      have hav := move_avoids_below (hf t1) (by rw [hzt1]; exact ht1_ne.symm)
        (Fin.castSucc_lt_last j)
      rcases hcov1 _ (hval t1.succ j.castSucc) with h | h | h | h
      · exact absurd (h.trans hzt1.symm) hav.2.2.2
      · exact absurd h hav.2.2.1
      · exact Or.inl h
      · exact Or.inr h
    have hlb1 := dist_ge_psi n (fun _ => by omega) (by omega) hr2 hr3 hr23.symm hr31 hr21 hend1
      hp1_rev
    have himg1 : (univ.filter fun _ : Fin n => (1 : ℕ) = 1).image Fin.val = range n := by
      ext x; simp only [mem_image, mem_filter, mem_univ, true_and, mem_range]
      exact ⟨fun ⟨j, hj⟩ => hj ▸ j.isLt, fun hx => ⟨⟨x, hx⟩, rfl⟩⟩
    rw [himg1] at hlb1
    have ht1_ge : psi (range n) ≤ m - (t1.val + 1) :=
      le_trans hlb1 (activeSteps_le_len hf1 _)
    have hphi_eq : phi (n + 1) = 2 * psi (range n) + 1 := by
      have := psi_range_phi n
      have hp : 1 ≤ phi (n + 1) := phi_pos (by omega)
      omega
    omega

private lemma opt3_le (n : ℕ) : opt 3 n ≤ 2 ^ n - 1 :=
  Nat.sInf_le (path3_upper n (by omega) (by omega) (by omega))

private lemma opt4_le (n : ℕ) : opt 4 n ≤ phi n :=
  Nat.sInf_le (path4_upper n (by omega) (by omega) (by omega))

private lemma fourPegs_proof : FourPegs := by
  intro n hn
  refine ⟨gmin n, gmin_lt hn, fun m hm => ?_⟩
  have h1 := opt4_le (gmin n)
  have h2 := opt3_le (n - gmin n)
  have h3 := phi_gmin hn
  have h4 := solves4_ge_phi hn hm
  change 2 * opt 4 (gmin n) + opt 3 (n - gmin n) ≤ m
  omega

end CsHKr0002FourPegs

theorem BR.solution : Boundless.Problems.Curated.FrameStewart.FourPegs :=
  CsHKr0002FourPegs.fourPegs_proof
