import Boundless.Problems.Curated.MoranStrongestSuppressor
import Mathlib.Tactic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Complex.Exponential

namespace CsJCb0028Lower

open Boundless.Problems.Curated.MoranStrongestSuppressor
open Finset

section GraphOperator

variable {W : Type} [Fintype W] [DecidableEq W]
variable (G : SimpleGraph W) [DecidableRel G.Adj]

private def cutNbr (S : Finset W) (x : W) : Finset W :=
  (G.neighborFinset x).filter (fun y => y ∉ S)

private noncomputable def moranOp (r : ℝ) (u : Finset W → ℝ) (S : Finset W) : ℝ :=
  ∑ x : W, ∑ y ∈ G.neighborFinset x,
    fit r S x / totalFit r S * (1 / (G.degree x : ℝ)) * u (step S x y)

private noncomputable def phi (S : Finset W) : ℝ :=
  ∑ v ∈ S, (1 : ℝ) / (G.degree v : ℝ)

private noncomputable def phiF (f : W → ℝ) (S : Finset W) : ℝ :=
  ∑ v ∈ S, f v / (G.degree v : ℝ)

private noncomputable def drift (A B : Finset W) : ℝ :=
  ∑ x ∈ A, ∑ y ∈ (G.neighborFinset x).filter (fun y => y ∈ B),
    (1 : ℝ) / ((G.degree x : ℝ) * (G.degree y : ℝ))

private lemma deg_pos (hconn : G.Connected) (hW : 2 ≤ Fintype.card W) (u : W) :
    0 < G.degree u := by
  have hex : ∃ v : W, v ≠ u := by
    by_contra hall
    push Not at hall
    have hsub : (Finset.univ : Finset W) ⊆ {u} := fun v _ => Finset.mem_singleton.mpr (hall v)
    have hle : Fintype.card W ≤ 1 := by
      simpa using Finset.card_le_card hsub
    omega
  rcases hex with ⟨v, hvu⟩
  obtain ⟨p⟩ := hconn u v
  cases p with
  | nil => exact absurd rfl hvu
  | @cons _ w _ hadj _ =>
    exact Finset.card_pos.mpr ⟨w, (G.mem_neighborFinset u w).mpr hadj⟩

omit [DecidableRel G.Adj] in
private lemma exists_cut_edge (hconn : G.Connected) (S : Finset W)
    (hne : S ≠ ∅) (hnu : S ≠ Finset.univ) :
    ∃ x ∈ S, ∃ y ∉ S, G.Adj x y := by
  obtain ⟨a, ha⟩ := Finset.nonempty_iff_ne_empty.mpr hne
  have hex_b : ∃ b : W, b ∉ S := by
    by_contra hall
    push Not at hall
    exact hnu (Finset.eq_univ_iff_forall.mpr hall)
  rcases hex_b with ⟨b, hb⟩
  obtain ⟨p⟩ := hconn a b
  have aux : ∀ {u v : W}, G.Walk u v → u ∈ S → v ∉ S → ∃ x ∈ S, ∃ y ∉ S, G.Adj x y := by
    intro u v w hu hv
    induction w with
    | nil => exact absurd hu hv
    | @cons x y z hadj rest ih =>
      by_cases hy : y ∈ S
      · exact ih hy hv
      · exact ⟨x, hu, y, hy, hadj⟩
  exact aux p ha hb

private lemma totalFit_pos (hW : 2 ≤ Fintype.card W) (hr : 1 < r) (S : Finset W) :
    0 < totalFit r S := by
  unfold totalFit
  have hterm : ∀ u : W, (1 : ℝ) ≤ fit r S u := by
    intro u; unfold fit; split_ifs <;> linarith
  have hsum : (Fintype.card W : ℝ) ≤ ∑ u : W, fit r S u := by
    calc (Fintype.card W : ℝ) = ∑ _u : W, (1 : ℝ) := by simp [Finset.sum_const]
      _ ≤ ∑ u : W, fit r S u := Finset.sum_le_sum fun u _ => hterm u
  have h2 : (2 : ℝ) ≤ (Fintype.card W : ℝ) := by exact_mod_cast hW
  linarith

private lemma moranOp_const (hconn : G.Connected) (hW : 2 ≤ Fintype.card W) (hr : 1 < r)
    (c : ℝ) (S : Finset W) : moranOp G r (fun _ => c) S = c := by
  unfold moranOp
  have hWpos : 0 < totalFit r S := totalFit_pos hW hr S
  have hinner : ∀ x : W,
      ∑ y ∈ G.neighborFinset x,
        fit r S x / totalFit r S * (1 / (G.degree x : ℝ)) * c =
      fit r S x / totalFit r S * c := by
    intro x
    have hdpos : (0 : ℝ) < (G.degree x : ℝ) := by exact_mod_cast deg_pos G hconn hW x
    rw [Finset.sum_const, nsmul_eq_mul, SimpleGraph.card_neighborFinset_eq_degree]
    field_simp [hdpos.ne']
  simp_rw [hinner, ← Finset.sum_mul, ← Finset.sum_div]
  change totalFit r S / totalFit r S * c = c
  field_simp [hWpos.ne']

private lemma moranOp_sub (r : ℝ) (u v : Finset W → ℝ) (S : Finset W) :
    moranOp G r (fun T => u T - v T) S = moranOp G r u S - moranOp G r v S := by
  unfold moranOp
  simp_rw [mul_sub, Finset.sum_sub_distrib]

private lemma moranOp_const_mul (r c : ℝ) (u : Finset W → ℝ) (S : Finset W) :
    moranOp G r (fun T => c * u T) S = c * moranOp G r u S := by
  unfold moranOp
  simp_rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring

private lemma moranOp_mono (hconn : G.Connected) (hW : 2 ≤ Fintype.card W) (hr : 1 < r)
    (u v : Finset W → ℝ) (S : Finset W) (hle : ∀ T, u T ≤ v T) :
    moranOp G r u S ≤ moranOp G r v S := by
  unfold moranOp
  have hWpos : 0 < totalFit r S := totalFit_pos hW hr S
  refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
  have hfpos : 0 < fit r S x := by unfold fit; split_ifs <;> linarith
  have hdpos : (0 : ℝ) < (G.degree x : ℝ) := by exact_mod_cast deg_pos G hconn hW x
  exact mul_le_mul_of_nonneg_left (hle _) (by positivity)

private lemma moranOp_diff_eq (hconn : G.Connected) (hW : 2 ≤ Fintype.card W) (hr : 1 < r)
    (u : Finset W → ℝ) (S : Finset W) :
    moranOp G r u S - u S =
      (1 / totalFit r S) *
        ∑ x ∈ S, ∑ y ∈ cutNbr G S x,
          (r / (G.degree x : ℝ) * (u (insert y S) - u S) +
            1 / (G.degree y : ℝ) * (u (S.erase x) - u S)) := by
  have hconst := moranOp_const G hconn hW hr (u S) S
  have hsub : moranOp G r u S - u S =
      ∑ x : W, ∑ y ∈ G.neighborFinset x,
        fit r S x / totalFit r S * (1 / (G.degree x : ℝ)) * (u (step S x y) - u S) := by
    calc moranOp G r u S - u S = moranOp G r u S - moranOp G r (fun _ => u S) S := by rw [hconst]
      _ = moranOp G r (fun T => u T - u S) S := (moranOp_sub G r u (fun _ => u S) S).symm
  rw [hsub]
  have hsplit_x :
      (∑ x : W, ∑ y ∈ G.neighborFinset x,
        fit r S x / totalFit r S * (1 / (G.degree x : ℝ)) * (u (step S x y) - u S)) =
      (∑ x ∈ S, ∑ y ∈ G.neighborFinset x,
        r / totalFit r S * (1 / (G.degree x : ℝ)) * (u (insert y S) - u S)) +
      (∑ x ∈ Sᶜ, ∑ y ∈ G.neighborFinset x,
        1 / totalFit r S * (1 / (G.degree x : ℝ)) * (u (S.erase y) - u S)) := by
    rw [← Finset.sum_add_sum_compl S]
    congr 1
    · refine Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun y _ => ?_
      simp only [fit, step, hx, ↓reduceIte]
    · refine Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun y _ => ?_
      have hx' : x ∉ S := Finset.mem_compl.mp hx
      simp only [fit, step, hx', ↓reduceIte]
  rw [hsplit_x]
  have h1 :
      (∑ x ∈ S, ∑ y ∈ G.neighborFinset x,
        r / totalFit r S * (1 / (G.degree x : ℝ)) * (u (insert y S) - u S)) =
      (1 / totalFit r S) *
        ∑ x ∈ S, ∑ y ∈ cutNbr G S x, r / (G.degree x : ℝ) * (u (insert y S) - u S) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum, cutNbr, Finset.sum_filter]
    refine Finset.sum_congr rfl fun y _ => ?_
    by_cases hy : y ∈ S
    · simp only [hy, not_true_eq_false, ↓reduceIte, Finset.insert_eq_of_mem hy, sub_self,
        mul_zero]
    · simp only [hy, not_false_eq_true, ↓reduceIte]
      ring
  have h2 :
      (∑ x ∈ Sᶜ, ∑ y ∈ G.neighborFinset x,
        1 / totalFit r S * (1 / (G.degree x : ℝ)) * (u (S.erase y) - u S)) =
      (1 / totalFit r S) *
        ∑ x ∈ S, ∑ y ∈ cutNbr G S x, 1 / (G.degree y : ℝ) * (u (S.erase x) - u S) := by
    have hfilt :
        (∑ y ∈ Sᶜ, ∑ x ∈ G.neighborFinset y,
          1 / totalFit r S * (1 / (G.degree y : ℝ)) * (u (S.erase x) - u S)) =
        ∑ y ∈ Sᶜ, ∑ x ∈ S,
          if G.Adj x y then 1 / totalFit r S * (1 / (G.degree y : ℝ)) * (u (S.erase x) - u S)
          else 0 := by
      refine Finset.sum_congr rfl fun y _ => ?_
      have hsub1 :
          (∑ x ∈ G.neighborFinset y,
            1 / totalFit r S * (1 / (G.degree y : ℝ)) * (u (S.erase x) - u S)) =
          ∑ x ∈ (G.neighborFinset y).filter (fun x => x ∈ S),
            1 / totalFit r S * (1 / (G.degree y : ℝ)) * (u (S.erase x) - u S) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun x _ => ?_
        by_cases hx : x ∈ S
        · simp only [hx, ↓reduceIte]
        · simp only [hx, ↓reduceIte, Finset.erase_eq_of_notMem hx, sub_self, mul_zero]
      rw [hsub1, ← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext x
      simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset, and_comm]
      exact ⟨fun ⟨h1, h2⟩ => ⟨h1, h2.symm⟩, fun ⟨h1, h2⟩ => ⟨h1, h2.symm⟩⟩
    rw [hfilt, Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
    have hcut :
        (∑ y ∈ Sᶜ,
          if G.Adj x y then 1 / totalFit r S * (1 / (G.degree y : ℝ)) * (u (S.erase x) - u S)
          else 0) =
        ∑ y ∈ cutNbr G S x,
          1 / totalFit r S * (1 / (G.degree y : ℝ)) * (u (S.erase x) - u S) := by
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext y
      simp only [cutNbr, Finset.mem_filter, Finset.mem_compl, SimpleGraph.mem_neighborFinset,
        and_comm]
    rw [hcut]
    refine Finset.sum_congr rfl fun y _ => by ring
  rw [h1, h2, ← mul_add, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun x _ => (Finset.sum_add_distrib).symm

private lemma discrete_min_principle (hconn : G.Connected) (hW : 2 ≤ Fintype.card W)
    (hr : 1 < r) (h : Finset W → ℝ) (hh : IsFixationFn G r h)
    (A : Finset (Finset W)) (hAe : ∅ ∉ A) (hAu : Finset.univ ∉ A)
    (u : Finset W → ℝ)
    (hbdy : ∀ S : Finset W, S ∉ A → u S ≤ h S)
    (hsub : ∀ S ∈ A, u S ≤ moranOp G r u S) :
    ∀ S : Finset W, u S ≤ h S := by
  let d : Finset W → ℝ := fun S => h S - u S
  have hd_nonneg : ∀ S : Finset W, 0 ≤ d S := by
    by_contra hneg
    push Not at hneg
    rcases hneg with ⟨Sneg, hSneg⟩
    let m : ℝ := Finset.univ.inf' Finset.univ_nonempty d
    have hm_le : ∀ S : Finset W, m ≤ d S := fun S => Finset.inf'_le d (Finset.mem_univ S)
    have hm_neg : m < 0 := lt_of_le_of_lt (hm_le Sneg) hSneg
    obtain ⟨Smin, _, hSmin⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty d
    let M : Finset (Finset W) := Finset.univ.filter (fun S => d S = m)
    have hMne : M.Nonempty := ⟨Smin, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hSmin.symm⟩⟩
    obtain ⟨S0, hS0M, hS0max⟩ := Finset.exists_max_image M Finset.card hMne
    have hS0m : d S0 = m := (Finset.mem_filter.mp hS0M).2
    have hS0A : S0 ∈ A := by
      by_contra hnotA
      have := hbdy S0 hnotA
      dsimp only [d] at hS0m
      linarith
    have hS0e : S0 ≠ ∅ := fun he => hAe (he ▸ hS0A)
    have hS0u : S0 ≠ Finset.univ := fun hu => hAu (hu ▸ hS0A)
    have hhS0 : h S0 = moranOp G r h S0 := hh.2.2 S0 hS0e hS0u
    have huS0 : u S0 ≤ moranOp G r u S0 := hsub S0 hS0A
    have hd_super : moranOp G r d S0 ≤ d S0 := by
      change moranOp G r (fun T => h T - u T) S0 ≤ h S0 - u S0
      rw [moranOp_sub]
      linarith
    have hdiff_le : moranOp G r d S0 - d S0 ≤ 0 := by linarith
    have hconst := moranOp_const G hconn hW hr m S0
    have hsum_le :
        ∑ x : W, ∑ y ∈ G.neighborFinset x,
          fit r S0 x / totalFit r S0 * (1 / (G.degree x : ℝ)) * (d (step S0 x y) - m) ≤ 0 := by
      have heq :
          (∑ x : W, ∑ y ∈ G.neighborFinset x,
            fit r S0 x / totalFit r S0 * (1 / (G.degree x : ℝ)) * (d (step S0 x y) - m)) =
          moranOp G r d S0 - m := by
        calc (∑ x : W, ∑ y ∈ G.neighborFinset x,
              fit r S0 x / totalFit r S0 * (1 / (G.degree x : ℝ)) * (d (step S0 x y) - m))
            = moranOp G r (fun T => d T - m) S0 := rfl
          _ = moranOp G r d S0 - moranOp G r (fun _ => m) S0 := moranOp_sub G r d (fun _ => m) S0
          _ = moranOp G r d S0 - m := by rw [hconst]
      rw [heq, ← hS0m]
      exact hdiff_le
    obtain ⟨x0, hx0, y0, hy0, hadj⟩ := exists_cut_edge G hconn S0 hS0e hS0u
    have hWpos : 0 < totalFit r S0 := totalFit_pos hW hr S0
    have hterm_nn : ∀ x : W, ∀ y ∈ G.neighborFinset x,
        0 ≤ fit r S0 x / totalFit r S0 * (1 / (G.degree x : ℝ)) * (d (step S0 x y) - m) := by
      intro x y _
      have hfpos : 0 < fit r S0 x := by unfold fit; split_ifs <;> linarith
      have hdpos : (0 : ℝ) < (G.degree x : ℝ) := by exact_mod_cast deg_pos G hconn hW x
      have hdm : 0 ≤ d (step S0 x y) - m := by linarith [hm_le (step S0 x y)]
      positivity
    have houter_nn : ∀ x : W,
        0 ≤ ∑ y ∈ G.neighborFinset x,
          fit r S0 x / totalFit r S0 * (1 / (G.degree x : ℝ)) * (d (step S0 x y) - m) :=
      fun x => Finset.sum_nonneg fun y hy => hterm_nn x y hy
    have hsingle_outer :
        (∑ y ∈ G.neighborFinset x0,
          fit r S0 x0 / totalFit r S0 * (1 / (G.degree x0 : ℝ)) * (d (step S0 x0 y) - m)) ≤ 0 := by
      have hle := Finset.single_le_sum (fun x _ => houter_nn x) (Finset.mem_univ x0)
      linarith
    have hsingle :
        fit r S0 x0 / totalFit r S0 * (1 / (G.degree x0 : ℝ)) * (d (step S0 x0 y0) - m) ≤ 0 := by
      have hle := Finset.single_le_sum (fun y hy => hterm_nn x0 y hy)
        ((G.mem_neighborFinset x0 y0).mpr hadj)
      linarith
    have hwt_pos : 0 < fit r S0 x0 / totalFit r S0 * (1 / (G.degree x0 : ℝ)) := by
      have hfpos : 0 < fit r S0 x0 := by simp only [fit, hx0, ↓reduceIte]; linarith
      have hdpos : (0 : ℝ) < (G.degree x0 : ℝ) := by exact_mod_cast deg_pos G hconn hW x0
      positivity
    have hd_step : d (insert y0 S0) = m := by
      have hstep : step S0 x0 y0 = insert y0 S0 := by simp [step, hx0]
      rw [hstep] at hsingle
      have hle0 : d (insert y0 S0) - m ≤ 0 := nonpos_of_mul_nonpos_right hsingle hwt_pos
      have hge0 : 0 ≤ d (insert y0 S0) - m := by linarith [hm_le (insert y0 S0)]
      linarith
    have hinsM : insert y0 S0 ∈ M := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd_step⟩
    have hcard_le : (insert y0 S0).card ≤ S0.card := hS0max (insert y0 S0) hinsM
    rw [Finset.card_insert_of_notMem hy0] at hcard_le
    omega
  intro S
  have := hd_nonneg S
  dsimp only [d] at this
  linarith

private lemma fixation_nonneg (hconn : G.Connected) (hW : 2 ≤ Fintype.card W)
    (hr : 1 < r) (h : Finset W → ℝ) (hh : IsFixationFn G r h) :
    ∀ S : Finset W, 0 ≤ h S := by
  let A : Finset (Finset W) := Finset.univ.filter (fun S => S ≠ ∅ ∧ S ≠ Finset.univ)
  refine discrete_min_principle G hconn hW hr h hh A (by simp [A]) (by simp [A]) (fun _ => 0) ?_ ?_
  · intro S hS
    simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, not_and_or, not_not] at hS
    rcases hS with rfl | rfl
    · rw [hh.1]
    · rw [hh.2.1]; norm_num
  · intro S _
    rw [moranOp_const G hconn hW hr 0 S]

omit [DecidableEq W] in
private lemma phi_nonneg (S : Finset W) : 0 ≤ phi G S :=
  Finset.sum_nonneg fun _ _ => by positivity

omit [DecidableEq W] in
private lemma phi_mono {A B : Finset W} (hAB : A ⊆ B) : phi G A ≤ phi G B :=
  Finset.sum_le_sum_of_subset_of_nonneg hAB (fun _ _ _ => by positivity)

private lemma phi_union_disjoint {A B : Finset W} (hd : Disjoint A B) :
    phi G (A ∪ B) = phi G A + phi G B :=
  Finset.sum_union hd

private lemma phi_sdiff {A B : Finset W} (hBA : B ⊆ A) :
    phi G (A \ B) = phi G A - phi G B := by
  have h := Finset.sum_sdiff hBA (f := fun v => (1 : ℝ) / (G.degree v : ℝ))
  change phi G (A \ B) + phi G B = phi G A at h
  linarith

private lemma phi_univ_ge_one (hconn : G.Connected) (hW : 2 ≤ Fintype.card W) :
    1 ≤ phi G Finset.univ := by
  have hterm : ∀ v : W, (1 : ℝ) / (Fintype.card W : ℝ) ≤ (1 : ℝ) / (G.degree v : ℝ) := by
    intro v
    have hdpos : (0 : ℝ) < (G.degree v : ℝ) := by exact_mod_cast deg_pos G hconn hW v
    have hdlt : G.degree v < Fintype.card W := G.degree_lt_card_verts v
    have hdle : (G.degree v : ℝ) ≤ (Fintype.card W : ℝ) := by exact_mod_cast hdlt.le
    exact one_div_le_one_div_of_le hdpos hdle
  have hNpos : (0 : ℝ) < (Fintype.card W : ℝ) := by exact_mod_cast (by omega : 0 < Fintype.card W)
  calc (1 : ℝ) = (Fintype.card W : ℝ) * ((1 : ℝ) / (Fintype.card W : ℝ)) := by
        field_simp [hNpos.ne']
    _ = ∑ _v : W, (1 : ℝ) / (Fintype.card W : ℝ) := by simp [Finset.sum_const]
    _ ≤ phi G Finset.univ := Finset.sum_le_sum fun v _ => hterm v

private lemma drift_nonneg (A B : Finset W) : 0 ≤ drift G A B :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity

private lemma drift_symm (A B : Finset W) : drift G A B = drift G B A := by
  unfold drift
  have h1 : ∀ X Y : Finset W,
      (∑ x ∈ X, ∑ y ∈ (G.neighborFinset x).filter (fun y => y ∈ Y),
        (1 : ℝ) / ((G.degree x : ℝ) * (G.degree y : ℝ))) =
      ∑ x ∈ X, ∑ y ∈ Y,
        if G.Adj x y then (1 : ℝ) / ((G.degree x : ℝ) * (G.degree y : ℝ)) else 0 := by
    intro X Y
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext y
    simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset, and_comm]
  rw [h1 A B, h1 B A, Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
  by_cases hadj : G.Adj x y
  · have hsym : G.Adj y x := hadj.symm
    simp only [hadj, hsym, ↓reduceIte]
    ring
  · have hsym : ¬ G.Adj y x := fun h => hadj h.symm
    simp only [hadj, hsym, ↓reduceIte]

private lemma drift_mono {A1 A2 B1 B2 : Finset W} (hA : A1 ⊆ A2) (hB : B1 ⊆ B2) :
    drift G A1 B1 ≤ drift G A2 B2 := by
  unfold drift
  calc ∑ x ∈ A1, ∑ y ∈ (G.neighborFinset x).filter (fun y => y ∈ B1),
          (1 : ℝ) / ((G.degree x : ℝ) * (G.degree y : ℝ))
      ≤ ∑ x ∈ A1, ∑ y ∈ (G.neighborFinset x).filter (fun y => y ∈ B2),
          (1 : ℝ) / ((G.degree x : ℝ) * (G.degree y : ℝ)) := by
        refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum_of_subset_of_nonneg ?_
          (fun _ _ _ => by positivity)
        intro y hy
        simp only [Finset.mem_filter] at hy ⊢
        exact ⟨hy.1, hB hy.2⟩
    _ ≤ ∑ x ∈ A2, ∑ y ∈ (G.neighborFinset x).filter (fun y => y ∈ B2),
          (1 : ℝ) / ((G.degree x : ℝ) * (G.degree y : ℝ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg hA
          (fun _ _ _ => Finset.sum_nonneg fun _ _ => by positivity)

private lemma drift_union_left {A1 A2 B : Finset W} (hd : Disjoint A1 A2) :
    drift G (A1 ∪ A2) B = drift G A1 B + drift G A2 B :=
  Finset.sum_union hd

private lemma drift_union_right {A B1 B2 : Finset W} (hd : Disjoint B1 B2) :
    drift G A (B1 ∪ B2) = drift G A B1 + drift G A B2 := by
  rw [drift_symm, drift_union_left G hd, drift_symm, drift_symm G B2 A]

private lemma drift_empty_left (B : Finset W) : drift G ∅ B = 0 := by simp [drift]
private lemma drift_empty_right (A : Finset W) : drift G A ∅ = 0 := by
  rw [drift_symm, drift_empty_left]

private lemma deg_drift (hconn : G.Connected) (hW : 2 ≤ Fintype.card W)
    (S1 S2 : Finset W) (d1 d2 : ℝ) (hd2 : 0 < d2)
    (h1 : ∀ u ∈ S1, (G.degree u : ℝ) ≤ d1) (h2 : ∀ v ∈ S2, d2 ≤ (G.degree v : ℝ)) :
    drift G S1 S2 ≤ d1 * phi G S1 / d2 := by
  have hrow : ∀ u ∈ S1,
      (∑ v ∈ (G.neighborFinset u).filter (fun y => y ∈ S2),
        (1 : ℝ) / ((G.degree u : ℝ) * (G.degree v : ℝ))) ≤ 1 / d2 := by
    intro u _
    have hdu : (0 : ℝ) < (G.degree u : ℝ) := by exact_mod_cast deg_pos G hconn hW u
    have hterm : ∀ v ∈ (G.neighborFinset u).filter (fun y => y ∈ S2),
        (1 : ℝ) / ((G.degree u : ℝ) * (G.degree v : ℝ)) ≤ 1 / ((G.degree u : ℝ) * d2) := by
      intro v hv
      have hv2 : d2 ≤ (G.degree v : ℝ) := h2 v (Finset.mem_filter.mp hv).2
      exact one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left hv2 hdu.le)
    have hcard : (((G.neighborFinset u).filter (fun y => y ∈ S2)).card : ℝ) ≤ (G.degree u : ℝ) := by
      have hc : ((G.neighborFinset u).filter (fun y => y ∈ S2)).card ≤ G.degree u := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        exact Finset.card_filter_le _ _
      exact_mod_cast hc
    calc ∑ v ∈ (G.neighborFinset u).filter (fun y => y ∈ S2),
            (1 : ℝ) / ((G.degree u : ℝ) * (G.degree v : ℝ))
        ≤ ∑ _v ∈ (G.neighborFinset u).filter (fun y => y ∈ S2),
            (1 : ℝ) / ((G.degree u : ℝ) * d2) := Finset.sum_le_sum hterm
      _ = (((G.neighborFinset u).filter (fun y => y ∈ S2)).card : ℝ) *
            ((1 : ℝ) / ((G.degree u : ℝ) * d2)) := by simp [Finset.sum_const]
      _ ≤ (G.degree u : ℝ) * ((1 : ℝ) / ((G.degree u : ℝ) * d2)) :=
            mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = 1 / d2 := by field_simp [hdu.ne', hd2.ne']
  have hcard1 : (S1.card : ℝ) ≤ d1 * phi G S1 := by
    unfold phi
    rw [Finset.mul_sum]
    calc (S1.card : ℝ) = ∑ _u ∈ S1, (1 : ℝ) := by simp [Finset.sum_const]
      _ ≤ ∑ u ∈ S1, d1 * (1 / (G.degree u : ℝ)) := by
          refine Finset.sum_le_sum fun u hu => ?_
          have hdu : (0 : ℝ) < (G.degree u : ℝ) := by exact_mod_cast deg_pos G hconn hW u
          rw [mul_one_div, one_le_div hdu]
          exact h1 u hu
  calc drift G S1 S2
      ≤ ∑ _u ∈ S1, (1 / d2) := Finset.sum_le_sum hrow
    _ = (S1.card : ℝ) / d2 := by simp [Finset.sum_const, div_eq_mul_inv]
    _ ≤ d1 * phi G S1 / d2 := div_le_div_of_nonneg_right hcard1 hd2.le

end GraphOperator

section Giakkoupis

private lemma hasDerivAt_const_rpow' {r : ℝ} (hrpos : 0 < r) (x : ℝ) :
    HasDerivAt (fun t : ℝ => r ^ t) (r ^ x * Real.log r) x := by
  have heq : (fun t : ℝ => r ^ t) = fun t => Real.exp (Real.log r * t) := by
    funext t; rw [Real.rpow_def_of_pos hrpos]
  rw [heq]
  have h1 : HasDerivAt (fun t : ℝ => Real.log r * t) (Real.log r) x := by
    simpa using (hasDerivAt_id x).const_mul (Real.log r)
  have h2 := h1.exp
  convert h2 using 1
  rw [Real.rpow_def_of_pos hrpos]

private lemma lem_tech {r a b : ℝ} (hr : 1 < r) (ha0 : 0 < a) (ha1 : a ≤ 1)
    (hb0 : 0 < b) (hb1 : b ≤ 1) :
    (r * a) / (r * a + b) * r ^ (-b) + b / (r * a + b) * r ^ a ≤ 1 := by
  have hrpos : 0 < r := by linarith
  have hlogr : 0 < Real.log r := Real.log_pos hr
  have hdenom : 0 < r * a + b := by positivity
  have hrb : 0 < r ^ b := Real.rpow_pos_of_pos hrpos b
  let f : ℝ → ℝ := fun x => x * r ^ (x + a) - (r * a + x) * r ^ x + r * a
  have hf_eq : f b / (r ^ b * (r * a + b)) =
      (r * a) / (r * a + b) * r ^ (-b) + b / (r * a + b) * r ^ a - 1 := by
    have hadd : r ^ (b + a) = r ^ b * r ^ a := Real.rpow_add hrpos b a
    have hneg : r ^ (-b) = (r ^ b)⁻¹ := Real.rpow_neg hrpos.le b
    dsimp only [f]
    rw [hadd, hneg]
    field_simp [hrb.ne', hdenom.ne']
    ring
  have hf_le : f b ≤ 0 := by
    have hf0 : f 0 = 0 := by simp [f]
    have hf1 : f 1 ≤ 0 := by
      let g : ℝ → ℝ := fun x => r ^ x - 1 + (1 - r) * x
      have hg0 : g 0 = 0 := by simp [g]
      have hg1 : g 1 = 0 := by simp [g]
      have hg_deriv : ∀ x : ℝ, HasDerivAt g (r ^ x * Real.log r + (1 - r)) x := by
        intro x
        have h1 : HasDerivAt (fun t : ℝ => r ^ t) (r ^ x * Real.log r) x :=
          hasDerivAt_const_rpow' hrpos x
        have h2 : HasDerivAt (fun t : ℝ => (1 - r) * t) (1 - r) x := by
          simpa using (hasDerivAt_id x).const_mul (1 - r)
        have h3 := (h1.sub (hasDerivAt_const x (1 : ℝ))).add h2
        convert h3 using 1
        ring
      have hga : g a ≤ 0 := by
        by_contra hpos
        push Not at hpos
        have ha_lt1 : a < 1 := lt_of_le_of_ne ha1 (fun h => by rw [h, hg1] at hpos; linarith)
        have hcont : Continuous g :=
          ((Real.continuous_const_rpow hrpos.ne').sub continuous_const).add
            (continuous_const.mul continuous_id)
        obtain ⟨c1, hc1, hmc1⟩ := exists_hasDerivAt_eq_slope g
          (fun t => r ^ t * Real.log r + (1 - r)) ha0 hcont.continuousOn
          (fun t _ => hg_deriv t)
        obtain ⟨c2, hc2, hmc2⟩ := exists_hasDerivAt_eq_slope g
          (fun t => r ^ t * Real.log r + (1 - r)) ha_lt1 hcont.continuousOn
          (fun t _ => hg_deriv t)
        have hgc1 : 0 < r ^ c1 * Real.log r + (1 - r) := by
          rw [hmc1, hg0, sub_zero, sub_zero]; exact div_pos hpos ha0
        have hgc2 : r ^ c2 * Real.log r + (1 - r) < 0 := by
          rw [hmc2, hg1, zero_sub]; exact div_neg_of_neg_of_pos (by linarith) (by linarith)
        have hc12 : c1 < c2 := lt_trans hc1.2 hc2.1
        have hr12 : r ^ c1 < r ^ c2 := Real.rpow_lt_rpow_of_exponent_lt hr hc12
        nlinarith
      have hfeq1 : f 1 = r * g a := by
        dsimp only [f, g]
        rw [Real.rpow_add hrpos 1 a, Real.rpow_one]
        ring
      rw [hfeq1]
      exact mul_nonpos_of_nonneg_of_nonpos hrpos.le hga
    have hf_deriv : ∀ x : ℝ,
        HasDerivAt f
          (r ^ x * (x * ((r ^ a - 1) * Real.log r) + (r ^ a - 1 - a * r * Real.log r))) x := by
      intro x
      have hrx : HasDerivAt (fun t : ℝ => r ^ t) (r ^ x * Real.log r) x :=
        hasDerivAt_const_rpow' hrpos x
      have hra : HasDerivAt (fun t : ℝ => t * r ^ (t + a))
          (r ^ (x + a) + x * (r ^ x * Real.log r * r ^ a)) x := by
        have hrew : (fun t : ℝ => t * r ^ (t + a)) = fun t => t * (r ^ t * r ^ a) := by
          funext t; rw [Real.rpow_add hrpos]
        rw [hrew]
        have hd := (hasDerivAt_id x).fun_mul (hrx.mul_const (r ^ a))
        convert hd using 1
        · rfl
        · dsimp only [id]; rw [Real.rpow_add hrpos]; ring
      have hlin : HasDerivAt (fun t : ℝ => (r * a + t) * r ^ t)
          (1 * r ^ x + (r * a + x) * (r ^ x * Real.log r)) x := by
        have h1 : HasDerivAt (fun t : ℝ => r * a + t) 1 x := by
          simpa using (hasDerivAt_const x (r * a)).fun_add (hasDerivAt_id x)
        exact h1.fun_mul hrx
      have htot := (hra.fun_sub hlin).fun_add (hasDerivAt_const x (r * a))
      convert htot using 1
      rw [Real.rpow_add hrpos]; ring
    by_contra hpos
    push Not at hpos
    have hb_lt1 : b < 1 := lt_of_le_of_ne hb1 (fun h => by rw [h] at hpos; linarith)
    have hcont : Continuous f := by
      have hc1 : Continuous (fun t : ℝ => r ^ t) := Real.continuous_const_rpow hrpos.ne'
      have hc2 : Continuous (fun t : ℝ => r ^ (t + a)) :=
        hc1.comp (continuous_id.add continuous_const)
      exact ((continuous_id.mul hc2).sub
        ((continuous_const.add continuous_id).mul hc1)).add continuous_const
    obtain ⟨c1, hc1, hmc1⟩ := exists_hasDerivAt_eq_slope f _ hb0 hcont.continuousOn
      (fun t _ => hf_deriv t)
    obtain ⟨c2, hc2, hmc2⟩ := exists_hasDerivAt_eq_slope f _ hb_lt1 hcont.continuousOn
      (fun t _ => hf_deriv t)
    have hfc1 : 0 < r ^ c1 * (c1 * ((r ^ a - 1) * Real.log r) +
        (r ^ a - 1 - a * r * Real.log r)) := by
      rw [hmc1, hf0, sub_zero, sub_zero]; exact div_pos hpos hb0
    have hfc2 : r ^ c2 * (c2 * ((r ^ a - 1) * Real.log r) +
        (r ^ a - 1 - a * r * Real.log r)) < 0 := by
      rw [hmc2]; exact div_neg_of_neg_of_pos (by linarith) (by linarith)
    have h1 : 0 < c1 * ((r ^ a - 1) * Real.log r) + (r ^ a - 1 - a * r * Real.log r) :=
      pos_of_mul_pos_right hfc1 (Real.rpow_pos_of_pos hrpos c1).le
    have h2 : c2 * ((r ^ a - 1) * Real.log r) + (r ^ a - 1 - a * r * Real.log r) < 0 :=
      neg_of_mul_neg_right hfc2 (Real.rpow_pos_of_pos hrpos c2).le
    have hc12 : c1 < c2 := lt_trans hc1.2 hc2.1
    have hra1 : 1 < r ^ a := Real.one_lt_rpow hr ha0
    have hslope : 0 < (r ^ a - 1) * Real.log r := mul_pos (by linarith) hlogr
    nlinarith
  have hdiv : f b / (r ^ b * (r * a + b)) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg hf_le (by positivity)
  linarith

variable {W : Type} [Fintype W] [DecidableEq W]
variable (G : SimpleGraph W) [DecidableRel G.Adj]

private lemma giakkoupis_bound (hconn : G.Connected) (hW : 2 ≤ Fintype.card W)
    {r : ℝ} (hr : 1 < r) (h : Finset W → ℝ) (hh : IsFixationFn G r h) :
    ∀ S : Finset W, 1 - r ^ (-phi G S) ≤ h S := by
  have hrpos : 0 < r := by linarith
  have hphiV : 1 ≤ phi G Finset.univ := phi_univ_ge_one G hconn hW
  have hden_pos : 0 < 1 - r ^ (-phi G Finset.univ) := by
    have hlt : r ^ (-phi G Finset.univ) < 1 := by
      rw [Real.rpow_neg hrpos.le, inv_lt_one_iff₀]
      exact Or.inr (Real.one_lt_rpow hr (by linarith))
    linarith
  have hden_le1 : 1 - r ^ (-phi G Finset.univ) ≤ 1 := by
    have : 0 < r ^ (-phi G Finset.univ) := Real.rpow_pos_of_pos hrpos _
    linarith
  let u : Finset W → ℝ := fun S => (1 - r ^ (-phi G S)) / (1 - r ^ (-phi G Finset.univ))
  let A : Finset (Finset W) := Finset.univ.filter (fun S => S ≠ ∅ ∧ S ≠ Finset.univ)
  have hu_le : ∀ S : Finset W, u S ≤ h S := by
    refine discrete_min_principle G hconn hW hr h hh A (by simp [A]) (by simp [A]) u ?_ ?_
    · intro S hS
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, not_and_or, not_not] at hS
      rcases hS with rfl | rfl
      · simp [u, phi, hh.1]
      · rw [hh.2.1]; dsimp only [u]; rw [div_self hden_pos.ne']
    · intro S _
      have hdiff := moranOp_diff_eq G hconn hW hr u S
      have hWpos : 0 < totalFit r S := totalFit_pos hW hr S
      suffices hsum : 0 ≤ ∑ x ∈ S, ∑ y ∈ cutNbr G S x,
          (r / (G.degree x : ℝ) * (u (insert y S) - u S) +
            1 / (G.degree y : ℝ) * (u (S.erase x) - u S)) by
        have : 0 ≤ moranOp G r u S - u S := by rw [hdiff]; positivity
        linarith
      refine Finset.sum_nonneg fun x hx => Finset.sum_nonneg fun y hy => ?_
      have hyS : y ∉ S := (Finset.mem_filter.mp hy).2
      have hdx_nat : 1 ≤ G.degree x := deg_pos G hconn hW x
      have hdy_nat : 1 ≤ G.degree y := deg_pos G hconn hW y
      have hdx : (1 : ℝ) ≤ (G.degree x : ℝ) := by exact_mod_cast hdx_nat
      have hdy : (1 : ℝ) ≤ (G.degree y : ℝ) := by exact_mod_cast hdy_nat
      set a : ℝ := 1 / (G.degree x : ℝ)
      set b : ℝ := 1 / (G.degree y : ℝ)
      have ha0 : 0 < a := by positivity
      have hb0 : 0 < b := by positivity
      have ha1 : a ≤ 1 := div_le_one_of_le₀ hdx (by linarith)
      have hb1 : b ≤ 1 := div_le_one_of_le₀ hdy (by linarith)
      have htech := lem_tech hr ha0 ha1 hb0 hb1
      have hmul : r * a * r ^ (-b) + b * r ^ a ≤ r * a + b := by
        have hpos : 0 < r * a + b := by positivity
        have h1 := mul_le_mul_of_nonneg_left htech hpos.le
        have heq : (r * a + b) * ((r * a) / (r * a + b) * r ^ (-b) +
            b / (r * a + b) * r ^ a) = r * a * r ^ (-b) + b * r ^ a := by
          field_simp [hpos.ne']
        linarith
      have hins : phi G (insert y S) = phi G S + b := by
        unfold phi; rw [Finset.sum_insert hyS]; ring
      have hera : phi G (S.erase x) = phi G S - a := by
        unfold phi
        have hsum := Finset.add_sum_erase S (fun v => (1 : ℝ) / (G.degree v : ℝ)) hx
        linarith
      have hstep_ins : u (insert y S) - u S =
          r ^ (-phi G S) * (1 - r ^ (-b)) / (1 - r ^ (-phi G Finset.univ)) := by
        dsimp only [u]
        rw [hins, show -(phi G S + b) = -phi G S + (-b) by ring, Real.rpow_add hrpos]
        ring
      have hstep_era : u (S.erase x) - u S =
          r ^ (-phi G S) * (1 - r ^ a) / (1 - r ^ (-phi G Finset.univ)) := by
        dsimp only [u]
        rw [hera, show -(phi G S - a) = -phi G S + a by ring, Real.rpow_add hrpos]
        ring
      rw [hstep_ins, hstep_era]
      have hrew :
          r / (G.degree x : ℝ) *
              (r ^ (-phi G S) * (1 - r ^ (-b)) / (1 - r ^ (-phi G Finset.univ))) +
          1 / (G.degree y : ℝ) *
              (r ^ (-phi G S) * (1 - r ^ a) / (1 - r ^ (-phi G Finset.univ))) =
          (r ^ (-phi G S) / (1 - r ^ (-phi G Finset.univ))) *
            ((r * a + b) - (r * a * r ^ (-b) + b * r ^ a)) := by
        dsimp only [a, b]; ring
      rw [hrew]
      have hfac : 0 < r ^ (-phi G S) / (1 - r ^ (-phi G Finset.univ)) :=
        div_pos (Real.rpow_pos_of_pos hrpos _) hden_pos
      exact mul_nonneg hfac.le (by linarith)
  intro S
  have h1 := hu_le S
  have hnum : 0 ≤ 1 - r ^ (-phi G S) := by
    have hle : r ^ (-phi G S) ≤ 1 := by
      rw [Real.rpow_neg hrpos.le]
      exact inv_le_one_of_one_le₀ (Real.one_le_rpow hr.le (phi_nonneg G S))
    linarith
  have h2 : 1 - r ^ (-phi G S) ≤ u S := by
    dsimp only [u]
    exact le_div_iff₀ hden_pos |>.mpr (mul_le_of_le_one_right hnum hden_le1)
  linarith

private lemma one_sub_rpow_neg_ge {r c : ℝ} (hr : 1 < r) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    (r - 1) / (2 * r) * c ≤ 1 - r ^ (-c) := by
  have hrpos : 0 < r := by linarith
  have hlogr : (r - 1) / r ≤ Real.log r := by
    have h1 := Real.log_le_sub_one_of_pos (inv_pos.mpr hrpos)
    rw [Real.log_inv] at h1
    have h2 : 1 - r⁻¹ = (r - 1) / r := by field_simp [hrpos.ne']
    linarith
  set z : ℝ := min 1 (c * Real.log r)
  have hz0 : 0 ≤ z := le_min (by norm_num) (mul_nonneg hc0 (Real.log_pos hr).le)
  have hz1 : z ≤ 1 := min_le_left _ _
  have hz_le : z ≤ c * Real.log r := min_le_right _ _
  have hrz : r ^ (-c) ≤ Real.exp (-z) := by
    rw [Real.rpow_def_of_pos hrpos]
    exact Real.exp_le_exp.mpr (by linarith)
  have hexp_lb : z / 2 ≤ 1 - Real.exp (-z) := by
    have h1 : 1 + z ≤ Real.exp z := by linarith [Real.add_one_le_exp z]
    have h2 : Real.exp (-z) ≤ 1 / (1 + z) := by
      rw [Real.exp_neg, ← one_div]
      exact one_div_le_one_div_of_le (by linarith) h1
    have h3 : z / 2 ≤ 1 - 1 / (1 + z) := by
      have heq : 1 - 1 / (1 + z) = z / (1 + z) := by
        field_simp [(by linarith : (1 + z) ≠ 0)]; ring
      rw [heq]
      exact div_le_div_of_nonneg_left hz0 (by linarith) (by linarith)
    linarith
  have hz_ge : (r - 1) / r * c ≤ z := by
    refine le_min ?_ ?_
    · have hlt1 : (r - 1) / r ≤ 1 := (div_le_one hrpos).mpr (by linarith)
      nlinarith only [hlt1, hc0, hc1]
    · nlinarith only [hlogr, hc0]
  have hhalf : ((r - 1) / r * c) / 2 = (r - 1) / (2 * r) * c := by ring
  linarith

private lemma giakkoupis_fixProb_lower (hconn : G.Connected) (hW : 2 ≤ Fintype.card W)
    {r : ℝ} (hr : 1 < r) (h : Finset W → ℝ) (hh : IsFixationFn G r h) :
    (r - 1) / (2 * r) * phi G Finset.univ / (Fintype.card W : ℝ) ≤ fixProb h := by
  have hgiak := giakkoupis_bound G hconn hW hr h hh
  have hterm : ∀ v : W, (r - 1) / (2 * r) * (1 / (G.degree v : ℝ)) ≤ h {v} := by
    intro v
    have hd : (1 : ℝ) ≤ (G.degree v : ℝ) := by exact_mod_cast deg_pos G hconn hW v
    have h1 := one_sub_rpow_neg_ge hr (by positivity : 0 ≤ 1 / (G.degree v : ℝ))
      (div_le_one_of_le₀ hd (by linarith))
    have h2 := hgiak {v}
    simp only [phi, Finset.sum_singleton] at h2
    linarith
  unfold fixProb phi
  have hNpos : (0 : ℝ) < (Fintype.card W : ℝ) := by exact_mod_cast (by omega : 0 < Fintype.card W)
  refine div_le_div_of_nonneg_right ?_ hNpos.le
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun v _ => hterm v

end Giakkoupis

section DiscountedPotential

private lemma exp_le_one_add_add_sq {z : ℝ} (hz : |z| ≤ 1) :
    Real.exp z ≤ 1 + z + z ^ 2 := by
  have hb := Real.exp_bound hz (n := 2) (by decide)
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one,
    Nat.succ_eq_add_one, Nat.factorial_two, Nat.cast_ofNat] at hb
  have h1 := (abs_sub_le_iff.mp hb).1
  rw [sq_abs] at h1
  nlinarith [sq_nonneg z]

variable {W : Type} [Fintype W] [DecidableEq W]
variable (G : SimpleGraph W) [DecidableRel G.Adj]

private def IsValidFor (r : ℝ) (f : W → ℝ) (S : Finset W) : Prop :=
  let lam := (r + 1) / 2
  (∑ x ∈ S, ∑ y ∈ (cutNbr G S x).filter (fun y => lam * f y < f x),
      f x / ((G.degree x : ℝ) * (G.degree y : ℝ))) ≤
    (r - 1) / (4 * r) *
      (∑ x ∈ S, ∑ y ∈ (cutNbr G S x).filter (fun y => f x ≤ lam * f y),
        f y / ((G.degree x : ℝ) * (G.degree y : ℝ)))

private lemma phiF_subharmonic (hconn : G.Connected) (hW : 2 ≤ Fintype.card W)
    {r : ℝ} (hr : 1 < r) (f : W → ℝ) (hf : ∀ v, 0 ≤ f v) (S : Finset W)
    (hval : IsValidFor G r f S) :
    phiF G f S ≤ moranOp G r (phiF G f) S := by
  have hdiff := moranOp_diff_eq G hconn hW hr (phiF G f) S
  have hWpos : 0 < totalFit r S := totalFit_pos hW hr S
  suffices hsum : 0 ≤ ∑ x ∈ S, ∑ y ∈ cutNbr G S x,
      (r / (G.degree x : ℝ) * (phiF G f (insert y S) - phiF G f S) +
        1 / (G.degree y : ℝ) * (phiF G f (S.erase x) - phiF G f S)) by
    have : 0 ≤ moranOp G r (phiF G f) S - phiF G f S := by rw [hdiff]; positivity
    linarith
  set lam : ℝ := (r + 1) / 2
  have hrew :
      (∑ x ∈ S, ∑ y ∈ cutNbr G S x,
        (r / (G.degree x : ℝ) * (phiF G f (insert y S) - phiF G f S) +
          1 / (G.degree y : ℝ) * (phiF G f (S.erase x) - phiF G f S))) =
      ∑ x ∈ S, ∑ y ∈ cutNbr G S x,
        (r * f y - f x) / ((G.degree x : ℝ) * (G.degree y : ℝ)) := by
    refine Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun y hy => ?_
    have hyS : y ∉ S := (Finset.mem_filter.mp hy).2
    have hins : phiF G f (insert y S) - phiF G f S = f y / (G.degree y : ℝ) := by
      unfold phiF; rw [Finset.sum_insert hyS]; ring
    have hera : phiF G f (S.erase x) - phiF G f S = -(f x / (G.degree x : ℝ)) := by
      unfold phiF
      have hs := Finset.add_sum_erase S (fun v => f v / (G.degree v : ℝ)) hx
      linarith
    rw [hins, hera]
    ring
  rw [hrew]
  have hsplit :
      (∑ x ∈ S, ∑ y ∈ cutNbr G S x, (r * f y - f x) / ((G.degree x : ℝ) * (G.degree y : ℝ))) =
      (∑ x ∈ S, ∑ y ∈ (cutNbr G S x).filter (fun y => f x ≤ lam * f y),
          (r * f y - f x) / ((G.degree x : ℝ) * (G.degree y : ℝ))) +
      (∑ x ∈ S, ∑ y ∈ (cutNbr G S x).filter (fun y => lam * f y < f x),
          (r * f y - f x) / ((G.degree x : ℝ) * (G.degree y : ℝ))) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    have hnot : (cutNbr G S x).filter (fun y => lam * f y < f x) =
        (cutNbr G S x).filter (fun y => ¬ (f x ≤ lam * f y)) := by
      ext y; simp [not_le]
    rw [hnot, Finset.sum_filter_add_sum_filter_not]
  rw [hsplit]
  have h1 :
      ((r - 1) / 2) *
        (∑ x ∈ S, ∑ y ∈ (cutNbr G S x).filter (fun y => f x ≤ lam * f y),
          f y / ((G.degree x : ℝ) * (G.degree y : ℝ))) ≤
      ∑ x ∈ S, ∑ y ∈ (cutNbr G S x).filter (fun y => f x ≤ lam * f y),
        (r * f y - f x) / ((G.degree x : ℝ) * (G.degree y : ℝ)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun y hy => ?_
    have hle : f x ≤ lam * f y := (Finset.mem_filter.mp hy).2
    have hdx : (0 : ℝ) < (G.degree x : ℝ) := by exact_mod_cast deg_pos G hconn hW x
    have hdy : (0 : ℝ) < (G.degree y : ℝ) := by exact_mod_cast deg_pos G hconn hW y
    rw [mul_div_assoc']
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    dsimp only [lam] at hle
    linarith
  have h2 :
      -(∑ x ∈ S, ∑ y ∈ (cutNbr G S x).filter (fun y => lam * f y < f x),
          f x / ((G.degree x : ℝ) * (G.degree y : ℝ))) ≤
      ∑ x ∈ S, ∑ y ∈ (cutNbr G S x).filter (fun y => lam * f y < f x),
        (r * f y - f x) / ((G.degree x : ℝ) * (G.degree y : ℝ)) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun x _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun y _ => ?_
    have hdx : (0 : ℝ) < (G.degree x : ℝ) := by exact_mod_cast deg_pos G hconn hW x
    have hdy : (0 : ℝ) < (G.degree y : ℝ) := by exact_mod_cast deg_pos G hconn hW y
    rw [← neg_div]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    have hfy : 0 ≤ f y := hf y
    nlinarith
  have hgood_nn : 0 ≤ ∑ x ∈ S, ∑ y ∈ (cutNbr G S x).filter (fun y => f x ≤ lam * f y),
      f y / ((G.degree x : ℝ) * (G.degree y : ℝ)) :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun y _ =>
      div_nonneg (hf y) (by positivity)
  have hcoef : (r - 1) / (4 * r) ≤ (r - 1) / 2 := by
    refine div_le_div_of_nonneg_left (by linarith) (by norm_num) (by linarith)
  have hval' : (∑ x ∈ S, ∑ y ∈ (cutNbr G S x).filter (fun y => lam * f y < f x),
      f x / ((G.degree x : ℝ) * (G.degree y : ℝ))) ≤
      (r - 1) / (4 * r) * (∑ x ∈ S, ∑ y ∈ (cutNbr G S x).filter (fun y => f x ≤ lam * f y),
        f y / ((G.degree x : ℝ) * (G.degree y : ℝ))) := hval
  nlinarith

private lemma one_sub_psif_subharmonic (hconn : G.Connected) (hW : 2 ≤ Fintype.card W)
    {r mf : ℝ} (hr : 1 < r) (hmf : 0 < mf) (f : W → ℝ) (hf0 : ∀ v, 0 ≤ f v)
    (hf_le : ∀ v, f v / (G.degree v : ℝ) ≤ mf) (S : Finset W)
    (hval : IsValidFor G r f S) :
    let beta := (r - 1) / (6 * r + 2)
    let u : Finset W → ℝ := fun T => 1 - Real.exp (-(beta / mf) * phiF G f T)
    u S ≤ moranOp G r u S := by
  intro beta u
  set lam : ℝ := (r + 1) / 2
  have hbeta_pos : 0 < beta := by dsimp only [beta]; positivity
  have hbeta_lt1 : beta < 1 := by
    dsimp only [beta]; rw [div_lt_one (by linarith)]; linarith
  have hdiff := moranOp_diff_eq G hconn hW hr u S
  have hWpos : 0 < totalFit r S := totalFit_pos hW hr S
  suffices hsum : 0 ≤ ∑ x ∈ S, ∑ y ∈ cutNbr G S x,
      (r / (G.degree x : ℝ) * (u (insert y S) - u S) +
        1 / (G.degree y : ℝ) * (u (S.erase x) - u S)) by
    have : 0 ≤ moranOp G r u S - u S := by rw [hdiff]; positivity
    linarith
  have hpsipos : 0 < Real.exp (-(beta / mf) * phiF G f S) := Real.exp_pos _
  have hterm_eq : ∀ x ∈ S, ∀ y ∈ cutNbr G S x,
      r / (G.degree x : ℝ) * (u (insert y S) - u S) +
        1 / (G.degree y : ℝ) * (u (S.erase x) - u S) =
      Real.exp (-(beta / mf) * phiF G f S) *
        (r / (G.degree x : ℝ) * (1 - Real.exp (-(beta / mf) * (f y / (G.degree y : ℝ)))) +
          1 / (G.degree y : ℝ) * (1 - Real.exp ((beta / mf) * (f x / (G.degree x : ℝ))))) := by
    intro x hx y hy
    have hyS : y ∉ S := (Finset.mem_filter.mp hy).2
    have hins : phiF G f (insert y S) = phiF G f S + f y / (G.degree y : ℝ) := by
      unfold phiF; rw [Finset.sum_insert hyS]; ring
    have hera : phiF G f (S.erase x) = phiF G f S - f x / (G.degree x : ℝ) := by
      unfold phiF
      have hs := Finset.add_sum_erase S (fun v => f v / (G.degree v : ℝ)) hx
      linarith
    dsimp only [u]
    rw [hins, hera,
      show -(beta / mf) * (phiF G f S + f y / (G.degree y : ℝ)) =
        -(beta / mf) * phiF G f S + (-(beta / mf) * (f y / (G.degree y : ℝ))) by ring,
      show -(beta / mf) * (phiF G f S - f x / (G.degree x : ℝ)) =
        -(beta / mf) * phiF G f S + (beta / mf) * (f x / (G.degree x : ℝ)) by ring,
      Real.exp_add, Real.exp_add]
    ring
  have hsum_eq :
      (∑ x ∈ S, ∑ y ∈ cutNbr G S x,
        (r / (G.degree x : ℝ) * (u (insert y S) - u S) +
          1 / (G.degree y : ℝ) * (u (S.erase x) - u S))) =
      Real.exp (-(beta / mf) * phiF G f S) *
        ∑ x ∈ S, ∑ y ∈ cutNbr G S x,
          (r / (G.degree x : ℝ) * (1 - Real.exp (-(beta / mf) * (f y / (G.degree y : ℝ)))) +
            1 / (G.degree y : ℝ) * (1 - Real.exp ((beta / mf) * (f x / (G.degree x : ℝ))))) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun y hy => hterm_eq x hx y hy
  rw [hsum_eq]
  refine mul_nonneg hpsipos.le ?_
  have hsplit :
      (∑ x ∈ S, ∑ y ∈ cutNbr G S x,
        (r / (G.degree x : ℝ) * (1 - Real.exp (-(beta / mf) * (f y / (G.degree y : ℝ)))) +
          1 / (G.degree y : ℝ) * (1 - Real.exp ((beta / mf) * (f x / (G.degree x : ℝ)))))) =
      (∑ x ∈ S, ∑ y ∈ (cutNbr G S x).filter (fun y => f x ≤ lam * f y),
        (r / (G.degree x : ℝ) * (1 - Real.exp (-(beta / mf) * (f y / (G.degree y : ℝ)))) +
          1 / (G.degree y : ℝ) * (1 - Real.exp ((beta / mf) * (f x / (G.degree x : ℝ)))))) +
      (∑ x ∈ S, ∑ y ∈ (cutNbr G S x).filter (fun y => lam * f y < f x),
        (r / (G.degree x : ℝ) * (1 - Real.exp (-(beta / mf) * (f y / (G.degree y : ℝ)))) +
          1 / (G.degree y : ℝ) * (1 - Real.exp ((beta / mf) * (f x / (G.degree x : ℝ)))))) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    have hnot : (cutNbr G S x).filter (fun y => lam * f y < f x) =
        (cutNbr G S x).filter (fun y => ¬ (f x ≤ lam * f y)) := by ext y; simp [not_le]
    rw [hnot, Finset.sum_filter_add_sum_filter_not]
  rw [hsplit]
  have hgood_term : ∀ x ∈ S, ∀ y ∈ (cutNbr G S x).filter (fun y => f x ≤ lam * f y),
      ((r - 1) / 4 * (beta / mf)) * (f y / ((G.degree x : ℝ) * (G.degree y : ℝ))) ≤
      r / (G.degree x : ℝ) * (1 - Real.exp (-(beta / mf) * (f y / (G.degree y : ℝ)))) +
        1 / (G.degree y : ℝ) * (1 - Real.exp ((beta / mf) * (f x / (G.degree x : ℝ)))) := by
    intro x _ y hy
    have hle : f x ≤ lam * f y := (Finset.mem_filter.mp hy).2
    have hdx : (0 : ℝ) < (G.degree x : ℝ) := by exact_mod_cast deg_pos G hconn hW x
    have hdy : (0 : ℝ) < (G.degree y : ℝ) := by exact_mod_cast deg_pos G hconn hW y
    set zx : ℝ := (beta / mf) * (f x / (G.degree x : ℝ))
    set zy : ℝ := (beta / mf) * (f y / (G.degree y : ℝ))
    have hzx0 : 0 ≤ zx := mul_nonneg (by positivity) (div_nonneg (hf0 x) hdx.le)
    have hzy0 : 0 ≤ zy := mul_nonneg (by positivity) (div_nonneg (hf0 y) hdy.le)
    have hzx1 : zx ≤ beta := by
      have := mul_le_mul_of_nonneg_left (hf_le x) (by positivity : 0 ≤ beta / mf)
      rwa [div_mul_cancel₀ _ hmf.ne'] at this
    have hzy1 : zy ≤ beta := by
      have := mul_le_mul_of_nonneg_left (hf_le y) (by positivity : 0 ≤ beta / mf)
      rwa [div_mul_cancel₀ _ hmf.ne'] at this
    have hexpx : Real.exp zx ≤ 1 + zx + zx ^ 2 :=
      exp_le_one_add_add_sq (by rw [abs_of_nonneg hzx0]; linarith)
    have hexpy : Real.exp (-zy) ≤ 1 - zy + zy ^ 2 := by
      have h := exp_le_one_add_add_sq (z := -zy) (by rw [abs_neg, abs_of_nonneg hzy0]; linarith)
      linarith [show (-zy) ^ 2 = zy ^ 2 by ring]
    have hstep1 :
        r / (G.degree x : ℝ) * (zy - zy ^ 2) + 1 / (G.degree y : ℝ) * (-zx - zx ^ 2) ≤
        r / (G.degree x : ℝ) * (1 - Real.exp (-zy)) +
          1 / (G.degree y : ℝ) * (1 - Real.exp zx) := by
      have h1 : zy - zy ^ 2 ≤ 1 - Real.exp (-zy) := by linarith
      have h2 : -zx - zx ^ 2 ≤ 1 - Real.exp zx := by linarith
      have hm1 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ r / (G.degree x : ℝ))
      have hm2 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 1 / (G.degree y : ℝ))
      linarith
    have hzx_sq : zx ^ 2 ≤ beta * zx := by nlinarith
    have hzy_sq : zy ^ 2 ≤ beta * zy := by nlinarith
    have hstep2 :
        (beta / mf) / ((G.degree x : ℝ) * (G.degree y : ℝ)) *
          (r * f y - f x - beta * (r * f y + f x)) ≤
        r / (G.degree x : ℝ) * (zy - zy ^ 2) + 1 / (G.degree y : ℝ) * (-zx - zx ^ 2) := by
      have hm1 : r / (G.degree x : ℝ) * (zy - beta * zy) ≤
          r / (G.degree x : ℝ) * (zy - zy ^ 2) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      have hm2 : 1 / (G.degree y : ℝ) * (-zx - beta * zx) ≤
          1 / (G.degree y : ℝ) * (-zx - zx ^ 2) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      have halg : r / (G.degree x : ℝ) * (zy - beta * zy) +
            1 / (G.degree y : ℝ) * (-zx - beta * zx) =
          (beta / mf) / ((G.degree x : ℝ) * (G.degree y : ℝ)) *
            (r * f y - f x - beta * (r * f y + f x)) := by
        dsimp only [zx, zy]; field_simp [hdx.ne', hdy.ne', hmf.ne']; ring
      linarith
    have halg2 : (r - 1) / 4 * f y ≤ r * f y - f x - beta * (r * f y + f x) := by
      have hident : r - lam - beta * r - beta * lam = (r - 1) / 4 := by
        dsimp only [lam, beta]
        field_simp [(by linarith : (6 * r + 2) ≠ 0)]
        ring
      have hfx_le : (1 + beta) * f x ≤ (1 + beta) * (lam * f y) :=
        mul_le_mul_of_nonneg_left hle (by linarith)
      have hrhs : r * f y - f x - beta * (r * f y + f x) =
          (r - beta * r) * f y - (1 + beta) * f x := by ring
      have hcomb : (r - lam - beta * r - beta * lam) * f y =
          (r - beta * r) * f y - (1 + beta) * (lam * f y) := by ring
      have hmul := congrArg (· * f y) hident
      linarith
    have hstep3 :
        ((r - 1) / 4 * (beta / mf)) * (f y / ((G.degree x : ℝ) * (G.degree y : ℝ))) ≤
        (beta / mf) / ((G.degree x : ℝ) * (G.degree y : ℝ)) *
          (r * f y - f x - beta * (r * f y + f x)) := by
      have hfac : 0 ≤ (beta / mf) / ((G.degree x : ℝ) * (G.degree y : ℝ)) := by positivity
      have hm := mul_le_mul_of_nonneg_left halg2 hfac
      have heq : (beta / mf) / ((G.degree x : ℝ) * (G.degree y : ℝ)) * ((r - 1) / 4 * f y) =
          ((r - 1) / 4 * (beta / mf)) * (f y / ((G.degree x : ℝ) * (G.degree y : ℝ))) := by ring
      linarith
    have hneg_zy : -(beta / mf) * (f y / (G.degree y : ℝ)) = -zy := by dsimp only [zy]; ring
    rw [hneg_zy]
    exact le_trans (le_trans hstep3 hstep2) hstep1
  have hbad_term : ∀ x ∈ S, ∀ y ∈ (cutNbr G S x).filter (fun y => lam * f y < f x),
      -(r * (beta / mf)) * (f x / ((G.degree x : ℝ) * (G.degree y : ℝ))) ≤
      r / (G.degree x : ℝ) * (1 - Real.exp (-(beta / mf) * (f y / (G.degree y : ℝ)))) +
        1 / (G.degree y : ℝ) * (1 - Real.exp ((beta / mf) * (f x / (G.degree x : ℝ)))) := by
    intro x _ y _
    have hdx : (0 : ℝ) < (G.degree x : ℝ) := by exact_mod_cast deg_pos G hconn hW x
    have hdy : (0 : ℝ) < (G.degree y : ℝ) := by exact_mod_cast deg_pos G hconn hW y
    set zx : ℝ := (beta / mf) * (f x / (G.degree x : ℝ))
    have hzx0 : 0 ≤ zx := mul_nonneg (by positivity) (div_nonneg (hf0 x) hdx.le)
    have hzx1 : zx ≤ beta := by
      have := mul_le_mul_of_nonneg_left (hf_le x) (by positivity : 0 ≤ beta / mf)
      rwa [div_mul_cancel₀ _ hmf.ne'] at this
    have h1_nn : 0 ≤ r / (G.degree x : ℝ) *
        (1 - Real.exp (-(beta / mf) * (f y / (G.degree y : ℝ)))) := by
      have hexp_le1 : Real.exp (-(beta / mf) * (f y / (G.degree y : ℝ))) ≤ 1 := by
        rw [Real.exp_le_one_iff]
        have : 0 ≤ (beta / mf) * (f y / (G.degree y : ℝ)) :=
          mul_nonneg (by positivity) (div_nonneg (hf0 y) hdy.le)
        linarith
      exact mul_nonneg (by positivity) (by linarith)
    have hexpx : Real.exp zx ≤ 1 + zx + zx ^ 2 :=
      exp_le_one_add_add_sq (by rw [abs_of_nonneg hzx0]; linarith)
    have hzx_sq : zx ^ 2 ≤ beta * zx := by nlinarith
    have h1b_le_r : 1 + beta ≤ r := by
      dsimp only [beta]
      have h1 : (r - 1) / (6 * r + 2) ≤ r - 1 := by
        exact div_le_self (by linarith) (by linarith)
      linarith
    have h2 : -(r * (beta / mf)) * (f x / ((G.degree x : ℝ) * (G.degree y : ℝ))) ≤
        1 / (G.degree y : ℝ) * (1 - Real.exp zx) := by
      have h2a : -(r * zx) ≤ 1 - Real.exp zx := by nlinarith
      have h2b := mul_le_mul_of_nonneg_left h2a (by positivity : 0 ≤ 1 / (G.degree y : ℝ))
      have heq : 1 / (G.degree y : ℝ) * -(r * zx) =
          -(r * (beta / mf)) * (f x / ((G.degree x : ℝ) * (G.degree y : ℝ))) := by
        dsimp only [zx]; field_simp [hdx.ne', hdy.ne', hmf.ne']
      linarith
    linarith
  have hsum1 :
      ((r - 1) / 4 * (beta / mf)) *
        (∑ x ∈ S, ∑ y ∈ (cutNbr G S x).filter (fun y => f x ≤ lam * f y),
          f y / ((G.degree x : ℝ) * (G.degree y : ℝ))) ≤
      ∑ x ∈ S, ∑ y ∈ (cutNbr G S x).filter (fun y => f x ≤ lam * f y),
        (r / (G.degree x : ℝ) * (1 - Real.exp (-(beta / mf) * (f y / (G.degree y : ℝ)))) +
          1 / (G.degree y : ℝ) * (1 - Real.exp ((beta / mf) * (f x / (G.degree x : ℝ))))) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun x hx => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun y hy => hgood_term x hx y hy
  have hsum2 :
      -(r * (beta / mf)) *
        (∑ x ∈ S, ∑ y ∈ (cutNbr G S x).filter (fun y => lam * f y < f x),
          f x / ((G.degree x : ℝ) * (G.degree y : ℝ))) ≤
      ∑ x ∈ S, ∑ y ∈ (cutNbr G S x).filter (fun y => lam * f y < f x),
        (r / (G.degree x : ℝ) * (1 - Real.exp (-(beta / mf) * (f y / (G.degree y : ℝ)))) +
          1 / (G.degree y : ℝ) * (1 - Real.exp ((beta / mf) * (f x / (G.degree x : ℝ))))) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun x hx => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun y hy => hbad_term x hx y hy
  have hval_scaled :
      (r * (beta / mf)) *
        (∑ x ∈ S, ∑ y ∈ (cutNbr G S x).filter (fun y => lam * f y < f x),
          f x / ((G.degree x : ℝ) * (G.degree y : ℝ))) ≤
      ((r - 1) / 4 * (beta / mf)) *
        (∑ x ∈ S, ∑ y ∈ (cutNbr G S x).filter (fun y => f x ≤ lam * f y),
          f y / ((G.degree x : ℝ) * (G.degree y : ℝ))) := by
    have hmul := mul_le_mul_of_nonneg_left hval (by positivity : 0 ≤ r * (beta / mf))
    have heq : r * (beta / mf) * ((r - 1) / (4 * r)) = (r - 1) / 4 * (beta / mf) := by
      field_simp [(by linarith : r ≠ 0)]
    calc (r * (beta / mf)) *
          (∑ x ∈ S, ∑ y ∈ (cutNbr G S x).filter (fun y => lam * f y < f x),
            f x / ((G.degree x : ℝ) * (G.degree y : ℝ)))
        ≤ (r * (beta / mf)) * ((r - 1) / (4 * r) *
            (∑ x ∈ S, ∑ y ∈ (cutNbr G S x).filter (fun y => f x ≤ lam * f y),
              f y / ((G.degree x : ℝ) * (G.degree y : ℝ)))) := hmul
      _ = ((r - 1) / 4 * (beta / mf)) *
            (∑ x ∈ S, ∑ y ∈ (cutNbr G S x).filter (fun y => f x ≤ lam * f y),
              f y / ((G.degree x : ℝ) * (G.degree y : ℝ))) := by rw [← mul_assoc, heq]
  linarith

end DiscountedPotential

section LayeredPartition

variable {W : Type} [Fintype W] [DecidableEq W]
variable (G : SimpleGraph W) [DecidableRel G.Adj]

private def degIn (U : Finset W) (v : W) : ℕ :=
  ((G.neighborFinset v).filter (fun w => w ∈ U)).card

private lemma lem_deg_inc (U : Finset W) (hU : U.Nonempty) :
    ∃ R : Finset W, R.Nonempty ∧ R ⊆ U ∧
      ∀ v ∈ R, (∑ u ∈ U, (degIn G U u : ℝ)) ≤ 2 * (U.card : ℝ) * (degIn G R v : ℝ) := by
  induction hn : U.card using Nat.strong_induction_on generalizing U with
  | ind m ih =>
    rw [← hn]
    by_cases hall : ∀ v ∈ U,
        (∑ u ∈ U, (degIn G U u : ℝ)) ≤ 2 * (U.card : ℝ) * (degIn G U v : ℝ)
    · exact ⟨U, hU, Finset.Subset.refl U, hall⟩
    · push Not at hall
      rcases hall with ⟨v0, hv0U, hv0lt⟩
      let U' := U.erase v0
      have hU'card : U'.card < m := by
        rw [← hn]; exact Finset.card_erase_lt_of_mem hv0U
      have hU'ne : U'.Nonempty := by
        by_contra hemp
        rw [Finset.not_nonempty_iff_eq_empty] at hemp
        have hUeq : U = {v0} := by
          ext x
          simp only [Finset.mem_singleton]
          constructor
          · intro hx
            by_contra hne
            have : x ∈ U' := Finset.mem_erase.mpr ⟨hne, hx⟩
            rw [hemp] at this; exact Finset.notMem_empty x this
          · rintro rfl; exact hv0U
        subst hUeq
        have hdeg0 : degIn G {v0} v0 = 0 := by
          unfold degIn
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro w hw
          simp only [Finset.mem_singleton]
          rintro rfl
          exact G.loopless.irrefl w ((G.mem_neighborFinset w w).mp hw)
        simp only [Finset.sum_singleton, hdeg0, Nat.cast_zero, mul_zero] at hv0lt
        linarith
      have hsum_drop :
          (∑ u ∈ U, (degIn G U u : ℝ)) =
          (∑ u ∈ U', (degIn G U' u : ℝ)) + 2 * (degIn G U v0 : ℝ) := by
        have h1 : ∑ u ∈ U, degIn G U u = degIn G U v0 + ∑ u ∈ U', degIn G U u :=
          (Finset.add_sum_erase U (degIn G U) hv0U).symm
        have h2 : ∀ u ∈ U',
            degIn G U u = degIn G U' u + if G.Adj u v0 then 1 else 0 := by
          intro u hu
          unfold degIn
          have hsub : (G.neighborFinset u).filter (fun w => w ∈ U') =
              ((G.neighborFinset u).filter (fun w => w ∈ U)).erase v0 := by
            ext w; simp only [U', Finset.mem_filter, Finset.mem_erase]; tauto
          rw [hsub]
          by_cases hadj : G.Adj u v0
          · have hmem : v0 ∈ (G.neighborFinset u).filter (fun w => w ∈ U) :=
              Finset.mem_filter.mpr ⟨(G.mem_neighborFinset u v0).mpr hadj, hv0U⟩
            simp only [hadj, ↓reduceIte]
            exact (Finset.card_erase_add_one hmem).symm
          · have hnot : v0 ∉ (G.neighborFinset u).filter (fun w => w ∈ U) := by
              intro h; exact hadj ((G.mem_neighborFinset u v0).mp (Finset.mem_filter.mp h).1)
            simp only [hadj, ↓reduceIte, add_zero, Finset.erase_eq_of_notMem hnot]
        have h3 : ∑ u ∈ U', (if G.Adj u v0 then (1 : ℕ) else 0) = degIn G U v0 := by
          rw [← Finset.card_filter]
          unfold degIn
          congr 1
          ext u
          simp only [U', Finset.mem_filter, Finset.mem_erase, SimpleGraph.mem_neighborFinset]
          constructor
          · rintro ⟨⟨_, huU⟩, hadj⟩; exact ⟨hadj.symm, huU⟩
          · rintro ⟨hadj, huU⟩
            exact ⟨⟨fun h => G.loopless.irrefl v0 (h ▸ hadj), huU⟩, hadj.symm⟩
        have hnat : ∑ u ∈ U, degIn G U u = (∑ u ∈ U', degIn G U' u) + 2 * degIn G U v0 := by
          rw [h1, Finset.sum_congr rfl h2, Finset.sum_add_distrib, h3]
          ring
        exact_mod_cast hnat
      have havg_inc :
          (∑ u ∈ U, (degIn G U u : ℝ)) / (U.card : ℝ) ≤
          (∑ u ∈ U', (degIn G U' u : ℝ)) / (U'.card : ℝ) := by
        have hUpos : (0 : ℝ) < (U.card : ℝ) := by exact_mod_cast hU.card_pos
        have hU'pos : (0 : ℝ) < (U'.card : ℝ) := by exact_mod_cast hU'ne.card_pos
        have hUeq : (U.card : ℝ) = (U'.card : ℝ) + 1 := by
          have : U'.card + 1 = U.card := Finset.card_erase_add_one hv0U
          exact_mod_cast this.symm
        rw [div_le_div_iff₀ hUpos hU'pos]
        have hdiff : (∑ u ∈ U', (degIn G U' u : ℝ)) * (U.card : ℝ) -
            (∑ u ∈ U, (degIn G U u : ℝ)) * (U'.card : ℝ) =
            (∑ u ∈ U, (degIn G U u : ℝ)) - 2 * (U.card : ℝ) * (degIn G U v0 : ℝ) := by
          rw [hsum_drop, hUeq]; ring
        linarith
      obtain ⟨R, hRne, hRsub, hRdeg⟩ := ih U'.card hU'card U' hU'ne rfl
      refine ⟨R, hRne, Finset.Subset.trans hRsub (Finset.erase_subset v0 U), fun v hv => ?_⟩
      have hUpos : (0 : ℝ) < (U.card : ℝ) := by exact_mod_cast hU.card_pos
      have hU'pos : (0 : ℝ) < (U'.card : ℝ) := by exact_mod_cast hU'ne.card_pos
      have h1 : (∑ u ∈ U', (degIn G U' u : ℝ)) / (U'.card : ℝ) ≤ 2 * (degIn G R v : ℝ) := by
        rw [div_le_iff₀ hU'pos]
        linarith [hRdeg v hv]
      have h2 : (∑ u ∈ U, (degIn G U u : ℝ)) / (U.card : ℝ) ≤ 2 * (degIn G R v : ℝ) :=
        le_trans havg_inc h1
      have h3 := (div_le_iff₀ hUpos).mp h2
      calc (∑ u ∈ U, (degIn G U u : ℝ)) ≤ 2 * (degIn G R v : ℝ) * (U.card : ℝ) := h3
        _ = 2 * (U.card : ℝ) * (degIn G R v : ℝ) := by ring

private lemma lem_makeR_univ (hconn : G.Connected) (hW : 2 ≤ Fintype.card W) :
    ∃ R : Finset W,
      1 / (8 * phi G Finset.univ) ≤ phi G R ∧
      (∀ Y : Finset W, Y ⊆ R → phi G Y ≤ 1 / (16 * phi G Finset.univ) →
        phi G Y / (16 * phi G Finset.univ) ≤ drift G Y (R \ Y)) ∧
      (∀ v ∈ R, (Fintype.card W : ℝ) / (8 * phi G Finset.univ) ≤ (G.degree v : ℝ)) := by
  set n : ℝ := (Fintype.card W : ℝ)
  set phiV : ℝ := phi G Finset.univ
  have hnpos : 0 < n := by dsimp only [n]; exact_mod_cast (by omega : 0 < Fintype.card W)
  have hphiV_ge1 : 1 ≤ phiV := phi_univ_ge_one G hconn hW
  have hphiV_pos : 0 < phiV := by linarith
  let X : Finset W := Finset.univ.filter (fun x => n / (2 * phiV) ≤ (G.degree x : ℝ))
  have hXc_card : (Xᶜ.card : ℝ) ≤ n / 2 := by
    have hterm : ∀ u ∈ Xᶜ, (2 * phiV) / n ≤ (1 : ℝ) / (G.degree u : ℝ) := by
      intro u hu
      have hlt : (G.degree u : ℝ) < n / (2 * phiV) := by
        simp only [X, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hu
        exact hu
      have hdu : (0 : ℝ) < (G.degree u : ℝ) := by exact_mod_cast deg_pos G hconn hW u
      rw [div_le_div_iff₀ hnpos hdu, one_mul]
      have := (lt_div_iff₀ (by positivity : 0 < 2 * phiV)).mp hlt
      linarith
    have hphi_le : (Xᶜ.card : ℝ) * ((2 * phiV) / n) ≤ phiV := by
      calc (Xᶜ.card : ℝ) * ((2 * phiV) / n)
          = ∑ _u ∈ Xᶜ, ((2 * phiV) / n) := by simp [Finset.sum_const]
        _ ≤ phi G Xᶜ := Finset.sum_le_sum hterm
        _ ≤ phiV := phi_mono G (Finset.subset_univ _)
    have hmul := mul_le_mul_of_nonneg_right hphi_le (by positivity : 0 ≤ n / (2 * phiV))
    have h1 : (Xᶜ.card : ℝ) * (2 * phiV / n) * (n / (2 * phiV)) = (Xᶜ.card : ℝ) := by
      field_simp [hnpos.ne', hphiV_pos.ne']
    have h2 : phiV * (n / (2 * phiV)) = n / 2 := by field_simp [hphiV_pos.ne']
    linarith
  have hX_card : n / 2 ≤ (X.card : ℝ) := by
    have hsum : X.card + Xᶜ.card = Fintype.card W := Finset.card_add_card_compl X
    have hsumR : (X.card : ℝ) + (Xᶜ.card : ℝ) = n := by dsimp only [n]; exact_mod_cast hsum
    linarith
  have hdeg_sum : n ^ 2 / (4 * phiV) ≤ ∑ u : W, (degIn G Finset.univ u : ℝ) := by
    have hdeq : ∀ u : W, degIn G Finset.univ u = G.degree u := by
      intro u; simp [degIn, SimpleGraph.card_neighborFinset_eq_degree]
    simp_rw [hdeq]
    calc n ^ 2 / (4 * phiV) = (n / 2) * (n / (2 * phiV)) := by ring
      _ ≤ (X.card : ℝ) * (n / (2 * phiV)) := mul_le_mul_of_nonneg_right hX_card (by positivity)
      _ = ∑ _u ∈ X, (n / (2 * phiV)) := by simp [Finset.sum_const]
      _ ≤ ∑ u ∈ X, (G.degree u : ℝ) :=
          Finset.sum_le_sum fun u hu => (Finset.mem_filter.mp hu).2
      _ ≤ ∑ u : W, (G.degree u : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ X) (fun _ _ _ => by positivity)
  have huniv_ne : (Finset.univ : Finset W).Nonempty :=
    Finset.card_pos.mp (by rw [Finset.card_univ]; omega)
  obtain ⟨R, hRne, _, hRdeg⟩ := lem_deg_inc G Finset.univ huniv_ne
  have hRmin : ∀ v ∈ R, n / (8 * phiV) ≤ (degIn G R v : ℝ) := by
    intro v hv
    have h1 := hRdeg v hv
    have hcard : ((Finset.univ : Finset W).card : ℝ) = n := by simp [n]
    rw [hcard] at h1
    have h2 : n ^ 2 / (4 * phiV) ≤ 2 * n * (degIn G R v : ℝ) := le_trans hdeg_sum h1
    have h3 : 2 * n * (n / (8 * phiV)) = n ^ 2 / (4 * phiV) := by field_simp [hnpos.ne']; ring
    exact le_of_mul_le_mul_left (by linarith) (by positivity : 0 < 2 * n)
  have hdeg_ge : ∀ v ∈ R, n / (8 * phiV) ≤ (G.degree v : ℝ) := by
    intro v hv
    have hle : degIn G R v ≤ G.degree v := by
      unfold degIn
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      exact Finset.card_filter_le _ _
    have hleR : (degIn G R v : ℝ) ≤ (G.degree v : ℝ) := by exact_mod_cast hle
    exact le_trans (hRmin v hv) hleR
  have hRcard : n / (8 * phiV) ≤ (R.card : ℝ) := by
    obtain ⟨v0, hv0⟩ := hRne
    have hsub : (G.neighborFinset v0).filter (fun w => w ∈ R) ⊆ R :=
      fun w hw => (Finset.mem_filter.mp hw).2
    have hle : (degIn G R v0 : ℝ) ≤ (R.card : ℝ) := by exact_mod_cast Finset.card_le_card hsub
    exact le_trans (hRmin v0 hv0) hle
  refine ⟨R, ?_, ?_, hdeg_ge⟩
  · have hterm : ∀ v ∈ R, 1 / n ≤ 1 / (G.degree v : ℝ) := by
      intro v _
      have hdv : (0 : ℝ) < (G.degree v : ℝ) := by exact_mod_cast deg_pos G hconn hW v
      have hlt : (G.degree v : ℝ) ≤ n := by
        dsimp only [n]; exact_mod_cast (G.degree_lt_card_verts v).le
      exact one_div_le_one_div_of_le hdv hlt
    calc 1 / (8 * phiV) = (n / (8 * phiV)) * (1 / n) := by field_simp [hnpos.ne']
      _ ≤ (R.card : ℝ) * (1 / n) := mul_le_mul_of_nonneg_right hRcard (by positivity)
      _ = ∑ _v ∈ R, (1 / n) := by simp [Finset.sum_const]
      _ ≤ phi G R := Finset.sum_le_sum hterm
  · intro Y hYR hYphi
    have hYcard : (Y.card : ℝ) ≤ n * phi G Y := by
      unfold phi
      rw [Finset.mul_sum]
      calc (Y.card : ℝ) = ∑ _v ∈ Y, (1 : ℝ) := by simp [Finset.sum_const]
        _ ≤ ∑ v ∈ Y, n * (1 / (G.degree v : ℝ)) := by
            refine Finset.sum_le_sum fun v _ => ?_
            have hdv : (0 : ℝ) < (G.degree v : ℝ) := by exact_mod_cast deg_pos G hconn hW v
            have hle : (G.degree v : ℝ) ≤ n := by
              dsimp only [n]; exact_mod_cast (G.degree_lt_card_verts v).le
            rw [mul_one_div, one_le_div hdv]; exact hle
    have hYcard_ub : (Y.card : ℝ) ≤ n / (16 * phiV) := by
      have hmul := mul_le_mul_of_nonneg_left hYphi hnpos.le
      have heq : n * (1 / (16 * phiV)) = n / (16 * phiV) := by ring
      linarith
    have hrow : ∀ x ∈ Y,
        (1 / (G.degree x : ℝ)) * (1 / (16 * phiV)) ≤
        ∑ y ∈ (G.neighborFinset x).filter (fun y => y ∈ R \ Y),
          (1 : ℝ) / ((G.degree x : ℝ) * (G.degree y : ℝ)) := by
      intro x hxY
      have hxR : x ∈ R := hYR hxY
      have hdx : (0 : ℝ) < (G.degree x : ℝ) := by exact_mod_cast deg_pos G hconn hW x
      have hnbr_cnt : n / (16 * phiV) ≤
          (((G.neighborFinset x).filter (fun y => y ∈ R \ Y)).card : ℝ) := by
        have hsub : (G.neighborFinset x).filter (fun y => y ∈ R) ⊆
            (G.neighborFinset x).filter (fun y => y ∈ R \ Y) ∪ Y := by
          intro y hy
          simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_sdiff] at hy ⊢
          by_cases hyY : y ∈ Y
          · exact Or.inr hyY
          · exact Or.inl ⟨hy.1, hy.2, hyY⟩
        have hc := le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
        have hcR : (degIn G R x : ℝ) ≤
            (((G.neighborFinset x).filter (fun y => y ∈ R \ Y)).card : ℝ) + (Y.card : ℝ) := by
          exact_mod_cast hc
        have hdiff : n / (8 * phiV) - n / (16 * phiV) = n / (16 * phiV) := by ring
        linarith [hRmin x hxR, hYcard_ub]
      have hterm : ∀ y ∈ (G.neighborFinset x).filter (fun y => y ∈ R \ Y),
          1 / ((G.degree x : ℝ) * n) ≤ 1 / ((G.degree x : ℝ) * (G.degree y : ℝ)) := by
        intro y _
        have hdy : (0 : ℝ) < (G.degree y : ℝ) := by exact_mod_cast deg_pos G hconn hW y
        have hlt : (G.degree y : ℝ) ≤ n := by
          dsimp only [n]; exact_mod_cast (G.degree_lt_card_verts y).le
        exact one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left hlt hdx.le)
      calc (1 / (G.degree x : ℝ)) * (1 / (16 * phiV))
          = (n / (16 * phiV)) * (1 / ((G.degree x : ℝ) * n)) := by field_simp [hnpos.ne', hdx.ne']
        _ ≤ (((G.neighborFinset x).filter (fun y => y ∈ R \ Y)).card : ℝ) *
              (1 / ((G.degree x : ℝ) * n)) := mul_le_mul_of_nonneg_right hnbr_cnt (by positivity)
        _ = ∑ _y ∈ (G.neighborFinset x).filter (fun y => y ∈ R \ Y),
              (1 / ((G.degree x : ℝ) * n)) := by simp [Finset.sum_const]
        _ ≤ ∑ y ∈ (G.neighborFinset x).filter (fun y => y ∈ R \ Y),
              (1 : ℝ) / ((G.degree x : ℝ) * (G.degree y : ℝ)) := Finset.sum_le_sum hterm
    calc phi G Y / (16 * phiV)
        = ∑ x ∈ Y, (1 / (G.degree x : ℝ)) * (1 / (16 * phiV)) := by
          unfold phi; rw [← Finset.sum_mul, div_eq_mul_inv, one_div]
      _ ≤ drift G Y (R \ Y) := Finset.sum_le_sum hrow

private def part {q : ℕ} (L : W → Fin (q + 1)) (i : ℕ) : Finset W :=
  Finset.univ.filter (fun v => (L v).1 = i)

private def partLe {q : ℕ} (L : W → Fin (q + 1)) (k : ℕ) : Finset W :=
  Finset.univ.filter (fun v => (L v).1 ≤ k)

private noncomputable def badDrift {q : ℕ} (L : W → Fin (q + 1)) (X : Finset W) : ℝ :=
  ∑ x ∈ X, ∑ y ∈ (cutNbr G X x).filter (fun y => (L y).1 + 2 ≤ (L x).1),
    (1 : ℝ) / ((G.degree x : ℝ) * (G.degree y : ℝ))

private noncomputable def goodDrift {q : ℕ} (L : W → Fin (q + 1)) (X : Finset W) : ℝ :=
  ∑ x ∈ X, ∑ y ∈ (cutNbr G X x).filter (fun y => (L x).1 ≤ (L y).1 + 1),
    (1 : ℝ) / ((G.degree x : ℝ) * (G.degree y : ℝ))

private def mergeTop {q : ℕ} (hq : 1 ≤ q) (L : W → Fin (q + 1)) : W → Fin (q - 1 + 1) :=
  fun v => if _hv : (L v).1 = q then ⟨q - 1, by omega⟩ else ⟨(L v).1, by omega⟩

private def dropLvl {q : ℕ} (hq : 1 ≤ q) (L : W → Fin (q + 1)) (Y : Finset W) :
    W → Fin (q + 1) :=
  fun v => if (L v).1 = q ∧ v ∈ Y then ⟨q - 1, by omega⟩ else L v

private noncomputable def splitLvl {q : ℕ} (L : W → Fin (q + 1)) (thr : ℝ) : W → Fin (q + 2) :=
  fun v => if (L v).1 = q ∧ thr ≤ (G.degree v : ℝ) then Fin.last (q + 1) else (L v).castSucc

private noncomputable def topT {q : ℕ} (L : W → Fin (q + 1)) (thr : ℝ) : Finset W :=
  Finset.univ.filter (fun v => (L v).1 = q - 1 ∧ thr ≤ (G.degree v : ℝ))

private lemma bad_add_good_eq_drift {q : ℕ} (L : W → Fin (q + 1)) (X : Finset W) :
    badDrift G L X + goodDrift G L X = drift G X Xᶜ := by
  unfold badDrift goodDrift drift
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  have hnot : (cutNbr G X x).filter (fun y => (L x).1 ≤ (L y).1 + 1) =
      (cutNbr G X x).filter (fun y => ¬ ((L y).1 + 2 ≤ (L x).1)) := by
    ext y; simp only [Finset.mem_filter]
    constructor <;> (rintro ⟨h1, h2⟩; exact ⟨h1, by omega⟩)
  rw [hnot, Finset.sum_filter_add_sum_filter_not]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext y; simp [cutNbr]

private lemma badDrift_nonneg {q : ℕ} (L : W → Fin (q + 1)) (X : Finset W) :
    0 ≤ badDrift G L X :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity

private lemma goodDrift_nonneg {q : ℕ} (L : W → Fin (q + 1)) (X : Finset W) :
    0 ≤ goodDrift G L X :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity

private lemma badDrift_eq_zero_of_le_one (L : W → Fin 2) (X : Finset W) :
    badDrift G L X = 0 := by
  unfold badDrift
  refine Finset.sum_eq_zero fun x _ => ?_
  have hemp : (cutNbr G X x).filter (fun y => (L y).1 + 2 ≤ (L x).1) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro y _
    have hx := (L x).2
    have hy := (L y).2
    omega
  rw [hemp, Finset.sum_empty]

private lemma lem_split_drift {q : ℕ} (hq : 2 ≤ q) (L : W → Fin (q + 1)) (Y : Finset W) :
    goodDrift G (mergeTop (by omega) L) Y =
      goodDrift G L Y + drift G (part L q ∩ Y) (part L (q - 2) \ Y) := by
  have hsum1 := bad_add_good_eq_drift G (mergeTop (by omega) L) Y
  have hsum2 := bad_add_good_eq_drift G L Y
  suffices hbad : badDrift G L Y =
      badDrift G (mergeTop (by omega) L) Y + drift G (part L q ∩ Y) (part L (q - 2) \ Y) by
    linarith
  unfold badDrift drift
  have hpart_eq :
      (∑ x ∈ part L q ∩ Y,
        ∑ y ∈ (G.neighborFinset x).filter (fun y => y ∈ part L (q - 2) \ Y),
          (1 : ℝ) / ((G.degree x : ℝ) * (G.degree y : ℝ))) =
      ∑ x ∈ Y,
        ∑ y ∈ (cutNbr G Y x).filter (fun y => (L x).1 = q ∧ (L y).1 = q - 2),
          (1 : ℝ) / ((G.degree x : ℝ) * (G.degree y : ℝ)) := by
    have hfilt : part L q ∩ Y = Y.filter (fun x => (L x).1 = q) := by
      ext x; simp [part, and_comm]
    rw [hfilt, Finset.sum_filter]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hxq : (L x).1 = q
    · simp only [hxq, ↓reduceIte, true_and]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext y
      simp only [cutNbr, part, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and]
      tauto
    · simp only [hxq, ↓reduceIte, false_and, Finset.filter_false, Finset.sum_empty]
  rw [hpart_eq, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  have hdisj : Disjoint
      ((cutNbr G Y x).filter (fun y => (mergeTop (by omega) L y).1 + 2 ≤
        (mergeTop (by omega) L x).1))
      ((cutNbr G Y x).filter (fun y => (L x).1 = q ∧ (L y).1 = q - 2)) := by
    rw [Finset.disjoint_left]
    intro y h1 h2
    have hm1 := (Finset.mem_filter.mp h1).2
    have hm2 := (Finset.mem_filter.mp h2).2
    have hmx : (mergeTop (by omega) L x).1 = q - 1 := by
      simp [mergeTop, hm2.1]
    have hmy : (mergeTop (by omega) L y).1 = q - 2 := by
      have hne : (L y).1 ≠ q := by omega
      unfold mergeTop
      split_ifs
      · omega
      · exact hm2.2
    omega
  rw [← Finset.sum_union hdisj]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext y
  simp only [Finset.mem_filter, Finset.mem_union]
  constructor
  · rintro ⟨hy, hle⟩
    have hxm : (L x).1 ≤ q := Nat.lt_succ_iff.mp (L x).2
    have hym : (L y).1 ≤ q := Nat.lt_succ_iff.mp (L y).2
    by_cases hcase : (L x).1 = q ∧ (L y).1 = q - 2
    · exact Or.inr ⟨hy, hcase⟩
    · refine Or.inl ⟨hy, ?_⟩
      unfold mergeTop
      split_ifs <;> simp_all <;> omega
  · rintro (⟨hy, hle⟩ | ⟨hy, hxq, hyq⟩)
    · refine ⟨hy, ?_⟩
      have hxm : (L x).1 ≤ q := Nat.lt_succ_iff.mp (L x).2
      have hym : (L y).1 ≤ q := Nat.lt_succ_iff.mp (L y).2
      unfold mergeTop at hle
      split_ifs at hle <;> simp_all <;> omega
    · exact ⟨hy, by omega⟩

private def IsIGood {q : ℕ} (Lam : ℝ) (i : ℕ) (L : W → Fin (q + 1)) (X : Finset W) : Prop :=
  (i : ℝ) * Lam * badDrift G L X ≤ goodDrift G L X

private lemma lem_goodness_bound {q : ℕ} (hq : 2 ≤ q) {Lam : ℝ} (hLam : 1 < Lam)
    (i : ℕ) (hi : 2 ≤ i) (L : W → Fin (q + 1)) (Y : Finset W)
    (hprev : IsIGood G Lam i (mergeTop (by omega) L) Y)
    (hnot : ¬ IsIGood G Lam (i - 1) L Y) :
    goodDrift G L Y ≤ (i : ℝ) ^ 2 * Lam * drift G (part L (q - 2)) (part L q ∩ Y) := by
  have hi_pos : (0 : ℝ) < (i : ℝ) := by exact_mod_cast (by omega : 0 < i)
  have hi1_pos : (0 : ℝ) < ((i - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < i - 1)
  have hLam_pos : 0 < Lam := by linarith
  have hnot' : goodDrift G L Y < ((i - 1 : ℕ) : ℝ) * Lam * badDrift G L Y := by
    unfold IsIGood at hnot; linarith
  have hsum1 := bad_add_good_eq_drift G (mergeTop (by omega) L) Y
  have hsum2 := bad_add_good_eq_drift G L Y
  have hsplit := lem_split_drift G hq L Y
  set d := drift G (part L q ∩ Y) (part L (q - 2) \ Y)
  have hd_nn : 0 ≤ d := drift_nonneg G _ _
  have hprev' : (i : ℝ) * Lam * badDrift G (mergeTop (by omega) L) Y ≤
      goodDrift G (mergeTop (by omega) L) Y := hprev
  have hi_cast : ((i - 1 : ℕ) : ℝ) = (i : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ i), Nat.cast_one]
  rw [hi_cast] at hnot'
  have hkey : goodDrift G L Y ≤ ((i : ℝ) * ((i : ℝ) - 1) * Lam + ((i : ℝ) - 1)) * d := by
    have hbadL : badDrift G L Y = badDrift G (mergeTop (by omega) L) Y + d := by linarith
    have h1 : (i : ℝ) * Lam * goodDrift G L Y <
        (i : ℝ) * Lam * (((i : ℝ) - 1) * Lam * (badDrift G (mergeTop (by omega) L) Y + d)) := by
      have : goodDrift G L Y <
          ((i : ℝ) - 1) * Lam * (badDrift G (mergeTop (by omega) L) Y + d) := by
        rwa [← hbadL]
      exact mul_lt_mul_of_pos_left this (by positivity)
    have h2 : (i : ℝ) * Lam * (((i : ℝ) - 1) * Lam * badDrift G (mergeTop (by omega) L) Y) ≤
        ((i : ℝ) - 1) * Lam * (goodDrift G L Y + d) := by
      have hi1_nn : 0 ≤ ((i : ℝ) - 1) * Lam := mul_nonneg (by linarith) hLam_pos.le
      have hm := mul_le_mul_of_nonneg_left hprev' hi1_nn
      have hcomm : (i : ℝ) * Lam * (((i : ℝ) - 1) * Lam * badDrift G (mergeTop (by omega) L) Y) =
          ((i : ℝ) - 1) * Lam * ((i : ℝ) * Lam * badDrift G (mergeTop (by omega) L) Y) := by ring
      rw [hsplit] at hm
      linarith
    have h3 : Lam * goodDrift G L Y ≤
        Lam * (((i : ℝ) * ((i : ℝ) - 1) * Lam + ((i : ℝ) - 1)) * d) := by
      have heq : (i : ℝ) * Lam * (((i : ℝ) - 1) * Lam *
            (badDrift G (mergeTop (by omega) L) Y + d)) =
          (i : ℝ) * Lam * (((i : ℝ) - 1) * Lam * badDrift G (mergeTop (by omega) L) Y) +
          (i : ℝ) * ((i : ℝ) - 1) * Lam ^ 2 * d := by ring
      linarith
    exact le_of_mul_le_mul_left h3 hLam_pos
  have hcoef : (i : ℝ) * ((i : ℝ) - 1) * Lam + ((i : ℝ) - 1) ≤ (i : ℝ) ^ 2 * Lam := by
    nlinarith
  have hd_le : d ≤ drift G (part L (q - 2)) (part L q ∩ Y) := by
    dsimp only [d]
    rw [drift_symm]
    exact drift_mono G Finset.sdiff_subset (Finset.Subset.refl _)
  calc goodDrift G L Y
      ≤ ((i : ℝ) * ((i : ℝ) - 1) * Lam + ((i : ℝ) - 1)) * d := hkey
    _ ≤ ((i : ℝ) ^ 2 * Lam) * d := mul_le_mul_of_nonneg_right hcoef hd_nn
    _ ≤ ((i : ℝ) ^ 2 * Lam) * drift G (part L (q - 2)) (part L q ∩ Y) :=
        mul_le_mul_of_nonneg_left hd_le (by positivity)

private structure IsGoodPart (R : Finset W) (h_lvl : ℕ) (alpha Lam D : ℝ)
    (delta : ℕ → ℝ) {q : ℕ} (hq : 2 ≤ q) (L : W → Fin (q + 1)) : Prop where
  g1 : ∀ X : Finset W, phi G (X ∩ R) ≤ alpha →
    IsIGood G Lam (h_lvl + 2 - q) (mergeTop (by omega) L) X
  g3 : phi G (R \ part L q) ≤ alpha / 2
  g4 : ∀ v : W, 1 ≤ (L v).1 → delta (L v).1 ≤ (G.degree v : ℝ)
  g5 : drift G (partLe L (q - 2)) (part L q ∪ topT G L (delta q)) ≤
    (Lam * (h_lvl : ℝ)) ^ (2 * (q - 1)) * D
  g6 : drift G (part L q) (topT G L (delta q)) ≤
    (h_lvl : ℝ) ^ 2 * Lam * drift G (part L (q - 2)) (topT G L (delta q))

private lemma lem_drop_safe (R : Finset W) (h_lvl : ℕ) (alpha Lam D : ℝ)
    (delta : ℕ → ℝ) {q : ℕ} (hq2 : 2 ≤ q) (hqh : q ≤ h_lvl)
    (hLam : 8 ≤ Lam) (hDpos : 0 < D) (hphiV_pos : 0 < phi G Finset.univ)
    (hRexp : ∀ Y : Finset W, Y ⊆ R → phi G Y ≤ 2 * alpha →
      phi G Y / (16 * phi G Finset.univ) ≤ drift G Y (R \ Y))
    (hRdeg : ∀ v ∈ R, delta q ≤ (G.degree v : ℝ))
    (hdelta_mono : ∀ i j, 1 ≤ i → i < j → j ≤ h_lvl → delta i < delta j)
    (hDdef : 16 * phi G Finset.univ * (Lam * (h_lvl : ℝ)) ^ (2 * h_lvl) * D ≤ alpha / 2)
    (L : W → Fin (q + 1)) (hgood : IsGoodPart G R h_lvl alpha Lam D delta hq2 L)
    (Y : Finset W) (hsafe : phi G (Y ∩ R) ≤ alpha)
    (hnot : ¬ IsIGood G Lam (h_lvl + 1 - q) L Y) :
    IsGoodPart G R h_lvl alpha Lam D delta hq2 (dropLvl (by omega) L Y) ∧
      (topT G L (delta q)).card < (topT G (dropLvl (by omega) L Y) (delta q)).card := by
  let L' := dropLvl (by omega) L Y
  have hmerge : mergeTop (by omega) L' = mergeTop (by omega) L := by
    funext v
    apply Fin.ext
    have hmerge_val : ∀ (M : W → Fin (q + 1)),
        (mergeTop (by omega) M v).1 = if (M v).1 = q then q - 1 else (M v).1 := by
      intro M; unfold mergeTop; split_ifs <;> rfl
    rw [hmerge_val L', hmerge_val L]
    have hL' : (L' v).1 = if (L v).1 = q ∧ v ∈ Y then q - 1 else (L v).1 := by
      dsimp only [L', dropLvl]; split_ifs <;> rfl
    rw [hL']
    split_ifs <;> omega
  have hpart_q : part L' q = part L q \ Y := by
    ext v
    simp only [part, L', dropLvl, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff]
    split_ifs with h1
    · dsimp only
      constructor
      · intro h; omega
      · intro ⟨_, hnotY⟩; exact absurd h1.2 hnotY
    · tauto
  have hpart_le : partLe L' (q - 2) = partLe L (q - 2) := by
    ext v
    simp only [partLe, L', dropLvl, Finset.mem_filter, Finset.mem_univ, true_and]
    split_ifs with h1
    · dsimp only
      constructor <;> (intro h; omega)
    · rfl
  have hpart_q2 : part L' (q - 2) = part L (q - 2) := by
    ext v
    simp only [part, L', dropLvl, Finset.mem_filter, Finset.mem_univ, true_and]
    split_ifs with h1
    · dsimp only
      constructor <;> (intro h; omega)
    · rfl
  have hT_eq : topT G L' (delta q) = topT G L (delta q) ∪ (part L q ∩ Y) := by
    ext v
    simp only [topT, part, L', dropLvl, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_union, Finset.mem_inter]
    split_ifs with h1
    · have hdv : delta q ≤ (G.degree v : ℝ) := by
        have h := hgood.g4 v (by omega)
        rwa [h1.1] at h
      exact ⟨fun _ => Or.inr h1, fun _ => ⟨rfl, hdv⟩⟩
    · tauto
  have hT_disj : Disjoint (topT G L (delta q)) (part L q ∩ Y) := by
    rw [Finset.disjoint_left]
    intro v h1 h2
    have hv1 := (Finset.mem_filter.mp h1).2.1
    have hv2 := (Finset.mem_filter.mp (Finset.mem_inter.mp h2).1).2
    omega
  have hne_drop : (part L q ∩ Y).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hsp := lem_split_drift G hq2 L Y
    rw [hemp, drift_empty_left, add_zero] at hsp
    have hsum1 := bad_add_good_eq_drift G (mergeTop (by omega) L) Y
    have hsum2 := bad_add_good_eq_drift G L Y
    have hbad_eq : badDrift G L Y = badDrift G (mergeTop (by omega) L) Y := by linarith
    have hg1 := hgood.g1 Y hsafe
    have hmono : ((h_lvl + 1 - q : ℕ) : ℝ) ≤ ((h_lvl + 2 - q : ℕ) : ℝ) := by
      exact_mod_cast (by omega : h_lvl + 1 - q ≤ h_lvl + 2 - q)
    have hbad_nn : 0 ≤ badDrift G L Y := badDrift_nonneg G L Y
    have his : IsIGood G Lam (h_lvl + 1 - q) L Y := by
      unfold IsIGood at hg1 ⊢
      have hm := mul_le_mul_of_nonneg_right hmono (by positivity : 0 ≤ Lam * badDrift G L Y)
      calc ((h_lvl + 1 - q : ℕ) : ℝ) * Lam * badDrift G L Y
          = ((h_lvl + 1 - q : ℕ) : ℝ) * (Lam * badDrift G L Y) := by ring
        _ ≤ ((h_lvl + 2 - q : ℕ) : ℝ) * (Lam * badDrift G L Y) := hm
        _ = ((h_lvl + 2 - q : ℕ) : ℝ) * Lam * badDrift G (mergeTop (by omega) L) Y := by
            rw [hbad_eq]; ring
        _ ≤ goodDrift G (mergeTop (by omega) L) Y := hg1
        _ = goodDrift G L Y := hsp
    exact hnot his
  have hT_lt : (topT G L (delta q)).card < (topT G L' (delta q)).card := by
    rw [hT_eq, Finset.card_union_of_disjoint hT_disj]
    have := hne_drop.card_pos
    omega
  have hU_eq : part L' q ∪ topT G L' (delta q) = part L q ∪ topT G L (delta q) := by
    rw [hpart_q, hT_eq]
    ext v
    simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]
    tauto
  have hg6' : drift G (part L' q) (topT G L' (delta q)) ≤
      (h_lvl : ℝ) ^ 2 * Lam * drift G (part L' (q - 2)) (topT G L' (delta q)) := by
    have hi2 : 2 ≤ h_lvl + 2 - q := by omega
    have hnot' : ¬ IsIGood G Lam (h_lvl + 2 - q - 1) L Y := by
      rwa [show h_lvl + 2 - q - 1 = h_lvl + 1 - q by omega]
    have hgb := lem_goodness_bound G hq2 (by linarith) (h_lvl + 2 - q) hi2 L Y
      (hgood.g1 Y hsafe) hnot'
    have hi_le : ((h_lvl + 2 - q : ℕ) : ℝ) ≤ (h_lvl : ℝ) := by
      exact_mod_cast (by omega : h_lvl + 2 - q ≤ h_lvl)
    have hgb_h : goodDrift G L Y ≤
        (h_lvl : ℝ) ^ 2 * Lam * drift G (part L (q - 2)) (part L q ∩ Y) := by
      have hsq : ((h_lvl + 2 - q : ℕ) : ℝ) ^ 2 ≤ (h_lvl : ℝ) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hi_le 2
      have hdn : 0 ≤ Lam * drift G (part L (q - 2)) (part L q ∩ Y) :=
        mul_nonneg (by linarith) (drift_nonneg G _ _)
      nlinarith
    have hdr_le_good : drift G (part L q \ Y) (part L q ∩ Y) ≤ goodDrift G L Y := by
      rw [drift_symm]
      unfold drift goodDrift
      have hsub1 : part L q ∩ Y ⊆ Y := Finset.inter_subset_right
      refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg hsub1
        (fun _ _ _ => Finset.sum_nonneg fun _ _ => by positivity))
      refine Finset.sum_le_sum fun x hx => ?_
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
      intro y hy
      simp only [Finset.mem_filter, Finset.mem_sdiff, cutNbr, part, Finset.mem_univ,
        true_and] at hy ⊢
      have hxq : (L x).1 = q := (Finset.mem_filter.mp (Finset.mem_inter.mp hx).1).2
      exact ⟨⟨hy.1, hy.2.2⟩, by omega⟩
    rw [hpart_q, hT_eq, hpart_q2, drift_union_right G hT_disj, drift_union_right G hT_disj]
    have h1 : drift G (part L q \ Y) (topT G L (delta q)) ≤
        drift G (part L q) (topT G L (delta q)) :=
      drift_mono G Finset.sdiff_subset (Finset.Subset.refl _)
    linarith [hgood.g6]
  have hg5' : drift G (partLe L' (q - 2)) (part L' q ∪ topT G L' (delta q)) ≤
      (Lam * (h_lvl : ℝ)) ^ (2 * (q - 1)) * D := by
    rw [hpart_le, hU_eq]; exact hgood.g5
  have hg3' : phi G (R \ part L' q) ≤ alpha / 2 := by
    have hsubR : R \ part L' q ⊆ (R \ part L q) ∪ (Y ∩ R) := by
      intro v hv
      rw [hpart_q] at hv
      simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_inter] at hv ⊢
      tauto
    have hphi_le : phi G (R \ part L' q) ≤ 2 * alpha := by
      have h1 := phi_mono G hsubR
      have h2 : phi G ((R \ part L q) ∪ (Y ∩ R)) ≤ phi G (R \ part L q) + phi G (Y ∩ R) := by
        have hu : (R \ part L q) ∪ (Y ∩ R) = (R \ part L q) ∪ ((Y ∩ R) \ (R \ part L q)) := by
          ext v; simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]; tauto
        rw [hu, phi_union_disjoint G disjoint_sdiff_self_right]
        linarith [phi_mono G (Finset.sdiff_subset : (Y ∩ R) \ (R \ part L q) ⊆ Y ∩ R)]
      have halpha_nn : 0 ≤ alpha := by linarith [hgood.g3, phi_nonneg G (R \ part L q)]
      linarith [hgood.g3, hsafe]
    have hexp := hRexp (R \ part L' q) Finset.sdiff_subset hphi_le
    have hRsub : R \ part L' q ⊆ partLe L' (q - 2) ∪ topT G L' (delta q) := by
      intro v hv
      simp only [Finset.mem_sdiff, part, Finset.mem_filter, Finset.mem_univ, true_and] at hv
      have hdv : delta q ≤ (G.degree v : ℝ) := hRdeg v hv.1
      have hlq : (L' v).1 ≤ q := Nat.lt_succ_iff.mp (L' v).2
      simp only [Finset.mem_union, partLe, topT, Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hle : (L' v).1 ≤ q - 2
      · exact Or.inl hle
      · exact Or.inr ⟨by omega, hdv⟩
    have hRint : R \ (R \ part L' q) ⊆ part L' q := by
      intro v hv; simp only [Finset.mem_sdiff] at hv; tauto
    have hdisj_pt : Disjoint (partLe L' (q - 2)) (topT G L' (delta q)) := by
      rw [Finset.disjoint_left]
      intro v h1 h2
      have hv1 := (Finset.mem_filter.mp h1).2
      have hv2 := (Finset.mem_filter.mp h2).2.1
      omega
    have hdr1 : drift G (R \ part L' q) (R \ (R \ part L' q)) ≤
        drift G (partLe L' (q - 2)) (part L' q) + drift G (topT G L' (delta q)) (part L' q) := by
      calc drift G (R \ part L' q) (R \ (R \ part L' q))
          ≤ drift G (partLe L' (q - 2) ∪ topT G L' (delta q)) (part L' q) :=
            drift_mono G hRsub hRint
        _ = drift G (partLe L' (q - 2)) (part L' q) +
              drift G (topT G L' (delta q)) (part L' q) := drift_union_left G hdisj_pt
    have hpartq2_sub : part L' (q - 2) ⊆ partLe L' (q - 2) := by
      intro v hv; simp only [part, partLe, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
      omega
    have hdisj_qT : Disjoint (part L' q) (topT G L' (delta q)) := by
      rw [Finset.disjoint_left]
      intro v h1 h2
      have hv1 := (Finset.mem_filter.mp h1).2
      have hv2 := (Finset.mem_filter.mp h2).2.1
      omega
    have hh_ge1 : (1 : ℝ) ≤ (h_lvl : ℝ) := by exact_mod_cast (by omega : 1 ≤ h_lvl)
    have hcoef_ge1 : (1 : ℝ) ≤ (h_lvl : ℝ) ^ 2 * Lam := by nlinarith
    have hdr2 : drift G (partLe L' (q - 2)) (part L' q) +
          drift G (topT G L' (delta q)) (part L' q) ≤
        (Lam * (h_lvl : ℝ)) ^ (2 * h_lvl) * D := by
      have h1 : drift G (topT G L' (delta q)) (part L' q) ≤
          (h_lvl : ℝ) ^ 2 * Lam * drift G (partLe L' (q - 2)) (topT G L' (delta q)) := by
        rw [drift_symm]
        exact le_trans hg6' (mul_le_mul_of_nonneg_left
          (drift_mono G hpartq2_sub (Finset.Subset.refl _)) (by positivity))
      have h2 : drift G (partLe L' (q - 2)) (part L' q) ≤
          (h_lvl : ℝ) ^ 2 * Lam * drift G (partLe L' (q - 2)) (part L' q) :=
        le_mul_of_one_le_left (drift_nonneg G _ _) hcoef_ge1
      have h3 : drift G (partLe L' (q - 2)) (part L' q) +
            drift G (topT G L' (delta q)) (part L' q) ≤
          (h_lvl : ℝ) ^ 2 * Lam *
            drift G (partLe L' (q - 2)) (part L' q ∪ topT G L' (delta q)) := by
        rw [drift_union_right G hdisj_qT]; linarith
      have h4 : (h_lvl : ℝ) ^ 2 * Lam * ((Lam * (h_lvl : ℝ)) ^ (2 * (q - 1)) * D) ≤
          (Lam * (h_lvl : ℝ)) ^ (2 * q) * D := by
        have heq : (Lam * (h_lvl : ℝ)) ^ (2 * q) =
            Lam * ((h_lvl : ℝ) ^ 2 * Lam * (Lam * (h_lvl : ℝ)) ^ (2 * (q - 1))) := by
          have hpow : 2 * q = 2 * (q - 1) + 2 := by omega
          rw [hpow, pow_add]; ring
        have hpos : 0 ≤ (h_lvl : ℝ) ^ 2 * Lam * (Lam * (h_lvl : ℝ)) ^ (2 * (q - 1)) * D := by
          positivity
        have hle := le_mul_of_one_le_left hpos (by linarith : (1 : ℝ) ≤ Lam)
        calc (h_lvl : ℝ) ^ 2 * Lam * ((Lam * (h_lvl : ℝ)) ^ (2 * (q - 1)) * D)
            = (h_lvl : ℝ) ^ 2 * Lam * (Lam * (h_lvl : ℝ)) ^ (2 * (q - 1)) * D := by ring
          _ ≤ Lam * ((h_lvl : ℝ) ^ 2 * Lam * (Lam * (h_lvl : ℝ)) ^ (2 * (q - 1)) * D) := hle
          _ = (Lam * (h_lvl : ℝ)) ^ (2 * q) * D := by rw [heq]; ring
      have h5 : (Lam * (h_lvl : ℝ)) ^ (2 * q) * D ≤ (Lam * (h_lvl : ℝ)) ^ (2 * h_lvl) * D := by
        refine mul_le_mul_of_nonneg_right ?_ hDpos.le
        exact pow_le_pow_right₀ (by nlinarith) (by omega)
      calc drift G (partLe L' (q - 2)) (part L' q) +
              drift G (topT G L' (delta q)) (part L' q)
          ≤ (h_lvl : ℝ) ^ 2 * Lam *
              drift G (partLe L' (q - 2)) (part L' q ∪ topT G L' (delta q)) := h3
        _ ≤ (h_lvl : ℝ) ^ 2 * Lam * ((Lam * (h_lvl : ℝ)) ^ (2 * (q - 1)) * D) :=
            mul_le_mul_of_nonneg_left hg5' (by positivity)
        _ ≤ (Lam * (h_lvl : ℝ)) ^ (2 * q) * D := h4
        _ ≤ (Lam * (h_lvl : ℝ)) ^ (2 * h_lvl) * D := h5
    have hmul := (div_le_iff₀ (by positivity : 0 < 16 * phi G Finset.univ)).mp
      (le_trans hexp (le_trans hdr1 hdr2))
    linarith
  refine ⟨⟨?_, hg3', ?_, hg5', hg6'⟩, hT_lt⟩
  · intro X hX; rw [hmerge]; exact hgood.g1 X hX
  · intro v hv
    dsimp only [L', dropLvl] at hv ⊢
    split_ifs at hv ⊢ with h1
    · have hq_deg : delta q ≤ (G.degree v : ℝ) := by
        have := hgood.g4 v (by omega); rwa [h1.1] at this
      have hlt : delta (q - 1) < delta q := hdelta_mono (q - 1) q (by omega) (by omega) hqh
      linarith
    · exact hgood.g4 v hv

private lemma lem_split_safe (hconn : G.Connected) (hW : 2 ≤ Fintype.card W)
    (R : Finset W) (h_lvl : ℕ) (alpha Lam D : ℝ)
    (delta : ℕ → ℝ) {q : ℕ} (hq2 : 2 ≤ q) (hqlt : q < h_lvl)
    (hLam : 8 ≤ Lam) (hDpos : 0 < D)
    (hRdeg : ∀ v ∈ R, delta (q + 1) ≤ (G.degree v : ℝ))
    (hdelta_ratio : delta q * phi G Finset.univ / delta (q + 1) = D)
    (hdelta_pos : 0 < delta (q + 1))
    (L : W → Fin (q + 1)) (hgood : IsGoodPart G R h_lvl alpha Lam D delta hq2 L)
    (hall : ∀ Y : Finset W, phi G (Y ∩ R) ≤ alpha → IsIGood G Lam (h_lvl + 1 - q) L Y) :
    IsGoodPart G R h_lvl alpha Lam D delta (by omega : 2 ≤ q + 1)
      (splitLvl G L (delta (q + 1))) := by
  let L' := splitLvl G L (delta (q + 1))
  have hmerge : mergeTop (by omega) L' = L := by
    funext v
    dsimp only [L', mergeTop, splitLvl]
    split_ifs with h1 h2 h3
    · exact Fin.ext (by simp [h1.1])
    · exfalso; simp [Fin.val_last] at h2
    · exfalso; simp only [Fin.val_castSucc] at h3; have := (L v).2; omega
    · exact Fin.ext rfl
  have hT_emp : topT G L' (delta (q + 1)) = ∅ := by
    unfold topT
    rw [Finset.filter_eq_empty_iff]
    intro v _
    dsimp only [L', splitLvl]
    split_ifs with h1
    · simp only [Fin.val_last]; omega
    · simp only [Fin.val_castSucc, Nat.add_sub_cancel]
      exact h1
  have hpart_top : part L' (q + 1) =
      (part L q).filter (fun v => delta (q + 1) ≤ (G.degree v : ℝ)) := by
    ext v
    simp only [part, L', splitLvl, Finset.mem_filter, Finset.mem_univ, true_and]
    split_ifs with h1
    · simp [Fin.val_last, h1]
    · simp only [Fin.val_castSucc]
      have hne : (L v).1 ≠ q + 1 := by have := (L v).2; omega
      tauto
  have hpart_le : partLe L' (q - 1) = partLe L (q - 1) := by
    ext v
    simp only [partLe, L', splitLvl, Finset.mem_filter, Finset.mem_univ, true_and]
    split_ifs with h1
    · simp only [Fin.val_last]; constructor <;> (intro h; omega)
    · simp only [Fin.val_castSucc]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro X hX
    rw [hmerge]
    have hidx : h_lvl + 2 - (q + 1) = h_lvl + 1 - q := by omega
    rw [hidx]
    exact hall X hX
  · have heq : R \ part L' (q + 1) = R \ part L q := by
      rw [hpart_top]
      ext v
      simp only [Finset.mem_sdiff, Finset.mem_filter]
      constructor
      · rintro ⟨hvR, hnot⟩
        exact ⟨hvR, fun hvq => hnot ⟨hvq, hRdeg v hvR⟩⟩
      · rintro ⟨hvR, hnot⟩
        exact ⟨hvR, fun ⟨hvq, _⟩ => hnot hvq⟩
    rw [heq]; exact hgood.g3
  · intro v hv
    dsimp only [L', splitLvl] at hv ⊢
    split_ifs at hv ⊢ with h1
    · exact h1.2
    · exact hgood.g4 v hv
  · rw [show q + 1 - 2 = q - 1 by omega, hT_emp, Finset.union_empty, hpart_le]
    have hsub_top : part L' (q + 1) ⊆ part L q := by
      rw [hpart_top]; exact Finset.filter_subset _ _
    have hsplit_le : partLe L (q - 1) =
        partLe L (q - 2) ∪ topT G L (delta q) ∪ (part L (q - 1) \ topT G L (delta q)) := by
      ext v
      simp only [partLe, part, topT, Finset.mem_union, Finset.mem_sdiff, Finset.mem_filter,
        Finset.mem_univ, true_and]
      constructor
      · intro hle
        by_cases h1 : (L v).1 ≤ q - 2
        · exact Or.inl (Or.inl h1)
        · have hvq1 : (L v).1 = q - 1 := by omega
          by_cases h2 : delta q ≤ (G.degree v : ℝ)
          · exact Or.inl (Or.inr ⟨hvq1, h2⟩)
          · exact Or.inr ⟨hvq1, fun h => h2 h.2⟩
      · rintro ((h1 | ⟨h2, _⟩) | ⟨h3, _⟩) <;> omega
    have hdisj1 : Disjoint (partLe L (q - 2)) (topT G L (delta q)) := by
      rw [Finset.disjoint_left]; intro v h1 h2
      have := (Finset.mem_filter.mp h1).2
      have := (Finset.mem_filter.mp h2).2.1
      omega
    have hdisj2 : Disjoint (partLe L (q - 2) ∪ topT G L (delta q))
        (part L (q - 1) \ topT G L (delta q)) := by
      rw [Finset.disjoint_left]; intro v h1 h2
      simp only [Finset.mem_union, Finset.mem_sdiff, partLe, part, topT,
        Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      rcases h1 with hle | ht
      · omega
      · exact h2.2 ht
    rw [hsplit_le, drift_union_left G hdisj2, drift_union_left G hdisj1]
    have hterm3 : drift G (part L (q - 1) \ topT G L (delta q)) (part L' (q + 1)) ≤ D := by
      have hd := deg_drift G hconn hW (part L (q - 1) \ topT G L (delta q)) (part L' (q + 1))
        (delta q) (delta (q + 1)) hdelta_pos
        (fun u hu => by
          simp only [Finset.mem_sdiff, part, topT, Finset.mem_filter, Finset.mem_univ,
            true_and] at hu
          by_contra hgt; push Not at hgt; exact hu.2 ⟨hu.1, hgt.le⟩)
        (fun v hv => by
          rw [hpart_top] at hv; exact (Finset.mem_filter.mp hv).2)
      have hphi_le : phi G (part L (q - 1) \ topT G L (delta q)) ≤ phi G Finset.univ :=
        phi_mono G (Finset.subset_univ _)
      have hdq_nn : 0 ≤ delta q := by
        by_contra hneg; push Not at hneg
        have hphiV : 1 ≤ phi G Finset.univ := phi_univ_ge_one G hconn hW
        have : delta q * phi G Finset.univ / delta (q + 1) < 0 :=
          div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hneg (by linarith)) hdelta_pos
        linarith
      calc drift G (part L (q - 1) \ topT G L (delta q)) (part L' (q + 1))
          ≤ delta q * phi G (part L (q - 1) \ topT G L (delta q)) / delta (q + 1) := hd
        _ ≤ delta q * phi G Finset.univ / delta (q + 1) :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hphi_le hdq_nn) hdelta_pos.le
        _ = D := hdelta_ratio
    have hpartq2_sub : part L (q - 2) ⊆ partLe L (q - 2) := by
      intro v hv; simp only [part, partLe, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
      omega
    have hdisj_qT : Disjoint (part L q) (topT G L (delta q)) := by
      rw [Finset.disjoint_left]; intro v h1 h2
      have := (Finset.mem_filter.mp h1).2
      have := (Finset.mem_filter.mp h2).2.1
      omega
    have hterm1 : drift G (partLe L (q - 2)) (part L' (q + 1)) ≤
        drift G (partLe L (q - 2)) (part L q) :=
      drift_mono G (Finset.Subset.refl _) hsub_top
    have hterm2 : drift G (topT G L (delta q)) (part L' (q + 1)) ≤
        (h_lvl : ℝ) ^ 2 * Lam * drift G (partLe L (q - 2)) (topT G L (delta q)) := by
      calc drift G (topT G L (delta q)) (part L' (q + 1))
          ≤ drift G (topT G L (delta q)) (part L q) := drift_mono G (Finset.Subset.refl _) hsub_top
        _ = drift G (part L q) (topT G L (delta q)) := drift_symm G _ _
        _ ≤ (h_lvl : ℝ) ^ 2 * Lam * drift G (part L (q - 2)) (topT G L (delta q)) := hgood.g6
        _ ≤ (h_lvl : ℝ) ^ 2 * Lam * drift G (partLe L (q - 2)) (topT G L (delta q)) :=
            mul_le_mul_of_nonneg_left (drift_mono G hpartq2_sub (Finset.Subset.refl _))
              (by positivity)
    have hh_ge2 : (2 : ℝ) ≤ (h_lvl : ℝ) := by exact_mod_cast (by omega : 2 ≤ h_lvl)
    have hcoef_ge1 : (1 : ℝ) ≤ (h_lvl : ℝ) ^ 2 * Lam := by nlinarith
    have hcomb : drift G (partLe L (q - 2)) (part L q) +
          (h_lvl : ℝ) ^ 2 * Lam * drift G (partLe L (q - 2)) (topT G L (delta q)) ≤
        (h_lvl : ℝ) ^ 2 * Lam * ((Lam * (h_lvl : ℝ)) ^ (2 * (q - 1)) * D) := by
      have hle1 : drift G (partLe L (q - 2)) (part L q) ≤
          (h_lvl : ℝ) ^ 2 * Lam * drift G (partLe L (q - 2)) (part L q) :=
        le_mul_of_one_le_left (drift_nonneg G _ _) hcoef_ge1
      have hsum : drift G (partLe L (q - 2)) (part L q) +
            (h_lvl : ℝ) ^ 2 * Lam * drift G (partLe L (q - 2)) (topT G L (delta q)) ≤
          (h_lvl : ℝ) ^ 2 * Lam *
            drift G (partLe L (q - 2)) (part L q ∪ topT G L (delta q)) := by
        rw [drift_union_right G hdisj_qT]; linarith
      exact le_trans hsum (mul_le_mul_of_nonneg_left hgood.g5 (by positivity))
    have hfinal :
        (h_lvl : ℝ) ^ 2 * Lam * ((Lam * (h_lvl : ℝ)) ^ (2 * (q - 1)) * D) + D ≤
        (Lam * (h_lvl : ℝ)) ^ (2 * (q + 1 - 1)) * D := by
      have hpow : 2 * (q + 1 - 1) = 2 * (q - 1) + 2 := by omega
      rw [hpow, pow_add]
      have hM : (1 : ℝ) ≤ (Lam * (h_lvl : ℝ)) ^ (2 * (q - 1)) :=
        one_le_pow₀ (by nlinarith)
      have halg : (Lam * (h_lvl : ℝ)) ^ (2 * (q - 1)) * (Lam * (h_lvl : ℝ)) ^ 2 -
          (h_lvl : ℝ) ^ 2 * Lam * (Lam * (h_lvl : ℝ)) ^ (2 * (q - 1)) =
          (Lam - 1) * (h_lvl : ℝ) ^ 2 * Lam * (Lam * (h_lvl : ℝ)) ^ (2 * (q - 1)) := by ring
      have hge1 : (1 : ℝ) ≤
          (Lam - 1) * (h_lvl : ℝ) ^ 2 * Lam * (Lam * (h_lvl : ℝ)) ^ (2 * (q - 1)) := by
        have hstepA : (1 : ℝ) ≤ (Lam - 1) * (h_lvl : ℝ) ^ 2 * Lam := by nlinarith
        exact one_le_mul_of_one_le_of_one_le hstepA hM
      nlinarith
    linarith
  · rw [hT_emp, drift_empty_right, drift_empty_right, mul_zero]

private lemma drop_to_saturated (R : Finset W) (h_lvl : ℕ) (alpha Lam D : ℝ)
    (delta : ℕ → ℝ) {q : ℕ} (hq2 : 2 ≤ q) (hqh : q ≤ h_lvl)
    (hLam : 8 ≤ Lam) (hDpos : 0 < D) (hphiV_pos : 0 < phi G Finset.univ)
    (hRexp : ∀ Y : Finset W, Y ⊆ R → phi G Y ≤ 2 * alpha →
      phi G Y / (16 * phi G Finset.univ) ≤ drift G Y (R \ Y))
    (hRdeg : ∀ v ∈ R, delta q ≤ (G.degree v : ℝ))
    (hdelta_mono : ∀ i j, 1 ≤ i → i < j → j ≤ h_lvl → delta i < delta j)
    (hDdef : 16 * phi G Finset.univ * (Lam * (h_lvl : ℝ)) ^ (2 * h_lvl) * D ≤ alpha / 2)
    (L0 : W → Fin (q + 1)) (hgood0 : IsGoodPart G R h_lvl alpha Lam D delta hq2 L0) :
    ∃ L : W → Fin (q + 1), IsGoodPart G R h_lvl alpha Lam D delta hq2 L ∧
      ∀ Y : Finset W, phi G (Y ∩ R) ≤ alpha → IsIGood G Lam (h_lvl + 1 - q) L Y := by
  have aux : ∀ k : ℕ, ∀ L : W → Fin (q + 1),
      Fintype.card W - (topT G L (delta q)).card ≤ k →
      IsGoodPart G R h_lvl alpha Lam D delta hq2 L →
      ∃ L' : W → Fin (q + 1), IsGoodPart G R h_lvl alpha Lam D delta hq2 L' ∧
        ∀ Y : Finset W, phi G (Y ∩ R) ≤ alpha → IsIGood G Lam (h_lvl + 1 - q) L' Y := by
    intro k
    induction k with
    | zero =>
      intro L hk hgood
      by_cases hall : ∀ Y : Finset W, phi G (Y ∩ R) ≤ alpha → IsIGood G Lam (h_lvl + 1 - q) L Y
      · exact ⟨L, hgood, hall⟩
      · push Not at hall
        rcases hall with ⟨Y, hsafe, hnot⟩
        have ⟨_, hlt⟩ := lem_drop_safe G R h_lvl alpha Lam D delta hq2 hqh hLam hDpos hphiV_pos
          hRexp hRdeg hdelta_mono hDdef L hgood Y hsafe hnot
        have hleW : (topT G (dropLvl (by omega) L Y) (delta q)).card ≤ Fintype.card W :=
          Finset.card_le_univ _
        omega
    | succ k ih =>
      intro L hk hgood
      by_cases hall : ∀ Y : Finset W, phi G (Y ∩ R) ≤ alpha → IsIGood G Lam (h_lvl + 1 - q) L Y
      · exact ⟨L, hgood, hall⟩
      · push Not at hall
        rcases hall with ⟨Y, hsafe, hnot⟩
        obtain ⟨hgood', hlt⟩ := lem_drop_safe G R h_lvl alpha Lam D delta hq2 hqh hLam hDpos
          hphiV_pos hRexp hRdeg hdelta_mono hDdef L hgood Y hsafe hnot
        exact ih (dropLvl (by omega) L Y) (by omega) hgood'
  exact aux (Fintype.card W) L0 (Nat.sub_le _ _) hgood0

private lemma exists_finished_partition (hconn : G.Connected) (hW : 2 ≤ Fintype.card W)
    (R : Finset W) (h_lvl : ℕ) (hh2 : 2 ≤ h_lvl) (alpha Lam D : ℝ) (delta : ℕ → ℝ)
    (hLam : 8 ≤ Lam) (hDpos : 0 < D)
    (hRexp : ∀ Y : Finset W, Y ⊆ R → phi G Y ≤ 2 * alpha →
      phi G Y / (16 * phi G Finset.univ) ≤ drift G Y (R \ Y))
    (hRdeg : ∀ i, 1 ≤ i → i ≤ h_lvl → ∀ v ∈ R, delta i ≤ (G.degree v : ℝ))
    (hdelta_pos : ∀ i, 1 ≤ i → i ≤ h_lvl → 0 < delta i)
    (hdelta_mono : ∀ i j, 1 ≤ i → i < j → j ≤ h_lvl → delta i < delta j)
    (hdelta_ratio : ∀ i, 1 ≤ i → i < h_lvl → delta i * phi G Finset.univ / delta (i + 1) = D)
    (hDdef : 16 * phi G Finset.univ * (Lam * (h_lvl : ℝ)) ^ (2 * h_lvl) * D ≤ alpha / 2) :
    ∃ L : W → Fin (h_lvl + 1),
      (∀ X : Finset W, phi G (X ∩ R) ≤ alpha → IsIGood G Lam 1 L X) ∧
      phi G (R \ part L h_lvl) ≤ alpha / 2 ∧
      (∀ v : W, 1 ≤ (L v).1 → delta 1 ≤ (G.degree v : ℝ)) := by
  let L2 : W → Fin 3 := fun v =>
    if (G.degree v : ℝ) < delta 1 then ⟨0, by decide⟩
    else if (G.degree v : ℝ) < delta 2 then ⟨1, by decide⟩
    else ⟨2, by decide⟩
  have hgood2 : IsGoodPart G R h_lvl alpha Lam D delta (le_refl 2) L2 := by
    have hT2 : topT G L2 (delta 2) = ∅ := by
      unfold topT
      rw [Finset.filter_eq_empty_iff]
      intro v _
      dsimp only [L2]
      split_ifs with h1 h2
      · simp
      · intro ⟨_, hge⟩; linarith
      · simp
    have hR2 : R \ part L2 2 = ∅ := by
      rw [Finset.sdiff_eq_empty_iff_subset]
      intro v hv
      simp only [part, L2, Finset.mem_filter, Finset.mem_univ, true_and]
      have h2 := hRdeg 2 (by omega) hh2 v hv
      have h1 := hdelta_mono 1 2 (by omega) (by omega) hh2
      have hn1 : ¬ (G.degree v : ℝ) < delta 1 := by linarith
      have hn2 : ¬ (G.degree v : ℝ) < delta 2 := by linarith
      simp [hn1, hn2]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro X _
      unfold IsIGood
      rw [badDrift_eq_zero_of_le_one G (mergeTop (by omega) L2) X, mul_zero]
      exact goodDrift_nonneg G _ _
    · rw [hR2, show phi G ∅ = 0 by simp [phi]]
      have hphiV : 1 ≤ phi G Finset.univ := phi_univ_ge_one G hconn hW
      have hh1 : (1 : ℝ) ≤ (h_lvl : ℝ) := by exact_mod_cast (by omega : 1 ≤ h_lvl)
      have hpow : 0 ≤ (Lam * (h_lvl : ℝ)) ^ (2 * h_lvl) := by positivity
      linarith [mul_nonneg (mul_nonneg (by positivity : 0 ≤ 16 * phi G Finset.univ) hpow) hDpos.le]
    · intro v hv
      dsimp only [L2] at hv ⊢
      split_ifs at hv ⊢ with h1 h2
      · simp at hv
      · linarith
      · linarith
    · rw [hT2, Finset.union_empty]
      have hd := deg_drift G hconn hW (partLe L2 0) (part L2 2) (delta 1) (delta 2)
        (hdelta_pos 2 (by omega) hh2)
        (fun u hu => by
          simp only [partLe, L2, Finset.mem_filter, Finset.mem_univ, true_and] at hu
          split_ifs at hu with h1 h2
          · exact h1.le
          · simp at hu
          · simp at hu)
        (fun v hv => by
          simp only [part, L2, Finset.mem_filter, Finset.mem_univ, true_and] at hv
          by_cases h1 : (G.degree v : ℝ) < delta 1
          · simp [h1] at hv
          · by_cases h2 : (G.degree v : ℝ) < delta 2
            · simp [h1, h2] at hv
            · linarith)
      have hphi_le := phi_mono G (Finset.subset_univ (partLe L2 0))
      have hd1_pos := hdelta_pos 1 (by omega) (by omega)
      have hd2_pos := hdelta_pos 2 (by omega) hh2
      have hleD : drift G (partLe L2 0) (part L2 2) ≤ D := by
        calc drift G (partLe L2 0) (part L2 2)
            ≤ delta 1 * phi G (partLe L2 0) / delta 2 := hd
          _ ≤ delta 1 * phi G Finset.univ / delta 2 :=
              div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hphi_le hd1_pos.le) hd2_pos.le
          _ = D := hdelta_ratio 1 (by omega) (by omega)
      have hh1 : (1 : ℝ) ≤ (h_lvl : ℝ) := by exact_mod_cast (by omega : 1 ≤ h_lvl)
      have hpow : (1 : ℝ) ≤ (Lam * (h_lvl : ℝ)) ^ (2 * (2 - 1)) := one_le_pow₀ (by nlinarith)
      nlinarith
    · rw [hT2, drift_empty_right, drift_empty_right, mul_zero]
  have hphiV_pos : 0 < phi G Finset.univ :=
    lt_of_lt_of_le (by norm_num) (phi_univ_ge_one G hconn hW)
  have hstep : ∀ (q : ℕ) (hq2 : 2 ≤ q), q ≤ h_lvl →
      ∃ L : W → Fin (q + 1), IsGoodPart G R h_lvl alpha Lam D delta hq2 L := by
    intro q hq2
    induction q, hq2 using Nat.le_induction with
    | base => intro _; exact ⟨L2, hgood2⟩
    | succ q hq2 ih =>
      intro hle
      obtain ⟨Lq, hgoodq⟩ := ih (by omega)
      obtain ⟨Lq', hgoodq', hallq'⟩ := drop_to_saturated G R h_lvl alpha Lam D delta
        hq2 (by omega : q ≤ h_lvl) hLam hDpos hphiV_pos
        hRexp (hRdeg q (by omega) (by omega)) hdelta_mono hDdef Lq hgoodq
      refine ⟨splitLvl G Lq' (delta (q + 1)), ?_⟩
      exact lem_split_safe G hconn hW R h_lvl alpha Lam D delta hq2 (by omega)
        hLam hDpos (hRdeg (q + 1) (by omega) hle)
        (hdelta_ratio q (by omega) (by omega))
        (hdelta_pos (q + 1) (by omega) hle) Lq' hgoodq' hallq'
  obtain ⟨Lh0, hgoodh0⟩ := hstep h_lvl hh2 (le_refl _)
  obtain ⟨Lf, hgoodf, hallf⟩ := drop_to_saturated G R h_lvl alpha Lam D delta
    hh2 (le_refl _) hLam hDpos hphiV_pos hRexp
    (hRdeg h_lvl (by omega) (le_refl _)) hdelta_mono hDdef Lh0 hgoodh0
  have hidx1 : h_lvl + 1 - h_lvl = 1 := by omega
  refine ⟨Lf, fun X hX => by rw [← hidx1]; exact hallf X hX, hgoodf.g3, fun v hv => ?_⟩
  have hdv := hgoodf.g4 v hv
  by_cases h1 : (Lf v).1 = 1
  · rwa [h1] at hdv
  · have hlt := hdelta_mono 1 (Lf v).1 (le_refl 1) (by omega) (Nat.lt_succ_iff.mp (Lf v).2)
    linarith

end LayeredPartition

section MainProof

private lemma pow_div_factorial_le_exp {y : ℝ} (hy : 0 ≤ y) (k : ℕ) :
    y ^ k / (k.factorial : ℝ) ≤ Real.exp y := by
  have hsum := Real.sum_le_exp_of_nonneg hy (k + 1)
  have hsingle := Finset.single_le_sum (f := fun i => y ^ i / (i.factorial : ℝ))
    (fun i _ => by positivity) (Finset.mem_range.mpr (Nat.lt_succ_self k))
  exact le_trans hsingle hsum

private lemma case2_build_potential {W : Type} [Fintype W] [DecidableEq W]
    (G : SimpleGraph W) [DecidableRel G.Adj]
    (hconn : G.Connected) (hW2 : 2 ≤ Fintype.card W)
    (r : ℝ) (hr : 1 < r)
    (K_lam C_d s : ℝ)
    (hKlam_def : K_lam = 8 * r / (r - 1))
    (hKlam_ge8 : 8 ≤ K_lam)
    (hCd1 : 1 ≤ C_d)
    (hCd_ge : (Real.log (1024 * r) + 2 * Real.log K_lam + 2) / Real.log r ≤ C_d)
    (hs_ge100 : 100 ≤ s)
    (hCd_sq : 10000 * C_d ^ 2 ≤ s)
    (hlogn_eq : Real.log (Fintype.card W : ℝ) = Real.log r * s ^ 3)
    (hcase1 : phi G Finset.univ < ((r + 1) / 2) ^ (s / 6)) :
    ∃ f : W → ℝ,
      (∀ v, 0 ≤ f v) ∧
      (∀ v, f v ≤ 1) ∧
      (∀ v, f v / (G.degree v : ℝ) ≤ 1 / ((r + 1) / 2) ^ Nat.ceil (s / 2)) ∧
      (1 / (32 * phi G Finset.univ) / 2 ≤ phiF G f Finset.univ) ∧
      (∀ X : Finset W, phiF G f X < 1 / (32 * phi G Finset.univ) / 2 →
        IsValidFor G r f X) := by
  let n : ℝ := (Fintype.card W : ℝ)
  let lam : ℝ := (r + 1) / 2
  let phiV : ℝ := phi G Finset.univ
  change Real.log n = Real.log r * s ^ 3 at hlogn_eq
  change phiV < lam ^ (s / 6) at hcase1
  have hrpos : 0 < r := by linarith
  have hlogr : 0 < Real.log r := Real.log_pos hr
  have hlam1 : 1 < lam := by dsimp only [lam]; linarith
  have hlam_lt_r : lam < r := by dsimp only [lam]; linarith
  have hnpos : 0 < n := by dsimp only [n]; exact_mod_cast (by omega : 0 < Fintype.card W)
  have hspos : 0 < s := by linarith
  have hphiV_ge1 : 1 ≤ phiV := phi_univ_ge_one G hconn hW2
  have hphiV_pos : 0 < phiV := by linarith
  obtain ⟨R, hRphi, hRexp, hRdeg0⟩ := lem_makeR_univ G hconn hW2
  change 1 / (8 * phiV) ≤ phi G R at hRphi
  let h_lvl : ℕ := Nat.ceil (s / 2)
  have hh_le : (h_lvl : ℝ) ≤ s / 2 + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have hh2 : 2 ≤ h_lvl := by
    have hh_ge : s / 2 ≤ (h_lvl : ℝ) := Nat.le_ceil (s / 2)
    have : (2 : ℝ) ≤ (h_lvl : ℝ) := by linarith
    exact_mod_cast this
  let alpha : ℝ := 1 / (32 * phiV)
  have halpha_pos : 0 < alpha := by positivity
  have halpha_le : alpha ≤ 1 / 32 := by
    dsimp only [alpha]; exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  let Lam : ℝ := 8 * r ^ (h_lvl + 1) / (r - 1)
  have hLam8 : 8 ≤ Lam := by
    dsimp only [Lam]
    rw [le_div_iff₀ (by linarith)]
    have h2 : r ≤ r ^ (h_lvl + 1) := by
      calc r = r ^ 1 := (pow_one r).symm
        _ ≤ r ^ (h_lvl + 1) := pow_le_pow_right₀ hr.le (by omega)
    calc 8 * (r - 1) ≤ 8 * r := by linarith
      _ ≤ 8 * r ^ (h_lvl + 1) := mul_le_mul_of_nonneg_left h2 (by norm_num)
  let D : ℝ := alpha / (32 * phiV * (Lam * (h_lvl : ℝ)) ^ (2 * h_lvl))
  have hDpos : 0 < D := by
    dsimp only [D]
    have hLam_pos : 0 < Lam := by linarith
    have hh_pos : (0 : ℝ) < (h_lvl : ℝ) := by exact_mod_cast (by omega : 0 < h_lvl)
    exact div_pos halpha_pos (mul_pos (mul_pos (by norm_num) hphiV_pos)
      (pow_pos (mul_pos hLam_pos hh_pos) _))
  have hD_lt : D < 1 / 8 := by
    dsimp only [D]
    have hhh : (1 : ℝ) ≤ (h_lvl : ℝ) := by exact_mod_cast (by omega : 1 ≤ h_lvl)
    have hpow : (1 : ℝ) ≤ (Lam * (h_lvl : ℝ)) ^ (2 * h_lvl) :=
      one_le_pow₀ (by nlinarith only [hLam8, hhh])
    have hden_pos : 0 < 32 * phiV * (Lam * (h_lvl : ℝ)) ^ (2 * h_lvl) := by
      have hLam_pos : 0 < Lam := by linarith
      exact mul_pos (mul_pos (by norm_num) hphiV_pos)
        (pow_pos (mul_pos hLam_pos (by linarith)) _)
    rw [div_lt_iff₀ hden_pos]
    nlinarith only [halpha_le, hphiV_ge1, hpow]
  have hD_div_lt1 : D / phiV < 1 := by
    rw [div_lt_one hphiV_pos]; linarith
  let delta : ℕ → ℝ := fun i => n * (D / phiV) ^ (h_lvl + 1 - i)
  have hRexp' : ∀ Y : Finset W, Y ⊆ R → phi G Y ≤ 2 * alpha →
      phi G Y / (16 * phiV) ≤ drift G Y (R \ Y) := by
    intro Y hYR hY
    refine hRexp Y hYR ?_
    have heq : 2 * alpha = 1 / (16 * phiV) := by
      dsimp only [alpha]; field_simp [hphiV_pos.ne']; ring
    linarith
  have hdelta_pos : ∀ i, 1 ≤ i → i ≤ h_lvl → 0 < delta i :=
    fun _ _ _ => by dsimp only [delta]; positivity
  have hdelta_mono : ∀ i j, 1 ≤ i → i < j → j ≤ h_lvl → delta i < delta j := by
    intro i j _ hij hjh
    dsimp only [delta]
    refine mul_lt_mul_of_pos_left ?_ hnpos
    exact pow_lt_pow_right_of_lt_one₀ (by positivity) hD_div_lt1 (by omega)
  have hdelta_ratio : ∀ i, 1 ≤ i → i < h_lvl → delta i * phiV / delta (i + 1) = D := by
    intro i _ hih
    dsimp only [delta]
    have hexp : h_lvl + 1 - i = (h_lvl + 1 - (i + 1)) + 1 := by omega
    rw [hexp, pow_succ]
    have hpow_ne : (D / phiV) ^ (h_lvl + 1 - (i + 1)) ≠ 0 := by positivity
    field_simp [hnpos.ne', hphiV_pos.ne', hpow_ne]
  have hRdeg : ∀ i, 1 ≤ i → i ≤ h_lvl → ∀ v ∈ R, delta i ≤ (G.degree v : ℝ) := by
    intro i hi1 hih v hv
    have hd_le_h : delta i ≤ delta h_lvl := by
      by_cases heq : i = h_lvl
      · rw [heq]
      · exact (hdelta_mono i h_lvl hi1 (by omega) (le_refl _)).le
    have hdh : delta h_lvl ≤ n / (8 * phiV) := by
      dsimp only [delta]
      rw [show h_lvl + 1 - h_lvl = 1 by omega, pow_one]
      have heq : n * (D / phiV) = n * D / phiV := by ring
      rw [heq]
      have heq2 : n / (8 * phiV) = n * (1 / 8) / phiV := by ring
      rw [heq2]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hD_lt.le hnpos.le) hphiV_pos.le
    exact le_trans (le_trans hd_le_h hdh) (hRdeg0 v hv)
  have hDdef : 16 * phiV * (Lam * (h_lvl : ℝ)) ^ (2 * h_lvl) * D ≤ alpha / 2 := by
    dsimp only [D]
    have hpow_ne : (Lam * (h_lvl : ℝ)) ^ (2 * h_lvl) ≠ 0 := by positivity
    field_simp [hphiV_pos.ne', hpow_ne]
    linarith
  obtain ⟨Lf, hLf_good, hLf_R, hLf_deg⟩ := exists_finished_partition G hconn hW2 R h_lvl hh2
    alpha Lam D delta hLam8 hDpos hRexp' hRdeg hdelta_pos hdelta_mono hdelta_ratio hDdef
  let f : W → ℝ := fun v => lam ^ (Lf v).1 / lam ^ h_lvl
  have hf0 : ∀ v, 0 ≤ f v := fun _ => by dsimp only [f]; positivity
  have hf_le1 : ∀ v, f v ≤ 1 := by
    intro v; dsimp only [f]
    rw [div_le_one (by positivity)]
    exact pow_le_pow_right₀ hlam1.le (Nat.lt_succ_iff.mp (Lf v).2)
  have hdelta1_ge : lam ^ h_lvl ≤ delta 1 := by
    dsimp only [delta]
    rw [show h_lvl + 1 - 1 = h_lvl by omega]
    have hpow_le : (lam * phiV / D) ^ h_lvl ≤ n := by
      rw [← Real.log_le_log_iff (by positivity) hnpos, Real.log_pow, hlogn_eq]
      have hbase_eq : lam * phiV / D =
          1024 * lam * phiV ^ 3 * (Lam * (h_lvl : ℝ)) ^ (2 * h_lvl) := by
        dsimp only [D, alpha]
        field_simp [hphiV_pos.ne', (by positivity : (Lam * (h_lvl : ℝ)) ^ (2 * h_lvl) ≠ 0)]
        ring
      rw [hbase_eq]
      have h1 : 1024 * lam * phiV ^ 3 * (Lam * (h_lvl : ℝ)) ^ (2 * h_lvl) ≤
          (1024 * r) * r ^ (s / 2) * (K_lam * r ^ h_lvl * (h_lvl : ℝ)) ^ (2 * h_lvl) := by
        have hphi3 : phiV ^ 3 ≤ r ^ (s / 2) := by
          have h1' : phiV ^ 3 ≤ (lam ^ (s / 6)) ^ 3 :=
            pow_le_pow_left₀ hphiV_pos.le hcase1.le 3
          have h2' : (lam ^ (s / 6)) ^ 3 = lam ^ (s / 2) := by
            rw [← Real.rpow_natCast (lam ^ (s / 6)) 3, ← Real.rpow_mul (by positivity)]
            congr 1; push_cast; ring
          rw [h2'] at h1'
          exact le_trans h1' (Real.rpow_le_rpow (by positivity) hlam_lt_r.le (by positivity))
        have hLam_eq : Lam = K_lam * r ^ h_lvl := by
          dsimp only [Lam]; rw [hKlam_def, pow_succ]; ring
        rw [hLam_eq]
        gcongr
      have hCd_mul : Real.log (1024 * r) + 2 * Real.log K_lam + 2 ≤ C_d * Real.log r :=
        (div_le_iff₀ hlogr).mp hCd_ge
      have hKlam_pos : 0 < Real.log K_lam := Real.log_pos (by linarith)
      have h1024_pos : 0 < Real.log (1024 * r) := Real.log_pos (by linarith)
      have hlog_ub : Real.log (1024 * lam * phiV ^ 3 * (Lam * (h_lvl : ℝ)) ^ (2 * h_lvl)) ≤
          Real.log r * (C_d + s / 2 +
            2 * (h_lvl : ℝ) * (C_d + (h_lvl : ℝ) + Real.log (h_lvl : ℝ) / Real.log r)) := by
        have hlg := Real.log_le_log (by positivity) h1
        have hrhs_log :
            Real.log ((1024 * r) * r ^ (s / 2) *
              (K_lam * r ^ h_lvl * (h_lvl : ℝ)) ^ (2 * h_lvl)) =
            Real.log (1024 * r) + s / 2 * Real.log r +
              2 * (h_lvl : ℝ) * (Real.log K_lam + (h_lvl : ℝ) * Real.log r +
                Real.log (h_lvl : ℝ)) := by
          have hl1 : Real.log ((1024 * r) * r ^ (s / 2)) =
              Real.log (1024 * r) + s / 2 * Real.log r := by
            rw [Real.log_mul (by positivity) (by positivity), Real.log_rpow hrpos]
          have hl2 : Real.log ((K_lam * r ^ h_lvl * (h_lvl : ℝ)) ^ (2 * h_lvl)) =
              2 * (h_lvl : ℝ) * (Real.log K_lam + (h_lvl : ℝ) * Real.log r +
                Real.log (h_lvl : ℝ)) := by
            rw [Real.log_pow, Real.log_mul (by positivity) (by positivity),
              Real.log_mul (by positivity) (by positivity), Real.log_pow]
            push_cast; ring
          rw [Real.log_mul (by positivity) (by positivity), hl1, hl2]
        rw [hrhs_log] at hlg
        have hlg1 : Real.log (1024 * r) ≤ C_d * Real.log r := by linarith
        have hlg2 : Real.log K_lam ≤ C_d * Real.log r := by linarith
        have hprod2 : 2 * (h_lvl : ℝ) * Real.log K_lam ≤
            2 * (h_lvl : ℝ) * (C_d * Real.log r) :=
          mul_le_mul_of_nonneg_left hlg2 (by positivity)
        have hrhs_expand :
            Real.log r * (C_d + s / 2 +
              2 * (h_lvl : ℝ) * (C_d + (h_lvl : ℝ) + Real.log (h_lvl : ℝ) / Real.log r)) =
            C_d * Real.log r + s / 2 * Real.log r +
              2 * (h_lvl : ℝ) * (C_d * Real.log r + (h_lvl : ℝ) * Real.log r +
                Real.log (h_lvl : ℝ)) := by
          field_simp [hlogr.ne']
        rw [hrhs_expand]
        linarith only [hlg, hlg1, hprod2]
      have h2_le_Cd : 2 ≤ C_d * Real.log r := by linarith
      have hlogh_sq : Real.log (h_lvl : ℝ) / Real.log r ≤ C_d * Real.sqrt (h_lvl : ℝ) := by
        have hhpos : (0 : ℝ) < (h_lvl : ℝ) := by positivity
        have hsqpos : 0 < Real.sqrt (h_lvl : ℝ) := Real.sqrt_pos.mpr hhpos
        have h1' := Real.log_le_sub_one_of_pos hsqpos
        have h2' : Real.log (h_lvl : ℝ) = 2 * Real.log (Real.sqrt (h_lvl : ℝ)) := by
          conv_lhs => rw [← Real.sq_sqrt hhpos.le]
          rw [Real.log_pow]; norm_num
        have h3' : Real.log (h_lvl : ℝ) ≤ 2 * Real.sqrt (h_lvl : ℝ) := by linarith
        rw [div_le_iff₀ hlogr]
        have h4' : 2 * Real.sqrt (h_lvl : ℝ) ≤ C_d * Real.log r * Real.sqrt (h_lvl : ℝ) :=
          mul_le_mul_of_nonneg_right h2_le_Cd hsqpos.le
        linarith only [h3', h4']
      have hCd_le : C_d ≤ s / 100 := by nlinarith only [hCd1, hCd_sq]
      have hCd_sqrt : C_d * Real.sqrt (h_lvl : ℝ) ≤ s / 100 := by
        have hsq_le : (C_d * Real.sqrt (h_lvl : ℝ)) ^ 2 ≤ (s / 100) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by positivity)]
          have hh_le_s : (h_lvl : ℝ) ≤ s := by linarith
          have hmul_s : C_d ^ 2 * (h_lvl : ℝ) ≤ C_d ^ 2 * s :=
            mul_le_mul_of_nonneg_left hh_le_s (sq_nonneg C_d)
          nlinarith only [hmul_s, hCd_sq, hspos]
        have hnn : 0 ≤ C_d * Real.sqrt (h_lvl : ℝ) :=
          mul_nonneg (by linarith) (Real.sqrt_nonneg _)
        nlinarith only [hsq_le, hnn, hspos]
      have hh_ub : (h_lvl : ℝ) ≤ 51 / 100 * s := by linarith
      have hbrack :
          C_d + s / 2 + 2 * (h_lvl : ℝ) *
            (C_d + (h_lvl : ℝ) + Real.log (h_lvl : ℝ) / Real.log r) ≤
          15 / 10 * s ^ 2 := by
        have hinner : C_d + (h_lvl : ℝ) + Real.log (h_lvl : ℝ) / Real.log r ≤ 53 / 100 * s := by
          linarith
        have hmul1 : 2 * (h_lvl : ℝ) *
            (C_d + (h_lvl : ℝ) + Real.log (h_lvl : ℝ) / Real.log r) ≤
            2 * (51 / 100 * s) * (53 / 100 * s) :=
          mul_le_mul (by linarith) hinner (by positivity) (by positivity)
        nlinarith only [hmul1, hCd_le, hs_ge100]
      have htot : (h_lvl : ℝ) *
          Real.log (1024 * lam * phiV ^ 3 * (Lam * (h_lvl : ℝ)) ^ (2 * h_lvl)) ≤
          Real.log r * s ^ 3 := by
        have h1' := mul_le_mul_of_nonneg_left hlog_ub (by positivity : (0 : ℝ) ≤ (h_lvl : ℝ))
        have hbr : (h_lvl : ℝ) * (Real.log r * (C_d + s / 2 +
            2 * (h_lvl : ℝ) * (C_d + (h_lvl : ℝ) + Real.log (h_lvl : ℝ) / Real.log r))) ≤
            (h_lvl : ℝ) * (Real.log r * (15 / 10 * s ^ 2)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hbrack hlogr.le) (by positivity)
        have h3' : (h_lvl : ℝ) * (15 / 10 * s ^ 2) ≤ s ^ 3 := by
          nlinarith only [hh_ub, hspos]
        have h2' : (h_lvl : ℝ) * (Real.log r * (15 / 10 * s ^ 2)) ≤ Real.log r * s ^ 3 := by
          have heq : (h_lvl : ℝ) * (Real.log r * (15 / 10 * s ^ 2)) =
              Real.log r * ((h_lvl : ℝ) * (15 / 10 * s ^ 2)) := by ring
          rw [heq]
          exact mul_le_mul_of_nonneg_left h3' hlogr.le
        exact le_trans h1' (le_trans hbr h2')
      exact htot
    have hdiv_eq : (lam * phiV / D) ^ h_lvl * (D / phiV) ^ h_lvl = lam ^ h_lvl := by
      rw [← mul_pow]; congr 1; field_simp [hphiV_pos.ne', hDpos.ne']
    have hmul := mul_le_mul_of_nonneg_right hpow_le (by positivity : 0 ≤ (D / phiV) ^ h_lvl)
    linarith
  have hf_le_mf : ∀ v : W, f v / (G.degree v : ℝ) ≤ 1 / lam ^ h_lvl := by
    intro v
    have hdv : (0 : ℝ) < (G.degree v : ℝ) := by exact_mod_cast deg_pos G hconn hW2 v
    by_cases hv0 : (Lf v).1 = 0
    · dsimp only [f]
      rw [hv0, pow_zero]
      have h1 : (1 : ℝ) ≤ (G.degree v : ℝ) := by exact_mod_cast deg_pos G hconn hW2 v
      exact div_le_self (by positivity) h1
    · have hv1 : 1 ≤ (Lf v).1 := by omega
      have hdeg_v : delta 1 ≤ (G.degree v : ℝ) := hLf_deg v hv1
      calc f v / (G.degree v : ℝ)
          ≤ 1 / (G.degree v : ℝ) := div_le_div_of_nonneg_right (hf_le1 v) hdv.le
        _ ≤ 1 / delta 1 := one_div_le_one_div_of_le (hdelta_pos 1 (by omega) (by omega)) hdeg_v
        _ ≤ 1 / lam ^ h_lvl := one_div_le_one_div_of_le (by positivity) hdelta1_ge
  have hphiF_univ : alpha / 2 ≤ phiF G f Finset.univ := by
    have hsub : R ∩ part Lf h_lvl ⊆ Finset.univ := Finset.subset_univ _
    have h1 : phi G (R ∩ part Lf h_lvl) = phiF G f (R ∩ part Lf h_lvl) := by
      unfold phi phiF
      refine Finset.sum_congr rfl fun v hv => ?_
      have hvh : (Lf v).1 = h_lvl := (Finset.mem_filter.mp (Finset.mem_inter.mp hv).2).2
      simp only [f, hvh, div_self (by positivity : lam ^ h_lvl ≠ 0)]
    have h2 : phiF G f (R ∩ part Lf h_lvl) ≤ phiF G f Finset.univ :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun v _ _ => div_nonneg (hf0 v) (by positivity))
    have h3 : phi G R = phi G (R ∩ part Lf h_lvl) + phi G (R \ part Lf h_lvl) := by
      rw [← phi_union_disjoint G (by
        rw [Finset.disjoint_left]; intro v h1' h2'
        exact (Finset.mem_sdiff.mp h2').2 (Finset.mem_inter.mp h1').2)]
      congr 1; ext v; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
    have h4 : 4 * alpha ≤ phi G R := by
      dsimp only [alpha]; have : 4 * (1 / (32 * phiV)) = 1 / (8 * phiV) := by ring
      linarith [hRphi]
    linarith [hLf_R]
  have hf_valid : ∀ X : Finset W, phiF G f X < alpha / 2 → IsValidFor G r f X := by
    intro X hXlt
    have hsafe : phi G (X ∩ R) ≤ alpha := by
      have hsplit : X ∩ R = (X ∩ (R ∩ part Lf h_lvl)) ∪ (X ∩ (R \ part Lf h_lvl)) := by
        ext v; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
      have hdisj : Disjoint (X ∩ (R ∩ part Lf h_lvl)) (X ∩ (R \ part Lf h_lvl)) := by
        rw [Finset.disjoint_left]; intro v h1 h2
        exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp h2).2).2
          (Finset.mem_inter.mp (Finset.mem_inter.mp h1).2).2
      rw [hsplit, phi_union_disjoint G hdisj]
      have h1 : phi G (X ∩ (R ∩ part Lf h_lvl)) ≤ phiF G f X := by
        have heq : phi G (X ∩ (R ∩ part Lf h_lvl)) = phiF G f (X ∩ (R ∩ part Lf h_lvl)) := by
          unfold phi phiF
          refine Finset.sum_congr rfl fun v hv => ?_
          have hvh : (Lf v).1 = h_lvl :=
            (Finset.mem_filter.mp (Finset.mem_inter.mp (Finset.mem_inter.mp hv).2).2).2
          simp only [f, hvh, div_self (by positivity : lam ^ h_lvl ≠ 0)]
        rw [heq]
        exact Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_left
          (fun v _ _ => div_nonneg (hf0 v) (by positivity))
      have h2 : phi G (X ∩ (R \ part Lf h_lvl)) ≤ phi G (R \ part Lf h_lvl) :=
        phi_mono G Finset.inter_subset_right
      linarith [hLf_R]
    have h1good : Lam * badDrift G Lf X ≤ goodDrift G Lf X := by
      have := hLf_good X hsafe
      unfold IsIGood at this
      simpa using this
    unfold IsValidFor
    have hbad_eq : ∀ x : W,
        (cutNbr G X x).filter (fun y => (r + 1) / 2 * f y < f x) =
        (cutNbr G X x).filter (fun y => (Lf y).1 + 2 ≤ (Lf x).1) := by
      intro x; ext y
      simp only [Finset.mem_filter, f]
      constructor
      · rintro ⟨hy, hlt⟩
        refine ⟨hy, ?_⟩
        by_contra hle; push Not at hle
        have hpow : lam ^ (Lf x).1 ≤ lam ^ ((Lf y).1 + 1) :=
          pow_le_pow_right₀ hlam1.le (by omega)
        rw [pow_succ'] at hpow
        have hdiv : lam ^ (Lf x).1 / lam ^ h_lvl ≤ lam * (lam ^ (Lf y).1 / lam ^ h_lvl) := by
          rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right hpow (by positivity)
        dsimp only [lam] at hdiv; linarith
      · rintro ⟨hy, hge⟩
        refine ⟨hy, ?_⟩
        have hpow : lam ^ ((Lf y).1 + 1) < lam ^ (Lf x).1 :=
          pow_lt_pow_right₀ hlam1 (by omega)
        rw [pow_succ'] at hpow
        have hdiv : lam * (lam ^ (Lf y).1 / lam ^ h_lvl) < lam ^ (Lf x).1 / lam ^ h_lvl := by
          rw [← mul_div_assoc]; exact div_lt_div_of_pos_right hpow (by positivity)
        dsimp only [lam] at hdiv; linarith
    have hgood_eq : ∀ x : W,
        (cutNbr G X x).filter (fun y => f x ≤ (r + 1) / 2 * f y) =
        (cutNbr G X x).filter (fun y => (Lf x).1 ≤ (Lf y).1 + 1) := by
      intro x; ext y
      simp only [Finset.mem_filter]
      have hiff := Finset.ext_iff.mp (hbad_eq x) y
      simp only [Finset.mem_filter] at hiff
      constructor
      · rintro ⟨hy, hle⟩
        refine ⟨hy, ?_⟩
        by_contra hlt; push Not at hlt
        have := (hiff.mpr ⟨hy, by omega⟩).2
        linarith
      · rintro ⟨hy, hle⟩
        refine ⟨hy, ?_⟩
        by_contra hlt; push Not at hlt
        have := (hiff.mp ⟨hy, hlt⟩).2
        omega
    have hlhs :
        (∑ x ∈ X, ∑ y ∈ (cutNbr G X x).filter (fun y => (r + 1) / 2 * f y < f x),
            f x / ((G.degree x : ℝ) * (G.degree y : ℝ))) ≤ badDrift G Lf X := by
      unfold badDrift
      refine Finset.sum_le_sum fun x _ => ?_
      rw [hbad_eq x]
      refine Finset.sum_le_sum fun y _ => div_le_div_of_nonneg_right (hf_le1 x) (by positivity)
    have hrhs :
        (1 / lam ^ h_lvl) * goodDrift G Lf X ≤
        ∑ x ∈ X, ∑ y ∈ (cutNbr G X x).filter (fun y => f x ≤ (r + 1) / 2 * f y),
            f y / ((G.degree x : ℝ) * (G.degree y : ℝ)) := by
      unfold goodDrift
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun x _ => ?_
      rw [hgood_eq x, Finset.mul_sum]
      refine Finset.sum_le_sum fun y _ => ?_
      have hfy : 1 / lam ^ h_lvl ≤ f y := by
        dsimp only [f]
        exact div_le_div_of_nonneg_right (one_le_pow₀ hlam1.le) (by positivity)
      rw [mul_div_assoc', mul_one]
      exact div_le_div_of_nonneg_right hfy (by positivity)
    have hcoef : lam ^ h_lvl / Lam ≤ (r - 1) / (4 * r) := by
      dsimp only [Lam]
      have hpow_le : lam ^ h_lvl ≤ r ^ h_lvl := pow_le_pow_left₀ (by positivity) hlam_lt_r.le _
      have hr_pow : r ^ (h_lvl + 1) = r * r ^ h_lvl := by rw [pow_succ']
      rw [hr_pow, div_div_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
      have h1 : lam ^ h_lvl * (r - 1) * (4 * r) ≤ r ^ h_lvl * (r - 1) * (4 * r) := by
        have h1a : lam ^ h_lvl * (r - 1) ≤ r ^ h_lvl * (r - 1) :=
          mul_le_mul_of_nonneg_right hpow_le (by linarith)
        exact mul_le_mul_of_nonneg_right h1a (by positivity)
      have hpos_r : 0 ≤ (r - 1) * (r * r ^ h_lvl) := by positivity
      linarith only [h1, hpos_r]
    have hstep1 : badDrift G Lf X ≤ (1 / Lam) * goodDrift G Lf X := by
      rw [one_div, inv_mul_eq_div, le_div_iff₀ (by linarith)]
      linarith
    have hstep2 : (1 / Lam) * goodDrift G Lf X =
        (lam ^ h_lvl / Lam) * ((1 / lam ^ h_lvl) * goodDrift G Lf X) := by
      field_simp [(by positivity : lam ^ h_lvl ≠ 0), (by linarith : Lam ≠ 0)]
    have hgood_nn : 0 ≤ (1 / lam ^ h_lvl) * goodDrift G Lf X :=
      mul_nonneg (by positivity) (goodDrift_nonneg G Lf X)
    calc (∑ x ∈ X, ∑ y ∈ (cutNbr G X x).filter (fun y => (r + 1) / 2 * f y < f x),
            f x / ((G.degree x : ℝ) * (G.degree y : ℝ)))
        ≤ badDrift G Lf X := hlhs
      _ ≤ (lam ^ h_lvl / Lam) * ((1 / lam ^ h_lvl) * goodDrift G Lf X) := by linarith
      _ ≤ ((r - 1) / (4 * r)) * ((1 / lam ^ h_lvl) * goodDrift G Lf X) :=
          mul_le_mul_of_nonneg_right hcoef hgood_nn
      _ ≤ ((r - 1) / (4 * r)) *
            (∑ x ∈ X, ∑ y ∈ (cutNbr G X x).filter (fun y => f x ≤ (r + 1) / 2 * f y),
              f y / ((G.degree x : ℝ) * (G.degree y : ℝ))) :=
          mul_le_mul_of_nonneg_left hrhs (by positivity)
  exact ⟨f, hf0, hf_le1, hf_le_mf, hphiF_univ, hf_valid⟩

private lemma case2_xPlus_lt (r M_log B2 s logn phiV : ℝ) (hr : 1 < r)
    (hMlog_ge : Real.log r ≤ M_log) (hs_ge100 : 100 ≤ s) (hB2_lt : B2 < s)
    (hB2_ge : 64 * 5040 * M_log ^ 2 / (Real.log ((r + 1) / 2) / 6) ^ 7 ≤ B2)
    (hlogn_eq : logn = Real.log r * s ^ 3)
    (hphiV_pos : 0 < phiV) (hcase1 : phiV < ((r + 1) / 2) ^ (s / 6)) :
    1 / ((r + 1) / 2) ^ Nat.ceil (s / 2) * logn ^ 2 < 1 / (32 * phiV) / 2 := by
  let lam : ℝ := (r + 1) / 2
  let a0 : ℝ := Real.log lam / 6
  let h_lvl : ℕ := Nat.ceil (s / 2)
  change phiV < lam ^ (s / 6) at hcase1
  change 64 * 5040 * M_log ^ 2 / a0 ^ 7 ≤ B2 at hB2_ge
  have hlogr : 0 < Real.log r := Real.log_pos hr
  have hlam1 : 1 < lam := by dsimp only [lam]; linarith
  have hloglam : 0 < Real.log lam := Real.log_pos hlam1
  have ha0 : 0 < a0 := by dsimp only [a0]; positivity
  have hspos : 0 < s := by linarith
  have hh_ge : s / 2 ≤ (h_lvl : ℝ) := Nat.le_ceil (s / 2)
  have hlam_ge : lam ^ (s / 2) ≤ lam ^ h_lvl := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hlam1.le hh_ge
  have h64 : 64 * logn ^ 2 < lam ^ (s / 3) := by
    have hexp_eq : lam ^ (s / 3) = Real.exp (2 * a0 * s) := by
      rw [Real.rpow_def_of_pos (by linarith : 0 < lam)]
      dsimp only [a0]; congr 1; ring
    rw [hexp_eq]
    have ht7 := pow_div_factorial_le_exp (by positivity : 0 ≤ 2 * a0 * s) 7
    have h7f : ((7 : ℕ).factorial : ℝ) = 5040 := by norm_num
    rw [h7f] at ht7
    have h1 : 64 * logn ^ 2 ≤ 64 * M_log ^ 2 * s ^ 6 := by
      rw [hlogn_eq]
      have hsq_r : (Real.log r) ^ 2 ≤ M_log ^ 2 := pow_le_pow_left₀ hlogr.le hMlog_ge 2
      have hmul := mul_le_mul_of_nonneg_right hsq_r (pow_nonneg hspos.le 6)
      nlinarith only [hmul]
    have h2 : 64 * M_log ^ 2 * s ^ 6 < (2 * a0 * s) ^ 7 / 5040 := by
      have ha07 : 0 < a0 ^ 7 := by positivity
      have hlt := (div_lt_iff₀ ha07).mp (lt_of_le_of_lt hB2_ge hB2_lt)
      have hmul := mul_lt_mul_of_pos_right hlt (pow_pos hspos 6)
      have hpow7 : (2 * a0 * s) ^ 7 = 128 * (a0 ^ 7 * s * s ^ 6) := by ring
      rw [hpow7]
      have hpos_m : 0 ≤ M_log ^ 2 * s ^ 6 := by positivity
      nlinarith only [hmul, hpos_m]
    linarith
  have hprod : 64 * phiV * logn ^ 2 < lam ^ h_lvl := by
    have h1 : 64 * phiV * logn ^ 2 < lam ^ (s / 6) * lam ^ (s / 3) := by
      have := mul_lt_mul'' hcase1 h64 hphiV_pos.le (by positivity)
      linarith
    have h2 : lam ^ (s / 6) * lam ^ (s / 3) = lam ^ (s / 2) := by
      rw [← Real.rpow_add (by linarith : 0 < lam)]; congr 1; ring
    linarith
  have heq : 1 / (32 * phiV) / 2 = 1 / (64 * phiV) := by ring
  rw [one_div_mul_eq_div, heq, div_lt_div_iff₀ (by positivity) (by positivity)]
  linarith

private lemma case2_algebra_bound (r C K_const s n logn phiV L : ℝ) (hr : 1 < r)
    (hK_def : K_const = 32768 * r / (r - 1))
    (hnpos : 0 < n) (hlogn_ge1 : 1 ≤ logn)
    (hphiV_pos : 0 < phiV)
    (hL_ge : ((r + 1) / 2) ^ (s / 2) ≤ L)
    (hgrowth : K_const * logn ^ (C + 2) < ((r + 1) / 2) ^ (s / 6))
    (hcase1 : phiV < ((r + 1) / 2) ^ (s / 6)) :
    logn ^ C / n <
      ((r - 1) / (2 * r) * (1 / (32 * phiV) / 2) / 2 /
        (1 / L * logn ^ 2 + 1 / L)) *
        (1 / (32 * phiV) / 2) / n := by
  let lam : ℝ := (r + 1) / 2
  let alpha : ℝ := 1 / (32 * phiV)
  let mf : ℝ := 1 / L
  let cB : ℝ := (r - 1) / (2 * r) * (alpha / 2)
  let xPlus : ℝ := mf * logn ^ 2
  change lam ^ (s / 2) ≤ L at hL_ge
  change K_const * logn ^ (C + 2) < lam ^ (s / 6) at hgrowth
  change phiV < lam ^ (s / 6) at hcase1
  have hrpos : 0 < r := by linarith
  have hlam1 : 1 < lam := by dsimp only [lam]; linarith
  have hlam_pos : 0 < lam := by linarith
  have hKpos : 0 < K_const := by rw [hK_def]; positivity
  have hlogn_pos : 0 < logn := by linarith
  have hL_pos : 0 < L := lt_of_lt_of_le (Real.rpow_pos_of_pos hlam_pos _) hL_ge
  have halpha_pos : 0 < alpha := by positivity
  have hmf_pos : 0 < mf := by positivity
  have hcB_pos : 0 < cB := by positivity
  have hxPlus_ub : xPlus + mf ≤ 2 * mf * logn ^ 2 := by
    dsimp only [xPlus]
    have hsq1 : (1 : ℝ) ≤ logn ^ 2 := by nlinarith only [hlogn_ge1]
    nlinarith only [hmf_pos, hsq1]
  have hphiV2_lt : phiV ^ 2 < lam ^ (s / 3) := by
    have h1 : phiV ^ 2 < (lam ^ (s / 6)) ^ 2 := pow_lt_pow_left₀ hcase1 hphiV_pos.le (by decide)
    have h2 : (lam ^ (s / 6)) ^ 2 = lam ^ (s / 3) := by
      rw [← Real.rpow_natCast (lam ^ (s / 6)) 2, ← Real.rpow_mul hlam_pos.le]
      congr 1; push_cast; ring
    rwa [h2] at h1
  have hlow1 : (cB / 2 / (2 * mf * logn ^ 2)) * (alpha / 2) ≤
      (cB / 2 / (xPlus + mf)) * (alpha / 2) := by
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) hxPlus_ub
  have hlow2 : (cB / 2 / (2 * mf * logn ^ 2)) * (alpha / 2) =
      (1 / K_const) * (L / (phiV ^ 2 * logn ^ 2)) := by
    dsimp only [cB, alpha, mf]; rw [hK_def]
    field_simp [hrpos.ne', hphiV_pos.ne', (by linarith : (r - 1) ≠ 0),
      hlogn_pos.ne', hL_pos.ne']
    ring
  have hlow3 : logn ^ C < (1 / K_const) * (L / (phiV ^ 2 * logn ^ 2)) := by
    have hratio : lam ^ (s / 6) < L / phiV ^ 2 := by
      rw [lt_div_iff₀ (by positivity)]
      have h1 : lam ^ (s / 6) * phiV ^ 2 < lam ^ (s / 6) * lam ^ (s / 3) :=
        mul_lt_mul_of_pos_left hphiV2_lt (Real.rpow_pos_of_pos hlam_pos _)
      have h2 : lam ^ (s / 6) * lam ^ (s / 3) = lam ^ (s / 2) := by
        rw [← Real.rpow_add hlam_pos]; congr 1; ring
      rw [h2] at h1
      exact lt_of_lt_of_le h1 hL_ge
    have hpow_split : logn ^ (C + 2) = logn ^ C * logn ^ 2 := by
      rw [Real.rpow_add hlogn_pos, Real.rpow_two]
    rw [hpow_split] at hgrowth
    have hlt1 : K_const * (logn ^ C * logn ^ 2) < L / phiV ^ 2 := lt_trans hgrowth hratio
    have hlt2 : logn ^ C * (K_const * logn ^ 2) < L / phiV ^ 2 := by
      rwa [show logn ^ C * (K_const * logn ^ 2) = K_const * (logn ^ C * logn ^ 2) by ring]
    have hlt3 := (lt_div_iff₀ (by positivity : 0 < K_const * logn ^ 2)).mpr hlt2
    have heq : (L / phiV ^ 2) / (K_const * logn ^ 2) =
        (1 / K_const) * (L / (phiV ^ 2 * logn ^ 2)) := by
      field_simp [hKpos.ne', hphiV_pos.ne', hlogn_pos.ne']
    rwa [heq] at hlt3
  rw [← hlow2] at hlow3
  have hnum_gt : logn ^ C < (cB / 2 / (xPlus + mf)) * (alpha / 2) := lt_of_lt_of_le hlow3 hlow1
  exact div_lt_div_of_pos_right hnum_gt hnpos

private lemma case2_dmp_lower {W : Type} [Fintype W] [DecidableEq W]
    (G : SimpleGraph W) [DecidableRel G.Adj]
    (hconn : G.Connected) (hW2 : 2 ≤ Fintype.card W)
    (r s : ℝ) (hr : 1 < r)
    (h : Finset W → ℝ) (hh : IsFixationFn G r h)
    (hbeta_ln : 1 ≤ (r - 1) / (6 * r + 2) * (Real.log (Fintype.card W : ℝ)) ^ 2)
    (hxPlus_lt : 1 / ((r + 1) / 2) ^ Nat.ceil (s / 2) * (Real.log (Fintype.card W : ℝ)) ^ 2 <
      1 / (32 * phi G Finset.univ) / 2)
    (f : W → ℝ)
    (hf0 : ∀ v, 0 ≤ f v)
    (hf_le1 : ∀ v, f v ≤ 1)
    (hf_le_mf : ∀ v, f v / (G.degree v : ℝ) ≤ 1 / ((r + 1) / 2) ^ Nat.ceil (s / 2))
    (hphiF_univ : 1 / (32 * phi G Finset.univ) / 2 ≤ phiF G f Finset.univ)
    (hf_valid : ∀ X : Finset W, phiF G f X < 1 / (32 * phi G Finset.univ) / 2 →
      IsValidFor G r f X) :
    ((r - 1) / (2 * r) * (1 / (32 * phi G Finset.univ) / 2) / 2 /
        (1 / ((r + 1) / 2) ^ Nat.ceil (s / 2) * (Real.log (Fintype.card W : ℝ)) ^ 2 +
          1 / ((r + 1) / 2) ^ Nat.ceil (s / 2))) *
      (1 / (32 * phi G Finset.univ) / 2) / (Fintype.card W : ℝ) ≤ fixProb h := by
  let n : ℝ := (Fintype.card W : ℝ)
  let lam : ℝ := (r + 1) / 2
  let beta : ℝ := (r - 1) / (6 * r + 2)
  let phiV : ℝ := phi G Finset.univ
  let h_lvl : ℕ := Nat.ceil (s / 2)
  let alpha : ℝ := 1 / (32 * phiV)
  let mf : ℝ := 1 / lam ^ h_lvl
  let xPlus : ℝ := mf * (Real.log n) ^ 2
  let cB : ℝ := (r - 1) / (2 * r) * (alpha / 2)
  change 1 ≤ beta * (Real.log n) ^ 2 at hbeta_ln
  change xPlus < alpha / 2 at hxPlus_lt
  change ∀ v, f v / (G.degree v : ℝ) ≤ mf at hf_le_mf
  change alpha / 2 ≤ phiF G f Finset.univ at hphiF_univ
  change ∀ X : Finset W, phiF G f X < alpha / 2 → IsValidFor G r f X at hf_valid
  have hrpos : 0 < r := by linarith
  have hlam1 : 1 < lam := by dsimp only [lam]; linarith
  have hbeta_pos : 0 < beta := by dsimp only [beta]; positivity
  have hnpos : 0 < n := by dsimp only [n]; exact_mod_cast (by omega : 0 < Fintype.card W)
  have hphiV_ge1 : 1 ≤ phiV := phi_univ_ge_one G hconn hW2
  have hphiV_pos : 0 < phiV := by linarith
  have halpha_pos : 0 < alpha := by positivity
  have halpha_le : alpha ≤ 1 / 32 := by
    dsimp only [alpha]; exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hmf_pos : 0 < mf := by positivity
  have hcB_pos : 0 < cB := by positivity
  have hxPlus_nn : 0 ≤ xPlus := by dsimp only [xPlus]; positivity
  have hstep1_B : ∀ S : Finset W, alpha / 2 ≤ phiF G f S → cB ≤ h S := by
    intro S hS
    have hphi_ge : alpha / 2 ≤ phi G S := by
      have hle : phiF G f S ≤ phi G S :=
        Finset.sum_le_sum fun v _ => div_le_div_of_nonneg_right (hf_le1 v) (by positivity)
      linarith
    have h1 := one_sub_rpow_neg_ge hr (by positivity : 0 ≤ alpha / 2) (by linarith)
    have h2 : 1 - r ^ (-(alpha / 2)) ≤ 1 - r ^ (-phi G S) := by
      have hle : r ^ (-phi G S) ≤ r ^ (-(alpha / 2)) :=
        Real.rpow_le_rpow_of_exponent_le hr.le (by linarith)
      linarith
    have h3 := giakkoupis_bound G hconn hW2 hr h hh S
    dsimp only [cB]
    linarith
  let u1 : Finset W → ℝ := fun S => cB * (1 - Real.exp (-(beta / mf) * phiF G f S))
  let A1 : Finset (Finset W) :=
    Finset.univ.filter (fun S => 0 < phiF G f S ∧ phiF G f S < alpha / 2)
  have hu1_le : ∀ S : Finset W, u1 S ≤ h S := by
    refine discrete_min_principle G hconn hW2 hr h hh A1
      (by intro hmem
          have h0 := (Finset.mem_filter.mp hmem).2.1
          simp only [phiF, Finset.sum_empty, lt_self_iff_false] at h0)
      (by simp only [A1, Finset.mem_filter, Finset.mem_univ, true_and, not_and_or, not_lt]
          exact Or.inr hphiF_univ)
      u1 ?_ ?_
    · intro S hS
      simp only [A1, Finset.mem_filter, Finset.mem_univ, true_and, not_and_or, not_lt] at hS
      rcases hS with hle0 | hge
      · have hphi0 : phiF G f S = 0 :=
          le_antisymm hle0 (Finset.sum_nonneg fun v _ => div_nonneg (hf0 v) (by positivity))
        simp only [u1, hphi0, mul_zero, Real.exp_zero, sub_self, mul_zero]
        exact fixation_nonneg G hconn hW2 hr h hh S
      · have hle_cB : u1 S ≤ cB := by
          dsimp only [u1]
          have hexp : 0 < Real.exp (-(beta / mf) * phiF G f S) := Real.exp_pos _
          nlinarith only [hcB_pos, hexp]
        exact le_trans hle_cB (hstep1_B S hge)
    · intro S hS
      have hlt := (Finset.mem_filter.mp hS).2.2
      have hsub := one_sub_psif_subharmonic G hconn hW2 hr hmf_pos f hf0 hf_le_mf S
        (hf_valid S hlt)
      dsimp only [u1]
      rw [moranOp_const_mul]
      exact mul_le_mul_of_nonneg_left hsub hcB_pos.le
  have hstep2_xPlus : ∀ S : Finset W, xPlus ≤ phiF G f S → cB / 2 ≤ h S := by
    intro S hS
    have hexp_le : Real.exp (-(beta / mf) * phiF G f S) ≤ 1 / 2 := by
      have harg : -(beta / mf) * phiF G f S ≤ -1 := by
        have h1 : beta * (Real.log n) ^ 2 ≤ (beta / mf) * phiF G f S := by
          have hm := mul_le_mul_of_nonneg_left hS (by positivity : 0 ≤ beta / mf)
          have heq : (beta / mf) * xPlus = beta * (Real.log n) ^ 2 := by
            dsimp only [xPlus]; field_simp [hmf_pos.ne']
          linarith
        linarith
      have h2 : Real.exp (-(beta / mf) * phiF G f S) ≤ Real.exp (-1) := Real.exp_le_exp.mpr harg
      have h3 : Real.exp (-1) ≤ 1 / 2 := by
        rw [Real.exp_neg, ← one_div]
        exact one_div_le_one_div_of_le (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)])
      exact le_trans h2 h3
    have h1 : cB / 2 ≤ u1 S := by dsimp only [u1]; nlinarith only [hcB_pos, hexp_le]
    exact le_trans h1 (hu1_le S)
  let u2 : Finset W → ℝ := fun S => (cB / 2) * min (phiF G f S / (xPlus + mf)) 1
  let A2 : Finset (Finset W) := Finset.univ.filter (fun S => 0 < phiF G f S ∧ phiF G f S < xPlus)
  have hu2_le : ∀ S : Finset W, u2 S ≤ h S := by
    refine discrete_min_principle G hconn hW2 hr h hh A2
      (by intro hmem
          have h0 := (Finset.mem_filter.mp hmem).2.1
          simp only [phiF, Finset.sum_empty, lt_self_iff_false] at h0)
      (by simp only [A2, Finset.mem_filter, Finset.mem_univ, true_and, not_and_or, not_lt]
          exact Or.inr (le_trans hxPlus_lt.le hphiF_univ))
      u2 ?_ ?_
    · intro S hS
      simp only [A2, Finset.mem_filter, Finset.mem_univ, true_and, not_and_or, not_lt] at hS
      rcases hS with hle0 | hge
      · have hphi0 : phiF G f S = 0 :=
          le_antisymm hle0 (Finset.sum_nonneg fun v _ => div_nonneg (hf0 v) (by positivity))
        simp only [u2, hphi0, zero_div, min_eq_left (by norm_num : (0 : ℝ) ≤ 1), mul_zero]
        exact fixation_nonneg G hconn hW2 hr h hh S
      · have hle : u2 S ≤ cB / 2 := by
          dsimp only [u2]
          exact mul_le_of_le_one_right (by positivity) (min_le_right _ _)
        exact le_trans hle (hstep2_xPlus S hge)
    · intro S hS
      have hlt : phiF G f S < xPlus := (Finset.mem_filter.mp hS).2.2
      have hstep_le : ∀ x : W, ∀ y ∈ G.neighborFinset x,
          u2 (step S x y) = (cB / 2 / (xPlus + mf)) * phiF G f (step S x y) := by
        intro x y _
        have hphi_step : phiF G f (step S x y) ≤ xPlus + mf := by
          unfold step
          split_ifs
          · by_cases hy : y ∈ S
            · rw [Finset.insert_eq_of_mem hy]; linarith
            · have hsum : phiF G f (insert y S) = f y / (G.degree y : ℝ) + phiF G f S :=
                Finset.sum_insert hy
              linarith [hf_le_mf y]
          · by_cases hy : y ∈ S
            · have hs := Finset.add_sum_erase S (fun v => f v / (G.degree v : ℝ)) hy
              change f y / (G.degree y : ℝ) + phiF G f (S.erase y) = phiF G f S at hs
              have hnn : 0 ≤ f y / (G.degree y : ℝ) := div_nonneg (hf0 y) (by positivity)
              linarith
            · rw [Finset.erase_eq_of_notMem hy]; linarith
        dsimp only [u2]
        rw [min_eq_left ((div_le_one (by positivity)).mpr hphi_step)]
        ring
      have hu2S : u2 S = (cB / 2 / (xPlus + mf)) * phiF G f S := by
        dsimp only [u2]
        rw [min_eq_left ((div_le_one (by positivity)).mpr (by linarith))]
        ring
      have hlin_eq : moranOp G r u2 S =
          (cB / 2 / (xPlus + mf)) * moranOp G r (phiF G f) S := by
        rw [← moranOp_const_mul]
        unfold moranOp
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y hy => ?_
        rw [hstep_le x y hy]
      rw [hu2S, hlin_eq]
      exact mul_le_mul_of_nonneg_left
        (phiF_subharmonic G hconn hW2 hr f hf0 S (hf_valid S (lt_trans hlt hxPlus_lt)))
        (by positivity)
  have hsing : ∀ v : W, (cB / 2 / (xPlus + mf)) * (f v / (G.degree v : ℝ)) ≤ h {v} := by
    intro v
    have h1 := hu2_le {v}
    have hphi_v : phiF G f {v} = f v / (G.degree v : ℝ) := by simp [phiF]
    have hle1 : phiF G f {v} / (xPlus + mf) ≤ 1 := by
      rw [div_le_one (by positivity), hphi_v]
      linarith [hf_le_mf v]
    dsimp only [u2] at h1
    rw [min_eq_left hle1, hphi_v] at h1
    have heq : cB / 2 / (xPlus + mf) * (f v / (G.degree v : ℝ)) =
        cB / 2 * (f v / (G.degree v : ℝ) / (xPlus + mf)) := by ring
    linarith
  have hfix_ge : (cB / 2 / (xPlus + mf)) * phiF G f Finset.univ / n ≤ fixProb h := by
    unfold fixProb phiF
    refine div_le_div_of_nonneg_right ?_ hnpos.le
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun v _ => hsing v
  have hmono : (cB / 2 / (xPlus + mf)) * (alpha / 2) / n ≤
      (cB / 2 / (xPlus + mf)) * phiF G f Finset.univ / n := by
    refine div_le_div_of_nonneg_right ?_ hnpos.le
    exact mul_le_mul_of_nonneg_left hphiF_univ (by positivity)
  exact le_trans hmono hfix_ge

private lemma main_lower_case2 {W : Type} [Fintype W] [DecidableEq W]
    (G : SimpleGraph W) [DecidableRel G.Adj]
    (hconn : G.Connected) (hW2 : 2 ≤ Fintype.card W)
    (r C : ℝ) (hr : 1 < r)
    (h : Finset W → ℝ) (hh : IsFixationFn G r h)
    (K_const M_log B2 K_lam C_d s : ℝ)
    (hK_def : K_const = 32768 * r / (r - 1))
    (hKlam_def : K_lam = 8 * r / (r - 1))
    (hKlam_ge8 : 8 ≤ K_lam)
    (hCd1 : 1 ≤ C_d)
    (hCd_ge : (Real.log (1024 * r) + 2 * Real.log K_lam + 2) / Real.log r ≤ C_d)
    (hMlog_ge : Real.log r ≤ M_log)
    (hs_ge100 : 100 ≤ s)
    (hB2_lt : B2 < s)
    (hB2_ge : 64 * 5040 * M_log ^ 2 / (Real.log ((r + 1) / 2) / 6) ^ 7 ≤ B2)
    (hCd_sq : 10000 * C_d ^ 2 ≤ s)
    (hlogn_eq : Real.log (Fintype.card W : ℝ) = Real.log r * s ^ 3)
    (hbeta_ln : 1 ≤ (r - 1) / (6 * r + 2) * (Real.log (Fintype.card W : ℝ)) ^ 2)
    (hlogn_ge1 : 1 ≤ Real.log (Fintype.card W : ℝ))
    (hgrowth : K_const * (Real.log (Fintype.card W : ℝ)) ^ (C + 2) < ((r + 1) / 2) ^ (s / 6))
    (hcase1 : phi G Finset.univ < ((r + 1) / 2) ^ (s / 6)) :
    Real.log (Fintype.card W : ℝ) ^ C / (Fintype.card W : ℝ) < fixProb h := by
  have hnpos : (0 : ℝ) < (Fintype.card W : ℝ) := by exact_mod_cast (by omega : 0 < Fintype.card W)
  have hphiV_pos : 0 < phi G Finset.univ := lt_of_lt_of_le zero_lt_one (phi_univ_ge_one G hconn hW2)
  obtain ⟨f, hf0, hf_le1, hf_le_mf, hphiF_univ, hf_valid⟩ :=
    case2_build_potential G hconn hW2 r hr K_lam C_d s hKlam_def hKlam_ge8 hCd1 hCd_ge
      hs_ge100 hCd_sq hlogn_eq hcase1
  have hxPlus_lt := case2_xPlus_lt r M_log B2 s (Real.log (Fintype.card W : ℝ))
    (phi G Finset.univ) hr hMlog_ge hs_ge100 hB2_lt hB2_ge hlogn_eq hphiV_pos hcase1
  have hdmp := case2_dmp_lower G hconn hW2 r s hr h hh hbeta_ln hxPlus_lt
    f hf0 hf_le1 hf_le_mf hphiF_univ hf_valid
  have hL_ge : ((r + 1) / 2) ^ (s / 2) ≤ ((r + 1) / 2) ^ Nat.ceil (s / 2) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (Nat.le_ceil (s / 2))
  have halg := case2_algebra_bound r C K_const s (Fintype.card W : ℝ)
    (Real.log (Fintype.card W : ℝ)) (phi G Finset.univ) (((r + 1) / 2) ^ Nat.ceil (s / 2))
    hr hK_def hnpos hlogn_ge1 hphiV_pos hL_ge hgrowth hcase1
  exact lt_of_lt_of_le halg hdmp

private lemma main_lower (r : ℝ) (hr : 1 < r) (C : ℝ) (hC : 0 < C) :
    ∃ N : ℕ, ∀ (W : Type) [Fintype W] [DecidableEq W]
      (G : SimpleGraph W) [DecidableRel G.Adj],
      G.Connected → N ≤ Fintype.card W → 2 ≤ Fintype.card W →
      ∀ h : Finset W → ℝ, IsFixationFn G r h →
        Real.log (Fintype.card W : ℝ) ^ C / (Fintype.card W : ℝ) < fixProb h := by
  let lam : ℝ := (r + 1) / 2
  let beta : ℝ := (r - 1) / (6 * r + 2)
  have hlam1 : 1 < lam := by dsimp only [lam]; linarith
  have hrpos : 0 < r := by linarith
  have hlogr : 0 < Real.log r := Real.log_pos hr
  have hloglam : 0 < Real.log lam := Real.log_pos hlam1
  have hbeta_pos : 0 < beta := by dsimp only [beta]; positivity
  let kC : ℕ := Nat.ceil (3 * (C + 2)) + 1
  let K_const : ℝ := 32768 * r / (r - 1)
  have hKpos : 0 < K_const := by dsimp only [K_const]; positivity
  let a0 : ℝ := Real.log lam / 6
  have ha0 : 0 < a0 := by positivity
  let M_log : ℝ := max 1 (Real.log r)
  have hMlog1 : 1 ≤ M_log := le_max_left _ _
  have hlogr_le : Real.log r ≤ M_log := le_max_right _ _
  let B1 : ℝ := max 1 (K_const * (kC.factorial : ℝ) * M_log ^ (kC : ℕ) / a0 ^ kC)
  let B2 : ℝ := max 1 (64 * 5040 * M_log ^ 2 / a0 ^ 7)
  let B3 : ℝ := max 1 (1 / (beta * Real.log r ^ 2) + 1)
  let K_lam : ℝ := 8 * r / (r - 1)
  have hKlam_ge8 : 8 ≤ K_lam := by
    dsimp only [K_lam]; rw [le_div_iff₀ (by linarith)]; linarith
  let C_d : ℝ := max 1 ((Real.log (1024 * r) + 2 * Real.log K_lam + 2) / Real.log r)
  have hCd1 : 1 ≤ C_d := le_max_left _ _
  let s0 : ℝ := max 100 (max (B1 + 1) (max (B2 + 1) (max B3 (10000 * C_d ^ 2))))
  have hs0_100 : 100 ≤ s0 := le_max_left _ _
  let N0 : ℕ := Nat.ceil (r ^ (s0 ^ 3)) + 2
  refine ⟨N0, fun W _ _ G _ hconn hWN hW2 h hh => ?_⟩
  let n : ℝ := (Fintype.card W : ℝ)
  have hn_ge : r ^ (s0 ^ 3) ≤ n := by
    have h1 : (Nat.ceil (r ^ (s0 ^ 3)) : ℝ) ≤ n := by
      have : Nat.ceil (r ^ (s0 ^ 3)) ≤ Fintype.card W := by omega
      dsimp only [n]; exact_mod_cast this
    exact le_trans (Nat.le_ceil _) h1
  have hnpos : 0 < n := by dsimp only [n]; exact_mod_cast (by omega : 0 < Fintype.card W)
  have hn_gt1 : 1 < n := by
    have : (2 : ℝ) ≤ n := by dsimp only [n]; exact_mod_cast hW2
    linarith
  have hlogn_pos : 0 < Real.log n := Real.log_pos hn_gt1
  let s : ℝ := (Real.log n / Real.log r) ^ ((1 : ℝ) / 3)
  have hs3 : s ^ 3 = Real.log n / Real.log r := by
    dsimp only [s]
    rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul (by positivity)]
    norm_num
  have hs_ge_s0 : s0 ≤ s := by
    have hlog_ge : s0 ^ 3 * Real.log r ≤ Real.log n := by
      have h := Real.log_le_log (Real.rpow_pos_of_pos hrpos _) hn_ge
      rwa [Real.log_rpow hrpos] at h
    have hs3_ge : s0 ^ 3 ≤ s ^ 3 := by
      rw [hs3, le_div_iff₀ hlogr]; exact hlog_ge
    exact le_of_pow_le_pow_left₀ (by decide : (3 : ℕ) ≠ 0) (by positivity) hs3_ge
  have hs_ge100 : 100 ≤ s := le_trans hs0_100 hs_ge_s0
  have hspos : 0 < s := by linarith
  have hlogn_eq : Real.log n = Real.log r * s ^ 3 := by
    rw [hs3]; field_simp [hlogr.ne']
  have hbeta_ln : 1 ≤ beta * (Real.log n) ^ 2 := by
    rw [hlogn_eq]
    have hB3 : B3 ≤ s := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
      (le_trans (le_max_right _ _) (le_max_right _ _)))) hs_ge_s0
    have h1 : 1 / (beta * Real.log r ^ 2) < s := by
      have : 1 / (beta * Real.log r ^ 2) + 1 ≤ B3 := le_max_right _ _
      linarith
    have hpos1 : 1 / (beta * Real.log r ^ 2) ≤ s ^ 6 :=
      le_trans h1.le (le_self_pow₀ (by linarith) (by decide))
    have hmul := mul_le_mul_of_nonneg_left hpos1 (by positivity : 0 ≤ beta * Real.log r ^ 2)
    have heq1 : beta * Real.log r ^ 2 * (1 / (beta * Real.log r ^ 2)) = 1 := by
      field_simp [hbeta_pos.ne', hlogr.ne']
    have heq2 : beta * Real.log r ^ 2 * s ^ 6 = beta * (Real.log r * s ^ 3) ^ 2 := by ring
    linarith only [hmul, heq1, heq2]
  have hlogn_ge1 : 1 ≤ Real.log n := by
    have hbeta_lt1 : beta < 1 := by dsimp only [beta]; rw [div_lt_one (by linarith)]; linarith
    have hsq : 1 ≤ (Real.log n) ^ 2 := by
      have hle : beta * (Real.log n) ^ 2 ≤ 1 * (Real.log n) ^ 2 :=
        mul_le_mul_of_nonneg_right hbeta_lt1.le (sq_nonneg _)
      linarith only [hbeta_ln, hle]
    nlinarith only [hsq, hlogn_pos]
  have hgrowth : K_const * (Real.log n) ^ (C + 2) < lam ^ (s / 6) := by
    have ha0s : 0 ≤ a0 * s := by positivity
    have hexp_eq : lam ^ (s / 6) = Real.exp (a0 * s) := by
      rw [Real.rpow_def_of_pos (by linarith : 0 < lam)]
      dsimp only [a0]; congr 1; ring
    rw [hexp_eq]
    have htaylor := pow_div_factorial_le_exp ha0s kC
    have hs_gt_B1 : B1 < s := by
      have : B1 + 1 ≤ s0 := le_trans (le_max_left _ _) (le_max_right _ _)
      linarith
    have hkC_ge : 3 * (C + 2) + 1 ≤ (kC : ℝ) := by
      have : (Nat.ceil (3 * (C + 2)) : ℝ) ≥ 3 * (C + 2) := Nat.le_ceil _
      push_cast [kC]; linarith
    have hlog_pow : (Real.log n) ^ (C + 2) ≤ M_log ^ (kC : ℕ) * s ^ (kC - 1) := by
      have h1 : Real.log n ≤ M_log * s ^ 3 := by
        rw [hlogn_eq]; exact mul_le_mul_of_nonneg_right hlogr_le (by positivity)
      have h2 : (Real.log n) ^ (C + 2) ≤ (M_log * s ^ 3) ^ (C + 2) :=
        Real.rpow_le_rpow hlogn_pos.le h1 (by linarith)
      rw [Real.mul_rpow (by positivity) (by positivity)] at h2
      have hMpow : M_log ^ (C + 2) ≤ M_log ^ (kC : ℕ) := by
        rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le hMlog1 (by linarith)
      have hspow : (s ^ 3) ^ (C + 2) ≤ s ^ (kC - 1) := by
        rw [← Real.rpow_natCast s 3, ← Real.rpow_mul hspos.le, ← Real.rpow_natCast s (kC - 1)]
        refine Real.rpow_le_rpow_of_exponent_le (by linarith) ?_
        have hk1 : ((kC - 1 : ℕ) : ℝ) = (kC : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega : 1 ≤ kC), Nat.cast_one]
        rw [hk1]; push_cast; linarith
      calc (Real.log n) ^ (C + 2)
          ≤ M_log ^ (C + 2) * (s ^ 3) ^ (C + 2) := h2
        _ ≤ M_log ^ (kC : ℕ) * s ^ (kC - 1) :=
            mul_le_mul hMpow hspow (by positivity) (by positivity)
    have hB1_ge : K_const * (kC.factorial : ℝ) * M_log ^ (kC : ℕ) / a0 ^ kC ≤ B1 :=
      le_max_right _ _
    have hstrict : K_const * (M_log ^ (kC : ℕ) * s ^ (kC - 1)) <
        (a0 * s) ^ kC / (kC.factorial : ℝ) := by
      have hfac_pos : (0 : ℝ) < (kC.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos kC
      have ha0_pow : 0 < a0 ^ kC := by positivity
      have hs_pow : s ^ kC = s * s ^ (kC - 1) := by
        have hkpos : 1 ≤ kC := by omega
        conv_lhs => rw [← Nat.sub_add_cancel hkpos, pow_succ']
      rw [mul_pow, hs_pow, lt_div_iff₀ hfac_pos]
      have h1 : K_const * (kC.factorial : ℝ) * M_log ^ (kC : ℕ) < a0 ^ kC * s := by
        have hlt : K_const * (kC.factorial : ℝ) * M_log ^ (kC : ℕ) / a0 ^ kC < s :=
          lt_of_le_of_lt hB1_ge hs_gt_B1
        have hmul := (div_lt_iff₀ ha0_pow).mp hlt
        linarith
      have h2 := mul_lt_mul_of_pos_right h1 (pow_pos hspos (kC - 1))
      linarith
    have h3 : K_const * (Real.log n) ^ (C + 2) ≤
        K_const * (M_log ^ (kC : ℕ) * s ^ (kC - 1)) :=
      mul_le_mul_of_nonneg_left hlog_pow hKpos.le
    linarith
  by_cases hcase1 : lam ^ (s / 6) ≤ phi G Finset.univ
  · have hgiak := giakkoupis_fixProb_lower G hconn hW2 hr h hh
    have hpow_le : (Real.log n) ^ C ≤ (Real.log n) ^ (C + 2) :=
      Real.rpow_le_rpow_of_exponent_le hlogn_ge1 (by linarith)
    have hcoef : 2 * r / (r - 1) ≤ K_const := by
      dsimp only [K_const]
      exact div_le_div_of_nonneg_right (by linarith) (by linarith)
    have hnum : (Real.log n) ^ C < (r - 1) / (2 * r) * phi G Finset.univ := by
      have h1 : 2 * r / (r - 1) * (Real.log n) ^ C < lam ^ (s / 6) := by
        calc 2 * r / (r - 1) * (Real.log n) ^ C
            ≤ K_const * (Real.log n) ^ C := mul_le_mul_of_nonneg_right hcoef (by positivity)
          _ ≤ K_const * (Real.log n) ^ (C + 2) := mul_le_mul_of_nonneg_left hpow_le hKpos.le
          _ < lam ^ (s / 6) := hgrowth
      have h2 : 2 * r / (r - 1) * (Real.log n) ^ C < phi G Finset.univ := lt_of_lt_of_le h1 hcase1
      have h3 := mul_lt_mul_of_pos_left h2 (by positivity : 0 < (r - 1) / (2 * r))
      have heq : (r - 1) / (2 * r) * (2 * r / (r - 1) * (Real.log n) ^ C) = (Real.log n) ^ C := by
        field_simp [(by linarith : (r - 1) ≠ 0), hrpos.ne']
      linarith
    calc Real.log n ^ C / n
        < ((r - 1) / (2 * r) * phi G Finset.univ) / n := div_lt_div_of_pos_right hnum hnpos
      _ ≤ fixProb h := hgiak
  · push Not at hcase1
    have hB2_lt : B2 < s := by
      have : B2 + 1 ≤ s0 := le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
        (le_max_right _ _))
      linarith
    have hCd_sq : 10000 * C_d ^ 2 ≤ s :=
      le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
        (le_trans (le_max_right _ _) (le_max_right _ _)))) hs_ge_s0
    exact main_lower_case2 G hconn hW2 r C hr h hh K_const M_log B2 K_lam C_d s
      rfl rfl hKlam_ge8 hCd1 (le_max_right _ _) hlogr_le hs_ge100 hB2_lt (le_max_right _ _)
      hCd_sq hlogn_eq hbeta_ln hlogn_ge1 hgrowth hcase1

end MainProof

end CsJCb0028Lower

theorem BR.solution : Boundless.Problems.Curated.MoranStrongestSuppressor.Lower :=
  CsJCb0028Lower.main_lower
