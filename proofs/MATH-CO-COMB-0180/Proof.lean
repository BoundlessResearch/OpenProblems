import Boundless.Problems.Curated.DoInfinitelyManyConnectedGraphsSatisfyCh
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Zify
import Mathlib.Tactic.Tauto

/-!
Proof of MATH-CO-COMB-0180 (FM480, Conjecture (i) of Lau-Shiu-Premalatha-Zhang-Nalliah,
arXiv:2208.14707):
For every N, take n = max 3 N, m = 3, G = K_n (top on Fin n), H = K_3 (top on Fin 3).
Then G[H] = K_{3n} (top on Fin n x Fin 3), both G and H are connected with >= 3 vertices,
chromaticNum K_k = k, and localAntimagicChi K_k = k for all k >= 3 via the lexicographic
edge numbering f(i, j) = i * (2 * k - i - 3) / 2 + j for 0 <= i < j < k.
-/

namespace MathCoComb0180Proof

open Boundless.Problems.Curated.LocalAntimagicLexicographic
open Finset

private def lexRank (k i j : ℕ) : ℕ :=
  i * (2 * k - i - 3) / 2 + j

private lemma two_mul_lexRank {k i j : ℕ} (hi : i < j) (hj : j < k) :
    2 * lexRank k i j = i * (2 * k - i - 3) + 2 * j := by
  unfold lexRank
  have hdiv : 2 ∣ i * (2 * k - i - 3) := by
    rcases Nat.even_or_odd i with ⟨t, ht⟩ | ⟨t, ht⟩
    · refine ⟨t * (2 * k - i - 3), ?_⟩
      rw [ht]
      ring
    · have hsub : 2 * k - i - 3 = 2 * (k - t - 2) := by omega
      refine ⟨i * (k - t - 2), ?_⟩
      rw [hsub]
      ring
  rcases hdiv with ⟨q, hq⟩
  rw [hq, Nat.mul_div_cancel_left q (by omega)]
  ring

private lemma lexRank_lt_lexRank {k i₁ j₁ i₂ j₂ : ℕ}
    (h1 : i₁ < j₁) (hj1 : j₁ < k) (h2 : i₂ < j₂) (hj2 : j₂ < k)
    (hlex : i₁ < i₂ ∨ (i₁ = i₂ ∧ j₁ < j₂)) :
    lexRank k i₁ j₁ < lexRank k i₂ j₂ := by
  have e1 := two_mul_lexRank h1 hj1
  have e2 := two_mul_lexRank h2 hj2
  rcases hlex with hilt | ⟨rfl, hjlt⟩
  · have hbound : i₁ * (2 * k - i₁ - 3) + 2 * j₁ < i₂ * (2 * k - i₂ - 3) + 2 * j₂ := by
      have hstep : (i₁ + 1) * (2 * k - (i₁ + 1) - 3) + 2 * (i₁ + 2) =
          i₁ * (2 * k - i₁ - 3) + 2 * k := by
        rw [Nat.sub_sub, Nat.sub_sub]
        zify [show i₁ + 1 + 3 ≤ 2 * k by omega, show i₁ + 3 ≤ 2 * k by omega]
        ring
      have hmono : ∀ a b : ℕ, a ≤ b → b + 1 < k →
          a * (2 * k - a - 3) + 2 * (a + 1) ≤ b * (2 * k - b - 3) + 2 * (b + 1) := by
        intro a b hab hbk
        induction hab with
        | refl => exact le_refl _
        | @step m hm ih =>
          have hmk : m + 1 < k := by omega
          have hnext : m * (2 * k - m - 3) + 2 * (m + 1) ≤
              (m + 1) * (2 * k - (m + 1) - 3) + 2 * (m + 2) := by
            rw [Nat.sub_sub, Nat.sub_sub]
            zify [show m + 1 + 3 ≤ 2 * k by omega, show m + 3 ≤ 2 * k by omega]
            nlinarith
          exact le_trans (ih hmk) hnext
      have h12 : i₁ + 1 ≤ i₂ := hilt
      have hmono' := hmono (i₁ + 1) i₂ h12 (by omega)
      have hj1le : 2 * j₁ < 2 * k := by omega
      have hj2ge : 2 * (i₂ + 1) ≤ 2 * j₂ := by omega
      omega
    omega
  · omega

private lemma lexRank_ge_one {k i j : ℕ} (h : i < j) : 1 ≤ lexRank k i j := by
  unfold lexRank
  omega

private lemma lexRank_le_max {k i j : ℕ} (h : i < j) (hj : j < k) :
    lexRank k i j ≤ k * (k - 1) / 2 := by
  have e1 := two_mul_lexRank h hj
  have hle : i * (2 * k - i - 3) + 2 * j ≤ k * (k - 1) := by
    have hdiff : i * (2 * k - i - 3) + 2 * j ≤ i * (2 * k - i - 3) + 2 * (k - 1) := by omega
    have htop : i * (2 * k - i - 3) + 2 * (k - 1) ≤ k * (k - 1) := by
      rw [Nat.sub_sub]
      zify [show i + 3 ≤ 2 * k by omega, show 1 ≤ k by omega]
      nlinarith
    omega
  have heven : Even (k * (k - 1)) := Nat.even_mul_pred_self k
  rcases heven with ⟨q, hq⟩
  omega

private def sym2Lex (k : ℕ) : Sym2 (Fin k) → ℕ :=
  Sym2.lift ⟨fun a b => lexRank k (min a.val b.val) (max a.val b.val), by
    intro a b
    simp only [min_comm, max_comm]⟩

private lemma sym2Lex_mk {k : ℕ} (a b : Fin k) :
    sym2Lex k s(a, b) = lexRank k (min a.val b.val) (max a.val b.val) := rfl

private lemma top_edgeFinset_card {V : Type} [Fintype V] [DecidableEq V] :
    ((⊤ : SimpleGraph V).edgeFinset).card = Fintype.card V * (Fintype.card V - 1) / 2 := by
  have h1 : ((⊤ : SimpleGraph V).edgeFinset).card = (Fintype.card V).choose 2 := by
    rw [SimpleGraph.card_edgeFinset_top_eq_card_choose_two]
  rw [h1, Nat.choose_two_right]

private lemma top_chromaticNum {V : Type} [Fintype V] :
    chromaticNum (⊤ : SimpleGraph V) = Fintype.card V := by
  unfold chromaticNum
  apply le_antisymm
  · apply Nat.sInf_le
    refine ⟨Fintype.equivFin V, fun u v huv => ?_⟩
    exact fun h => huv ((Fintype.equivFin V).injective h)
  · apply le_csInf
    · exact ⟨Fintype.card V, Fintype.equivFin V, fun u v huv h =>
        huv ((Fintype.equivFin V).injective h)⟩
    · rintro k ⟨c, hc⟩
      have hinj : Function.Injective c := by
        intro u v huv
        by_contra hne
        exact hc u v hne huv
      have hcard := Fintype.card_le_of_injective c hinj
      simpa using hcard

private lemma top_has_localAntimagicLabeling {V : Type} [Fintype V] [DecidableEq V]
    (hk : 3 ≤ Fintype.card V) :
    ∃ f : Sym2 V → ℕ, IsLocalAntimagicLabeling (⊤ : SimpleGraph V) f := by
  set k := Fintype.card V
  let e : V ≃ Fin k := Fintype.equivFin V
  let f : Sym2 V → ℕ := fun x => sym2Lex k (Sym2.map e x)
  refine ⟨f, ?_, ?_, ?_⟩
  · intro x hx
    rw [top_edgeFinset_card]
    induction x using Sym2.ind with
    | _ u v =>
      have huv : u ≠ v := by
        simpa [SimpleGraph.mem_edgeFinset] using hx
      have hene : e u ≠ e v := fun h => huv (e.injective h)
      have hvalne : (e u).val ≠ (e v).val := fun h => hene (Fin.ext h)
      have hlt : min (e u).val (e v).val < max (e u).val (e v).val := by omega
      have hmax : max (e u).val (e v).val < k := by omega
      change 1 ≤ sym2Lex k s(e u, e v) ∧ sym2Lex k s(e u, e v) ≤ k * (k - 1) / 2
      rw [sym2Lex_mk]
      exact ⟨lexRank_ge_one hlt, lexRank_le_max hlt hmax⟩
  · intro x₁ hx₁ x₂ hx₂ hfeq
    induction x₁ using Sym2.ind with
    | _ u₁ v₁ =>
      induction x₂ using Sym2.ind with
      | _ u₂ v₂ =>
        have hne1 : (e u₁).val ≠ (e v₁).val := by
          have : u₁ ≠ v₁ := by simpa [SimpleGraph.mem_edgeFinset] using hx₁
          exact fun h => this (e.injective (Fin.ext h))
        have hne2 : (e u₂).val ≠ (e v₂).val := by
          have : u₂ ≠ v₂ := by simpa [SimpleGraph.mem_edgeFinset] using hx₂
          exact fun h => this (e.injective (Fin.ext h))
        change sym2Lex k s(e u₁, e v₁) = sym2Lex k s(e u₂, e v₂) at hfeq
        rw [sym2Lex_mk, sym2Lex_mk] at hfeq
        set a₁ := min (e u₁).val (e v₁).val
        set b₁ := max (e u₁).val (e v₁).val
        set a₂ := min (e u₂).val (e v₂).val
        set b₂ := max (e u₂).val (e v₂).val
        have hab1 : a₁ < b₁ := by omega
        have hb1 : b₁ < k := by omega
        have hab2 : a₂ < b₂ := by omega
        have hb2 : b₂ < k := by omega
        have haeq : a₁ = a₂ := by
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · exact ne_of_lt (lexRank_lt_lexRank hab1 hb1 hab2 hb2 (Or.inl hlt)) hfeq
          · exact ne_of_gt (lexRank_lt_lexRank hab2 hb2 hab1 hb1 (Or.inl hgt)) hfeq
        have hbeq : b₁ = b₂ := by
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · exact ne_of_lt (lexRank_lt_lexRank hab1 hb1 hab2 hb2 (Or.inr ⟨haeq, hlt⟩)) hfeq
          · exact ne_of_gt (lexRank_lt_lexRank hab2 hb2 hab1 hb1 (Or.inr ⟨haeq.symm, hgt⟩)) hfeq
        have hpair : (e u₁ = e u₂ ∧ e v₁ = e v₂) ∨ (e u₁ = e v₂ ∧ e v₁ = e u₂) := by
          by_cases h1 : (e u₁).val ≤ (e v₁).val <;> by_cases h2 : (e u₂).val ≤ (e v₂).val
          · left; constructor <;> apply Fin.ext <;> omega
          · right; constructor <;> apply Fin.ext <;> omega
          · right; constructor <;> apply Fin.ext <;> omega
          · left; constructor <;> apply Fin.ext <;> omega
        rcases hpair with ⟨hu, hv⟩ | ⟨hu, hv⟩
        · rw [e.injective hu, e.injective hv]
        · rw [e.injective hu, e.injective hv, Sym2.eq_swap]
  · intro u v huv
    have hsum_eq : ∀ w : V,
        (((⊤ : SimpleGraph V).edgeFinset).filter (fun x => w ∈ x)).sum f =
        (Finset.univ.erase w).sum (fun z => f s(w, z)) := by
      intro w
      symm
      apply Finset.sum_nbij (fun z => s(w, z))
      · intro z hz
        have hzw : z ≠ w := (Finset.mem_erase.mp hz).1
        rw [Finset.mem_filter, SimpleGraph.mem_edgeFinset]
        exact ⟨hzw.symm, Sym2.mem_mk_left w z⟩
      · intro z₁ _ z₂ _ hEq
        have hmem := Sym2.eq_iff.mp hEq
        rcases hmem with ⟨_, h⟩ | ⟨h1, h2⟩
        · exact h
        · exact h2.trans h1
      · intro x hx
        rw [Finset.mem_coe, Finset.mem_filter, SimpleGraph.mem_edgeFinset] at hx
        induction x using Sym2.ind with
        | _ a b =>
          rcases Sym2.mem_iff.mp hx.2 with rfl | rfl
          · exact ⟨b, Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨Ne.symm hx.1, Finset.mem_univ b⟩), rfl⟩
          · exact ⟨a, Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hx.1, Finset.mem_univ a⟩), Sym2.eq_swap⟩
      · intro _ _; rfl
    rw [hsum_eq u, hsum_eq v]
    have hlt_aux : ∀ a b : V, (e a).val < (e b).val →
        (Finset.univ.erase a).sum (fun z => f s(a, z)) <
        (Finset.univ.erase b).sum (fun z => f s(b, z)) := by
      intro a b hab
      have hne : a ≠ b := fun h => by subst h; omega
      let R : Finset V := (Finset.univ.erase a).erase b
      have hb_in : b ∈ Finset.univ.erase a := Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ b⟩
      have ha_in : a ∈ Finset.univ.erase b := Finset.mem_erase.mpr ⟨hne, Finset.mem_univ a⟩
      have hR_eq : (Finset.univ.erase b).erase a = R := Finset.erase_right_comm
      rw [← Finset.add_sum_erase _ _ hb_in, ← Finset.add_sum_erase _ _ ha_in, hR_eq]
      have hsym : f s(a, b) = f s(b, a) := by
        change sym2Lex k s(e a, e b) = sym2Lex k s(e b, e a)
        rw [Sym2.eq_swap]
      rw [hsym]
      have hR_nonempty : R.Nonempty := by
        have hcardR : R.card = k - 2 := by
          rw [Finset.card_erase_of_mem hb_in, Finset.card_erase_of_mem (Finset.mem_univ a),
            Finset.card_univ]
          omega
        exact Finset.card_pos.mp (by omega)
      have hR_lt : R.sum (fun z => f s(a, z)) < R.sum (fun z => f s(b, z)) := by
        apply Finset.sum_lt_sum_of_nonempty hR_nonempty
        intro z hz
        have hzb : z ≠ b := (Finset.mem_erase.mp hz).1
        have hza : z ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hz).2).1
        have ez_ne_a : (e z).val ≠ (e a).val := fun h => hza (e.injective (Fin.ext h))
        have ez_ne_b : (e z).val ≠ (e b).val := fun h => hzb (e.injective (Fin.ext h))
        change sym2Lex k s(e a, e z) < sym2Lex k s(e b, e z)
        rw [sym2Lex_mk, sym2Lex_mk]
        apply lexRank_lt_lexRank (by omega) (by omega) (by omega) (by omega)
        by_cases h1 : (e z).val < (e a).val
        · right; constructor <;> omega
        · left; omega
      change f s(b, a) + R.sum (fun z => f s(a, z)) < f s(b, a) + R.sum (fun z => f s(b, z))
      exact Nat.add_lt_add_left hR_lt _
    have hvalne : (e u).val ≠ (e v).val := fun h => huv (e.injective (Fin.ext h))
    rcases lt_or_gt_of_ne hvalne with hlt | hgt
    · exact ne_of_lt (hlt_aux u v hlt)
    · exact ne_of_gt (hlt_aux v u hgt)

private lemma top_localAntimagicChi {V : Type} [Fintype V] [DecidableEq V]
    (hk : 3 ≤ Fintype.card V) :
    localAntimagicChi (⊤ : SimpleGraph V) = Fintype.card V := by
  unfold localAntimagicChi
  have hmem : ∀ f : Sym2 V → ℕ, IsLocalAntimagicLabeling (⊤ : SimpleGraph V) f →
      ((Finset.univ : Finset V).image
        (fun v => (((⊤ : SimpleGraph V).edgeFinset).filter (fun e => v ∈ e)).sum f)).card =
      Fintype.card V := by
    intro f hf
    rw [Finset.card_image_of_injective]
    · exact Finset.card_univ
    · intro u v huv
      by_contra hne
      exact hf.2.2 u v hne huv
  rcases top_has_localAntimagicLabeling (V := V) hk with ⟨f0, hf0⟩
  apply le_antisymm
  · exact Nat.sInf_le ⟨f0, hf0, hmem f0 hf0⟩
  · refine le_csInf ⟨Fintype.card V, ⟨f0, hf0, hmem f0 hf0⟩⟩ ?_
    rintro m ⟨f, hf, hm⟩
    rw [← hm, hmem f hf]

private lemma lexProd_top_top {n m : ℕ} :
    lexProdGraph (⊤ : SimpleGraph (Fin n)) (⊤ : SimpleGraph (Fin m)) =
      (⊤ : SimpleGraph (Fin n × Fin m)) := by
  ext x y
  simp only [lexProdGraph, SimpleGraph.top_adj, ne_eq, Prod.ext_iff, not_and]
  tauto

private lemma top_connected {n : ℕ} (hn : 0 < n) :
    (⊤ : SimpleGraph (Fin n)).Connected := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  refine ⟨fun u v => ?_⟩
  by_cases h : u = v
  · subst h; exact SimpleGraph.Reachable.refl u
  · exact SimpleGraph.Adj.reachable h

end MathCoComb0180Proof

theorem BR.solution :
    Boundless.Problems.Curated.LocalAntimagicLexicographic.Goal := by
  intro N
  let n : ℕ := max 3 N
  refine ⟨n, 3, (⊤ : SimpleGraph (Fin n)), (⊤ : SimpleGraph (Fin 3)),
    inferInstance, inferInstance, by omega, by omega, by omega,
    MathCoComb0180Proof.top_connected (by omega),
    MathCoComb0180Proof.top_connected (by omega), ?_⟩
  have hchi_G :
      Boundless.Problems.Curated.LocalAntimagicLexicographic.localAntimagicChi
        (⊤ : SimpleGraph (Fin n)) = n := by
    simpa using MathCoComb0180Proof.top_localAntimagicChi (V := Fin n) (by simp; omega)
  have hchi_H :
      Boundless.Problems.Curated.LocalAntimagicLexicographic.localAntimagicChi
        (⊤ : SimpleGraph (Fin 3)) = 3 := by
    simpa using MathCoComb0180Proof.top_localAntimagicChi (V := Fin 3) (by simp)
  have hchrom_G :
      Boundless.Problems.Curated.LocalAntimagicLexicographic.chromaticNum
        (⊤ : SimpleGraph (Fin n)) = n := by
    simpa using MathCoComb0180Proof.top_chromaticNum (V := Fin n)
  have hchrom_H :
      Boundless.Problems.Curated.LocalAntimagicLexicographic.chromaticNum
        (⊤ : SimpleGraph (Fin 3)) = 3 := by
    simpa using MathCoComb0180Proof.top_chromaticNum (V := Fin 3)
  rw [hchi_G, hchi_H, hchrom_G, hchrom_H]
  refine ⟨?_, rfl⟩
  convert MathCoComb0180Proof.top_localAntimagicChi (V := Fin n × Fin 3) (by simp; omega)
  · exact MathCoComb0180Proof.lexProd_top_top
  · simp
