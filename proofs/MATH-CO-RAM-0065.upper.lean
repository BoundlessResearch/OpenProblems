import Boundless.Problems.Curated.ErdosMoserTournamentRamsey
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Card

namespace MATH_CO_RAM_0065_Upper

open Boundless.Problems.Curated.ErdosMoserTournamentRamsey

private lemma hasTT_finset {n : ℕ} (t : Fin n → Fin n → Bool) (ht : IsTournament t) :
    ∀ m : ℕ, ∀ S : Finset (Fin n), 2 ^ m ≤ S.card →
      ∃ f : Fin (m + 1) → Fin n,
        (∀ a, f a ∈ S) ∧ Function.Injective f ∧ ∀ a b, a < b → t (f a) (f b) = true
  | 0, S, hS => by
      have hne : S.Nonempty := Finset.card_pos.mp (by omega)
      rcases hne with ⟨v, hv⟩
      refine ⟨fun _ => v, fun _ => hv, fun a b _ => Fin.ext (by omega), fun a b hab => ?_⟩
      exact absurd (Fin.lt_def.mp hab) (by omega)
  | m + 1, S, hS => by
      have hne : S.Nonempty := Finset.card_pos.mp (by
        have hpow : 1 ≤ 2 ^ (m + 1) := Nat.one_le_pow (m + 1) 2 (by omega)
        omega)
      rcases hne with ⟨v, hv⟩
      let S' : Finset (Fin n) := S.erase v
      have hS'_card : S'.card = S.card - 1 := Finset.card_erase_of_mem hv
      let Sout : Finset (Fin n) := S'.filter (fun u => t v u = true)
      let Sin : Finset (Fin n) := S'.filter (fun u => ¬ (t v u = true))
      have hdisj : Disjoint Sout Sin :=
        Finset.disjoint_filter.mpr (fun _ _ h1 h2 => h2 h1)
      have hunion : Sout ∪ Sin = S' :=
        Finset.filter_union_filter_not_eq (fun u => t v u = true) S'
      have hpart : Sout.card + Sin.card = S'.card := by
        rw [← Finset.card_union_of_disjoint hdisj, hunion]
      have hpow_step : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
      have hcases : 2 ^ m ≤ Sout.card ∨ 2 ^ m ≤ Sin.card := by omega
      rcases hcases with hout | hin
      · rcases hasTT_finset t ht m Sout hout with ⟨g, hg_mem, hg_inj, hg_arc⟩
        refine ⟨Fin.cons v g, ?_, ?_, ?_⟩
        · intro a
          refine Fin.cases hv (fun i => ?_) a
          exact Finset.erase_subset v S (Finset.filter_subset _ S' (hg_mem i))
        · intro a b
          induction a using Fin.cases with
          | zero =>
            induction b using Fin.cases with
            | zero => intro _; rfl
            | succ j =>
              intro hab
              exfalso
              simp only [Fin.cons_zero, Fin.cons_succ] at hab
              have hmem : g j ∈ S.erase v := Finset.filter_subset _ S' (hg_mem j)
              exact (Finset.mem_erase.mp hmem).1 hab.symm
          | succ i =>
            induction b using Fin.cases with
            | zero =>
              intro hab
              exfalso
              simp only [Fin.cons_zero, Fin.cons_succ] at hab
              have hmem : g i ∈ S.erase v := Finset.filter_subset _ S' (hg_mem i)
              exact (Finset.mem_erase.mp hmem).1 hab
            | succ j =>
              intro hab
              simp only [Fin.cons_succ] at hab
              exact congrArg Fin.succ (hg_inj hab)
        · intro a b
          induction a using Fin.cases with
          | zero =>
            induction b using Fin.cases with
            | zero => intro hab; exact absurd hab (lt_irrefl _)
            | succ j =>
              intro _
              simp only [Fin.cons_zero, Fin.cons_succ]
              exact (Finset.mem_filter.mp (hg_mem j)).2
          | succ i =>
            induction b using Fin.cases with
            | zero => intro hab; exact absurd hab (not_lt_of_ge (Fin.zero_le i.succ))
            | succ j =>
              intro hab
              simp only [Fin.cons_succ]
              exact hg_arc i j (Fin.succ_lt_succ_iff.mp hab)
      · rcases hasTT_finset t ht m Sin hin with ⟨g, hg_mem, hg_inj, hg_arc⟩
        refine ⟨Fin.snoc g v, ?_, ?_, ?_⟩
        · intro a
          induction a using Fin.lastCases with
          | last => simpa only [Fin.snoc_last] using hv
          | cast i =>
            simp only [Fin.snoc_castSucc]
            exact Finset.erase_subset v S (Finset.filter_subset _ S' (hg_mem i))
        · intro a b
          induction a using Fin.lastCases with
          | last =>
            induction b using Fin.lastCases with
            | last => intro _; rfl
            | cast j =>
              intro hab
              exfalso
              simp only [Fin.snoc_last, Fin.snoc_castSucc] at hab
              have hmem : g j ∈ S.erase v := Finset.filter_subset _ S' (hg_mem j)
              exact (Finset.mem_erase.mp hmem).1 hab.symm
          | cast i =>
            induction b using Fin.lastCases with
            | last =>
              intro hab
              exfalso
              simp only [Fin.snoc_castSucc, Fin.snoc_last] at hab
              have hmem : g i ∈ S.erase v := Finset.filter_subset _ S' (hg_mem i)
              exact (Finset.mem_erase.mp hmem).1 hab
            | cast j =>
              intro hab
              simp only [Fin.snoc_castSucc] at hab
              exact congrArg Fin.castSucc (hg_inj hab)
        · intro a b
          induction a using Fin.lastCases with
          | last =>
            intro hab
            exact absurd hab (not_lt_of_ge (Fin.le_last b))
          | cast i =>
            induction b using Fin.lastCases with
            | last =>
              intro _
              simp only [Fin.snoc_castSucc, Fin.snoc_last]
              have hmem_filt := Finset.mem_filter.mp (hg_mem i)
              have hne_v : g i ≠ v := (Finset.mem_erase.mp hmem_filt.1).1
              have hnot : t v (g i) = false := Bool.eq_false_iff.mpr hmem_filt.2
              rw [ht (g i) v hne_v, hnot]
              rfl
            | cast j =>
              intro hab
              simp only [Fin.snoc_castSucc]
              exact hg_arc i j (Fin.castSucc_lt_castSucc_iff.mp hab)

/-- Erdos-Moser upper bound: every tournament on 2^(k-1) vertices contains a transitive
subtournament of size k. -/
private theorem solution_proof : Boundless.Problems.Curated.ErdosMoserTournamentRamsey.Upper := by
  intro k hk
  have hhas : HasTT (2 ^ (k - 1)) k := by
    intro t ht
    have hk_eq : (k - 1) + 1 = k := Nat.sub_add_cancel hk
    have hcard : 2 ^ (k - 1) ≤ (Finset.univ : Finset (Fin (2 ^ (k - 1)))).card := by
      simp
    rcases hasTT_finset t ht (k - 1) Finset.univ hcard with ⟨f, _, hf_inj, hf_arc⟩
    refine ⟨fun i => f (Fin.cast hk_eq.symm i), ?_, ?_⟩
    · intro a b hab
      exact Fin.cast_injective hk_eq.symm (hf_inj hab)
    · intro a b hab
      exact hf_arc (Fin.cast hk_eq.symm a) (Fin.cast hk_eq.symm b) hab
  exact Nat.sInf_le hhas

end MATH_CO_RAM_0065_Upper

theorem BR.solution : Boundless.Problems.Curated.ErdosMoserTournamentRamsey.Upper :=
  MATH_CO_RAM_0065_Upper.solution_proof
