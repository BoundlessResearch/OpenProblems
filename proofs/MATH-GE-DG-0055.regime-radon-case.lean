import Boundless.Problems.Curated.SierksmaTverbergCount
import Mathlib.Analysis.Convex.Radon
import Mathlib.LinearAlgebra.Dimension.Free

open Boundless.Problems.Curated.SierksmaTverbergCount

private lemma radon_two_labellings {N d : ℕ} (hN : N = d + 2)
    (x : Fin N → (Fin d → ℝ)) : 2 ≤ numLabellings 2 x := by
  classical
  have hnotind : ¬ AffineIndependent ℝ x := by
    rw [← finrank_vectorSpan_le_iff_not_affineIndependent ℝ x (n := d)]
    · have hle : Module.finrank ℝ (vectorSpan ℝ (Set.range x)) ≤
          Module.finrank ℝ (Fin d → ℝ) := Submodule.finrank_le _
      simpa [Module.finrank_fin_fun] using hle
    · simp [hN]
  obtain ⟨I, y, hyI, hyIc⟩ := Convex.radon_partition hnotind
  let f : Fin N → Fin 2 := fun i => if i ∈ I then 0 else 1
  let g : Fin N → Fin 2 := fun i => if i ∈ I then 1 else 0
  have hf : IsTverberg x f := by
    refine ⟨y, fun j => ?_⟩
    fin_cases j
    · have hset : {i : Fin N | f i = 0} = I := by
        ext i
        by_cases hi : i ∈ I <;> simp [f, hi]
      simpa [hset] using hyI
    · have hset : {i : Fin N | f i = 1} = Iᶜ := by
        ext i
        by_cases hi : i ∈ I <;> simp [f, hi]
      simpa [hset] using hyIc
  have hg : IsTverberg x g := by
    refine ⟨y, fun j => ?_⟩
    fin_cases j
    · have hset : {i : Fin N | g i = 0} = Iᶜ := by
        ext i
        by_cases hi : i ∈ I <;> simp [g, hi]
      simpa [hset] using hyIc
    · have hset : {i : Fin N | g i = 1} = I := by
        ext i
        by_cases hi : i ∈ I <;> simp [g, hi]
      simpa [hset] using hyI
  have hne : f ≠ g := by
    intro hfg
    have h0 : 0 < N := by omega
    have hval := congrArg (fun h => h ⟨0, h0⟩) hfg
    by_cases hmem : (⟨0, h0⟩ : Fin N) ∈ I
    · simp [f, g, hmem] at hval
    · simp [f, g, hmem] at hval
  have hsub : ({f, g} : Finset (Fin N → Fin 2)) ⊆
      Finset.univ.filter (fun h : Fin N → Fin 2 => IsTverberg x h) := by
    intro h hh
    simp only [Finset.mem_insert, Finset.mem_singleton] at hh
    rcases hh with rfl | rfl
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hg⟩
  have hcard : ({f, g} : Finset (Fin N → Fin 2)).card = 2 := Finset.card_pair hne
  have hle := Finset.card_le_card hsub
  rw [hcard] at hle
  simpa [numLabellings] using hle

theorem BR.solution : Boundless.Problems.Curated.SierksmaTverbergCount.RadonCase := by
  intro d x
  have hfact : Nat.factorial 2 * (Nat.factorial (2 - 1)) ^ d = 2 := by simp
  rw [hfact]
  exact radon_two_labellings (by omega) x
