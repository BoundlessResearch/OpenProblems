import Boundless.Problems.Zip.MsrSubpacketization
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.FreeAndStrongRankCondition
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Finset
open Boundless.Problems.Zip.MsrSubpacketization

private lemma finrank_sum_le_of_iInf_eq_bot {F : Type*} [Field F] {V : Type*} [AddCommGroup V]
    [Module F V] [FiniteDimensional F V] :
    ∀ (s : ℕ) (U : Fin s → Submodule F V), 2 ≤ s → (⨅ i, U i) = ⊥ →
      ∑ i, Module.finrank F (U i) ≤ (s - 1) * Module.finrank F (⨆ i, U i : Submodule F V) := by
  intro s
  induction s with
  | zero => intro _ hs; omega
  | succ n ih =>
    intro U hs hbot
    by_cases hn : n = 1
    · subst hn
      have h01 : U 0 ⊓ U 1 = ⊥ := by
        rw [← hbot]
        apply le_antisymm
        · refine le_iInf fun i => ?_
          fin_cases i
          · exact inf_le_left
          · exact inf_le_right
        · exact le_inf (iInf_le U 0) (iInf_le U 1)
      have hsup : (⨆ i : Fin 2, U i) = U 0 ⊔ U 1 := by
        apply le_antisymm
        · refine iSup_le fun i => ?_
          fin_cases i
          · exact le_sup_left
          · exact le_sup_right
        · exact sup_le (le_iSup U 0) (le_iSup U 1)
      have hsum : ∑ i : Fin 2, Module.finrank F (U i) =
          Module.finrank F (U 0) + Module.finrank F (U 1) := by
        simp [Fin.sum_univ_two]
      have hpie := Submodule.finrank_sup_add_finrank_inf_eq (U 0) (U 1)
      rw [h01, finrank_bot, add_zero] at hpie
      rw [hsum, hsup]
      omega
    · have hn2 : 2 ≤ n := by omega
      let U' : Fin n → Submodule F V := fun i =>
        if h : i.val = 0 then U 0 ⊓ U 1 else U i.succ
      have hU'0 : U' ⟨0, by omega⟩ = U 0 ⊓ U 1 := by simp [U']
      have hU'succ : ∀ j : Fin (n - 1),
          U' ⟨j.val + 1, by omega⟩ = U ⟨j.val + 2, by omega⟩ := by
        intro j
        simp [U', Fin.succ]
      have hbot' : (⨅ i : Fin n, U' i) = ⊥ := by
        rw [← hbot]
        apply le_antisymm
        · refine le_iInf fun k => ?_
          by_cases hk0 : k.val = 0
          · have hk : k = 0 := Fin.ext hk0
            subst hk
            exact le_trans (iInf_le U' ⟨0, by omega⟩) (by rw [hU'0]; exact inf_le_left)
          · by_cases hk1 : k.val = 1
            · have hk : k = 1 := by
                apply Fin.ext
                have : (1 : Fin (n + 1)).val = 1 % (n + 1) := rfl
                rw [this, Nat.mod_eq_of_lt (by omega)]
                exact hk1
              subst hk
              exact le_trans (iInf_le U' ⟨0, by omega⟩) (by rw [hU'0]; exact inf_le_right)
            · have hkl : k.val - 1 < n := by omega
              have hEq : U' ⟨k.val - 1, hkl⟩ = U k := by
                have hnz : k.val - 1 ≠ 0 := by omega
                have h1 : U' ⟨k.val - 1, hkl⟩ = U (⟨k.val - 1, hkl⟩ : Fin n).succ := by
                  simp [U', hnz]
                rw [h1]
                congr 1
                ext
                simp [Fin.succ]
                omega
              rw [← hEq]
              exact iInf_le U' ⟨k.val - 1, hkl⟩
        · refine le_iInf fun i => ?_
          by_cases hi0 : i.val = 0
          · have h1 : U' i = U 0 ⊓ U 1 := by simp [U', hi0]
            rw [h1]
            exact le_inf (iInf_le U 0) (iInf_le U 1)
          · have h1 : U' i = U i.succ := by simp [U', hi0]
            rw [h1]
            exact iInf_le U i.succ
      have hih := ih U' hn2 hbot'
      have hsup_le : (⨆ i : Fin n, U' i) ≤ (⨆ i : Fin (n + 1), U i) := by
        refine iSup_le fun i => ?_
        by_cases hi0 : i.val = 0
        · have h1 : U' i = U 0 ⊓ U 1 := by simp [U', hi0]
          rw [h1]
          exact le_trans inf_le_left (le_iSup U 0)
        · have h1 : U' i = U i.succ := by simp [U', hi0]
          rw [h1]
          exact le_iSup U i.succ
      have h01_le : U 0 ⊔ U 1 ≤ (⨆ i : Fin (n + 1), U i) :=
        sup_le (le_iSup U 0) (le_iSup U 1)
      have hdim_sup : Module.finrank F (⨆ i : Fin n, U' i : Submodule F V) ≤
          Module.finrank F (⨆ i : Fin (n + 1), U i : Submodule F V) :=
        Submodule.finrank_mono hsup_le
      have hdim_01 : Module.finrank F (U 0 ⊔ U 1 : Submodule F V) ≤
          Module.finrank F (⨆ i : Fin (n + 1), U i : Submodule F V) :=
        Submodule.finrank_mono h01_le
      have hsum_step : ∑ i : Fin (n + 1), Module.finrank F (U i) ≤
          Module.finrank F (U 0 ⊔ U 1 : Submodule F V) +
          ∑ i : Fin n, Module.finrank F (U' i) := by
        have h1 : ∑ i : Fin (n + 1), Module.finrank F (U i) =
            Module.finrank F (U 0) + Module.finrank F (U 1) +
            ∑ j : Fin (n - 1), Module.finrank F (U ⟨j.val + 2, by omega⟩) := by
          rw [Fin.sum_univ_succ]
          have h2 : ∑ j : Fin n, Module.finrank F (U j.succ) =
              Module.finrank F (U 1) +
              ∑ j : Fin (n - 1), Module.finrank F (U ⟨j.val + 2, by omega⟩) := by
            have hn_eq : n = (n - 1) + 1 := by omega
            let e : Fin ((n - 1) + 1) ≃ Fin n := finCongr hn_eq.symm
            rw [← Equiv.sum_comp e (fun j => Module.finrank F (U j.succ)), Fin.sum_univ_succ]
            have h0eq : (e 0).succ = (1 : Fin (n + 1)) := by
              apply Fin.ext
              have h1v : (1 : Fin (n + 1)).val = 1 % (n + 1) := rfl
              rw [h1v, Nat.mod_eq_of_lt (by omega)]
              rfl
            rw [h0eq]
            congr 1
          rw [h2, add_assoc]
        have h2 : ∑ i : Fin n, Module.finrank F (U' i) =
            Module.finrank F (U 0 ⊓ U 1 : Submodule F V) +
            ∑ j : Fin (n - 1), Module.finrank F (U ⟨j.val + 2, by omega⟩) := by
          have hn_eq : n = (n - 1) + 1 := by omega
          let e : Fin ((n - 1) + 1) ≃ Fin n := finCongr hn_eq.symm
          rw [← Equiv.sum_comp e (fun i => Module.finrank F (U' i)), Fin.sum_univ_succ]
          have h0e : e 0 = ⟨0, by omega⟩ := by apply Fin.ext; rfl
          rw [h0e, hU'0]
          congr 1
        have hpie := Submodule.finrank_sup_add_finrank_inf_eq (U 0) (U 1)
        omega
      have hmul : Module.finrank F (⨆ i : Fin (n + 1), U i : Submodule F V) +
          (n - 1) * Module.finrank F (⨆ i : Fin (n + 1), U i : Submodule F V) =
          n * Module.finrank F (⨆ i : Fin (n + 1), U i : Submodule F V) := by
        have : 1 + (n - 1) = n := by omega
        calc Module.finrank F (⨆ i : Fin (n + 1), U i : Submodule F V) +
            (n - 1) * Module.finrank F (⨆ i : Fin (n + 1), U i : Submodule F V)
            = (1 + (n - 1)) * Module.finrank F (⨆ i : Fin (n + 1), U i : Submodule F V) := by ring
          _ = n * Module.finrank F (⨆ i : Fin (n + 1), U i : Submodule F V) := by rw [this]
      have hmul2 : (n - 1) * Module.finrank F (⨆ i : Fin n, U' i : Submodule F V) ≤
          (n - 1) * Module.finrank F (⨆ i : Fin (n + 1), U i : Submodule F V) :=
        Nat.mul_le_mul_left (n - 1) hdim_sup
      have hsub : n + 1 - 1 = n := by omega
      rw [hsub]
      omega

private def mapSpace {F : Type*} [Field F] {W : Type*} [AddCommGroup W] [Module F W]
    (A B : Submodule F W) : Submodule F (W →ₗ[F] W) where
  carrier := {ψ | Submodule.map ψ A ≤ B}
  add_mem' := by
    intro f g hf hg y hy
    rcases hy with ⟨x, hx, rfl⟩
    exact B.add_mem (hf ⟨x, hx, rfl⟩) (hg ⟨x, hx, rfl⟩)
  zero_mem' := by
    intro y hy
    rcases hy with ⟨x, _, rfl⟩
    exact B.zero_mem
  smul_mem' := by
    intro c f hf y hy
    rcases hy with ⟨x, hx, rfl⟩
    exact B.smul_mem c (hf ⟨x, hx, rfl⟩)

private def stabSpace {F : Type*} [Field F] {W : Type*} [AddCommGroup W] [Module F W]
    {N : ℕ} (H : Fin N → Submodule F W) (t : ℕ) : Submodule F (W →ₗ[F] W) :=
  ⨅ (i : Fin N) (_ : i.val < t), mapSpace (H i) (H i)

private lemma mem_stabSpace_iff {F : Type*} [Field F] {W : Type*} [AddCommGroup W] [Module F W]
    {N : ℕ} (H : Fin N → Submodule F W) (t : ℕ) (ψ : W →ₗ[F] W) :
    ψ ∈ stabSpace H t ↔ ∀ i : Fin N, i.val < t → Submodule.map ψ (H i) ≤ H i := by
  simp [stabSpace, mapSpace]

private lemma mapSpace_inf_eq {F : Type*} [Field F] {W : Type*} [AddCommGroup W] [Module F W]
    (A B₁ B₂ : Submodule F W) :
    mapSpace A B₁ ⊓ mapSpace A B₂ = mapSpace A (B₁ ⊓ B₂) := by
  ext ψ
  simp only [Submodule.mem_inf, mapSpace, Submodule.mem_mk, AddSubmonoid.mem_mk,
    AddSubsemigroup.mem_mk, Set.mem_ofPred_eq, Submodule.map_le_iff_le_comap]
  constructor
  · intro ⟨h1, h2⟩ x hx
    exact ⟨h1 hx, h2 hx⟩
  · intro h
    exact ⟨fun x hx => (h hx).1, fun x hx => (h hx).2⟩

private lemma mapSpace_sup_le {F : Type*} [Field F] {W : Type*} [AddCommGroup W] [Module F W]
    (A B₁ B₂ : Submodule F W) :
    mapSpace A B₁ ⊔ mapSpace A B₂ ≤ mapSpace A (B₁ ⊔ B₂) := by
  refine sup_le ?_ ?_
  · intro ψ hψ y hy
    exact Submodule.mem_sup_left (hψ hy)
  · intro ψ hψ y hy
    exact Submodule.mem_sup_right (hψ hy)

private lemma finrank_stab_map_conj {F : Type*} [Field F] {W : Type*} [AddCommGroup W]
    [Module F W] [FiniteDimensional F W] {N : ℕ} (H : Fin N → Submodule F W) (t : ℕ)
    (e₁ e₂ : W ≃ₗ[F] W)
    (he₁ : ∀ i : Fin N, i.val < t → Submodule.map (e₁ : W →ₗ[F] W) (H i) = H i)
    (he₂ : ∀ i : Fin N, i.val < t → Submodule.map (e₂ : W →ₗ[F] W) (H i) = H i)
    (A B : Submodule F W) :
    Module.finrank F (stabSpace H t ⊓ mapSpace (Submodule.map (e₁ : W →ₗ[F] W) A)
        (Submodule.map (e₂ : W →ₗ[F] W) B) : Submodule F (W →ₗ[F] W)) =
    Module.finrank F (stabSpace H t ⊓ mapSpace A B : Submodule F (W →ₗ[F] W)) := by
  have he₁_symm : ∀ i : Fin N, i.val < t →
      Submodule.map (e₁.symm : W →ₗ[F] W) (H i) = H i := by
    intro i hi
    have h := congrArg (Submodule.map (e₁.symm : W →ₗ[F] W)) (he₁ i hi)
    rw [← Submodule.map_comp] at h
    have hcomp : (e₁.symm : W →ₗ[F] W).comp (e₁ : W →ₗ[F] W) = LinearMap.id := by
      ext x; exact e₁.symm_apply_apply x
    rw [hcomp, Submodule.map_id] at h
    exact h.symm
  have he₂_symm : ∀ i : Fin N, i.val < t →
      Submodule.map (e₂.symm : W →ₗ[F] W) (H i) = H i := by
    intro i hi
    have h := congrArg (Submodule.map (e₂.symm : W →ₗ[F] W)) (he₂ i hi)
    rw [← Submodule.map_comp] at h
    have hcomp : (e₂.symm : W →ₗ[F] W).comp (e₂ : W →ₗ[F] W) = LinearMap.id := by
      ext x; exact e₂.symm_apply_apply x
    rw [hcomp, Submodule.map_id] at h
    exact h.symm
  let conj : (W →ₗ[F] W) ≃ₗ[F] (W →ₗ[F] W) :=
    { toFun := fun ψ => (e₂ : W →ₗ[F] W).comp (ψ.comp (e₁.symm : W →ₗ[F] W))
      invFun := fun ψ => (e₂.symm : W →ₗ[F] W).comp (ψ.comp (e₁ : W →ₗ[F] W))
      map_add' := fun f g => by ext x; simp
      map_smul' := fun c f => by ext x; simp
      left_inv := fun f => by ext x; simp
      right_inv := fun f => by ext x; simp }
  have hmap : Submodule.map (conj : (W →ₗ[F] W) →ₗ[F] (W →ₗ[F] W))
      (stabSpace H t ⊓ mapSpace A B) =
      stabSpace H t ⊓ mapSpace (Submodule.map (e₁ : W →ₗ[F] W) A)
        (Submodule.map (e₂ : W →ₗ[F] W) B) := by
    ext ψ
    constructor
    · rintro ⟨φ, ⟨hφs, hφm⟩, rfl⟩
      refine ⟨?_, ?_⟩
      · change (conj φ : W →ₗ[F] W) ∈ stabSpace H t
        rw [mem_stabSpace_iff]
        have hφs' : φ ∈ stabSpace H t := hφs
        rw [mem_stabSpace_iff] at hφs'
        intro i hi
        change Submodule.map ((e₂ : W →ₗ[F] W).comp (φ.comp (e₁.symm : W →ₗ[F] W))) (H i) ≤ H i
        rw [Submodule.map_comp, Submodule.map_comp, he₁_symm i hi]
        calc Submodule.map (e₂ : W →ₗ[F] W) (Submodule.map φ (H i))
            ≤ Submodule.map (e₂ : W →ₗ[F] W) (H i) := Submodule.map_mono (hφs' i hi)
          _ = H i := he₂ i hi
      · intro y hy
        rcases hy with ⟨x, ⟨a, ha, rfl⟩, rfl⟩
        change e₂ (φ (e₁.symm (e₁ a))) ∈ Submodule.map (e₂ : W →ₗ[F] W) B
        rw [e₁.symm_apply_apply]
        exact ⟨φ a, hφm ⟨a, ha, rfl⟩, rfl⟩
    · rintro ⟨hψs, hψm⟩
      refine ⟨conj.symm ψ, ⟨?_, ?_⟩, conj.apply_symm_apply ψ⟩
      · change conj.symm ψ ∈ stabSpace H t
        rw [mem_stabSpace_iff]
        have hψs' : ψ ∈ stabSpace H t := hψs
        rw [mem_stabSpace_iff] at hψs'
        intro i hi
        change Submodule.map ((e₂.symm : W →ₗ[F] W).comp (ψ.comp (e₁ : W →ₗ[F] W))) (H i) ≤ H i
        rw [Submodule.map_comp, Submodule.map_comp, he₁ i hi]
        calc Submodule.map (e₂.symm : W →ₗ[F] W) (Submodule.map ψ (H i))
            ≤ Submodule.map (e₂.symm : W →ₗ[F] W) (H i) := Submodule.map_mono (hψs' i hi)
          _ = H i := he₂_symm i hi
      · intro y hy
        rcases hy with ⟨a, ha, rfl⟩
        change e₂.symm (ψ (e₁ a)) ∈ B
        have hmem : ψ (e₁ a) ∈ Submodule.map (e₂ : W →ₗ[F] W) B :=
          hψm ⟨e₁ a, ⟨a, ha, rfl⟩, rfl⟩
        rcases hmem with ⟨b, hb, hbe⟩
        have hbe' : e₂ b = ψ (e₁ a) := hbe
        rw [← hbe', e₂.symm_apply_apply]
        exact hb
  rw [← hmap]
  exact LinearEquiv.finrank_map_eq conj (stabSpace H t ⊓ mapSpace A B)

private lemma stab_prefix_sum_le {F : Type*} [Field F] {W : Type*} [AddCommGroup W]
    [Module F W] [FiniteDimensional F W] {N r : ℕ} (H : Fin N → Submodule F W) (t : ℕ)
    (ht : t < N) (Φ : Fin r → (W ≃ₗ[F] W)) (hΦ0 : ∀ h : 0 < r, Φ ⟨0, h⟩ = LinearEquiv.refl F W)
    (hFix : ∀ p : Fin r, ∀ i : Fin N, i.val < t →
      Submodule.map (Φ p : W →ₗ[F] W) (H i) = H i)
    (hIndep : iSupIndep fun p : Fin r => Submodule.map (Φ p : W →ₗ[F] W) (H ⟨t, ht⟩))
    (i : Fin r) :
    ∀ s : ℕ, (hs : s < r) →
      ∑ j : Fin (s + 1),
        Module.finrank F (stabSpace H t ⊓
          mapSpace (Submodule.map (Φ i : W →ₗ[F] W) (H ⟨t, ht⟩))
            (Submodule.map (Φ ⟨j.val, by omega⟩ : W →ₗ[F] W) (H ⟨t, ht⟩)) :
          Submodule F (W →ₗ[F] W)) ≤
      s * Module.finrank F (stabSpace H t ⊓
          mapSpace (Submodule.map (Φ i : W →ₗ[F] W) (H ⟨t, ht⟩)) ⊥ :
          Submodule F (W →ₗ[F] W)) +
      Module.finrank F (stabSpace H t ⊓
          mapSpace (Submodule.map (Φ i : W →ₗ[F] W) (H ⟨t, ht⟩))
            (⨆ j : Fin (s + 1), Submodule.map (Φ ⟨j.val, by omega⟩ : W →ₗ[F] W) (H ⟨t, ht⟩)) :
          Submodule F (W →ₗ[F] W)) := by
  let A := Submodule.map (Φ i : W →ₗ[F] W) (H ⟨t, ht⟩)
  let B : Fin r → Submodule F W := fun p => Submodule.map (Φ p : W →ₗ[F] W) (H ⟨t, ht⟩)
  intro s
  induction s with
  | zero =>
    intro hs
    simp only [Nat.zero_mul, zero_add]
    have hsup1 : (⨆ j : Fin 1, B ⟨j.val, by omega⟩) = B ⟨0, hs⟩ := by
      simp
    change ∑ j : Fin 1, Module.finrank F (stabSpace H t ⊓ mapSpace A (B ⟨j.val, by omega⟩) :
        Submodule F (W →ₗ[F] W)) ≤
      Module.finrank F (stabSpace H t ⊓ mapSpace A (⨆ j : Fin 1, B ⟨j.val, by omega⟩) :
        Submodule F (W →ₗ[F] W))
    rw [Fin.sum_univ_one, hsup1]
    exact le_rfl
  | succ p ih =>
    intro hs
    have hp : p < r := by omega
    have hih := ih hp
    let S_p : Submodule F W := ⨆ j : Fin (p + 1), B ⟨j.val, by omega⟩
    let S_p1 : Submodule F W := ⨆ j : Fin (p + 2), B ⟨j.val, by omega⟩
    have hS_eq : S_p1 = S_p ⊔ B ⟨p + 1, hs⟩ := by
      apply le_antisymm
      · refine iSup_le fun j => ?_
        by_cases hjl : j.val < p + 1
        · exact le_trans (le_iSup (fun k : Fin (p + 1) => B ⟨k.val, by omega⟩) ⟨j.val, hjl⟩)
            le_sup_left
        · have hje : j.val = p + 1 := by omega
          have hfe : (⟨j.val, by omega⟩ : Fin r) = ⟨p + 1, hs⟩ := Fin.ext hje
          rw [hfe]
          exact le_sup_right
      · refine sup_le ?_ ?_
        · refine iSup_le fun j => ?_
          exact le_iSup (fun k : Fin (p + 2) => B ⟨k.val, by omega⟩) ⟨j.val, by omega⟩
        · exact le_iSup (fun k : Fin (p + 2) => B ⟨k.val, by omega⟩) ⟨p + 1, by omega⟩
    have hdisj : Disjoint S_p (B ⟨p + 1, hs⟩) := by
      have hdisj_full : Disjoint (B ⟨p + 1, hs⟩) (⨆ (q : Fin r) (_ : q ≠ ⟨p + 1, hs⟩), B q) :=
        hIndep ⟨p + 1, hs⟩
      have hle : S_p ≤ ⨆ (q : Fin r) (_ : q ≠ ⟨p + 1, hs⟩), B q := by
        refine iSup_le fun j => ?_
        have hne : (⟨j.val, by omega⟩ : Fin r) ≠ ⟨p + 1, hs⟩ := by
          intro heq
          have := congrArg Fin.val heq
          dsimp at this
          omega
        exact le_iSup₂_of_le ⟨j.val, by omega⟩ hne le_rfl
      exact (hdisj_full.mono_right hle).symm
    have hinf_bot : S_p ⊓ B ⟨p + 1, hs⟩ = ⊥ := hdisj.eq_bot
    let X : Submodule F (W →ₗ[F] W) := stabSpace H t ⊓ mapSpace A S_p
    let Y : Submodule F (W →ₗ[F] W) := stabSpace H t ⊓ mapSpace A (B ⟨p + 1, hs⟩)
    have hXY_inf : X ⊓ Y = stabSpace H t ⊓ mapSpace A ⊥ := by
      calc X ⊓ Y = (stabSpace H t ⊓ stabSpace H t) ⊓
              (mapSpace A S_p ⊓ mapSpace A (B ⟨p + 1, hs⟩)) := by
            simp only [X, Y, inf_assoc, inf_left_comm, inf_comm]
        _ = stabSpace H t ⊓ mapSpace A (S_p ⊓ B ⟨p + 1, hs⟩) := by
            rw [inf_idem, mapSpace_inf_eq]
        _ = stabSpace H t ⊓ mapSpace A ⊥ := by rw [hinf_bot]
    have hXY_sup : X ⊔ Y ≤ stabSpace H t ⊓ mapSpace A S_p1 := by
      rw [hS_eq]
      refine sup_le ?_ ?_
      · exact inf_le_inf_left _ (le_trans le_sup_left (mapSpace_sup_le A S_p (B ⟨p + 1, hs⟩)))
      · exact inf_le_inf_left _ (le_trans le_sup_right (mapSpace_sup_le A S_p (B ⟨p + 1, hs⟩)))
    have hpie := Submodule.finrank_sup_add_finrank_inf_eq X Y
    have hsup_dim : Module.finrank F (X ⊔ Y : Submodule F (W →ₗ[F] W)) ≤
        Module.finrank F (stabSpace H t ⊓ mapSpace A S_p1 : Submodule F (W →ₗ[F] W)) :=
      Submodule.finrank_mono hXY_sup
    have hsum_split :
        ∑ j : Fin (p + 2), Module.finrank F (stabSpace H t ⊓ mapSpace A (B ⟨j.val, by omega⟩) :
          Submodule F (W →ₗ[F] W)) =
        (∑ j : Fin (p + 1), Module.finrank F (stabSpace H t ⊓ mapSpace A (B ⟨j.val, by omega⟩) :
          Submodule F (W →ₗ[F] W))) + Module.finrank F Y := by
      rw [Fin.sum_univ_castSucc]
      rfl
    change (∑ j : Fin (p + 2), Module.finrank F (stabSpace H t ⊓ mapSpace A (B ⟨j.val, by omega⟩) :
        Submodule F (W →ₗ[F] W))) ≤
      (p + 1) * Module.finrank F (stabSpace H t ⊓ mapSpace A ⊥ : Submodule F (W →ₗ[F] W)) +
      Module.finrank F (stabSpace H t ⊓ mapSpace A S_p1 : Submodule F (W →ₗ[F] W))
    change (∑ j : Fin (p + 1), Module.finrank F (stabSpace H t ⊓ mapSpace A (B ⟨j.val, by omega⟩) :
        Submodule F (W →ₗ[F] W))) ≤
      p * Module.finrank F (stabSpace H t ⊓ mapSpace A ⊥ : Submodule F (W →ₗ[F] W)) +
      Module.finrank F X at hih
    rw [hsum_split]
    have hmul_eq : (p + 1) * Module.finrank F (stabSpace H t ⊓ mapSpace A ⊥ :
        Submodule F (W →ₗ[F] W)) =
        p * Module.finrank F (stabSpace H t ⊓ mapSpace A ⊥ : Submodule F (W →ₗ[F] W)) +
        Module.finrank F (stabSpace H t ⊓ mapSpace A ⊥ : Submodule F (W →ₗ[F] W)) := by ring
    rw [hmul_eq]
    rw [hXY_inf] at hpie
    have _ := hΦ0
    have _ := hFix
    omega

private lemma stab_geom_decay {F : Type*} [Field F] {W : Type*} [AddCommGroup W]
    [Module F W] [FiniteDimensional F W] {N r : ℕ} (hr : 2 ≤ r)
    (H : Fin N → Submodule F W) (t : ℕ) (ht : t < N)
    (Φ : Fin r → (W ≃ₗ[F] W)) (hΦ0 : Φ ⟨0, by omega⟩ = LinearEquiv.refl F W)
    (hFix : ∀ p : Fin r, ∀ i : Fin N, i.val < t →
      Submodule.map (Φ p : W →ₗ[F] W) (H i) = H i)
    (hIndep : iSupIndep fun p : Fin r => Submodule.map (Φ p : W →ₗ[F] W) (H ⟨t, ht⟩))
    (hSpan : (⨆ p : Fin r, Submodule.map (Φ p : W →ₗ[F] W) (H ⟨t, ht⟩)) = ⊤) :
    r * r * Module.finrank F (stabSpace H (t + 1)) ≤
      (r * r - r + 1) * Module.finrank F (stabSpace H t) := by
  have hst1 : stabSpace H (t + 1) = stabSpace H t ⊓ mapSpace (H ⟨t, ht⟩) (H ⟨t, ht⟩) := by
    ext ψ
    simp only [Submodule.mem_inf, mem_stabSpace_iff]
    constructor
    · intro h
      refine ⟨fun i hi => h i (by omega), h ⟨t, ht⟩ (by dsimp; omega)⟩
    · intro ⟨h1, h2⟩ i hi
      by_cases hit : i.val < t
      · exact h1 i hit
      · have heq : i = ⟨t, ht⟩ := Fin.ext (by dsimp; omega)
        subst heq
        exact h2
  let B : Fin r → Submodule F W := fun p => Submodule.map (Φ p : W →ₗ[F] W) (H ⟨t, ht⟩)
  let Z : Fin r → Submodule F (W →ₗ[F] W) := fun p => stabSpace H t ⊓ mapSpace (B p) ⊥
  have hZ_bot : (⨅ p : Fin r, Z p) = ⊥ := by
    rw [eq_bot_iff]
    intro ψ hψ
    rw [Submodule.mem_bot]
    ext w
    have hw : w ∈ (⨆ p : Fin r, B p) := by rw [hSpan]; trivial
    refine Submodule.iSup_induction (fun p => B p) (motive := fun x => ψ x = 0) hw ?_ ?_ ?_
    · intro p x hx
      have hp : ψ ∈ Z p := (Submodule.mem_iInf Z).mp hψ p
      have hmx : ψ x ∈ (⊥ : Submodule F W) := hp.2 ⟨x, hx, rfl⟩
      exact hmx
    · simp
    · intro x y hx hy
      rw [map_add, hx, hy, add_zero]
  have hZ_sup_le : (⨆ p : Fin r, Z p) ≤ stabSpace H t :=
    iSup_le fun p => inf_le_left
  have hL1 := finrank_sum_le_of_iInf_eq_bot r Z hr hZ_bot
  have hZ_sum_le : ∑ p : Fin r, Module.finrank F (Z p) ≤
      (r - 1) * Module.finrank F (stabSpace H t) :=
    le_trans hL1 (Nat.mul_le_mul_left (r - 1) (Submodule.finrank_mono hZ_sup_le))
  have hrow : ∀ i : Fin r, r * Module.finrank F (stabSpace H (t + 1)) ≤
      (r - 1) * Module.finrank F (Z i) + Module.finrank F (stabSpace H t) := by
    intro i
    have hpre := stab_prefix_sum_le H t ht Φ (fun _ => hΦ0) hFix hIndep i (r - 1) (by omega)
    have hsup_top : (⨆ j : Fin ((r - 1) + 1), B ⟨j.val, by omega⟩) = ⊤ := by
      rw [← hSpan]
      apply le_antisymm
      · exact iSup_le fun j => le_iSup B ⟨j.val, by omega⟩
      · exact iSup_le fun p => le_iSup (fun j : Fin ((r - 1) + 1) => B ⟨j.val, by omega⟩)
          ⟨p.val, by omega⟩
    have htop_eq : stabSpace H t ⊓ mapSpace (B i) ⊤ = stabSpace H t := by
      rw [inf_eq_left]
      intro ψ _ y _
      trivial
    have hsum_eq : ∑ j : Fin ((r - 1) + 1),
        Module.finrank F (stabSpace H t ⊓ mapSpace (B i) (B ⟨j.val, by omega⟩) :
          Submodule F (W →ₗ[F] W)) =
        r * Module.finrank F (stabSpace H (t + 1)) := by
      have hterm : ∀ j : Fin ((r - 1) + 1),
          Module.finrank F (stabSpace H t ⊓ mapSpace (B i) (B ⟨j.val, by omega⟩) :
            Submodule F (W →ₗ[F] W)) =
          Module.finrank F (stabSpace H (t + 1)) := by
        intro j
        rw [hst1]
        exact finrank_stab_map_conj H t (Φ i) (Φ ⟨j.val, by omega⟩) (hFix i)
          (hFix ⟨j.val, by omega⟩) (H ⟨t, ht⟩) (H ⟨t, ht⟩)
      simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      have : r - 1 + 1 = r := by omega
      rw [this]
    change ∑ j : Fin ((r - 1) + 1),
        Module.finrank F (stabSpace H t ⊓ mapSpace (B i) (B ⟨j.val, by omega⟩) :
          Submodule F (W →ₗ[F] W)) ≤
      (r - 1) * Module.finrank F (Z i) +
      Module.finrank F (stabSpace H t ⊓ mapSpace (B i)
        (⨆ j : Fin ((r - 1) + 1), B ⟨j.val, by omega⟩) : Submodule F (W →ₗ[F] W)) at hpre
    rw [hsum_eq, hsup_top, htop_eq] at hpre
    exact hpre
  have hsum_rows : ∑ i : Fin r, r * Module.finrank F (stabSpace H (t + 1)) ≤
      ∑ i : Fin r, ((r - 1) * Module.finrank F (Z i) + Module.finrank F (stabSpace H t)) :=
    Finset.sum_le_sum fun i _ => hrow i
  have hlhs : ∑ _i : Fin r, r * Module.finrank F (stabSpace H (t + 1)) =
      r * r * Module.finrank F (stabSpace H (t + 1)) := by
    simp [Finset.sum_const, smul_eq_mul, mul_assoc]
  have hrhs : ∑ i : Fin r, ((r - 1) * Module.finrank F (Z i) + Module.finrank F (stabSpace H t)) =
      (r - 1) * (∑ i : Fin r, Module.finrank F (Z i)) + r * Module.finrank F (stabSpace H t) := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    simp [Finset.sum_const, smul_eq_mul]
  rw [hlhs, hrhs] at hsum_rows
  have hmul_z : (r - 1) * (∑ i : Fin r, Module.finrank F (Z i)) ≤
      (r - 1) * ((r - 1) * Module.finrank F (stabSpace H t)) :=
    Nat.mul_le_mul_left (r - 1) hZ_sum_le
  have hcoeff : (r - 1) * (r - 1) + r = r * r - r + 1 := by
    have h1 : 1 ≤ r := by omega
    zify [h1, Nat.le_mul_self r]
    ring
  calc r * r * Module.finrank F (stabSpace H (t + 1))
      ≤ (r - 1) * ((r - 1) * Module.finrank F (stabSpace H t)) +
        r * Module.finrank F (stabSpace H t) := by omega
    _ = ((r - 1) * (r - 1) + r) * Module.finrank F (stabSpace H t) := by ring
    _ = (r * r - r + 1) * Module.finrank F (stabSpace H t) := by rw [hcoeff]

private lemma msr_subspace_family_exists {F : Type} [Field F] {n k m : ℕ}
    (hk2 : 2 ≤ k) (hr : 2 ≤ n - k)
    {C : Submodule F (Fin n → Fin ((n - k) * m) → F)} (hMsr : IsMsr n k m C) :
    ∃ (H : Fin (k - 1) → Submodule F (Module.Dual F (Fin ((n - k) * m) → F)))
      (Φ : Fin (k - 1) → Fin (n - k) →
        (Module.Dual F (Fin ((n - k) * m) → F) ≃ₗ[F] Module.Dual F (Fin ((n - k) * m) → F))),
      (∀ b, Φ b ⟨0, by omega⟩ = LinearEquiv.refl F _) ∧
      (∀ b a p, b ≠ a → Submodule.map (Φ b p).toLinearMap (H a) = H a) ∧
      (∀ a, iSupIndep fun p => Submodule.map (Φ a p).toLinearMap (H a)) ∧
      (∀ a, (⨆ p, Submodule.map (Φ a p).toLinearMap (H a)) = ⊤) := by
  rcases hMsr with ⟨hk_lt, hm_pos, hdimC, hMDS, hRepair⟩
  let r := n - k
  let ℓ := r * m
  let V := Fin ℓ → F
  let U := Fin m → F
  let W := Module.Dual F V
  let sysIdx : Fin k → Fin n := fun j => ⟨j.val, by omega⟩
  let parIdx : Fin r → Fin n := fun p => ⟨k + p.val, by omega⟩
  let projSys : C →ₗ[F] (Fin k → V) :=
    { toFun := fun c j => c.1 (sysIdx j)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hsys_inj : Function.Injective sysIdx := by
    intro a b hab
    exact Fin.ext (by simpa [sysIdx] using congrArg Fin.val hab)
  have hproj_inj : Function.Injective projSys := by
    intro c₁ c₂ hEq
    apply Subtype.ext
    have hdiff : c₁.1 - c₂.1 ∈ C := C.sub_mem c₁.2 c₂.2
    let S : Finset (Fin n) := Finset.univ.image sysIdx
    have hScard : S.card = k := by
      rw [Finset.card_image_of_injective _ hsys_inj]
      simp
    have hzero : ∀ t ∈ S, (c₁.1 - c₂.1) t = 0 := by
      intro t ht
      rcases Finset.mem_image.mp ht with ⟨j, _, rfl⟩
      have hj := congrFun hEq j
      simp only [projSys, LinearMap.coe_mk, AddHom.coe_mk] at hj
      change c₁.1 (sysIdx j) - c₂.1 (sysIdx j) = 0
      rw [hj, sub_self]
    have hsub0 := hMDS S hScard (c₁.1 - c₂.1) hdiff hzero
    exact sub_eq_zero.mp hsub0
  have hfin_eq : Module.finrank F C = Module.finrank F (Fin k → V) := by
    rw [hdimC, Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, Module.finrank_fin_fun]
  have hproj_bij : Function.Bijective projSys :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin_eq).mp hproj_inj |>
      fun hsurj => ⟨hproj_inj, hsurj⟩
  let enc : (Fin k → V) ≃ₗ[F] C := (LinearEquiv.ofBijective projSys hproj_bij).symm
  have henc_sys : ∀ (x : Fin k → V) (j : Fin k), (enc x).1 (sysIdx j) = x j := by
    intro x j
    have h := (LinearEquiv.ofBijective projSys hproj_bij).apply_symm_apply x
    exact congrFun h j
  let Cmap : Fin r → Fin k → (V →ₗ[F] V) := fun p j =>
    { toFun := fun v => (enc (Pi.single (M := fun _ : Fin k => V) j v)).1 (parIdx p)
      map_add' := fun u v => by
        have h := congrArg (fun c : C => c.1 (parIdx p))
          (map_add enc (Pi.single (M := fun _ : Fin k => V) j u)
            (Pi.single (M := fun _ : Fin k => V) j v))
        rw [← Pi.single_add] at h
        exact h
      map_smul' := fun s v => by
        have h := congrArg (fun c : C => c.1 (parIdx p))
          (map_smul enc s (Pi.single (M := fun _ : Fin k => V) j v))
        rw [← Pi.single_smul] at h
        exact h }
  have henc_par : ∀ (x : Fin k → V) (p : Fin r),
      (enc x).1 (parIdx p) = ∑ j : Fin k, Cmap p j (x j) := by
    intro x p
    have hx : x = ∑ j : Fin k, Pi.single (M := fun _ : Fin k => V) j (x j) := by
      ext j l
      simp [Pi.single_apply]
    conv_lhs => rw [hx, map_sum]
    simp [Cmap]
  have hCmap_bij : ∀ p j, Function.Bijective (Cmap p j) := by
    intro p j
    have hinj : Function.Injective (Cmap p j) := by
      intro u v huv
      let c := enc (Pi.single (M := fun _ : Fin k => V) j (u - v))
      let S : Finset (Fin n) := insert (parIdx p) ((Finset.univ.image sysIdx).erase (sysIdx j))
      have hpar_not : parIdx p ∉ (Finset.univ.image sysIdx).erase (sysIdx j) := by
        intro hmem
        have hmem2 := Finset.mem_of_mem_erase hmem
        rcases Finset.mem_image.mp hmem2 with ⟨j', _, hEq⟩
        have hv := congrArg Fin.val hEq
        simp only [sysIdx, parIdx] at hv
        omega
      have hjsys_mem : sysIdx j ∈ Finset.univ.image sysIdx :=
        Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩
      have hScard : S.card = k := by
        rw [Finset.card_insert_of_notMem hpar_not, Finset.card_erase_of_mem hjsys_mem,
          Finset.card_image_of_injective _ hsys_inj]
        simp; omega
      have hzero : ∀ t ∈ S, c.1 t = 0 := by
        intro t ht
        rcases Finset.mem_insert.mp ht with rfl | ht2
        · have hsub : Cmap p j (u - v) = 0 := by
            rw [map_sub, huv, sub_self]
          exact hsub
        · rcases Finset.mem_erase.mp ht2 with ⟨hne, ht3⟩
          rcases Finset.mem_image.mp ht3 with ⟨j', _, rfl⟩
          have hjne : j' ≠ j := fun heq => hne (congrArg sysIdx heq)
          rw [henc_sys, Pi.single_eq_of_ne hjne]
      have hc0 := hMDS S hScard c.1 c.2 hzero
      have hval : (u - v) = 0 := by
        have := congrFun hc0 (sysIdx j)
        rw [henc_sys, Pi.single_eq_same] at this
        exact this
      exact sub_eq_zero.mp hval
    exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  let Cequiv : Fin r → Fin k → (V ≃ₗ[F] V) := fun p j =>
    LinearEquiv.ofBijective (Cmap p j) (hCmap_bij p j)
  choose Smap hSmap using hRepair
  let T : Fin k → Fin r → Fin k → (V →ₗ[F] U) := fun a p j =>
    (Smap (sysIdx a) (parIdx p)).comp (Cmap p j)
  let Φrep : Fin k → (V →ₗ[F] (Fin r → U)) := fun a =>
    LinearMap.pi fun p => T a p a
  have hΦrep_bij : ∀ a : Fin k, Function.Bijective (Φrep a) := by
    intro a
    have hinj : Function.Injective (Φrep a) := by
      intro u v huv
      let c := enc (Pi.single (M := fun _ : Fin k => V) a (u - v))
      have hrem : ∀ t : Fin n, t ≠ sysIdx a → Smap (sysIdx a) t (c.1 t) = 0 := by
        intro t ht
        by_cases htk : t.val < k
        · let j' : Fin k := ⟨t.val, htk⟩
          have hteq : t = sysIdx j' := Fin.ext rfl
          have hjne : j' ≠ a := fun heq => ht (by rw [hteq, heq])
          rw [hteq, henc_sys, Pi.single_eq_of_ne hjne, map_zero]
        · let p' : Fin r := ⟨t.val - k, by omega⟩
          have hteq : t = parIdx p' := Fin.ext (by dsimp [parIdx, p']; omega)
          rw [hteq]
          change T a p' a (u - v) = 0
          have hp := congrFun huv p'
          change T a p' a u = T a p' a v at hp
          rw [map_sub, hp, sub_self]
      have ha0 := hSmap (sysIdx a) c.1 c.2 hrem
      rw [henc_sys, Pi.single_eq_same] at ha0
      exact sub_eq_zero.mp ha0
    have hfin : Module.finrank F V = Module.finrank F (Fin r → U) := by
      rw [Module.finrank_fin_fun, Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, smul_eq_mul, Module.finrank_fin_fun]
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mp hinj⟩
  have hT_surj : ∀ a p j, Function.Surjective (T a p j) := by
    intro a p j y
    obtain ⟨v, hv⟩ := (hΦrep_bij a).2 (Pi.single (M := fun _ : Fin r => U) p y)
    have hp : T a p a v = y := by
      have := congrFun hv p
      simpa [Φrep, Pi.single_eq_same] using this
    refine ⟨(Cequiv p j).symm (Cmap p a v), ?_⟩
    change Smap (sysIdx a) (parIdx p) (Cmap p j ((Cequiv p j).symm (Cmap p a v))) = y
    have hinv : Cmap p j ((Cequiv p j).symm (Cmap p a v)) = Cmap p a v :=
      (Cequiv p j).apply_symm_apply (Cmap p a v)
    rw [hinv]
    exact hp
  have hker_eq : ∀ a j : Fin k, a ≠ j → ∀ p : Fin r,
      LinearMap.ker (T a p j) = LinearMap.ker (Smap (sysIdx a) (sysIdx j)) := by
    intro a j haj p
    have hle : LinearMap.ker (Smap (sysIdx a) (sysIdx j)) ≤ LinearMap.ker (T a p j) := by
      intro v hv
      rw [LinearMap.mem_ker] at hv ⊢
      obtain ⟨w, hw⟩ := (hΦrep_bij a).2 (fun q => -(T a q j v))
      let xvec : Fin k → V :=
        Pi.single (M := fun _ : Fin k => V) a w + Pi.single (M := fun _ : Fin k => V) j v
      let c := enc xvec
      have hrem : ∀ t : Fin n, t ≠ sysIdx a → Smap (sysIdx a) t (c.1 t) = 0 := by
        intro t ht
        by_cases htk : t.val < k
        · let j' : Fin k := ⟨t.val, htk⟩
          have hteq : t = sysIdx j' := Fin.ext rfl
          have hjna : j' ≠ a := fun heq => ht (by rw [hteq, heq])
          rw [hteq, henc_sys]
          simp only [xvec, Pi.add_apply, Pi.single_eq_of_ne hjna, zero_add]
          by_cases hjj : j' = j
          · subst hjj; rw [Pi.single_eq_same]; exact hv
          · rw [Pi.single_eq_of_ne hjj, map_zero]
        · let p' : Fin r := ⟨t.val - k, by omega⟩
          have hteq : t = parIdx p' := Fin.ext (by dsimp [parIdx, p']; omega)
          rw [hteq, henc_par]
          have hsum : (∑ j' : Fin k, Cmap p' j' (xvec j')) =
              Cmap p' a w + Cmap p' j v := by
            have h1 : ∀ j' : Fin k, Cmap p' j' (xvec j') =
                Cmap p' j' (Pi.single (M := fun _ : Fin k => V) a w j') +
                Cmap p' j' (Pi.single (M := fun _ : Fin k => V) j v j') := by
              intro j'; simp only [xvec, Pi.add_apply, map_add]
            simp_rw [h1, Finset.sum_add_distrib]
            have ha_sum : ∑ j' : Fin k, Cmap p' j' (Pi.single (M := fun _ : Fin k => V) a w j') =
                Cmap p' a w := by
              rw [Finset.sum_eq_single a]
              · rw [Pi.single_eq_same]
              · intro b _ hba; rw [Pi.single_eq_of_ne hba, map_zero]
              · intro h; exact absurd (Finset.mem_univ a) h
            have hj_sum : ∑ j' : Fin k, Cmap p' j' (Pi.single (M := fun _ : Fin k => V) j v j') =
                Cmap p' j v := by
              rw [Finset.sum_eq_single j]
              · rw [Pi.single_eq_same]
              · intro b _ hbj; rw [Pi.single_eq_of_ne hbj, map_zero]
              · intro h; exact absurd (Finset.mem_univ j) h
            rw [ha_sum, hj_sum]
          rw [hsum, map_add]
          change T a p' a w + T a p' j v = 0
          have hwp := congrFun hw p'
          change T a p' a w = -(T a p' j v) at hwp
          rw [hwp, neg_add_cancel]
      have ha0 := hSmap (sysIdx a) c.1 c.2 hrem
      rw [henc_sys] at ha0
      simp only [xvec, Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne haj, add_zero] at ha0
      have hwp := congrFun hw p
      change T a p a w = -(T a p j v) at hwp
      rw [ha0, map_zero] at hwp
      exact neg_eq_zero.mp hwp.symm
    apply (Submodule.eq_of_le_of_finrank_eq hle ?_).symm
    apply le_antisymm (Submodule.finrank_mono hle)
    have h1 := LinearMap.finrank_range_add_finrank_ker (T a p j)
    have h2 := LinearMap.finrank_range_add_finrank_ker (Smap (sysIdx a) (sysIdx j))
    have hrt : Module.finrank F (LinearMap.range (T a p j)) = Module.finrank F U := by
      rw [LinearMap.range_eq_top.mpr (hT_surj a p j), finrank_top]
    have hrs : Module.finrank F (LinearMap.range (Smap (sysIdx a) (sysIdx j))) ≤
        Module.finrank F U := Submodule.finrank_le _
    have hVeq : Module.finrank F V = Module.finrank F (Fin ((n - k) * m) → F) := rfl
    have h3 : Module.finrank F U + Module.finrank F (LinearMap.ker (T a p j)) =
        Module.finrank F (LinearMap.range (Smap (sysIdx a) (sysIdx j))) +
        Module.finrank F (LinearMap.ker (Smap (sysIdx a) (sysIdx j))) := by
      rw [← hrt, h1, hVeq, ← h2]
    exact Nat.le_of_add_le_add_left (h3.le.trans (Nat.add_le_add_right hrs _))
  let Rsub : Fin k → Fin r → Fin k → Submodule F W := fun a p j =>
    LinearMap.range (T a p j).dualMap
  have hRsub_eq : ∀ a j : Fin k, a ≠ j → ∀ p : Fin r, Rsub a p j = Rsub a ⟨0, by omega⟩ j := by
    intro a j haj p
    simp only [Rsub]
    rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker_of_surjective _ (hT_surj a p j),
      LinearMap.range_dualMap_eq_dualAnnihilator_ker_of_surjective _ (hT_surj a ⟨0, by omega⟩ j),
      hker_eq a j haj p, hker_eq a j haj ⟨0, by omega⟩]
  have hRsub_span : ∀ a : Fin k, (⨆ p : Fin r, Rsub a p a) = ⊤ := by
    intro a
    rw [eq_top_iff]
    intro φ _
    let eΦ := LinearEquiv.ofBijective (Φrep a) (hΦrep_bij a)
    let ψ : Module.Dual F (Fin r → U) := φ.comp (eΦ.symm : (Fin r → U) →ₗ[F] V)
    have hφ_eq : φ = ∑ p : Fin r, (T a p a).dualMap
        (ψ.comp (LinearMap.single F (fun _ : Fin r => U) p)) := by
      apply LinearMap.ext
      intro v
      simp only [LinearMap.sum_apply, LinearMap.dualMap_apply, LinearMap.comp_apply, ψ]
      have hdecomp : Φrep a v =
          ∑ p : Fin r, LinearMap.single F (fun _ : Fin r => U) p (T a p a v) := by
        ext q l
        simp [Φrep, LinearMap.single_apply]
      rw [← map_sum, ← map_sum, ← hdecomp]
      change φ v = φ (eΦ.symm (eΦ v))
      rw [eΦ.symm_apply_apply]
    rw [hφ_eq]
    refine Submodule.sum_mem _ fun p _ => ?_
    exact Submodule.mem_iSup_of_mem p ⟨_, rfl⟩
  have hRsub_indep : ∀ a : Fin k, iSupIndep fun p : Fin r => Rsub a p a := by
    intro a p
    rw [disjoint_iff, eq_bot_iff]
    intro φ ⟨hφp, hφo⟩
    rw [Submodule.mem_bot]
    rcases hφp with ⟨η, rfl⟩
    apply LinearMap.ext
    intro v
    let eΦ := LinearEquiv.ofBijective (Φrep a) (hΦrep_bij a)
    let w : V := eΦ.symm (Pi.single (M := fun _ : Fin r => U) p (T a p a v))
    have hTw : ∀ q : Fin r, T a q a w = if q = p then T a p a v else 0 := by
      intro q
      have h1 : Φrep a w = Pi.single (M := fun _ : Fin r => U) p (T a p a v) :=
        eΦ.apply_symm_apply _
      have h2 := congrFun h1 q
      simpa [Φrep, Pi.single_apply] using h2
    have hzero_on_w : (T a p a).dualMap η w = 0 := by
      refine Submodule.iSup_induction (fun q => ⨆ (_ : q ≠ p), Rsub a q a)
        (motive := fun f => f w = 0) hφo ?_ ?_ ?_
      · intro q f hf
        refine Submodule.iSup_induction (fun _ : q ≠ p => Rsub a q a)
          (motive := fun g => g w = 0) hf ?_ ?_ ?_
        · intro hqp g hg
          rcases hg with ⟨μ, rfl⟩
          change μ (T a q a w) = 0
          rw [hTw q, ite_eq_right (fun h => absurd h hqp), map_zero]
        · rfl
        · intro g₁ g₂ h1 h2; rw [LinearMap.add_apply, h1, h2, add_zero]
      · rfl
      · intro f₁ f₂ h1 h2; rw [LinearMap.add_apply, h1, h2, add_zero]
    change η (T a p a v) = 0
    have hwp : T a p a w = T a p a v := by rw [hTw p]; simp only [↓reduceIte]
    rw [← hwp]
    exact hzero_on_w
  let j₀ : Fin k := ⟨k - 1, by omega⟩
  let castK : Fin (k - 1) → Fin k := fun a => ⟨a.val, by omega⟩
  have hcastK_ne_j₀ : ∀ a : Fin (k - 1), castK a ≠ j₀ := by
    intro a heq
    have := congrArg Fin.val heq
    simp only [castK, j₀] at this
    omega
  let H : Fin (k - 1) → Submodule F W := fun a => Rsub (castK a) ⟨0, by omega⟩ j₀
  let Ψ : Fin (k - 1) → Fin r → (W ≃ₗ[F] W) := fun b p =>
    ((Cequiv p (castK b)).trans (Cequiv p j₀).symm).dualMap
  have hΨ_map : ∀ (a b : Fin (k - 1)) (p : Fin r),
      Submodule.map (Ψ b p).toLinearMap (H a) = Rsub (castK a) p (castK b) := by
    intro a b p
    have hHa : H a = Rsub (castK a) p j₀ := (hRsub_eq (castK a) j₀ (hcastK_ne_j₀ a) p).symm
    rw [hHa]
    have hcomp : T (castK a) p (castK b) =
        (T (castK a) p j₀).comp (((Cequiv p (castK b)).trans (Cequiv p j₀).symm) : V →ₗ[F] V) := by
      apply LinearMap.ext
      intro v
      simp only [T, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.trans_apply]
      have hinv : (Cequiv p j₀) ((Cequiv p j₀).symm ((Cequiv p (castK b)) v)) =
          (Cequiv p (castK b)) v := (Cequiv p j₀).apply_symm_apply _
      exact congrArg (Smap (sysIdx (castK a)) (parIdx p)) hinv.symm
    have hdual : (T (castK a) p (castK b)).dualMap =
        (Ψ b p).toLinearMap.comp (T (castK a) p j₀).dualMap := by
      apply LinearMap.ext
      intro φ
      apply LinearMap.ext
      intro v
      rw [hcomp]
      rfl
    change Submodule.map (Ψ b p).toLinearMap (LinearMap.range (T (castK a) p j₀).dualMap) =
      LinearMap.range (T (castK a) p (castK b)).dualMap
    rw [hdual, LinearMap.range_comp]
  let Φ : Fin (k - 1) → Fin r → (W ≃ₗ[F] W) := fun b p =>
    (Ψ b p).trans (Ψ b ⟨0, by omega⟩).symm
  have hΦ_map : ∀ (b a : Fin (k - 1)) (p : Fin r),
      Submodule.map (Φ b p).toLinearMap (H a) =
        Submodule.map (Ψ b ⟨0, by omega⟩).symm.toLinearMap (Rsub (castK a) p (castK b)) := by
    intro b a p
    have hcomp : (Φ b p).toLinearMap = (Ψ b ⟨0, by omega⟩).symm.toLinearMap.comp
        (Ψ b p).toLinearMap := rfl
    rw [hcomp, Submodule.map_comp, hΨ_map a b p]
  refine ⟨H, Φ, ?_, ?_, ?_, ?_⟩
  · intro b
    exact LinearEquiv.self_trans_symm (Ψ b ⟨0, by omega⟩)
  · intro b a p hba
    have hne : castK a ≠ castK b := fun heq =>
      hba (Fin.ext (by simpa [castK] using (congrArg Fin.val heq).symm))
    rw [hΦ_map b a p, hRsub_eq (castK a) (castK b) hne p, ← hΨ_map a b ⟨0, by omega⟩,
      ← Submodule.map_comp]
    have hid : (Ψ b ⟨0, by omega⟩).symm.toLinearMap.comp (Ψ b ⟨0, by omega⟩).toLinearMap =
        LinearMap.id := by
      apply LinearMap.ext
      intro x
      exact (Ψ b ⟨0, by omega⟩).symm_apply_apply x
    rw [hid, Submodule.map_id]
  · intro a p
    let e := (Ψ a ⟨0, by omega⟩).symm
    have hEq : (fun q : Fin r => Submodule.map (Φ a q).toLinearMap (H a)) =
        (fun q : Fin r => Submodule.map e.toLinearMap (Rsub (castK a) q (castK a))) :=
      funext fun q => hΦ_map a a q
    rw [hEq, disjoint_iff, eq_bot_iff]
    intro w ⟨hwp, hwo⟩
    rw [Submodule.mem_bot]
    have hle : (⨆ (q : Fin r) (_ : q ≠ p),
          Submodule.map e.toLinearMap (Rsub (castK a) q (castK a))) ≤
        Submodule.map e.toLinearMap (⨆ (q : Fin r) (_ : q ≠ p), Rsub (castK a) q (castK a)) := by
      refine iSup₂_le fun q hqp => ?_
      exact Submodule.map_mono (le_iSup₂_of_le q hqp le_rfl)
    rcases hwp with ⟨u₁, hu₁, rfl⟩
    rcases hle hwo with ⟨u₂, hu₂, hEq2⟩
    have hu12 : u₁ = u₂ := e.injective hEq2.symm
    subst hu12
    have hbot : u₁ ∈ (⊥ : Submodule F W) := by
      rw [← (hRsub_indep (castK a) p).eq_bot]
      exact ⟨hu₁, hu₂⟩
    rw [Submodule.mem_bot] at hbot
    rw [hbot, map_zero]
  · intro a
    have hEq : (⨆ p : Fin r, Submodule.map (Φ a p).toLinearMap (H a)) =
        Submodule.map (Ψ a ⟨0, by omega⟩).symm.toLinearMap
          (⨆ p : Fin r, Rsub (castK a) p (castK a)) := by
      rw [Submodule.map_iSup]
      exact iSup_congr fun p => hΦ_map a a p
    rw [hEq, hRsub_span (castK a), Submodule.map_top, LinearMap.range_eq_top]
    exact (Ψ a ⟨0, by omega⟩).symm.surjective

private lemma msr_exp_bound_of_family {F W : Type} [Field F] [AddCommGroup W] [Module F W]
    [FiniteDimensional F W] {k r ℓ : ℕ} (hk2 : 2 ≤ k) (hr : 2 ≤ r) (hℓ_pos : 0 < ℓ)
    (hdimW : Module.finrank F W = ℓ)
    (H : Fin (k - 1) → Submodule F W) (Φ : Fin (k - 1) → Fin r → (W ≃ₗ[F] W))
    (hΦ0 : ∀ b, Φ b ⟨0, by omega⟩ = LinearEquiv.refl F W)
    (hFix : ∀ b a p, b ≠ a → Submodule.map (Φ b p).toLinearMap (H a) = H a)
    (hIndep : ∀ a, iSupIndep fun p : Fin r => Submodule.map (Φ a p).toLinearMap (H a))
    (hSpan : ∀ a, (⨆ p : Fin r, Submodule.map (Φ a p).toLinearMap (H a)) = ⊤) :
    Real.exp (((k : ℝ) - 1) * ((r : ℝ) - 1) / (2 * (r : ℝ) ^ 2)) ≤ (ℓ : ℝ) := by
  have hℓ_ge1 : (1 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ_pos
  have hdim0 : Module.finrank F (stabSpace H 0) = ℓ * ℓ := by
    have htop : stabSpace H 0 = ⊤ := by
      rw [eq_top_iff]
      intro ψ _
      rw [mem_stabSpace_iff]
      intro i hi
      omega
    rw [htop, finrank_top, Module.finrank_linearMap, hdimW]
  have hdim_end : 1 ≤ Module.finrank F (stabSpace H (k - 1)) := by
    have hid_mem : (LinearMap.id : W →ₗ[F] W) ∈ stabSpace H (k - 1) := by
      rw [mem_stabSpace_iff]
      intro i _
      simp
    have hW_pos : 0 < Module.finrank F W := by omega
    have : Nontrivial W := Module.nontrivial_of_finrank_pos hW_pos
    obtain ⟨w, hw⟩ := exists_ne (0 : W)
    have hid_ne : (LinearMap.id : W →ₗ[F] W) ≠ 0 := by
      intro h0
      have h3 : (LinearMap.id : W →ₗ[F] W) w = 0 := by rw [h0]; rfl
      exact hw h3
    have hspan_le : Submodule.span F {(LinearMap.id : W →ₗ[F] W)} ≤ stabSpace H (k - 1) :=
      Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hid_mem)
    have h1 : Module.finrank F (Submodule.span F {(LinearMap.id : W →ₗ[F] W)}) = 1 :=
      finrank_span_singleton hid_ne
    exact h1.symm.le.trans (Submodule.finrank_mono hspan_le)
  have hdecay : ∀ t ≤ k - 1,
      (r * r) ^ t * Module.finrank F (stabSpace H t) ≤
        (r * r - r + 1) ^ t * Module.finrank F (stabSpace H 0) := by
    intro t
    induction t with
    | zero => intro _; simp
    | succ s ih =>
      intro hs
      have hih := ih (by omega)
      have hstep : r * r * Module.finrank F (stabSpace H (s + 1)) ≤
          (r * r - r + 1) * Module.finrank F (stabSpace H s) :=
        stab_geom_decay hr H s (by omega) (Φ ⟨s, by omega⟩) (hΦ0 ⟨s, by omega⟩)
          (fun p i hi => hFix ⟨s, by omega⟩ i p (fun heq => by
            have := congrArg Fin.val heq; dsimp at this; omega))
          (hIndep ⟨s, by omega⟩) (hSpan ⟨s, by omega⟩)
      have hm1 := Nat.mul_le_mul_left ((r * r) ^ s) hstep
      have hm2 := Nat.mul_le_mul_left (r * r - r + 1) hih
      have he1 : (r * r) ^ (s + 1) * Module.finrank F (stabSpace H (s + 1)) =
          (r * r) ^ s * (r * r * Module.finrank F (stabSpace H (s + 1))) := by ring
      have he2 : (r * r) ^ s * ((r * r - r + 1) * Module.finrank F (stabSpace H s)) =
          (r * r - r + 1) * ((r * r) ^ s * Module.finrank F (stabSpace H s)) := by ring
      have he3 : (r * r - r + 1) * ((r * r - r + 1) ^ s * Module.finrank F (stabSpace H 0)) =
          (r * r - r + 1) ^ (s + 1) * Module.finrank F (stabSpace H 0) := by ring
      exact le_trans (he1.le.trans hm1) ((he2.le.trans hm2).trans he3.le)
  have hnat : (r * r) ^ (k - 1) ≤ (r * r - r + 1) ^ (k - 1) * (ℓ * ℓ) := by
    have h1 := hdecay (k - 1) le_rfl
    rw [hdim0] at h1
    have h2 : (r * r) ^ (k - 1) ≤ (r * r) ^ (k - 1) * Module.finrank F (stabSpace H (k - 1)) := by
      simpa only [mul_one] using Nat.mul_le_mul_left ((r * r) ^ (k - 1)) hdim_end
    exact le_trans h2 h1
  have hreal : ((r : ℝ) ^ 2) ^ (k - 1) ≤
      ((r : ℝ) ^ 2 - (r : ℝ) + 1) ^ (k - 1) * ((ℓ : ℝ) ^ 2) := by
    have hcast : (((r * r) ^ (k - 1) : ℕ) : ℝ) ≤
        (((r * r - r + 1) ^ (k - 1) * (ℓ * ℓ) : ℕ) : ℝ) := by exact_mod_cast hnat
    have hrle : r ≤ r * r := Nat.le_mul_self r
    have hsub_cast : ((r * r - r : ℕ) : ℝ) = (r : ℝ) ^ 2 - (r : ℝ) := by
      rw [Nat.cast_sub hrle, Nat.cast_mul]
      ring
    push_cast at hcast
    rw [hsub_cast] at hcast
    have hsq : ((r : ℝ) * (r : ℝ)) = (r : ℝ) ^ 2 := by ring
    have hℓsq : ((ℓ : ℝ) * (ℓ : ℝ)) = (ℓ : ℝ) ^ 2 := by ring
    rw [hsq, hℓsq] at hcast
    exact hcast
  have hrp : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (show 0 < r by omega)
  have hr2p : (0 : ℝ) < (r : ℝ) ^ 2 := by positivity
  have hratio_le : ((r : ℝ) ^ 2 - (r : ℝ) + 1) / (r : ℝ) ^ 2 ≤
      Real.exp (-(((r : ℝ) - 1) / (r : ℝ) ^ 2)) := by
    have heq : ((r : ℝ) ^ 2 - (r : ℝ) + 1) / (r : ℝ) ^ 2 =
        -(((r : ℝ) - 1) / (r : ℝ) ^ 2) + 1 := by
      field_simp
      ring
    rw [heq]
    exact Real.add_one_le_exp _
  have hratio_nn : 0 ≤ ((r : ℝ) ^ 2 - (r : ℝ) + 1) / (r : ℝ) ^ 2 := by
    have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (show 1 ≤ r by omega)
    have hnum : 0 ≤ (r : ℝ) ^ 2 - (r : ℝ) + 1 := by nlinarith
    exact div_nonneg hnum hr2p.le
  have hpow_le : (((r : ℝ) ^ 2 - (r : ℝ) + 1) / (r : ℝ) ^ 2) ^ (k - 1) ≤
      Real.exp (-(((k - 1 : ℕ) : ℝ) * (((r : ℝ) - 1) / (r : ℝ) ^ 2))) := by
    calc (((r : ℝ) ^ 2 - (r : ℝ) + 1) / (r : ℝ) ^ 2) ^ (k - 1)
        ≤ (Real.exp (-(((r : ℝ) - 1) / (r : ℝ) ^ 2))) ^ (k - 1) :=
          pow_le_pow_left₀ hratio_nn hratio_le (k - 1)
      _ = Real.exp (((k - 1 : ℕ) : ℝ) * -(((r : ℝ) - 1) / (r : ℝ) ^ 2)) := by
          rw [← Real.exp_nat_mul]
      _ = Real.exp (-(((k - 1 : ℕ) : ℝ) * (((r : ℝ) - 1) / (r : ℝ) ^ 2))) := by
          congr 1; ring
  have h1_le : (1 : ℝ) ≤
      (((r : ℝ) ^ 2 - (r : ℝ) + 1) / (r : ℝ) ^ 2) ^ (k - 1) * (ℓ : ℝ) ^ 2 := by
    rw [div_pow]
    have hp : (0 : ℝ) < ((r : ℝ) ^ 2) ^ (k - 1) := pow_pos hr2p (k - 1)
    rw [div_mul_eq_mul_div, one_le_div hp]
    exact hreal
  have h1_le_exp : (1 : ℝ) ≤
      Real.exp (-(((k - 1 : ℕ) : ℝ) * (((r : ℝ) - 1) / (r : ℝ) ^ 2))) * (ℓ : ℝ) ^ 2 := by
    calc (1 : ℝ) ≤ (((r : ℝ) ^ 2 - (r : ℝ) + 1) / (r : ℝ) ^ 2) ^ (k - 1) * (ℓ : ℝ) ^ 2 := h1_le
      _ ≤ Real.exp (-(((k - 1 : ℕ) : ℝ) * (((r : ℝ) - 1) / (r : ℝ) ^ 2))) * (ℓ : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_right hpow_le (sq_nonneg _)
  have hexp_sq : Real.exp (((k - 1 : ℕ) : ℝ) * (((r : ℝ) - 1) / (r : ℝ) ^ 2)) ≤ (ℓ : ℝ) ^ 2 := by
    have hpos := Real.exp_pos (((k - 1 : ℕ) : ℝ) * (((r : ℝ) - 1) / (r : ℝ) ^ 2))
    have hmul := mul_le_mul_of_nonneg_left h1_le_exp hpos.le
    rw [mul_one, ← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at hmul
    exact hmul
  have hk_cast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
    rw [Nat.cast_sub (show 1 ≤ k by omega), Nat.cast_one]
  have hsq_eq : (Real.exp (((k : ℝ) - 1) * ((r : ℝ) - 1) / (2 * (r : ℝ) ^ 2))) ^ 2 =
      Real.exp (((k - 1 : ℕ) : ℝ) * (((r : ℝ) - 1) / (r : ℝ) ^ 2)) := by
    rw [sq, ← Real.exp_add, hk_cast]
    congr 1
    field_simp
    ring
  have hsq_le : (Real.exp (((k : ℝ) - 1) * ((r : ℝ) - 1) / (2 * (r : ℝ) ^ 2))) ^ 2 ≤
      (ℓ : ℝ) ^ 2 := by
    rw [hsq_eq]
    exact hexp_sq
  nlinarith [Real.exp_pos (((k : ℝ) - 1) * ((r : ℝ) - 1) / (2 * (r : ℝ) ^ 2)), hℓ_ge1]

theorem BR.solution : Boundless.Problems.Zip.MsrSubpacketization.Lower := by
  intro F _ n k m C hr hMsr
  let r := n - k
  let ℓ := r * m
  have hm_pos : 0 < m := hMsr.2.1
  have hℓ_pos : 0 < ℓ := Nat.mul_pos (by omega) hm_pos
  have hℓ_ge1 : (1 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ_pos
  by_cases hk2 : k < 2
  · have hnum : ((k : ℝ) - 1) * ((r : ℝ) - 1) ≤ 0 := by
      have hk1 : (k : ℝ) ≤ 1 := by exact_mod_cast (show k ≤ 1 by omega)
      have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (show 1 ≤ r by omega)
      nlinarith
    have hden : (0 : ℝ) < 2 * (r : ℝ) ^ 2 := by
      have hrp : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (show 0 < r by omega)
      positivity
    have hexp_le : ((k : ℝ) - 1) * ((r : ℝ) - 1) / (2 * (r : ℝ) ^ 2) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg hnum hden.le
    calc Real.exp (((k : ℝ) - 1) * ((r : ℝ) - 1) / (2 * (r : ℝ) ^ 2))
        ≤ Real.exp 0 := Real.exp_le_exp.mpr hexp_le
      _ = 1 := Real.exp_zero
      _ ≤ (ℓ : ℝ) := hℓ_ge1
  · push Not at hk2
    obtain ⟨H, Φ, hΦ0, hFix, hIndep, hSpan⟩ := msr_subspace_family_exists hk2 hr hMsr
    have hdimW : Module.finrank F (Module.Dual F (Fin ℓ → F)) = ℓ := by
      rw [Subspace.dual_finrank_eq, Module.finrank_pi, Fintype.card_fin]
    exact msr_exp_bound_of_family hk2 hr hℓ_pos hdimW H Φ hΦ0 hFix hIndep hSpan
