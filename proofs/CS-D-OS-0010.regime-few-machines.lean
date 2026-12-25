import Boundless.Problems.Curated.OpenShopThreeHalves
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

open Finset
open Boundless.Problems.Curated.OpenShopThreeHalves

private lemma disjoint2_sub {a x b y a' x' b' y' : ℝ}
    (h : Disjoint2 a x b y) (ha : a ≤ a') (hax : a' + x' ≤ a + x)
    (hb : b ≤ b') (hby : b' + y' ≤ b + y) : Disjoint2 a' x' b' y' := by
  rcases h with h1 | h2
  · left; linarith
  · right; linarith

private lemma holdsFor_zero : HoldsFor 0 := by
  intro n p _ B _
  refine ⟨fun i _ => Fin.elim0 i, ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i,
    fun i => Fin.elim0 i⟩, fun i => Fin.elim0 i⟩

private lemma holdsFor_one : HoldsFor 1 := by
  intro n p hnn B hB
  let s : Fin 1 → Fin n → ℝ := fun _ j =>
    ∑ k ∈ univ.filter (fun k : Fin n => k.val < j.val), p 0 k
  have hBnn : 0 ≤ B := by
    have h0 : 0 ≤ ∑ j : Fin n, p 0 j := Finset.sum_nonneg fun j _ => hnn 0 j
    linarith [hB.1 0]
  refine ⟨s, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro i j
    fin_cases i
    exact Finset.sum_nonneg fun k _ => hnn 0 k
  · intro i j j' hne
    fin_cases i
    have hval : j.val < j'.val ∨ j'.val < j.val := by
      have : j.val ≠ j'.val := fun h => hne (Fin.ext h)
      omega
    rcases hval with hlt | hlt
    · left
      have hsub : insert j (univ.filter fun k : Fin n => k.val < j.val) ⊆
          univ.filter fun k : Fin n => k.val < j'.val := by
        intro k hk
        simp only [mem_insert, mem_filter, mem_univ, true_and] at hk ⊢
        rcases hk with rfl | hk <;> omega
      have hnot : j ∉ univ.filter fun k : Fin n => k.val < j.val := by simp
      have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ => hnn 0 k
      rw [Finset.sum_insert hnot] at hle
      dsimp [s]
      linarith
    · right
      have hsub : insert j' (univ.filter fun k : Fin n => k.val < j'.val) ⊆
          univ.filter fun k : Fin n => k.val < j.val := by
        intro k hk
        simp only [mem_insert, mem_filter, mem_univ, true_and] at hk ⊢
        rcases hk with rfl | hk <;> omega
      have hnot : j' ∉ univ.filter fun k : Fin n => k.val < j'.val := by simp
      have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ => hnn 0 k
      rw [Finset.sum_insert hnot] at hle
      dsimp [s]
      linarith
  · intro i i' j hne
    fin_cases i
    fin_cases i'
    exact (hne rfl).elim
  · intro i j
    fin_cases i
    have hnot : j ∉ univ.filter fun k : Fin n => k.val < j.val := by simp
    have hle := Finset.sum_le_sum_of_subset_of_nonneg
      (subset_univ (insert j (univ.filter fun k : Fin n => k.val < j.val)))
      fun k _ _ => hnn 0 k
    rw [Finset.sum_insert hnot] at hle
    dsimp [s]
    linarith [hB.1 0]

private def groupWeight {m n g : ℕ} (p : Fin m → Fin n → ℝ) (grp : Fin n → Fin g)
    (i : Fin m) (r : Fin g) : ℝ :=
  ∑ k ∈ univ.filter (fun k : Fin n => grp k = r), p i k

private def startInGroup {m n g : ℕ} (p : Fin m → Fin n → ℝ) (grp : Fin n → Fin g)
    (base : Fin m → Fin g → ℝ) (i : Fin m) (j : Fin n) : ℝ :=
  base i (grp j) + ∑ k ∈ univ.filter (fun k : Fin n => grp k = grp j ∧ k.val < j.val), p i k

private lemma feasible_of_groupSchedule {m n g : ℕ} {p : Fin m → Fin n → ℝ} {B : ℝ}
    (hnn : ∀ i j, 0 ≤ p i j) (grp : Fin n → Fin g) (base : Fin m → Fin g → ℝ)
    (hb_nn : ∀ i r, 0 ≤ base i r)
    (hb_m : ∀ i r r', r ≠ r' →
      Disjoint2 (base i r) (groupWeight p grp i r) (base i r') (groupWeight p grp i r'))
    (hb_g : ∀ i i' r, i ≠ i' →
      Disjoint2 (base i r) (groupWeight p grp i r) (base i' r) (groupWeight p grp i' r))
    (hb_end : ∀ i r, base i r + groupWeight p grp i r ≤ 3 / 2 * B) :
    ∃ s : Fin m → Fin n → ℝ, Feasible p s ∧ ∀ i j, s i j + p i j ≤ 3 / 2 * B := by
  let s := startInGroup p grp base
  have hge : ∀ i j, base i (grp j) ≤ s i j := by
    intro i j
    dsimp [s, startInGroup]
    have h0 : 0 ≤ ∑ k ∈ univ.filter (fun k : Fin n => grp k = grp j ∧ k.val < j.val), p i k :=
      Finset.sum_nonneg fun k _ => hnn i k
    linarith
  have hle : ∀ i j, s i j + p i j ≤ base i (grp j) + groupWeight p grp i (grp j) := by
    intro i j
    have hnot : j ∉ univ.filter (fun k : Fin n => grp k = grp j ∧ k.val < j.val) := by simp
    have hsub : insert j (univ.filter fun k : Fin n => grp k = grp j ∧ k.val < j.val) ⊆
        univ.filter fun k : Fin n => grp k = grp j := by
      intro k hk
      simp only [mem_insert, mem_filter, mem_univ, true_and] at hk ⊢
      rcases hk with rfl | hk
      · rfl
      · exact hk.1
    have hsum := Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ => hnn i k
    rw [Finset.sum_insert hnot] at hsum
    dsimp [s, startInGroup, groupWeight]
    linarith
  refine ⟨s, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro i j; linarith [hb_nn i (grp j), hge i j]
  · intro i j j' hne
    by_cases hgr : grp j = grp j'
    · have hval : j.val < j'.val ∨ j'.val < j.val := by
        have : j.val ≠ j'.val := fun h => hne (Fin.ext h)
        omega
      rcases hval with hlt | hlt
      · left
        have hnot : j ∉ univ.filter (fun k : Fin n => grp k = grp j ∧ k.val < j.val) := by simp
        have hsub : insert j (univ.filter fun k : Fin n => grp k = grp j ∧ k.val < j.val) ⊆
            univ.filter fun k : Fin n => grp k = grp j' ∧ k.val < j'.val := by
          intro k hk
          simp only [mem_insert, mem_filter, mem_univ, true_and] at hk ⊢
          rcases hk with rfl | hk
          · exact ⟨hgr, hlt⟩
          · exact ⟨hk.1.trans hgr, by omega⟩
        have hsum := Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ => hnn i k
        rw [Finset.sum_insert hnot] at hsum
        dsimp [s, startInGroup]
        simp only [hgr] at hsum ⊢
        linarith
      · right
        have hnot : j' ∉ univ.filter (fun k : Fin n => grp k = grp j' ∧ k.val < j'.val) := by simp
        have hsub : insert j' (univ.filter fun k : Fin n => grp k = grp j' ∧ k.val < j'.val) ⊆
            univ.filter fun k : Fin n => grp k = grp j ∧ k.val < j.val := by
          intro k hk
          simp only [mem_insert, mem_filter, mem_univ, true_and] at hk ⊢
          rcases hk with rfl | hk
          · exact ⟨hgr.symm, hlt⟩
          · exact ⟨hk.1.trans hgr.symm, by omega⟩
        have hsum := Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ => hnn i k
        rw [Finset.sum_insert hnot] at hsum
        dsimp [s, startInGroup]
        simp only [hgr] at hsum ⊢
        linarith
    · exact disjoint2_sub (hb_m i (grp j) (grp j') hgr) (hge i j) (hle i j) (hge i j') (hle i j')
  · intro i i' j hne
    exact disjoint2_sub (hb_g i i' (grp j) hne) (hge i j) (hle i j) (hge i' j) (hle i' j)
  · intro i j
    linarith [hle i j, hb_end i (grp j)]

private lemma permute_jobs {m n : ℕ} {p : Fin m → Fin n → ℝ} {B : ℝ} (σ : Equiv.Perm (Fin n))
    (h : ∃ s : Fin m → Fin n → ℝ, Feasible (fun i j => p i (σ j)) s ∧
      ∀ i j, s i j + p i (σ j) ≤ 3 / 2 * B) :
    ∃ s : Fin m → Fin n → ℝ, Feasible p s ∧ ∀ i j, s i j + p i j ≤ 3 / 2 * B := by
  rcases h with ⟨s, ⟨hs0, hsm, hsj⟩, hse⟩
  refine ⟨fun i j => s i (σ.symm j), ⟨?_, ?_, ?_⟩, ?_⟩
  · intro i j; exact hs0 i (σ.symm j)
  · intro i j j' hne
    have hne' : σ.symm j ≠ σ.symm j' := fun heq => hne (σ.symm.injective heq)
    simpa [Equiv.apply_symm_apply] using hsm i (σ.symm j) (σ.symm j') hne'
  · intro i i' j hne
    simpa [Equiv.apply_symm_apply] using hsj i i' (σ.symm j) hne
  · intro i j
    simpa [Equiv.apply_symm_apply] using hse i (σ.symm j)

private lemma permute_machines {m n : ℕ} {p : Fin m → Fin n → ℝ} {B : ℝ} (τ : Equiv.Perm (Fin m))
    (h : ∃ s : Fin m → Fin n → ℝ, Feasible (fun i j => p (τ i) j) s ∧
      ∀ i j, s i j + p (τ i) j ≤ 3 / 2 * B) :
    ∃ s : Fin m → Fin n → ℝ, Feasible p s ∧ ∀ i j, s i j + p i j ≤ 3 / 2 * B := by
  rcases h with ⟨s, ⟨hs0, hsm, hsj⟩, hse⟩
  refine ⟨fun i j => s (τ.symm i) j, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro i j; exact hs0 (τ.symm i) j
  · intro i j j' hne
    simpa [Equiv.apply_symm_apply] using hsm (τ.symm i) j j' hne
  · intro i i' j hne
    have hne' : τ.symm i ≠ τ.symm i' := fun heq => hne (τ.symm.injective heq)
    simpa [Equiv.apply_symm_apply] using hsj (τ.symm i) (τ.symm i') j hne'
  · intro i j
    simpa [Equiv.apply_symm_apply] using hse (τ.symm i) j

private lemma exists_perm_antitone : ∀ (n : ℕ) (f : Fin n → ℝ),
    ∃ σ : Equiv.Perm (Fin n), ∀ a b : Fin n, a ≤ b → f (σ b) ≤ f (σ a) := by
  intro n
  induction n with
  | zero =>
    intro f
    exact ⟨Equiv.refl _, fun a => Fin.elim0 a⟩
  | succ k ih =>
    intro f
    have hne : (univ : Finset (Fin (k + 1))).Nonempty := ⟨0, mem_univ 0⟩
    rcases Finset.exists_max_image univ f hne with ⟨j0, _, hj0⟩
    let sw : Equiv.Perm (Fin (k + 1)) := Equiv.swap 0 j0
    let f' : Fin k → ℝ := fun x => f (sw x.succ)
    rcases ih f' with ⟨σ', hσ'⟩
    let liftσ : Equiv.Perm (Fin (k + 1)) :=
      { toFun := fun i => Fin.cases 0 (fun x => (σ' x).succ) i
        invFun := fun i => Fin.cases 0 (fun x => (σ'.symm x).succ) i
        left_inv := fun i => by cases i using Fin.cases with | zero => rfl | succ x => simp
        right_inv := fun i => by cases i using Fin.cases with | zero => rfl | succ x => simp }
    refine ⟨liftσ.trans sw, ?_⟩
    intro a b hab
    cases a using Fin.cases with
    | zero =>
      have h0 : (liftσ.trans sw) 0 = j0 := by simp [liftσ, sw]
      rw [h0]
      exact hj0 _ (mem_univ _)
    | succ a' =>
      cases b using Fin.cases with
      | zero => exact False.elim (Nat.not_lt_zero _ hab)
      | succ b' =>
        have hle : a' ≤ b' := Fin.succ_le_succ_iff.mp hab
        exact hσ' a' b' hle

private lemma merge_step {m n : ℕ} {p : Fin m → Fin (n + 1) → ℝ} {B : ℝ}
    (hnn : ∀ i j, 0 ≤ p i j) (hB : BoundsLoads p B)
    (a b : Fin (n + 1)) (hab : a ≠ b)
    (hsum : (∑ i, p i a) + (∑ i, p i b) ≤ B)
    (hred : ∀ p' : Fin m → Fin n → ℝ, (∀ i j, 0 ≤ p' i j) → BoundsLoads p' B →
      ∃ s' : Fin m → Fin n → ℝ, Feasible p' s' ∧ ∀ i j, s' i j + p' i j ≤ 3 / 2 * B) :
    ∃ s : Fin m → Fin (n + 1) → ℝ, Feasible p s ∧ ∀ i j, s i j + p i j ≤ 3 / 2 * B := by
  let sw1 : Equiv.Perm (Fin (n + 1)) := Equiv.swap (Fin.last n) b
  let a1 : Fin (n + 1) := sw1.symm a
  have ha1_ne : a1 ≠ Fin.last n := by
    intro h
    apply hab
    have := congrArg sw1 h
    simp [a1, sw1] at this
    exact this
  let a0 : Fin n := ⟨a1.val, by
    have := a1.isLt
    have : a1.val ≠ n := fun hv => ha1_ne (Fin.ext hv)
    omega⟩
  let q : Fin m → Fin (n + 1) → ℝ := fun i j => p i (sw1 j)
  have hq_nn : ∀ i j, 0 ≤ q i j := fun i j => hnn i (sw1 j)
  have hq_B : BoundsLoads q B := by
    refine ⟨fun i => ?_, fun j => hB.2 (sw1 j)⟩
    have := Equiv.sum_comp sw1 (fun j => p i j)
    dsimp [q]
    rw [this]
    exact hB.1 i
  have hq_pair : (∑ i, q i a0.castSucc) + (∑ i, q i (Fin.last n)) ≤ B := by
    have h1 : sw1 a0.castSucc = a := by
      have : a0.castSucc = a1 := Fin.ext rfl
      rw [this]
      exact sw1.apply_symm_apply a
    have h2 : sw1 (Fin.last n) = b := Equiv.swap_apply_left _ _
    dsimp [q]
    rw [h1, h2]
    exact hsum
  apply permute_jobs sw1
  let p' : Fin m → Fin n → ℝ := fun i j =>
    if j = a0 then q i a0.castSucc + q i (Fin.last n) else q i j.castSucc
  have hp'_nn : ∀ i j, 0 ≤ p' i j := by
    intro i j
    dsimp [p']
    split_ifs
    · linarith [hq_nn i a0.castSucc, hq_nn i (Fin.last n)]
    · exact hq_nn i j.castSucc
  have hp'_B : BoundsLoads p' B := by
    refine ⟨fun i => ?_, fun j => ?_⟩
    · have hsplit : ∑ j : Fin n, p' i j = ∑ j : Fin (n + 1), q i j := by
        rw [Fin.sum_univ_castSucc]
        have hstep : ∑ j : Fin n, p' i j =
            (∑ j : Fin n, q i j.castSucc) + q i (Fin.last n) := by
          have h1 : ∑ j : Fin n, p' i j =
              ∑ j : Fin n, (q i j.castSucc + if j = a0 then q i (Fin.last n) else 0) := by
            apply Finset.sum_congr rfl
            intro j _
            dsimp [p']
            split_ifs with hj
            · subst hj; rfl
            · ring
          rw [h1, Finset.sum_add_distrib]
          simp
        exact hstep
      rw [hsplit]
      exact hq_B.1 i
    · dsimp [p']
      split_ifs with hj
      · rw [Finset.sum_add_distrib]
        exact hq_pair
      · exact hq_B.2 j.castSucc
  rcases hred p' hp'_nn hp'_B with ⟨s', ⟨hs0, hsm, hsj⟩, hse⟩
  let s : Fin m → Fin (n + 1) → ℝ := fun i j =>
    Fin.lastCases (s' i a0 + q i a0.castSucc) (fun k => s' i k) j
  refine ⟨s, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro i j
    cases j using Fin.lastCases with
    | last => dsimp [s]; simp; linarith [hs0 i a0, hq_nn i a0.castSucc]
    | cast k => dsimp [s]; simp; exact hs0 i k
  · intro i j j' hne
    cases j using Fin.lastCases with
    | last =>
      cases j' using Fin.lastCases with
      | last => exact (hne rfl).elim
      | cast k' =>
        dsimp [s]; simp only [Fin.lastCases_last, Fin.lastCases_castSucc]
        by_cases hk' : k' = a0
        · subst hk'; right; linarith
        · have hdisj := hsm i a0 k' (Ne.symm hk')
          have hpa : p' i a0 = q i a0.castSucc + q i (Fin.last n) := by simp [p']
          have hpk : p' i k' = q i k'.castSucc := by simp [p', hk']
          rw [hpa, hpk] at hdisj
          exact disjoint2_sub hdisj (by linarith [hq_nn i a0.castSucc]) (by linarith) le_rfl le_rfl
    | cast k =>
      cases j' using Fin.lastCases with
      | last =>
        dsimp [s]; simp only [Fin.lastCases_last, Fin.lastCases_castSucc]
        by_cases hk : k = a0
        · subst hk; left; linarith
        · have hdisj := hsm i k a0 hk
          have hpa : p' i a0 = q i a0.castSucc + q i (Fin.last n) := by simp [p']
          have hpk : p' i k = q i k.castSucc := by simp [p', hk]
          rw [hpa, hpk] at hdisj
          exact disjoint2_sub hdisj le_rfl le_rfl (by linarith [hq_nn i a0.castSucc]) (by linarith)
      | cast k' =>
        have hkk' : k ≠ k' := fun h => hne (by rw [h])
        dsimp [s]; simp only [Fin.lastCases_castSucc]
        have hdisj := hsm i k k' hkk'
        have hlk : q i k.castSucc ≤ p' i k := by
          dsimp [p']; split_ifs with h
          · subst h; linarith [hq_nn i (Fin.last n)]
          · exact le_rfl
        have hlk' : q i k'.castSucc ≤ p' i k' := by
          dsimp [p']; split_ifs with h
          · subst h; linarith [hq_nn i (Fin.last n)]
          · exact le_rfl
        exact disjoint2_sub hdisj le_rfl (by linarith) le_rfl (by linarith)
  · intro i i' j hne
    cases j using Fin.lastCases with
    | last =>
      dsimp [s]; simp only [Fin.lastCases_last]
      have hdisj := hsj i i' a0 hne
      have h1 : p' i a0 = q i a0.castSucc + q i (Fin.last n) := by simp [p']
      have h2 : p' i' a0 = q i' a0.castSucc + q i' (Fin.last n) := by simp [p']
      rw [h1, h2] at hdisj
      exact disjoint2_sub hdisj (by linarith [hq_nn i a0.castSucc]) (by linarith)
        (by linarith [hq_nn i' a0.castSucc]) (by linarith)
    | cast k =>
      dsimp [s]; simp only [Fin.lastCases_castSucc]
      have hdisj := hsj i i' k hne
      have h1 : q i k.castSucc ≤ p' i k := by
        dsimp [p']; split_ifs with h
        · subst h; linarith [hq_nn i (Fin.last n)]
        · exact le_rfl
      have h2 : q i' k.castSucc ≤ p' i' k := by
        dsimp [p']; split_ifs with h
        · subst h; linarith [hq_nn i' (Fin.last n)]
        · exact le_rfl
      exact disjoint2_sub hdisj le_rfl (by linarith) le_rfl (by linarith)
  · intro i j
    cases j using Fin.lastCases with
    | last =>
      dsimp [s]; simp only [Fin.lastCases_last]
      have he := hse i a0
      have h1 : p' i a0 = q i a0.castSucc + q i (Fin.last n) := by simp [p']
      rw [h1] at he
      linarith
    | cast k =>
      dsimp [s]; simp only [Fin.lastCases_castSucc]
      have he := hse i k
      have h1 : q i k.castSucc ≤ p' i k := by
        dsimp [p']; split_ifs with h
        · subst h; linarith [hq_nn i (Fin.last n)]
        · exact le_rfl
      linarith

private lemma twoRound_schedule {n : ℕ} {p : Fin 2 → Fin n → ℝ} {B : ℝ}
    (hnn : ∀ i j, 0 ≤ p i j) (hB : BoundsLoads p B) (grp : Fin n → Fin 2)
    (h0 : groupWeight p grp 0 0 + groupWeight p grp 1 0 ≤ 3 / 2 * B)
    (h1 : groupWeight p grp 0 1 + groupWeight p grp 1 1 ≤ 3 / 2 * B) :
    ∃ s : Fin 2 → Fin n → ℝ, Feasible p s ∧ ∀ i j, s i j + p i j ≤ 3 / 2 * B := by
  set w := groupWeight p grp
  have hwnn : ∀ i r, 0 ≤ w i r := fun i r => Finset.sum_nonneg fun k _ => hnn i k
  have hL : ∀ i, w i 0 + w i 1 ≤ B := by
    intro i
    have heq : w i 0 + w i 1 = ∑ j : Fin n, p i j := by
      dsimp [w, groupWeight]
      rw [← Finset.sum_union]
      · congr 1; ext j; simp only [mem_union, mem_filter, mem_univ, true_and]
        generalize grp j = r; fin_cases r <;> simp
      · rw [Finset.disjoint_left]; intro k hk0 hk1; simp at hk0 hk1
        rw [hk0] at hk1; exact absurd hk1 (by decide)
    rw [heq]
    exact hB.1 i
  have hBnn : 0 ≤ B := by linarith [hwnn 0 0, hwnn 0 1, hL 0]
  let base : Fin 2 → Fin 2 → ℝ := fun i r =>
    if i = r then 0 else max (w 0 0) (w 1 1)
  refine feasible_of_groupSchedule hnn grp base ?_ ?_ ?_ ?_
  · intro i r; dsimp [base]; split_ifs
    · exact le_rfl
    · exact le_trans (hwnn 0 0) (le_max_left _ _)
  · intro i r r' hne
    fin_cases i <;> fin_cases r <;> fin_cases r' <;> (try exact (hne rfl).elim)
    · left; dsimp [base]; linarith [le_max_left (w 0 0) (w 1 1)]
    · right; dsimp [base]; linarith [le_max_left (w 0 0) (w 1 1)]
    · right; dsimp [base]; linarith [le_max_right (w 0 0) (w 1 1)]
    · left; dsimp [base]; linarith [le_max_right (w 0 0) (w 1 1)]
  · intro i i' r hne
    fin_cases i <;> fin_cases i' <;> fin_cases r <;> (try exact (hne rfl).elim)
    · left; dsimp [base]; linarith [le_max_left (w 0 0) (w 1 1)]
    · right; dsimp [base]; linarith [le_max_right (w 0 0) (w 1 1)]
    · right; dsimp [base]; linarith [le_max_left (w 0 0) (w 1 1)]
    · left; dsimp [base]; linarith [le_max_right (w 0 0) (w 1 1)]
  · intro i r
    fin_cases i <;> fin_cases r <;> dsimp [base]
    · linarith [hL 0, hwnn 0 1]
    · rw [← max_add_add_right]
      exact max_le (by linarith [hL 0]) (by linarith [h1])
    · rw [← max_add_add_right]
      exact max_le (by linarith [h0]) (by linarith [hL 1])
    · linarith [hL 1, hwnn 1 0]

private lemma holdsFor_two_aux : ∀ n : ℕ, ∀ p : Fin 2 → Fin n → ℝ, (∀ i j, 0 ≤ p i j) →
    ∀ B : ℝ, BoundsLoads p B →
    ∃ s : Fin 2 → Fin n → ℝ, Feasible p s ∧ ∀ i j, s i j + p i j ≤ 3 / 2 * B := by
  intro n
  induction n with
  | zero =>
    intro p _ B _
    exact ⟨fun _ j => Fin.elim0 j, ⟨fun _ j => Fin.elim0 j, fun _ j => Fin.elim0 j,
      fun _ _ j => Fin.elim0 j⟩, fun _ j => Fin.elim0 j⟩
  | succ k ih =>
    intro p hnn B hB
    by_cases hk : k < 3
    · rcases exists_perm_antitone (k + 1) (fun j => ∑ i : Fin 2, p i j) with ⟨σ, hσ⟩
      apply permute_jobs σ
      let q : Fin 2 → Fin (k + 1) → ℝ := fun i j => p i (σ j)
      have hqnn : ∀ i j, 0 ≤ q i j := fun i j => hnn i (σ j)
      have hqB : BoundsLoads q B := by
        refine ⟨fun i => ?_, fun j => hB.2 (σ j)⟩
        have := Equiv.sum_comp σ (fun j => p i j)
        dsimp [q]; rw [this]; exact hB.1 i
      let grp : Fin (k + 1) → Fin 2 := fun j => if j.val = 0 then 0 else 1
      have hBnn : 0 ≤ B := by
        have h0 : 0 ≤ ∑ j : Fin (k + 1), q 0 j := Finset.sum_nonneg fun j _ => hqnn 0 j
        linarith [hqB.1 0]
      have hg0 : groupWeight q grp 0 0 + groupWeight q grp 1 0 ≤ 3 / 2 * B := by
        have hflt : univ.filter (fun j : Fin (k + 1) => grp j = 0) = {0} := by
          ext j; simp only [mem_filter, mem_univ, true_and, mem_singleton, grp]
          by_cases h0 : j.val = 0
          · have hj0 : j = 0 := Fin.ext h0
            simp [hj0]
          · have hne : j ≠ 0 := fun h => h0 (by rw [h]; rfl)
            simp [h0, hne]
        dsimp [groupWeight]
        rw [hflt, Finset.sum_singleton, Finset.sum_singleton]
        have hjob0 := hqB.2 0
        rw [Fin.sum_univ_two] at hjob0
        linarith
      have hg1 : groupWeight q grp 0 1 + groupWeight q grp 1 1 ≤ 3 / 2 * B := by
        have hsum_all : (∑ i : Fin 2, ∑ j : Fin (k + 1), q i j) ≤ 2 * B := by
          rw [Fin.sum_univ_two]; linarith [hqB.1 0, hqB.1 1]
        have h0_ge : ∀ j : Fin (k + 1), (∑ i : Fin 2, q i j) ≤ ∑ i : Fin 2, q i 0 := fun j =>
          hσ 0 j (Fin.zero_le j)
        have hflt : univ.filter (fun j : Fin (k + 1) => grp j = 1) = univ.erase 0 := by
          ext j; simp only [mem_filter, mem_univ, true_and, mem_erase, grp]
          by_cases h0 : j.val = 0
          · have hj0 : j = 0 := Fin.ext h0
            simp [hj0]
          · have hne : j ≠ 0 := fun h => h0 (by rw [h]; rfl)
            simp [h0, hne]
        dsimp [groupWeight]
        rw [hflt]
        have hcomb : (∑ j ∈ univ.erase (0 : Fin (k + 1)), q 0 j) +
            (∑ j ∈ univ.erase (0 : Fin (k + 1)), q 1 j) =
            ∑ j ∈ univ.erase (0 : Fin (k + 1)), (∑ i : Fin 2, q i j) := by
          rw [← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl
          intro j _; rw [Fin.sum_univ_two]
        rw [hcomb]
        have htot : (∑ i : Fin 2, q i 0) +
            (∑ j ∈ univ.erase (0 : Fin (k + 1)), (∑ i : Fin 2, q i j)) ≤ 2 * B := by
          rw [Finset.add_sum_erase univ (fun j => ∑ i : Fin 2, q i j) (mem_univ (0 : Fin (k + 1))),
              Finset.sum_comm]
          exact hsum_all
        have hcase : k = 0 ∨ k = 1 ∨ k = 2 := by omega
        rcases hcase with rfl | rfl | rfl
        · simp; linarith
        · have hsub : univ.erase (0 : Fin 2) = {1} := by decide
          rw [hsub, Finset.sum_singleton]
          linarith [hqB.2 1]
        · have hsub : univ.erase (0 : Fin 3) = {1, 2} := by decide
          rw [hsub, Finset.sum_pair (by decide)]
          have h10 := h0_ge 1
          have h20 := h0_ge 2
          rw [hsub, Finset.sum_pair (by decide)] at htot
          linarith
      exact twoRound_schedule hqnn hqB grp hg0 hg1
    · have hk4 : 4 ≤ k + 1 := by omega
      have htot : (∑ i : Fin 2, p i ⟨0, by omega⟩) + (∑ i : Fin 2, p i ⟨1, by omega⟩) +
          ((∑ i : Fin 2, p i ⟨2, by omega⟩) + (∑ i : Fin 2, p i ⟨3, by omega⟩)) ≤ 2 * B := by
        let S : Finset (Fin (k + 1)) := {⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩}
        have hle := Finset.sum_le_sum_of_subset_of_nonneg (subset_univ S)
          (f := fun j => ∑ i : Fin 2, p i j)
          (fun j _ _ => Finset.sum_nonneg fun i _ => hnn i j)
        have hS : ∑ j ∈ S, ∑ i : Fin 2, p i j =
            (∑ i : Fin 2, p i ⟨0, by omega⟩) + (∑ i : Fin 2, p i ⟨1, by omega⟩) +
            ((∑ i : Fin 2, p i ⟨2, by omega⟩) + (∑ i : Fin 2, p i ⟨3, by omega⟩)) := by
          dsimp [S]
          rw [Finset.sum_insert, Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton]
          · ring
          all_goals simp [Fin.ext_iff]
        have hsum_all : (∑ j : Fin (k + 1), ∑ i : Fin 2, p i j) ≤ 2 * B := by
          rw [Finset.sum_comm, Fin.sum_univ_two]
          linarith [hB.1 0, hB.1 1]
        linarith
      by_cases hp1 : (∑ i : Fin 2, p i ⟨0, by omega⟩) + (∑ i : Fin 2, p i ⟨1, by omega⟩) ≤ B
      · exact merge_step hnn hB ⟨0, by omega⟩ ⟨1, by omega⟩ (by simp [Fin.ext_iff]) hp1 (ih · · B ·)
      · have hp2 : (∑ i : Fin 2, p i ⟨2, by omega⟩) + (∑ i : Fin 2, p i ⟨3, by omega⟩) ≤ B := by
          linarith
        exact merge_step hnn hB ⟨2, by omega⟩ ⟨3, by omega⟩ (by simp [Fin.ext_iff]) hp2 (ih · · B ·)

private def baseC1 (w : Fin 3 → Fin 3 → ℝ) (i r : Fin 3) : ℝ :=
  match i.val, r.val with
  | 0, 0 => 0
  | 1, 1 => 0
  | 2, 2 => 0
  | 0, 1 => max (w 0 0) (w 1 1)
  | 1, 2 => max (w 1 1) (w 2 2)
  | 2, 0 => max (w 2 2) (w 0 0)
  | 0, 2 => max (max (w 0 0) (w 1 1) + w 0 1) (max (w 1 1) (w 2 2) + w 1 2)
  | 1, 0 => max (max (w 1 1) (w 2 2) + w 1 2) (max (w 2 2) (w 0 0) + w 2 0)
  | _, _ => max (max (w 2 2) (w 0 0) + w 2 0) (max (w 0 0) (w 1 1) + w 0 1)

private def baseC2 (w : Fin 3 → Fin 3 → ℝ) (i r : Fin 3) : ℝ :=
  match i.val, r.val with
  | 0, 0 => 0
  | 1, 1 => 0
  | 2, 2 => 0
  | 0, 2 => max (w 0 0) (w 2 2)
  | 1, 0 => max (w 1 1) (w 0 0)
  | 2, 1 => max (w 2 2) (w 1 1)
  | 0, 1 => max (max (w 0 0) (w 2 2) + w 0 2) (max (w 2 2) (w 1 1) + w 2 1)
  | 1, 2 => max (max (w 1 1) (w 0 0) + w 1 0) (max (w 0 0) (w 2 2) + w 0 2)
  | _, _ => max (max (w 2 2) (w 1 1) + w 2 1) (max (w 1 1) (w 0 0) + w 1 0)

private lemma schedule_c1 {n : ℕ} {p : Fin 3 → Fin n → ℝ} {B : ℝ}
    (hnn : ∀ i j, 0 ≤ p i j) (hB : BoundsLoads p B) (grp : Fin n → Fin 3)
    (h0a : groupWeight p grp 1 1 + groupWeight p grp 0 1 + groupWeight p grp 0 2 ≤ 3 / 2 * B)
    (h0b : groupWeight p grp 1 1 + groupWeight p grp 1 2 + groupWeight p grp 0 2 ≤ 3 / 2 * B)
    (h0c : groupWeight p grp 2 2 + groupWeight p grp 1 2 + groupWeight p grp 0 2 ≤ 3 / 2 * B)
    (h1a : groupWeight p grp 2 2 + groupWeight p grp 1 2 + groupWeight p grp 1 0 ≤ 3 / 2 * B)
    (h1b : groupWeight p grp 2 2 + groupWeight p grp 2 0 + groupWeight p grp 1 0 ≤ 3 / 2 * B)
    (h1c : groupWeight p grp 0 0 + groupWeight p grp 2 0 + groupWeight p grp 1 0 ≤ 3 / 2 * B)
    (h2a : groupWeight p grp 0 0 + groupWeight p grp 2 0 + groupWeight p grp 2 1 ≤ 3 / 2 * B)
    (h2b : groupWeight p grp 0 0 + groupWeight p grp 0 1 + groupWeight p grp 2 1 ≤ 3 / 2 * B)
    (h2c : groupWeight p grp 1 1 + groupWeight p grp 0 1 + groupWeight p grp 2 1 ≤ 3 / 2 * B) :
    ∃ s : Fin 3 → Fin n → ℝ, Feasible p s ∧ ∀ i j, s i j + p i j ≤ 3 / 2 * B := by
  set w := groupWeight p grp
  have hwnn : ∀ i r, 0 ≤ w i r := fun i r => Finset.sum_nonneg fun k _ => hnn i k
  have hL : ∀ i, w i 0 + w i 1 + w i 2 ≤ B := by
    intro i
    have heq : w i 0 + w i 1 + w i 2 = ∑ j : Fin n, p i j := by
      dsimp [w, groupWeight]
      have h01 : Disjoint (univ.filter fun k : Fin n => grp k = 0)
          (univ.filter fun k : Fin n => grp k = 1) := by
        rw [Finset.disjoint_left]; intro k ha hb; simp at ha hb
        rw [ha] at hb; exact absurd hb (by decide)
      have h012 : Disjoint ((univ.filter fun k : Fin n => grp k = 0) ∪
          (univ.filter fun k : Fin n => grp k = 1))
          (univ.filter fun k : Fin n => grp k = 2) := by
        rw [Finset.disjoint_left]; intro k ha hb; simp at ha hb
        rcases ha with ha | ha <;> rw [ha] at hb <;> exact absurd hb (by decide)
      rw [← Finset.sum_union h01, ← Finset.sum_union h012]
      congr 1; ext j; simp only [mem_union, mem_filter, mem_univ, true_and]
      generalize grp j = r; fin_cases r <;> simp
    rw [heq]; exact hB.1 i
  have hBnn : 0 ≤ B := by linarith [hwnn 0 0, hwnn 0 1, hwnn 0 2, hL 0]
  refine feasible_of_groupSchedule hnn grp (baseC1 w) ?_ ?_ ?_ ?_
  · intro i r; fin_cases i <;> fin_cases r <;> dsimp [baseC1]
    · exact le_rfl
    · exact le_trans (hwnn 0 0) (le_max_left _ _)
    · exact le_trans (by linarith [hwnn 0 0, hwnn 0 1, le_max_left (w 0 0) (w 1 1)])
        (le_max_left _ _)
    · exact le_trans (by linarith [hwnn 1 1, hwnn 1 2, le_max_left (w 1 1) (w 2 2)])
        (le_max_left _ _)
    · exact le_rfl
    · exact le_trans (hwnn 1 1) (le_max_left _ _)
    · exact le_trans (hwnn 2 2) (le_max_left _ _)
    · exact le_trans (by linarith [hwnn 2 2, hwnn 2 0, le_max_left (w 2 2) (w 0 0)])
        (le_max_left _ _)
    · exact le_rfl
  · intro i r r' hne
    fin_cases i <;> fin_cases r <;> fin_cases r' <;>
      (try exact (hne rfl).elim) <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, baseC1]
    · left; linarith [le_max_left (w 0 0) (w 1 1)]
    · left; linarith [le_max_left (w 0 0) (w 1 1), hwnn 0 1,
        le_max_left (max (w 0 0) (w 1 1) + w 0 1) (max (w 1 1) (w 2 2) + w 1 2)]
    · right; linarith [le_max_left (w 0 0) (w 1 1)]
    · left; exact le_max_left _ _
    · right; linarith [le_max_left (w 0 0) (w 1 1), hwnn 0 1,
        le_max_left (max (w 0 0) (w 1 1) + w 0 1) (max (w 1 1) (w 2 2) + w 1 2)]
    · right; exact le_max_left _ _
    · right; linarith [le_max_left (w 1 1) (w 2 2), hwnn 1 2,
        le_max_left (max (w 1 1) (w 2 2) + w 1 2) (max (w 2 2) (w 0 0) + w 2 0)]
    · right; exact le_max_left _ _
    · left; linarith [le_max_left (w 1 1) (w 2 2), hwnn 1 2,
        le_max_left (max (w 1 1) (w 2 2) + w 1 2) (max (w 2 2) (w 0 0) + w 2 0)]
    · left; linarith [le_max_left (w 1 1) (w 2 2)]
    · left; exact le_max_left _ _
    · right; linarith [le_max_left (w 1 1) (w 2 2)]
    · left; exact le_max_left _ _
    · right; linarith [le_max_left (w 2 2) (w 0 0)]
    · right; exact le_max_left _ _
    · right; linarith [le_max_left (w 2 2) (w 0 0), hwnn 2 0,
        le_max_left (max (w 2 2) (w 0 0) + w 2 0) (max (w 0 0) (w 1 1) + w 0 1)]
    · left; linarith [le_max_left (w 2 2) (w 0 0)]
    · left; linarith [le_max_left (w 2 2) (w 0 0), hwnn 2 0,
        le_max_left (max (w 2 2) (w 0 0) + w 2 0) (max (w 0 0) (w 1 1) + w 0 1)]
  · intro i i' r hne
    fin_cases i <;> fin_cases i' <;> fin_cases r <;>
      (try exact (hne rfl).elim) <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, baseC1]
    · left; linarith [le_max_right (w 2 2) (w 0 0), hwnn 2 0,
        le_max_right (max (w 1 1) (w 2 2) + w 1 2) (max (w 2 2) (w 0 0) + w 2 0)]
    · right; linarith [le_max_right (w 0 0) (w 1 1)]
    · right; exact le_max_right _ _
    · left; linarith [le_max_right (w 2 2) (w 0 0)]
    · left; exact le_max_right _ _
    · right; linarith [le_max_right (w 1 1) (w 2 2), hwnn 1 2,
        le_max_right (max (w 0 0) (w 1 1) + w 0 1) (max (w 1 1) (w 2 2) + w 1 2)]
    · right; linarith [le_max_right (w 2 2) (w 0 0), hwnn 2 0,
        le_max_right (max (w 1 1) (w 2 2) + w 1 2) (max (w 2 2) (w 0 0) + w 2 0)]
    · left; linarith [le_max_right (w 0 0) (w 1 1)]
    · left; exact le_max_right _ _
    · right; exact le_max_right _ _
    · left; linarith [le_max_right (w 0 0) (w 1 1), hwnn 0 1,
        le_max_right (max (w 2 2) (w 0 0) + w 2 0) (max (w 0 0) (w 1 1) + w 0 1)]
    · right; linarith [le_max_right (w 1 1) (w 2 2)]
    · right; linarith [le_max_right (w 2 2) (w 0 0)]
    · right; exact le_max_right _ _
    · left; linarith [le_max_right (w 1 1) (w 2 2), hwnn 1 2,
        le_max_right (max (w 0 0) (w 1 1) + w 0 1) (max (w 1 1) (w 2 2) + w 1 2)]
    · left; exact le_max_right _ _
    · right; linarith [le_max_right (w 0 0) (w 1 1), hwnn 0 1,
        le_max_right (max (w 2 2) (w 0 0) + w 2 0) (max (w 0 0) (w 1 1) + w 0 1)]
    · left; linarith [le_max_right (w 1 1) (w 2 2)]
  · intro i r
    have h0L : w 0 0 + w 0 1 + w 0 2 ≤ 3 / 2 * B := by linarith [hL 0]
    have h1L : w 1 1 + w 1 2 + w 1 0 ≤ 3 / 2 * B := by linarith [hL 1]
    have h2L : w 2 2 + w 2 0 + w 2 1 ≤ 3 / 2 * B := by linarith [hL 2]
    fin_cases i <;> fin_cases r <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, baseC1]
    · linarith [h0L, hwnn 0 1, hwnn 0 2]
    · rw [← max_add_add_right]
      exact max_le (by linarith [h0L, hwnn 0 2]) (by linarith [h0a, hwnn 0 2])
    · rw [← max_add_add_right, max_le_iff, ← max_add_add_right, ← max_add_add_right,
          ← max_add_add_right, ← max_add_add_right, max_le_iff, max_le_iff]
      exact ⟨⟨h0L, h0a⟩, ⟨h0b, h0c⟩⟩
    · rw [← max_add_add_right, max_le_iff, ← max_add_add_right, ← max_add_add_right,
          ← max_add_add_right, ← max_add_add_right, max_le_iff, max_le_iff]
      exact ⟨⟨h1L, h1a⟩, ⟨h1b, h1c⟩⟩
    · linarith [h1L, hwnn 1 2, hwnn 1 0]
    · rw [← max_add_add_right]
      exact max_le (by linarith [h1L, hwnn 1 0]) (by linarith [h1a, hwnn 1 0])
    · rw [← max_add_add_right]
      exact max_le (by linarith [h2L, hwnn 2 1]) (by linarith [h2a, hwnn 2 1])
    · rw [← max_add_add_right, max_le_iff, ← max_add_add_right, ← max_add_add_right,
          ← max_add_add_right, ← max_add_add_right, max_le_iff, max_le_iff]
      exact ⟨⟨h2L, h2a⟩, ⟨h2b, h2c⟩⟩
    · linarith [h2L, hwnn 2 0, hwnn 2 1]

private lemma schedule_c2 {n : ℕ} {p : Fin 3 → Fin n → ℝ} {B : ℝ}
    (hnn : ∀ i j, 0 ≤ p i j) (hB : BoundsLoads p B) (grp : Fin n → Fin 3)
    (h0a : groupWeight p grp 2 2 + groupWeight p grp 0 2 + groupWeight p grp 0 1 ≤ 3 / 2 * B)
    (h0b : groupWeight p grp 2 2 + groupWeight p grp 2 1 + groupWeight p grp 0 1 ≤ 3 / 2 * B)
    (h0c : groupWeight p grp 1 1 + groupWeight p grp 2 1 + groupWeight p grp 0 1 ≤ 3 / 2 * B)
    (h1a : groupWeight p grp 0 0 + groupWeight p grp 1 0 + groupWeight p grp 1 2 ≤ 3 / 2 * B)
    (h1b : groupWeight p grp 0 0 + groupWeight p grp 0 2 + groupWeight p grp 1 2 ≤ 3 / 2 * B)
    (h1c : groupWeight p grp 2 2 + groupWeight p grp 0 2 + groupWeight p grp 1 2 ≤ 3 / 2 * B)
    (h2a : groupWeight p grp 1 1 + groupWeight p grp 2 1 + groupWeight p grp 2 0 ≤ 3 / 2 * B)
    (h2b : groupWeight p grp 1 1 + groupWeight p grp 1 0 + groupWeight p grp 2 0 ≤ 3 / 2 * B)
    (h2c : groupWeight p grp 0 0 + groupWeight p grp 1 0 + groupWeight p grp 2 0 ≤ 3 / 2 * B) :
    ∃ s : Fin 3 → Fin n → ℝ, Feasible p s ∧ ∀ i j, s i j + p i j ≤ 3 / 2 * B := by
  set w := groupWeight p grp
  have hwnn : ∀ i r, 0 ≤ w i r := fun i r => Finset.sum_nonneg fun k _ => hnn i k
  have hL : ∀ i, w i 0 + w i 1 + w i 2 ≤ B := by
    intro i
    have heq : w i 0 + w i 1 + w i 2 = ∑ j : Fin n, p i j := by
      dsimp [w, groupWeight]
      have h01 : Disjoint (univ.filter fun k : Fin n => grp k = 0)
          (univ.filter fun k : Fin n => grp k = 1) := by
        rw [Finset.disjoint_left]; intro k ha hb; simp at ha hb
        rw [ha] at hb; exact absurd hb (by decide)
      have h012 : Disjoint ((univ.filter fun k : Fin n => grp k = 0) ∪
          (univ.filter fun k : Fin n => grp k = 1))
          (univ.filter fun k : Fin n => grp k = 2) := by
        rw [Finset.disjoint_left]; intro k ha hb; simp at ha hb
        rcases ha with ha | ha <;> rw [ha] at hb <;> exact absurd hb (by decide)
      rw [← Finset.sum_union h01, ← Finset.sum_union h012]
      congr 1; ext j; simp only [mem_union, mem_filter, mem_univ, true_and]
      generalize grp j = r; fin_cases r <;> simp
    rw [heq]; exact hB.1 i
  have hBnn : 0 ≤ B := by linarith [hwnn 0 0, hwnn 0 1, hwnn 0 2, hL 0]
  refine feasible_of_groupSchedule hnn grp (baseC2 w) ?_ ?_ ?_ ?_
  · intro i r; fin_cases i <;> fin_cases r <;> dsimp [baseC2]
    · exact le_rfl
    · exact le_trans (by linarith [hwnn 0 0, hwnn 0 2, le_max_left (w 0 0) (w 2 2)])
        (le_max_left _ _)
    · exact le_trans (hwnn 0 0) (le_max_left _ _)
    · exact le_trans (hwnn 1 1) (le_max_left _ _)
    · exact le_rfl
    · exact le_trans (by linarith [hwnn 1 1, hwnn 1 0, le_max_left (w 1 1) (w 0 0)])
        (le_max_left _ _)
    · exact le_trans (by linarith [hwnn 2 2, hwnn 2 1, le_max_left (w 2 2) (w 1 1)])
        (le_max_left _ _)
    · exact le_trans (hwnn 2 2) (le_max_left _ _)
    · exact le_rfl
  · intro i r r' hne
    fin_cases i <;> fin_cases r <;> fin_cases r' <;>
      (try exact (hne rfl).elim) <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, baseC2]
    · left; linarith [le_max_left (w 0 0) (w 2 2), hwnn 0 2,
        le_max_left (max (w 0 0) (w 2 2) + w 0 2) (max (w 2 2) (w 1 1) + w 2 1)]
    · left; linarith [le_max_left (w 0 0) (w 2 2)]
    · right; linarith [le_max_left (w 0 0) (w 2 2), hwnn 0 2,
        le_max_left (max (w 0 0) (w 2 2) + w 0 2) (max (w 2 2) (w 1 1) + w 2 1)]
    · right; exact le_max_left _ _
    · right; linarith [le_max_left (w 0 0) (w 2 2)]
    · left; exact le_max_left _ _
    · right; linarith [le_max_left (w 1 1) (w 0 0)]
    · left; exact le_max_left _ _
    · left; linarith [le_max_left (w 1 1) (w 0 0)]
    · left; linarith [le_max_left (w 1 1) (w 0 0), hwnn 1 0,
        le_max_left (max (w 1 1) (w 0 0) + w 1 0) (max (w 0 0) (w 2 2) + w 0 2)]
    · right; exact le_max_left _ _
    · right; linarith [le_max_left (w 1 1) (w 0 0), hwnn 1 0,
        le_max_left (max (w 1 1) (w 0 0) + w 1 0) (max (w 0 0) (w 2 2) + w 0 2)]
    · right; exact le_max_left _ _
    · right; linarith [le_max_left (w 2 2) (w 1 1), hwnn 2 1,
        le_max_left (max (w 2 2) (w 1 1) + w 2 1) (max (w 1 1) (w 0 0) + w 1 0)]
    · left; exact le_max_left _ _
    · right; linarith [le_max_left (w 2 2) (w 1 1)]
    · left; linarith [le_max_left (w 2 2) (w 1 1), hwnn 2 1,
        le_max_left (max (w 2 2) (w 1 1) + w 2 1) (max (w 1 1) (w 0 0) + w 1 0)]
    · left; linarith [le_max_left (w 2 2) (w 1 1)]
  · intro i i' r hne
    fin_cases i <;> fin_cases i' <;> fin_cases r <;>
      (try exact (hne rfl).elim) <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, baseC2]
    · left; linarith [le_max_right (w 1 1) (w 0 0)]
    · right; linarith [le_max_right (w 2 2) (w 1 1), hwnn 2 1,
        le_max_right (max (w 0 0) (w 2 2) + w 0 2) (max (w 2 2) (w 1 1) + w 2 1)]
    · left; exact le_max_right _ _
    · left; linarith [le_max_right (w 1 1) (w 0 0), hwnn 1 0,
        le_max_right (max (w 2 2) (w 1 1) + w 2 1) (max (w 1 1) (w 0 0) + w 1 0)]
    · right; exact le_max_right _ _
    · right; linarith [le_max_right (w 0 0) (w 2 2)]
    · right; linarith [le_max_right (w 1 1) (w 0 0)]
    · left; linarith [le_max_right (w 2 2) (w 1 1), hwnn 2 1,
        le_max_right (max (w 0 0) (w 2 2) + w 0 2) (max (w 2 2) (w 1 1) + w 2 1)]
    · right; exact le_max_right _ _
    · left; exact le_max_right _ _
    · left; linarith [le_max_right (w 2 2) (w 1 1)]
    · right; linarith [le_max_right (w 0 0) (w 2 2), hwnn 0 2,
        le_max_right (max (w 1 1) (w 0 0) + w 1 0) (max (w 0 0) (w 2 2) + w 0 2)]
    · right; linarith [le_max_right (w 1 1) (w 0 0), hwnn 1 0,
        le_max_right (max (w 2 2) (w 1 1) + w 2 1) (max (w 1 1) (w 0 0) + w 1 0)]
    · left; exact le_max_right _ _
    · left; linarith [le_max_right (w 0 0) (w 2 2)]
    · right; exact le_max_right _ _
    · right; linarith [le_max_right (w 2 2) (w 1 1)]
    · left; linarith [le_max_right (w 0 0) (w 2 2), hwnn 0 2,
        le_max_right (max (w 1 1) (w 0 0) + w 1 0) (max (w 0 0) (w 2 2) + w 0 2)]
  · intro i r
    have h0L : w 0 0 + w 0 2 + w 0 1 ≤ 3 / 2 * B := by linarith [hL 0]
    have h1L : w 1 1 + w 1 0 + w 1 2 ≤ 3 / 2 * B := by linarith [hL 1]
    have h2L : w 2 2 + w 2 1 + w 2 0 ≤ 3 / 2 * B := by linarith [hL 2]
    fin_cases i <;> fin_cases r <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, baseC2]
    · linarith [h0L, hwnn 0 1, hwnn 0 2]
    · rw [← max_add_add_right, max_le_iff, ← max_add_add_right, ← max_add_add_right,
          ← max_add_add_right, ← max_add_add_right, max_le_iff, max_le_iff]
      exact ⟨⟨h0L, h0a⟩, ⟨h0b, h0c⟩⟩
    · rw [← max_add_add_right]
      exact max_le (by linarith [h0L, hwnn 0 1]) (by linarith [h0a, hwnn 0 1])
    · rw [← max_add_add_right]
      exact max_le (by linarith [h1L, hwnn 1 2]) (by linarith [h1a, hwnn 1 2])
    · linarith [h1L, hwnn 1 0, hwnn 1 2]
    · rw [← max_add_add_right, max_le_iff, ← max_add_add_right, ← max_add_add_right,
          ← max_add_add_right, ← max_add_add_right, max_le_iff, max_le_iff]
      exact ⟨⟨h1L, h1a⟩, ⟨h1b, h1c⟩⟩
    · rw [← max_add_add_right, max_le_iff, ← max_add_add_right, ← max_add_add_right,
          ← max_add_add_right, ← max_add_add_right, max_le_iff, max_le_iff]
      exact ⟨⟨h2L, h2a⟩, ⟨h2b, h2c⟩⟩
    · rw [← max_add_add_right]
      exact max_le (by linarith [h2L, hwnn 2 0]) (by linarith [h2a, hwnn 2 0])
    · linarith [h2L, hwnn 2 0, hwnn 2 1]

private lemma sort_m3_n {n : ℕ} (hn : 0 < n) {p : Fin 3 → Fin n → ℝ} {B : ℝ}
    (hnn : ∀ i j, 0 ≤ p i j) (hB : BoundsLoads p B)
    (h : ∀ q : Fin 3 → Fin n → ℝ, (∀ i j, 0 ≤ q i j) → BoundsLoads q B →
      (∀ a b : Fin n, a ≤ b → (∑ i, q i b) ≤ ∑ i, q i a) →
      q 1 ⟨0, hn⟩ ≤ q 0 ⟨0, hn⟩ → q 2 ⟨0, hn⟩ ≤ q 1 ⟨0, hn⟩ →
      ∃ s : Fin 3 → Fin n → ℝ, Feasible q s ∧ ∀ i j, s i j + q i j ≤ 3 / 2 * B) :
    ∃ s : Fin 3 → Fin n → ℝ, Feasible p s ∧ ∀ i j, s i j + p i j ≤ 3 / 2 * B := by
  rcases exists_perm_antitone n (fun j => ∑ i : Fin 3, p i j) with ⟨σ, hσ⟩
  apply permute_jobs σ
  let p1 : Fin 3 → Fin n → ℝ := fun i j => p i (σ j)
  rcases exists_perm_antitone 3 (fun i => p1 i ⟨0, hn⟩) with ⟨τ, hτ⟩
  apply permute_machines τ
  let q : Fin 3 → Fin n → ℝ := fun i j => p1 (τ i) j
  have hqnn : ∀ i j, 0 ≤ q i j := fun i j => hnn (τ i) (σ j)
  have hqB : BoundsLoads q B := by
    refine ⟨fun i => ?_, fun j => ?_⟩
    · dsimp [q, p1]; rw [Equiv.sum_comp σ (fun j => p (τ i) j)]; exact hB.1 (τ i)
    · dsimp [q, p1]; rw [Equiv.sum_comp τ (fun i => p i (σ j))]; exact hB.2 (σ j)
  have hqjob : ∀ a b : Fin n, a ≤ b → (∑ i, q i b) ≤ ∑ i, q i a := by
    intro a b hab
    dsimp [q, p1]
    rw [Equiv.sum_comp τ (fun i => p i (σ b)), Equiv.sum_comp τ (fun i => p i (σ a))]
    exact hσ a b hab
  exact h q hqnn hqB hqjob (hτ 0 1 (by decide)) (hτ 1 2 (by decide))

private lemma m3_n3_sorted {p : Fin 3 → Fin 3 → ℝ} {B : ℝ}
    (hnn : ∀ i j, 0 ≤ p i j) (hB : BoundsLoads p B)
    (hJ : ∀ a b : Fin 3, a ≤ b → (∑ i, p i b) ≤ ∑ i, p i a)
    (hm01 : p 1 0 ≤ p 0 0) (hm12 : p 2 0 ≤ p 1 0) :
    ∃ s : Fin 3 → Fin 3 → ℝ, Feasible p s ∧ ∀ i j, s i j + p i j ≤ 3 / 2 * B := by
  have hL0 := hB.1 0; have hL1 := hB.1 1; have hL2 := hB.1 2
  have hP0 := hB.2 0; have hP1 := hB.2 1; have hP2 := hB.2 2
  have hJ01 := hJ 0 1 (by decide); have hJ12 := hJ 1 2 (by decide)
  simp only [Fin.sum_univ_three] at hL0 hL1 hL2 hP0 hP1 hP2 hJ01 hJ12
  have h00 := hnn 0 0; have h01 := hnn 0 1; have h02 := hnn 0 2
  have h10 := hnn 1 0; have h11 := hnn 1 1; have h12 := hnn 1 2
  have h20 := hnn 2 0; have h21 := hnn 2 1; have h22 := hnn 2 2
  let gA : Fin 3 → Fin 3 := fun j => match j with | 0 => 0 | 1 => 1 | 2 => 2
  let gB : Fin 3 → Fin 3 := fun j => match j with | 0 => 0 | 1 => 2 | 2 => 1
  have hwA : ∀ i r, groupWeight p gA i r = p i r := by
    intro i r; fin_cases i <;> fin_cases r <;> dsimp [groupWeight, gA] <;>
      (rw [Finset.sum_filter, Fin.sum_univ_three]; simp)
  have hwB : ∀ i, groupWeight p gB i 0 = p i 0 ∧ groupWeight p gB i 1 = p i 2 ∧
      groupWeight p gB i 2 = p i 1 := by
    intro i; fin_cases i <;> dsimp [groupWeight, gB] <;>
      refine ⟨?_, ?_, ?_⟩ <;> (rw [Finset.sum_filter, Fin.sum_univ_three]; simp)
  by_cases ha1 : p 2 2 + p 2 1 + p 0 1 ≤ 3 / 2 * B ∧
      p 0 0 + p 1 0 + p 1 2 ≤ 3 / 2 * B ∧ p 0 0 + p 0 2 + p 1 2 ≤ 3 / 2 * B
  · refine schedule_c2 hnn hB gA ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> simp only [hwA] <;> linarith
  · push Not at ha1
    refine schedule_c2 hnn hB gB ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
      simp only [(hwB 0).1, (hwB 0).2.1, (hwB 0).2.2, (hwB 1).1, (hwB 1).2.1, (hwB 1).2.2,
        (hwB 2).1, (hwB 2).2.1, (hwB 2).2.2]
    all_goals by_cases c1 : p 2 2 + p 2 1 + p 0 1 ≤ 3 / 2 * B
    all_goals by_cases c2 : p 0 0 + p 1 0 + p 1 2 ≤ 3 / 2 * B
    all_goals try linarith [ha1 c1 c2]
    all_goals linarith

private lemma m3_n4_sorted {p : Fin 3 → Fin 4 → ℝ} {B : ℝ}
    (hnn : ∀ i j, 0 ≤ p i j) (hB : BoundsLoads p B)
    (hJ : ∀ a b : Fin 4, a ≤ b → (∑ i, p i b) ≤ ∑ i, p i a)
    (hIrred : B < (∑ i, p i 2) + (∑ i, p i 3))
    (hm01 : p 1 0 ≤ p 0 0) (hm12 : p 2 0 ≤ p 1 0) :
    ∃ s : Fin 3 → Fin 4 → ℝ, Feasible p s ∧ ∀ i j, s i j + p i j ≤ 3 / 2 * B := by
  have hL0 := hB.1 0; have hL1 := hB.1 1; have hL2 := hB.1 2
  have hP0 := hB.2 0; have hP1 := hB.2 1; have hP2 := hB.2 2; have hP3 := hB.2 3
  have hJ01 := hJ 0 1 (by decide); have hJ12 := hJ 1 2 (by decide); have hJ23 := hJ 2 3 (by decide)
  simp only [Fin.sum_univ_four] at hL0 hL1 hL2
  simp only [Fin.sum_univ_three] at hP0 hP1 hP2 hP3 hJ01 hJ12 hJ23 hIrred
  have h00 := hnn 0 0; have h01 := hnn 0 1; have h02 := hnn 0 2; have h03 := hnn 0 3
  have h10 := hnn 1 0; have h11 := hnn 1 1; have h12 := hnn 1 2; have h13 := hnn 1 3
  have h20 := hnn 2 0; have h21 := hnn 2 1; have h22 := hnn 2 2; have h23 := hnn 2 3
  let g0 : Fin 4 → Fin 3 := fun j => match j with | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 2
  let g2 : Fin 4 → Fin 3 := fun j => match j with | 0 => 0 | 1 => 2 | 2 => 1 | 3 => 1
  let g3 : Fin 4 → Fin 3 := fun j => match j with | 0 => 0 | 1 => 2 | 2 => 1 | 3 => 2
  have hw0 : ∀ i, groupWeight p g0 i 0 = p i 0 ∧ groupWeight p g0 i 1 = p i 1 ∧
      groupWeight p g0 i 2 = p i 2 + p i 3 := by
    intro i; fin_cases i <;> dsimp [groupWeight, g0] <;>
      refine ⟨?_, ?_, ?_⟩ <;> (rw [Finset.sum_filter, Fin.sum_univ_four]; simp)
  have hw2 : ∀ i, groupWeight p g2 i 0 = p i 0 ∧ groupWeight p g2 i 1 = p i 2 + p i 3 ∧
      groupWeight p g2 i 2 = p i 1 := by
    intro i; fin_cases i <;> dsimp [groupWeight, g2] <;>
      refine ⟨?_, ?_, ?_⟩ <;> (rw [Finset.sum_filter, Fin.sum_univ_four]; simp)
  have hw3 : ∀ i, groupWeight p g3 i 0 = p i 0 ∧ groupWeight p g3 i 1 = p i 2 ∧
      groupWeight p g3 i 2 = p i 1 + p i 3 := by
    intro i; fin_cases i <;> dsimp [groupWeight, g3] <;>
      refine ⟨?_, ?_, ?_⟩ <;> (rw [Finset.sum_filter, Fin.sum_univ_four]; simp)
  by_cases c0b : p 1 1 + (p 1 2 + p 1 3) + (p 0 2 + p 0 3) ≤ 3 / 2 * B
  · by_cases c1a : (p 2 2 + p 2 3) + (p 1 2 + p 1 3) + p 1 0 ≤ 3 / 2 * B
    · by_cases c2a : p 0 0 + p 2 0 + p 2 1 ≤ 3 / 2 * B
      · by_cases c2b : p 0 0 + p 0 1 + p 2 1 ≤ 3 / 2 * B
        · refine schedule_c1 hnn hB g0 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
            simp only [(hw0 0).1, (hw0 0).2.1, (hw0 0).2.2, (hw0 1).1, (hw0 1).2.1, (hw0 1).2.2,
              (hw0 2).1, (hw0 2).2.1, (hw0 2).2.2] <;> linarith
        · refine schedule_c2 hnn hB g2 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
            simp only [(hw2 0).1, (hw2 0).2.1, (hw2 0).2.2, (hw2 1).1, (hw2 1).2.1, (hw2 1).2.2,
              (hw2 2).1, (hw2 2).2.1, (hw2 2).2.2] <;> linarith
      · refine schedule_c2 hnn hB g2 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
          simp only [(hw2 0).1, (hw2 0).2.1, (hw2 0).2.2, (hw2 1).1, (hw2 1).2.1, (hw2 1).2.2,
            (hw2 2).1, (hw2 2).2.1, (hw2 2).2.2] <;> linarith
    · by_cases d2a : (p 1 2 + p 1 3) + (p 2 2 + p 2 3) + p 2 0 ≤ 3 / 2 * B
      · refine schedule_c2 hnn hB g2 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
          simp only [(hw2 0).1, (hw2 0).2.1, (hw2 0).2.2, (hw2 1).1, (hw2 1).2.1, (hw2 1).2.2,
            (hw2 2).1, (hw2 2).2.1, (hw2 2).2.2] <;> linarith
      · by_cases e0b : p 1 2 + (p 1 1 + p 1 3) + (p 0 1 + p 0 3) ≤ 3 / 2 * B
        · refine schedule_c1 hnn hB g3 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
            simp only [(hw3 0).1, (hw3 0).2.1, (hw3 0).2.2, (hw3 1).1, (hw3 1).2.1, (hw3 1).2.2,
              (hw3 2).1, (hw3 2).2.1, (hw3 2).2.2] <;> linarith
        · refine schedule_c2 hnn hB g0 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
            simp only [(hw0 0).1, (hw0 0).2.1, (hw0 0).2.2, (hw0 1).1, (hw0 1).2.1, (hw0 1).2.2,
              (hw0 2).1, (hw0 2).2.1, (hw0 2).2.2] <;> linarith
  · refine schedule_c2 hnn hB g2 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
      simp only [(hw2 0).1, (hw2 0).2.1, (hw2 0).2.2, (hw2 1).1, (hw2 1).2.1, (hw2 1).2.2,
        (hw2 2).1, (hw2 2).2.1, (hw2 2).2.2] <;> linarith

private def g5_0 : Fin 5 → Fin 3 := fun j =>
  match j with | 0 => 0 | 1 => 1 | 2 => 1 | 3 => 2 | 4 => 2

private def g5_1 : Fin 5 → Fin 3 := fun j =>
  match j with | 0 => 0 | 1 => 2 | 2 => 0 | 3 => 1 | 4 => 2

private def g5_2 : Fin 5 → Fin 3 := fun j =>
  match j with | 0 => 0 | 1 => 2 | 2 => 1 | 3 => 1 | 4 => 0

private def g5_3 : Fin 5 → Fin 3 := fun j =>
  match j with | 0 => 0 | 1 => 2 | 2 => 2 | 3 => 1 | 4 => 1

private lemma hw5_0 (p : Fin 3 → Fin 5 → ℝ) (i : Fin 3) :
    groupWeight p g5_0 i 0 = p i 0 ∧ groupWeight p g5_0 i 1 = p i 1 + p i 2 ∧
      groupWeight p g5_0 i 2 = p i 3 + p i 4 := by
  fin_cases i <;> dsimp [groupWeight] <;>
    refine ⟨?_, ?_, ?_⟩ <;> (rw [Finset.sum_filter, Fin.sum_univ_five]; simp [g5_0])

private lemma hw5_1 (p : Fin 3 → Fin 5 → ℝ) (i : Fin 3) :
    groupWeight p g5_1 i 0 = p i 0 + p i 2 ∧ groupWeight p g5_1 i 1 = p i 3 ∧
      groupWeight p g5_1 i 2 = p i 1 + p i 4 := by
  fin_cases i <;> dsimp [groupWeight] <;>
    refine ⟨?_, ?_, ?_⟩ <;> (rw [Finset.sum_filter, Fin.sum_univ_five]; simp [g5_1])

private lemma hw5_2 (p : Fin 3 → Fin 5 → ℝ) (i : Fin 3) :
    groupWeight p g5_2 i 0 = p i 0 + p i 4 ∧ groupWeight p g5_2 i 1 = p i 2 + p i 3 ∧
      groupWeight p g5_2 i 2 = p i 1 := by
  fin_cases i <;> dsimp [groupWeight] <;>
    refine ⟨?_, ?_, ?_⟩ <;> (rw [Finset.sum_filter, Fin.sum_univ_five]; simp [g5_2])

private lemma hw5_3 (p : Fin 3 → Fin 5 → ℝ) (i : Fin 3) :
    groupWeight p g5_3 i 0 = p i 0 ∧ groupWeight p g5_3 i 1 = p i 3 + p i 4 ∧
      groupWeight p g5_3 i 2 = p i 1 + p i 2 := by
  fin_cases i <;> dsimp [groupWeight] <;>
    refine ⟨?_, ?_, ?_⟩ <;> (rw [Finset.sum_filter, Fin.sum_univ_five]; simp [g5_3])

private lemma m3_n5_pos {p : Fin 3 → Fin 5 → ℝ} {B : ℝ}
    (hnn : ∀ i j, 0 ≤ p i j) (hB : BoundsLoads p B)
    (hJ : ∀ a b : Fin 5, a ≤ b → (∑ i, p i b) ≤ ∑ i, p i a)
    (hIrred : B < (∑ i, p i 3) + (∑ i, p i 4))
    (hm01 : p 1 0 ≤ p 0 0) (hm12 : p 2 0 ≤ p 1 0)
    (a0a : (p 1 1 + p 1 2) + (p 0 1 + p 0 2) + (p 0 3 + p 0 4) ≤ 3 / 2 * B) :
    ∃ s : Fin 3 → Fin 5 → ℝ, Feasible p s ∧ ∀ i j, s i j + p i j ≤ 3 / 2 * B := by
  have hL0 := hB.1 0; have hL1 := hB.1 1; have hL2 := hB.1 2
  have hP0 := hB.2 0; have hP1 := hB.2 1; have hP2 := hB.2 2
  have hP3 := hB.2 3; have hP4 := hB.2 4
  have hJ01 := hJ 0 1 (by decide); have hJ12 := hJ 1 2 (by decide)
  have hJ23 := hJ 2 3 (by decide); have hJ34 := hJ 3 4 (by decide)
  simp only [Fin.sum_univ_five] at hL0 hL1 hL2
  simp only [Fin.sum_univ_three] at hP0 hP1 hP2 hP3 hP4 hJ01 hJ12 hJ23 hJ34 hIrred
  have h00 := hnn 0 0; have h01 := hnn 0 1; have h02 := hnn 0 2
  have h03 := hnn 0 3; have h04 := hnn 0 4
  have h10 := hnn 1 0; have h11 := hnn 1 1; have h12 := hnn 1 2
  have h13 := hnn 1 3; have h14 := hnn 1 4
  have h20 := hnn 2 0; have h21 := hnn 2 1; have h22 := hnn 2 2
  have h23 := hnn 2 3; have h24 := hnn 2 4
  by_cases a0b : (p 1 1 + p 1 2) + (p 1 3 + p 1 4) + (p 0 3 + p 0 4) ≤ 3 / 2 * B
  · by_cases a2a : p 0 0 + p 2 0 + (p 2 1 + p 2 2) ≤ 3 / 2 * B
    · by_cases a2b : p 0 0 + (p 0 1 + p 0 2) + (p 2 1 + p 2 2) ≤ 3 / 2 * B
      · refine schedule_c1 hnn hB g5_0 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
          simp only [(hw5_0 p 0).1, (hw5_0 p 0).2.1, (hw5_0 p 0).2.2,
            (hw5_0 p 1).1, (hw5_0 p 1).2.1, (hw5_0 p 1).2.2,
            (hw5_0 p 2).1, (hw5_0 p 2).2.1, (hw5_0 p 2).2.2] <;> linarith
      · by_cases d0a : (p 1 3 + p 1 4) + (p 0 3 + p 0 4) + (p 0 1 + p 0 2) ≤ 3 / 2 * B
        · by_cases d0b : (p 1 3 + p 1 4) + (p 1 1 + p 1 2) + (p 0 1 + p 0 2) ≤ 3 / 2 * B
          · refine schedule_c1 hnn hB g5_3 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
              simp only [(hw5_3 p 0).1, (hw5_3 p 0).2.1, (hw5_3 p 0).2.2,
                (hw5_3 p 1).1, (hw5_3 p 1).2.1, (hw5_3 p 1).2.2,
                (hw5_3 p 2).1, (hw5_3 p 2).2.1, (hw5_3 p 2).2.2] <;> linarith
          · refine schedule_c1 hnn hB g5_1 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
              simp only [(hw5_1 p 0).1, (hw5_1 p 0).2.1, (hw5_1 p 0).2.2,
                (hw5_1 p 1).1, (hw5_1 p 1).2.1, (hw5_1 p 1).2.2,
                (hw5_1 p 2).1, (hw5_1 p 2).2.1, (hw5_1 p 2).2.2] <;> linarith
        · by_cases e0b : p 1 3 + (p 1 1 + p 1 4) + (p 0 1 + p 0 4) ≤ 3 / 2 * B
          · refine schedule_c1 hnn hB g5_1 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
              simp only [(hw5_1 p 0).1, (hw5_1 p 0).2.1, (hw5_1 p 0).2.2,
                (hw5_1 p 1).1, (hw5_1 p 1).2.1, (hw5_1 p 1).2.2,
                (hw5_1 p 2).1, (hw5_1 p 2).2.1, (hw5_1 p 2).2.2] <;> linarith
          · refine schedule_c1 hnn hB g5_2 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
              simp only [(hw5_2 p 0).1, (hw5_2 p 0).2.1, (hw5_2 p 0).2.2,
                (hw5_2 p 1).1, (hw5_2 p 1).2.1, (hw5_2 p 1).2.2,
                (hw5_2 p 2).1, (hw5_2 p 2).2.1, (hw5_2 p 2).2.2] <;> linarith
    · refine schedule_c1 hnn hB g5_3 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
        simp only [(hw5_3 p 0).1, (hw5_3 p 0).2.1, (hw5_3 p 0).2.2,
          (hw5_3 p 1).1, (hw5_3 p 1).2.1, (hw5_3 p 1).2.2,
          (hw5_3 p 2).1, (hw5_3 p 2).2.1, (hw5_3 p 2).2.2] <;> linarith
  · by_cases b1a : (p 2 1 + p 2 4) + (p 1 1 + p 1 4) + (p 1 0 + p 1 2) ≤ 3 / 2 * B
    · by_cases b1b : (p 2 1 + p 2 4) + (p 2 0 + p 2 2) + (p 1 0 + p 1 2) ≤ 3 / 2 * B
      · refine schedule_c1 hnn hB g5_1 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
          simp only [(hw5_1 p 0).1, (hw5_1 p 0).2.1, (hw5_1 p 0).2.2,
            (hw5_1 p 1).1, (hw5_1 p 1).2.1, (hw5_1 p 1).2.2,
            (hw5_1 p 2).1, (hw5_1 p 2).2.1, (hw5_1 p 2).2.2] <;> linarith
      · refine schedule_c1 hnn hB g5_2 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
          simp only [(hw5_2 p 0).1, (hw5_2 p 0).2.1, (hw5_2 p 0).2.2,
            (hw5_2 p 1).1, (hw5_2 p 1).2.1, (hw5_2 p 1).2.2,
            (hw5_2 p 2).1, (hw5_2 p 2).2.1, (hw5_2 p 2).2.2] <;> linarith
    · refine schedule_c1 hnn hB g5_2 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
        simp only [(hw5_2 p 0).1, (hw5_2 p 0).2.1, (hw5_2 p 0).2.2,
          (hw5_2 p 1).1, (hw5_2 p 1).2.1, (hw5_2 p 1).2.2,
          (hw5_2 p 2).1, (hw5_2 p 2).2.1, (hw5_2 p 2).2.2] <;> linarith

private lemma m3_n5_neg {p : Fin 3 → Fin 5 → ℝ} {B : ℝ}
    (hnn : ∀ i j, 0 ≤ p i j) (hB : BoundsLoads p B)
    (hJ : ∀ a b : Fin 5, a ≤ b → (∑ i, p i b) ≤ ∑ i, p i a)
    (hIrred : B < (∑ i, p i 3) + (∑ i, p i 4))
    (hm01 : p 1 0 ≤ p 0 0) (hm12 : p 2 0 ≤ p 1 0)
    (a0a : ¬ (p 1 1 + p 1 2) + (p 0 1 + p 0 2) + (p 0 3 + p 0 4) ≤ 3 / 2 * B) :
    ∃ s : Fin 3 → Fin 5 → ℝ, Feasible p s ∧ ∀ i j, s i j + p i j ≤ 3 / 2 * B := by
  have hL0 := hB.1 0; have hL1 := hB.1 1; have hL2 := hB.1 2
  have hP0 := hB.2 0; have hP1 := hB.2 1; have hP2 := hB.2 2
  have hP3 := hB.2 3; have hP4 := hB.2 4
  have hJ01 := hJ 0 1 (by decide); have hJ12 := hJ 1 2 (by decide)
  have hJ23 := hJ 2 3 (by decide); have hJ34 := hJ 3 4 (by decide)
  simp only [Fin.sum_univ_five] at hL0 hL1 hL2
  simp only [Fin.sum_univ_three] at hP0 hP1 hP2 hP3 hP4 hJ01 hJ12 hJ23 hJ34 hIrred
  have h00 := hnn 0 0; have h01 := hnn 0 1; have h02 := hnn 0 2
  have h03 := hnn 0 3; have h04 := hnn 0 4
  have h10 := hnn 1 0; have h11 := hnn 1 1; have h12 := hnn 1 2
  have h13 := hnn 1 3; have h14 := hnn 1 4
  have h20 := hnn 2 0; have h21 := hnn 2 1; have h22 := hnn 2 2
  have h23 := hnn 2 3; have h24 := hnn 2 4
  by_cases c2a : (p 0 0 + p 0 4) + (p 2 0 + p 2 4) + (p 2 2 + p 2 3) ≤ 3 / 2 * B
  · by_cases c2b : (p 0 0 + p 0 4) + (p 0 2 + p 0 3) + (p 2 2 + p 2 3) ≤ 3 / 2 * B
    · refine schedule_c1 hnn hB g5_2 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
        simp only [(hw5_2 p 0).1, (hw5_2 p 0).2.1, (hw5_2 p 0).2.2,
          (hw5_2 p 1).1, (hw5_2 p 1).2.1, (hw5_2 p 1).2.2,
          (hw5_2 p 2).1, (hw5_2 p 2).2.1, (hw5_2 p 2).2.2] <;> linarith
    · by_cases d2a : (p 0 0 + p 0 2) + (p 2 0 + p 2 2) + p 2 3 ≤ 3 / 2 * B
      · refine schedule_c1 hnn hB g5_1 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
          simp only [(hw5_1 p 0).1, (hw5_1 p 0).2.1, (hw5_1 p 0).2.2,
            (hw5_1 p 1).1, (hw5_1 p 1).2.1, (hw5_1 p 1).2.2,
            (hw5_1 p 2).1, (hw5_1 p 2).2.1, (hw5_1 p 2).2.2] <;> linarith
      · refine schedule_c1 hnn hB g5_3 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
          simp only [(hw5_3 p 0).1, (hw5_3 p 0).2.1, (hw5_3 p 0).2.2,
            (hw5_3 p 1).1, (hw5_3 p 1).2.1, (hw5_3 p 1).2.2,
            (hw5_3 p 2).1, (hw5_3 p 2).2.1, (hw5_3 p 2).2.2] <;> linarith
  · by_cases d2a : (p 0 0 + p 0 2) + (p 2 0 + p 2 2) + p 2 3 ≤ 3 / 2 * B
    · refine schedule_c1 hnn hB g5_1 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
        simp only [(hw5_1 p 0).1, (hw5_1 p 0).2.1, (hw5_1 p 0).2.2,
          (hw5_1 p 1).1, (hw5_1 p 1).2.1, (hw5_1 p 1).2.2,
          (hw5_1 p 2).1, (hw5_1 p 2).2.1, (hw5_1 p 2).2.2] <;> linarith
    · refine schedule_c1 hnn hB g5_3 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
        simp only [(hw5_3 p 0).1, (hw5_3 p 0).2.1, (hw5_3 p 0).2.2,
          (hw5_3 p 1).1, (hw5_3 p 1).2.1, (hw5_3 p 1).2.2,
          (hw5_3 p 2).1, (hw5_3 p 2).2.1, (hw5_3 p 2).2.2] <;> linarith

private lemma m3_n5_sorted {p : Fin 3 → Fin 5 → ℝ} {B : ℝ}
    (hnn : ∀ i j, 0 ≤ p i j) (hB : BoundsLoads p B)
    (hJ : ∀ a b : Fin 5, a ≤ b → (∑ i, p i b) ≤ ∑ i, p i a)
    (hIrred : B < (∑ i, p i 3) + (∑ i, p i 4))
    (hm01 : p 1 0 ≤ p 0 0) (hm12 : p 2 0 ≤ p 1 0) :
    ∃ s : Fin 3 → Fin 5 → ℝ, Feasible p s ∧ ∀ i j, s i j + p i j ≤ 3 / 2 * B := by
  by_cases a0a : (p 1 1 + p 1 2) + (p 0 1 + p 0 2) + (p 0 3 + p 0 4) ≤ 3 / 2 * B
  · exact m3_n5_pos hnn hB hJ hIrred hm01 hm12 a0a
  · exact m3_n5_neg hnn hB hJ hIrred hm01 hm12 a0a

private def padProc {m n : ℕ} (p : Fin m → Fin n → ℝ) (i : Fin m) (j : Fin (n + 1)) : ℝ :=
  Fin.lastCases 0 (p i) j

private lemma pad_job {m n : ℕ} {p : Fin m → Fin n → ℝ} {B : ℝ}
    (h : ∃ s : Fin m → Fin (n + 1) → ℝ,
      Feasible (padProc p) s ∧ ∀ i j, s i j + padProc p i j ≤ 3 / 2 * B) :
    ∃ s : Fin m → Fin n → ℝ, Feasible p s ∧ ∀ i j, s i j + p i j ≤ 3 / 2 * B := by
  rcases h with ⟨s, ⟨hs0, hsm, hsj⟩, hse⟩
  refine ⟨fun i j => s i j.castSucc, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro i j; exact hs0 i j.castSucc
  · intro i j j' hne
    have hne' : j.castSucc ≠ j'.castSucc := fun heq => hne (Fin.castSucc_inj.mp heq)
    simpa [padProc] using hsm i j.castSucc j'.castSucc hne'
  · intro i i' j hne
    simpa [padProc] using hsj i i' j.castSucc hne
  · intro i j
    simpa [padProc] using hse i j.castSucc

private lemma pad_bounds {m n : ℕ} {p : Fin m → Fin n → ℝ} {B : ℝ}
    (hnn : ∀ i j, 0 ≤ p i j) (hB : BoundsLoads p B) (hBnn : 0 ≤ B) :
    (∀ i j, 0 ≤ padProc p i j) ∧ BoundsLoads (padProc p) B := by
  refine ⟨fun i j => ?_, ⟨fun i => ?_, fun j => ?_⟩⟩
  · cases j using Fin.lastCases with
    | last => simp [padProc]
    | cast k => simp [padProc]; exact hnn i k
  · rw [Fin.sum_univ_castSucc]
    simp only [padProc, Fin.lastCases_castSucc, Fin.lastCases_last, add_zero]
    exact hB.1 i
  · cases j using Fin.lastCases with
    | last => simp [padProc, hBnn]
    | cast k => simp only [padProc, Fin.lastCases_castSucc]; exact hB.2 k

private lemma holdsFor_three_aux : ∀ n : ℕ, ∀ p : Fin 3 → Fin n → ℝ, (∀ i j, 0 ≤ p i j) →
    ∀ B : ℝ, BoundsLoads p B →
    ∃ s : Fin 3 → Fin n → ℝ, Feasible p s ∧ ∀ i j, s i j + p i j ≤ 3 / 2 * B := by
  intro n
  induction n with
  | zero =>
    intro p _ B _
    exact ⟨fun _ j => Fin.elim0 j, ⟨fun _ j => Fin.elim0 j, fun _ j => Fin.elim0 j,
      fun _ _ j => Fin.elim0 j⟩, fun _ j => Fin.elim0 j⟩
  | succ k ih =>
    intro p hnn B hB
    have hBnn : 0 ≤ B := by
      have h0 : 0 ≤ ∑ j : Fin (k + 1), p 0 j := Finset.sum_nonneg fun j _ => hnn 0 j
      linarith [hB.1 0]
    match k with
    | 0 =>
      apply pad_job
      rcases pad_bounds hnn hB hBnn with ⟨h1, h2⟩
      apply pad_job
      rcases pad_bounds h1 h2 hBnn with ⟨h3, h4⟩
      exact sort_m3_n (by omega) h3 h4 fun q hq1 hq2 hqJ hm1 hm2 => m3_n3_sorted hq1 hq2 hqJ hm1 hm2
    | 1 =>
      apply pad_job
      rcases pad_bounds hnn hB hBnn with ⟨h1, h2⟩
      exact sort_m3_n (by omega) h1 h2 fun q hq1 hq2 hqJ hm1 hm2 => m3_n3_sorted hq1 hq2 hqJ hm1 hm2
    | 2 =>
      exact sort_m3_n (by omega) hnn hB fun q hq1 hq2 hqJ hm1 hm2 =>
        m3_n3_sorted hq1 hq2 hqJ hm1 hm2
    | 3 =>
      refine sort_m3_n (by omega) hnn hB fun q hq1 hq2 hqJ hm1 hm2 => ?_
      by_cases hmerge : (∑ i, q i 2) + (∑ i, q i 3) ≤ B
      · exact merge_step hq1 hq2 2 3 (by decide) hmerge (ih · · B ·)
      · push Not at hmerge
        exact m3_n4_sorted hq1 hq2 hqJ hmerge hm1 hm2
    | 4 =>
      refine sort_m3_n (by omega) hnn hB fun q hq1 hq2 hqJ hm1 hm2 => ?_
      by_cases hmerge : (∑ i, q i 3) + (∑ i, q i 4) ≤ B
      · exact merge_step hq1 hq2 3 4 (by decide) hmerge (ih · · B ·)
      · push Not at hmerge
        exact m3_n5_sorted hq1 hq2 hqJ hmerge hm1 hm2
    | k' + 5 =>
      have hk6 : 6 ≤ k' + 6 := by omega
      let i0 : Fin (k' + 6) := ⟨0, by omega⟩
      let i1 : Fin (k' + 6) := ⟨1, by omega⟩
      let i2 : Fin (k' + 6) := ⟨2, by omega⟩
      let i3 : Fin (k' + 6) := ⟨3, by omega⟩
      let i4 : Fin (k' + 6) := ⟨4, by omega⟩
      let i5 : Fin (k' + 6) := ⟨5, by omega⟩
      have htot : ((∑ i : Fin 3, p i i0) + (∑ i : Fin 3, p i i1)) +
          ((∑ i : Fin 3, p i i2) + (∑ i : Fin 3, p i i3)) +
          ((∑ i : Fin 3, p i i4) + (∑ i : Fin 3, p i i5)) ≤ 3 * B := by
        let S : Finset (Fin (k' + 6)) := {i0, i1, i2, i3, i4, i5}
        have hle := Finset.sum_le_sum_of_subset_of_nonneg (subset_univ S)
          (f := fun j => ∑ i : Fin 3, p i j)
          (fun j _ _ => Finset.sum_nonneg fun i _ => hnn i j)
        have hS : ∑ j ∈ S, ∑ i : Fin 3, p i j =
            ((∑ i : Fin 3, p i i0) + (∑ i : Fin 3, p i i1)) +
            ((∑ i : Fin 3, p i i2) + (∑ i : Fin 3, p i i3)) +
            ((∑ i : Fin 3, p i i4) + (∑ i : Fin 3, p i i5)) := by
          dsimp [S]
          rw [Finset.sum_insert, Finset.sum_insert, Finset.sum_insert,
              Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton]
          · ring
          all_goals simp [i0, i1, i2, i3, i4, i5, Fin.ext_iff]
        have hsum_all : (∑ j : Fin (k' + 6), ∑ i : Fin 3, p i j) ≤ 3 * B := by
          rw [Finset.sum_comm, Fin.sum_univ_three]
          linarith [hB.1 0, hB.1 1, hB.1 2]
        linarith
      by_cases hp1 : (∑ i : Fin 3, p i i0) + (∑ i : Fin 3, p i i1) ≤ B
      · exact merge_step hnn hB i0 i1 (by simp [i0, i1]) hp1 (ih · · B ·)
      · by_cases hp2 : (∑ i : Fin 3, p i i2) + (∑ i : Fin 3, p i i3) ≤ B
        · exact merge_step hnn hB i2 i3 (by simp [i2, i3]) hp2 (ih · · B ·)
        · have hp3 : (∑ i : Fin 3, p i i4) + (∑ i : Fin 3, p i i5) ≤ B := by linarith
          exact merge_step hnn hB i4 i5 (by simp [i4, i5]) hp3 (ih · · B ·)

theorem BR.solution : Boundless.Problems.Curated.OpenShopThreeHalves.FewMachines := by
  intro m hm
  have hcase : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 := by omega
  rcases hcase with rfl | rfl | rfl | rfl
  · exact holdsFor_zero
  · exact holdsFor_one
  · exact holdsFor_two_aux
  · exact holdsFor_three_aux
