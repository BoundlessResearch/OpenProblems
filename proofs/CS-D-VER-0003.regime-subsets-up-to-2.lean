import Boundless.Problems.Curated.CardosoSubsetSynchronization
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Ring

namespace CardosoSubsetSynchronizationSmallSubsets

open Boundless.Problems.Curated.CardosoSubsetSynchronization

private lemma run_append {n a : ℕ} (δ : Fin a → Fin n → Fin n)
    (u v : List (Fin a)) (q : Fin n) :
    run δ (u ++ v) q = run δ v (run δ u q) := by
  simp [run, List.foldl_append]

private lemma image_run_append {n a : ℕ} (δ : Fin a → Fin n → Fin n)
    (u v : List (Fin a)) (S : Finset (Fin n)) :
    S.image (run δ (u ++ v)) = (S.image (run δ u)).image (run δ v) := by
  rw [Finset.image_image]
  congr 1
  funext q
  exact run_append δ u v q

private lemma bound_one (n : ℕ) : bound n 1 = 0 := by
  unfold bound cdiv
  have h1 : ((n : ℤ) - (1 : ℕ) + (1 : ℕ) - 1) / (1 : ℕ) = (n : ℤ) - 1 := by omega
  have h2 : ((n : ℤ) + (1 : ℕ) - 1) / (1 : ℕ) = (n : ℤ) := by omega
  rw [h1, h2]
  have h3 : 2 * (n : ℤ) - (1 : ℕ) * (n : ℤ) - 1 = (n : ℤ) - 1 := by omega
  rw [h3, sq]
  exact sub_self _

private lemma bound_two (n : ℕ) (hn : 2 ≤ n) :
    bound n 2 = ((n * (n - 1) / 2 : ℕ) : ℤ) := by
  unfold bound cdiv
  rcases Nat.mod_two_eq_zero_or_one n with hmod | hmod
  · let k := n / 2
    have hk : n = 2 * k := by omega
    rw [hk]
    have hnat : (2 * k) * (2 * k - 1) / 2 = k * (2 * k - 1) := by
      have hm : 2 * k * (2 * k - 1) = 2 * (k * (2 * k - 1)) := mul_assoc 2 k (2 * k - 1)
      rw [hm, Nat.mul_div_right _ (by omega : 0 < 2)]
    rw [hnat]
    have h1 : (((2 * k : ℕ) : ℤ) - (2 : ℕ) + (2 : ℕ) - 1) / (2 : ℕ) = (k : ℤ) - 1 := by omega
    have h2 : (((2 * k : ℕ) : ℤ) + (2 : ℕ) - 1) / (2 : ℕ) = (k : ℤ) := by omega
    rw [h1, h2]
    have h3 : 2 * ((2 * k : ℕ) : ℤ) - (2 : ℕ) * (k : ℤ) - 1 = 2 * (k : ℤ) - 1 := by omega
    have h4 : ((2 * k : ℕ) : ℤ) - 1 = 2 * (k : ℤ) - 1 := by omega
    have h5 : ((k * (2 * k - 1) : ℕ) : ℤ) = (k : ℤ) * (2 * (k : ℤ) - 1) := by
      have hcast : ((2 * k - 1 : ℕ) : ℤ) = 2 * (k : ℤ) - 1 := by omega
      rw [Nat.cast_mul, hcast]
    rw [h3, h4, h5]
    ring
  · let k := n / 2
    have hk : n = 2 * k + 1 := by omega
    rw [hk]
    have hnat : (2 * k + 1) * (2 * k + 1 - 1) / 2 = k * (2 * k + 1) := by
      have hsub : 2 * k + 1 - 1 = 2 * k := by omega
      rw [hsub]
      have hm : (2 * k + 1) * (2 * k) = 2 * (k * (2 * k + 1)) := by
        rw [mul_comm (2 * k + 1), mul_assoc]
      rw [hm, Nat.mul_div_right _ (by omega : 0 < 2)]
    rw [hnat]
    have h1 : (((2 * k + 1 : ℕ) : ℤ) - (2 : ℕ) + (2 : ℕ) - 1) / (2 : ℕ) = (k : ℤ) := by omega
    have h2 : (((2 * k + 1 : ℕ) : ℤ) + (2 : ℕ) - 1) / (2 : ℕ) = (k : ℤ) + 1 := by omega
    rw [h1, h2]
    have h3 : 2 * ((2 * k + 1 : ℕ) : ℤ) - (2 : ℕ) * ((k : ℤ) + 1) - 1 = 2 * (k : ℤ) - 1 := by omega
    have h4 : ((2 * k + 1 : ℕ) : ℤ) - 1 = 2 * (k : ℤ) := by omega
    have h5 : ((k * (2 * k + 1) : ℕ) : ℤ) = (k : ℤ) * (2 * (k : ℤ) + 1) := by
      rw [Nat.cast_mul, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    rw [h3, h4, h5]
    ring

private lemma card_strict_pairs (n : ℕ) :
    (Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2)).card = n * (n - 1) / 2 := by
  induction n with
  | zero => simp
  | succ m ih =>
    have hsplit :
        (Finset.univ.filter (fun p : Fin (m + 1) × Fin (m + 1) => p.1 < p.2)) =
        ((Finset.univ.filter (fun p : Fin m × Fin m => p.1 < p.2)).image
          (fun p => (p.1.castSucc, p.2.castSucc))) ∪
        (Finset.univ.image (fun i : Fin m => (i.castSucc, Fin.last m))) := by
      ext ⟨u, v⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
        Finset.mem_image, Prod.mk.injEq]
      constructor
      · intro huv
        by_cases hv : v = Fin.last m
        · right
          subst hv
          refine ⟨⟨u.val, huv⟩, Fin.ext rfl, rfl⟩
        · left
          have hvlt : v.val < m := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp v.isLt)
            (fun h => hv (Fin.ext h))
          have hult : u.val < m := Nat.lt_trans huv hvlt
          refine ⟨(⟨u.val, hult⟩, ⟨v.val, hvlt⟩), huv, Fin.ext rfl, Fin.ext rfl⟩
      · rintro (⟨⟨a, b⟩, hab, rfl, rfl⟩ | ⟨a, rfl, rfl⟩)
        · exact hab
        · exact a.isLt
    have hdisj : Disjoint
        ((Finset.univ.filter (fun p : Fin m × Fin m => p.1 < p.2)).image
          (fun p => (p.1.castSucc, p.2.castSucc)))
        (Finset.univ.image (fun i : Fin m => (i.castSucc, Fin.last m))) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      rcases Finset.mem_image.mp hx1 with ⟨⟨a, b⟩, _, rfl⟩
      rcases Finset.mem_image.mp hx2 with ⟨i, _, hi⟩
      have hlast : Fin.last m = b.castSucc := (Prod.mk.inj hi).2
      have : m = b.val := congrArg Fin.val hlast
      omega
    rw [hsplit, Finset.card_union_of_disjoint hdisj]
    have hinj1 : Function.Injective (fun p : Fin m × Fin m => (p.1.castSucc, p.2.castSucc)) := by
      intro p q h
      exact Prod.ext (Fin.castSucc_injective m (Prod.mk.inj h).1)
        (Fin.castSucc_injective m (Prod.mk.inj h).2)
    have hinj2 : Function.Injective (fun i : Fin m => (i.castSucc, Fin.last m)) := by
      intro i j h
      exact Fin.castSucc_injective m (Prod.mk.inj h).1
    rw [Finset.card_image_of_injective _ hinj1, Finset.card_image_of_injective _ hinj2,
      ih, Finset.card_univ, Fintype.card_fin]
    cases m with
    | zero => simp
    | succ r =>
      have h1 : (r + 1) * (r + 1 - 1) = (r + 1) * r := by
        rw [Nat.add_sub_cancel]
      have h2 : (r + 2) * (r + 2 - 1) = (r + 1) * r + 2 * (r + 1) := by
        have hs : r + 2 - 1 = r + 1 := by omega
        rw [hs]
        ring
      rw [h1, h2, Nat.add_mul_div_left _ _ (by omega : 0 < 2)]

private lemma card_image_eq_one_of_sync {n a : ℕ} {δ : Fin a → Fin n → Fin n}
    (hsync : Synchronizing δ) {S : Finset (Fin n)} (hne : S.Nonempty) :
    ∃ w : List (Fin a), (S.image (run δ w)).card = 1 := by
  rcases hsync with ⟨w, hw⟩
  refine ⟨w, ?_⟩
  have hsub : S.image (run δ w) ⊆ Finset.univ.image (run δ w) :=
    Finset.image_subset_image (Finset.subset_univ S)
  have hle : (S.image (run δ w)).card ≤ 1 := hw ▸ Finset.card_le_card hsub
  have hge : 1 ≤ (S.image (run δ w)).card := Finset.card_pos.mpr (hne.image _)
  omega

private lemma cardoso_two : CardosoAt 2 := by
  intro n a δ hsync S hcard _
  have hn : 2 ≤ n := by
    have hle : S.card ≤ Fintype.card (Fin n) := Finset.card_le_univ S
    rw [hcard, Fintype.card_fin] at hle
    exact hle
  obtain ⟨p, q, _, rfl⟩ := Finset.card_eq_two.mp hcard
  have hex : ∃ L : ℕ, ∃ w : List (Fin a), w.length = L ∧
      (({p, q} : Finset (Fin n)).image (run δ w)).card = 1 := by
    obtain ⟨w, hw⟩ := card_image_eq_one_of_sync hsync ⟨p, Finset.mem_insert_self p {q}⟩
    exact ⟨w.length, w, rfl, hw⟩
  classical
  obtain ⟨w, hwlen, hwmerge⟩ := Nat.find_spec hex
  have hmin : ∀ u : List (Fin a), (({p, q} : Finset (Fin n)).image (run δ u)).card = 1 →
      w.length ≤ u.length := by
    intro u hu
    rw [hwlen]
    exact Nat.find_min' hex ⟨u, rfl, hu⟩
  have hne : ∀ k : Fin w.length, run δ (w.take k.val) p ≠ run δ (w.take k.val) q := by
    intro k heq
    have hcard1 : (({p, q} : Finset (Fin n)).image (run δ (w.take k.val))).card = 1 := by
      simp [Finset.image_insert, Finset.image_singleton, heq]
    have hle := hmin (w.take k.val) hcard1
    have hlt : (w.take k.val).length < w.length := by
      rw [List.length_take]
      have := k.isLt
      omega
    omega
  let ordPair : Fin w.length → Fin n × Fin n := fun k =>
    let u := run δ (w.take k.val) p
    let v := run δ (w.take k.val) q
    if u < v then (u, v) else (v, u)
  have hmem : ∀ k : Fin w.length,
      ordPair k ∈ Finset.univ.filter (fun x : Fin n × Fin n => x.1 < x.2) := by
    intro k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, ordPair]
    split_ifs with h
    · exact h
    · exact lt_of_le_of_ne (not_lt.mp h) (hne k).symm
  have hinj : Function.Injective ordPair := by
    intro k1 k2 heq
    by_contra hkne
    have hset : ({p, q} : Finset (Fin n)).image (run δ (w.take k1.val)) =
        ({p, q} : Finset (Fin n)).image (run δ (w.take k2.val)) := by
      simp only [Finset.image_insert, Finset.image_singleton]
      simp only [ordPair] at heq
      split_ifs at heq
      · rcases Prod.mk.inj heq with ⟨ha, hb⟩; rw [ha, hb]
      · rcases Prod.mk.inj heq with ⟨ha, hb⟩; rw [ha, hb, Finset.pair_comm]
      · rcases Prod.mk.inj heq with ⟨ha, hb⟩; rw [ha, hb, Finset.pair_comm]
      · rcases Prod.mk.inj heq with ⟨ha, hb⟩; rw [ha, hb]
    have hcut : ∀ i j : Fin w.length, i.val < j.val →
        ({p, q} : Finset (Fin n)).image (run δ (w.take i.val)) =
        ({p, q} : Finset (Fin n)).image (run δ (w.take j.val)) → False := by
      intro i j hij hEq
      let w' := w.take i.val ++ w.drop j.val
      have hw' : (({p, q} : Finset (Fin n)).image (run δ w')).card = 1 := by
        rw [image_run_append, hEq, ← image_run_append, List.take_append_drop]
        exact hwmerge
      have hlen' : w'.length < w.length := by
        simp only [w', List.length_append, List.length_take, List.length_drop]
        have := i.isLt
        have := j.isLt
        omega
      have hle := hmin w' hw'
      omega
    rcases lt_or_gt_of_ne (fun h => hkne (Fin.ext h)) with hlt | hgt
    · exact hcut k1 k2 hlt hset
    · exact hcut k2 k1 hgt hset.symm
  have hcard_le : w.length ≤ n * (n - 1) / 2 := by
    have h1 : (Finset.univ.image ordPair).card ≤
        (Finset.univ.filter (fun x : Fin n × Fin n => x.1 < x.2)).card := by
      apply Finset.card_le_card
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨k, _, rfl⟩
      exact hmem k
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin,
      card_strict_pairs] at h1
    exact h1
  refine ⟨w, hwmerge, ?_⟩
  rw [bound_two n hn]
  exact Int.ofNat_le.mpr hcard_le

end CardosoSubsetSynchronizationSmallSubsets

theorem BR.solution : Boundless.Problems.Curated.CardosoSubsetSynchronization.SmallSubsets := by
  intro s hs
  by_cases hs0 : s = 0
  · subst hs0
    intro n a δ _ S _ h1
    omega
  · by_cases hs1 : s = 1
    · subst hs1
      intro n a δ _ S hcard _
      refine ⟨[], ?_, ?_⟩
      · have hid :
            S.image (Boundless.Problems.Curated.CardosoSubsetSynchronization.run δ []) = S := by
          ext x
          simp [Boundless.Problems.Curated.CardosoSubsetSynchronization.run]
        rw [hid, hcard]
      · rw [CardosoSubsetSynchronizationSmallSubsets.bound_one n]
        simp
    · have hs2 : s = 2 := by omega
      subst hs2
      exact CardosoSubsetSynchronizationSmallSubsets.cardoso_two
