import Boundless.Problems.Curated.CanonicalRamseyNumbers
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic

namespace MATH_CO_RAM_0056_Lower

open Classical
open Boundless.Problems.Curated.CanonicalRamseyNumbers

private abbrev Edge (M : ℕ) := { p : Fin M × Fin M // p.1 < p.2 }

private lemma card_edgesIn {M t : ℕ} (S : Finset (Fin M)) (hS : S.card = t) :
    (Finset.univ.filter (fun e : Edge M => e.1.1 ∈ S ∧ e.1.2 ∈ S)).card = t.choose 2 := by
  rw [← hS, ← Finset.card_powersetCard 2 S]
  refine Finset.card_bij (fun e _ => ({e.1.1, e.1.2} : Finset (Fin M))) ?_ ?_ ?_
  · intro e he
    have hmem := (Finset.mem_filter.mp he).2
    refine Finset.mem_powersetCard.mpr ⟨?_, Finset.card_pair (ne_of_lt e.2)⟩
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · exact hmem.1
    · rw [Finset.mem_singleton.mp hx']; exact hmem.2
  · intro e₁ _ e₂ _ hEq
    apply Subtype.ext
    apply Prod.ext
    · have h1 : e₁.1.1 ∈ ({e₂.1.1, e₂.1.2} : Finset (Fin M)) := hEq ▸ Finset.mem_insert_self _ _
      have h2 : e₂.1.1 ∈ ({e₁.1.1, e₁.1.2} : Finset (Fin M)) :=
        hEq.symm ▸ Finset.mem_insert_self _ _
      rcases Finset.mem_insert.mp h1 with h11 | h12
      · exact h11
      · have h12' : e₁.1.1 = e₂.1.2 := Finset.mem_singleton.mp h12
        rcases Finset.mem_insert.mp h2 with h21 | h22
        · exact h21.symm
        · have h22' : e₂.1.1 = e₁.1.2 := Finset.mem_singleton.mp h22
          exact (lt_asymm e₁.2 (h12' ▸ h22' ▸ e₂.2)).elim
    · have h1 : e₁.1.2 ∈ ({e₂.1.1, e₂.1.2} : Finset (Fin M)) :=
        hEq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      have h2 : e₂.1.2 ∈ ({e₁.1.1, e₁.1.2} : Finset (Fin M)) :=
        hEq.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      rcases Finset.mem_insert.mp h1 with h11 | h12
      · rcases Finset.mem_insert.mp h2 with h21 | h22
        · exact (lt_asymm e₁.2 (h11 ▸ h21 ▸ e₂.2)).elim
        · exact (Finset.mem_singleton.mp h22).symm
      · exact Finset.mem_singleton.mp h12
  · intro P hP
    rcases Finset.mem_powersetCard.mp hP with ⟨hPS, hPcard⟩
    obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp hPcard
    rcases lt_or_gt_of_ne huv with hlt | hgt
    · refine ⟨⟨(u, v), hlt⟩, ?_, rfl⟩
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, hPS (Finset.mem_insert_self u _),
          hPS (Finset.mem_insert_of_mem (Finset.mem_singleton_self v))⟩
    · refine ⟨⟨(v, u), hgt⟩, ?_, Finset.pair_comm v u⟩
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, hPS (Finset.mem_insert_of_mem (Finset.mem_singleton_self v)),
          hPS (Finset.mem_insert_self u _)⟩

private lemma card_const_on_subset {M : ℕ} (A : Finset (Edge M)) (b : Bool) :
    (Finset.univ.filter (fun c : Edge M → Bool => ∀ e ∈ A, c e = b)).card =
      2 ^ (Fintype.card (Edge M) - A.card) := by
  let R := { e : Edge M // e ∉ A }
  have hcardR : Fintype.card R = Fintype.card (Edge M) - A.card := by
    simp [R, Fintype.card_coe]
  have hbij : (Finset.univ.filter (fun c : Edge M → Bool => ∀ e ∈ A, c e = b)).card =
      Fintype.card (R → Bool) := by
    rw [← Finset.card_univ]
    refine Finset.card_bij (fun c _ (e : R) => c e.1) ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro c₁ hc₁ c₂ hc₂ hEq
      have h1 := (Finset.mem_filter.mp hc₁).2
      have h2 := (Finset.mem_filter.mp hc₂).2
      funext e
      by_cases he : e ∈ A
      · rw [h1 e he, h2 e he]
      · exact congrFun hEq ⟨e, he⟩
    · intro f _
      refine ⟨fun e => if h : e ∈ A then b else f ⟨e, h⟩, ?_, ?_⟩
      · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun e he => ?_⟩
        simp [he]
      · funext ⟨e, he⟩
        simp [he]
  rw [hbij, Fintype.card_fun, Fintype.card_bool, hcardR]

private lemma erdos_two_color_exists {t : ℕ} (ht : 12 ≤ t) :
    ∃ g : Fin (2 ^ (t / 3)) → Fin (2 ^ (t / 3)) → ℕ,
      (∀ u v, g u v = g v u) ∧
      (∀ u v, g u v < 2) ∧
      ∀ f : Fin t → Fin (2 ^ (t / 3)), Function.Injective f →
        ¬ (∀ i j k l : Fin t, i ≠ j → k ≠ l → g (f i) (f j) = g (f k) (f l)) := by
  let M : ℕ := 2 ^ (t / 3)
  let E : ℕ := Fintype.card (Edge M)
  let badFor (S : Finset (Fin M)) (b : Bool) : Finset (Edge M → Bool) :=
    Finset.univ.filter (fun c => ∀ e : Edge M, e.1.1 ∈ S → e.1.2 ∈ S → c e = b)
  let bad : Finset (Edge M → Bool) :=
    ((Finset.univ : Finset (Fin M)).powersetCard t).biUnion (fun S =>
      badFor S false ∪ badFor S true)
  have hbad_le : bad.card ≤ M.choose t * (2 * 2 ^ (E - t.choose 2)) := by
    calc
      bad.card
          ≤ ∑ S ∈ (Finset.univ : Finset (Fin M)).powersetCard t,
              (badFor S false ∪ badFor S true).card := Finset.card_biUnion_le
      _ ≤ ∑ _S ∈ (Finset.univ : Finset (Fin M)).powersetCard t,
              (2 * 2 ^ (E - t.choose 2)) := by
            refine Finset.sum_le_sum fun S hS => ?_
            have hScard : S.card = t := (Finset.mem_powersetCard.mp hS).2
            let A : Finset (Edge M) := Finset.univ.filter (fun e : Edge M => e.1.1 ∈ S ∧ e.1.2 ∈ S)
            have hAcard : A.card = t.choose 2 := card_edgesIn S hScard
            have hbf : ∀ b : Bool, (badFor S b).card = 2 ^ (E - t.choose 2) := by
              intro b
              have hEq : badFor S b =
                  Finset.univ.filter (fun c : Edge M → Bool => ∀ e ∈ A, c e = b) := by
                ext c
                simp only [badFor, A, Finset.mem_filter, Finset.mem_univ, true_and, and_imp]
              rw [hEq, card_const_on_subset A b, hAcard]
            calc
              (badFor S false ∪ badFor S true).card
                  ≤ (badFor S false).card + (badFor S true).card := Finset.card_union_le _ _
              _ = 2 * 2 ^ (E - t.choose 2) := by rw [hbf false, hbf true]; ring
      _ = ((Finset.univ : Finset (Fin M)).powersetCard t).card * (2 * 2 ^ (E - t.choose 2)) := by
            rw [Finset.sum_const, smul_eq_mul]
      _ = M.choose t * (2 * 2 ^ (E - t.choose 2)) := by
            rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  have hMge : t ≤ M := by
    have h4 : 4 ≤ t / 3 := by omega
    have hpow : ∀ k, 4 ≤ k → 3 * k + 2 ≤ 2 ^ k := by
      intro k hk
      induction k with
      | zero => omega
      | succ k ih =>
          by_cases hk4 : k < 4
          · have hk3 : k = 3 := by omega
            subst hk3; decide
          · have := ih (by omega)
            rw [pow_succ]; omega
    have := hpow (t / 3) h4
    change t ≤ 2 ^ (t / 3)
    omega
  have hEge : t.choose 2 ≤ E := by
    let S0 : Finset (Fin M) := Finset.univ.filter (fun x : Fin M => x.val < t)
    have hS0card : S0.card = t := by
      have : S0 =
          Finset.univ.image (fun i : Fin t => (⟨i.val, lt_of_lt_of_le i.isLt hMge⟩ : Fin M)) := by
        ext x
        simp only [S0, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        constructor
        · intro hx; exact ⟨⟨x.val, hx⟩, Fin.ext rfl⟩
        · rintro ⟨i, rfl⟩; exact i.isLt
      rw [this, Finset.card_image_of_injective]
      · simp
      · intro i j hij; exact Fin.ext (congrArg (Fin.val : Fin M → ℕ) hij)
    rw [← card_edgesIn S0 hS0card]
    exact Finset.card_le_univ _
  have hexp_lt : (t / 3) * t + 1 < t.choose 2 := by
    rw [Nat.choose_two_right]
    have hq : t / 3 * 3 ≤ t := Nat.div_mul_le_self t 3
    have h1 : 6 * ((t / 3) * t + 1) ≤ 2 * t * t + 6 := by nlinarith
    have hsub : t * (t - 1) + t = t * t := by
      cases t with | zero => omega | succ m => simp [Nat.mul_succ]
    have h2 : 2 * t * t + 9 < 3 * (t * (t - 1)) := by nlinarith
    omega
  have hcoeff_lt : M.choose t * 2 < 2 ^ (t.choose 2) := by
    calc
      M.choose t * 2 ≤ M ^ t * 2 := Nat.mul_le_mul_right 2 (Nat.choose_le_pow M t)
      _ = 2 ^ ((t / 3) * t + 1) := by
            simp only [M, ← pow_mul, pow_succ]
      _ < 2 ^ (t.choose 2) := Nat.pow_lt_pow_right (by omega) hexp_lt
  have hbad_lt : bad.card < (Finset.univ : Finset (Edge M → Bool)).card := by
    have huniv : (Finset.univ : Finset (Edge M → Bool)).card = 2 ^ E := by
      rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool]
    rw [huniv]
    have hsplit : 2 ^ E = 2 ^ (t.choose 2) * 2 ^ (E - t.choose 2) := by
      rw [← pow_add, Nat.add_sub_of_le hEge]
    rw [hsplit]
    calc
      bad.card ≤ M.choose t * (2 * 2 ^ (E - t.choose 2)) := hbad_le
      _ = (M.choose t * 2) * 2 ^ (E - t.choose 2) := by ring
      _ < 2 ^ (t.choose 2) * 2 ^ (E - t.choose 2) :=
            Nat.mul_lt_mul_of_pos_right hcoeff_lt (Nat.pos_of_ne_zero (by positivity))
  have hnot_sub : ¬ (Finset.univ : Finset (Edge M → Bool)) ⊆ bad := fun hsub =>
    not_lt_of_ge (Finset.card_le_card hsub) hbad_lt
  obtain ⟨c0, _, hc0_not_bad⟩ := Finset.not_subset.mp hnot_sub
  let g : Fin M → Fin M → ℕ := fun u v =>
    if h1 : u < v then if c0 ⟨(u, v), h1⟩ then 1 else 0
    else if h2 : v < u then if c0 ⟨(v, u), h2⟩ then 1 else 0
    else 0
  refine ⟨g, ?_, ?_, ?_⟩
  · intro u v
    dsimp only [g]
    rcases lt_trichotomy u v with hlt | rfl | hgt
    · have hnot : ¬ v < u := not_lt_of_gt hlt
      simp [hlt, hnot]
    · simp
    · have hnot : ¬ u < v := not_lt_of_gt hgt
      simp [hgt, hnot]
  · intro u v
    dsimp only [g]
    split_ifs <;> omega
  · intro f hfinj hmono
    let S : Finset (Fin M) := Finset.univ.image f
    have hScard : S.card = t := by
      rw [Finset.card_image_of_injective _ hfinj, Finset.card_univ, Fintype.card_fin]
    have hSmem : S ∈ (Finset.univ : Finset (Fin M)).powersetCard t :=
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S, hScard⟩
    let i0 : Fin t := ⟨0, by omega⟩
    let i1 : Fin t := ⟨1, by omega⟩
    have hi01 : i0 ≠ i1 := by
      intro h; have := congrArg Fin.val h; simp [i0, i1] at this
    let b : Bool := decide (g (f i0) (f i1) = 1)
    have hbad_mem : c0 ∈ badFor S b := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun e he1 he2 => ?_⟩
      rcases Finset.mem_image.mp he1 with ⟨i, _, hi⟩
      rcases Finset.mem_image.mp he2 with ⟨j, _, hj⟩
      have hij : i ≠ j := by
        intro hEq; subst hEq; rw [hi] at hj; exact ne_of_lt e.2 hj
      have hcol : g (f i) (f j) = g (f i0) (f i1) := hmono i j i0 i1 hij hi01
      have hge : g e.1.1 e.1.2 = if c0 e then 1 else 0 := by
        dsimp only [g]
        simp only [e.2, ↓reduceDIte]
      rw [← hi, ← hj, hcol] at hge
      by_cases h1 : g (f i0) (f i1) = 1
      · cases hce : c0 e
        · simp only [hce, Bool.false_eq_true, ↓reduceIte] at hge
          omega
        · simp only [b, h1, decide_true]
      · cases hce : c0 e
        · simp only [b, h1, decide_false]
        · simp only [hce, ↓reduceIte] at hge
          omega
    apply hc0_not_bad
    refine Finset.mem_biUnion.mpr ⟨S, hSmem, ?_⟩
    by_cases hb : b = false
    · rw [hb] at hbad_mem
      exact Finset.mem_union_left _ hbad_mem
    · have hbt : b = true := by cases hbv : b <;> simp_all
      rw [hbt] at hbad_mem
      exact Finset.mem_union_right _ hbad_mem

private lemma canonical_ramsey_lower : Lower := by
  refine ⟨12, by omega, 12, ?_⟩
  intro t ht hArr
  obtain ⟨g0, hg0_symm, hg0_lt, hg0_nomono⟩ := erdos_two_color_exists ht
  let M : ℕ := 2 ^ (t / 3)
  let K : ℕ := (t - 2) / 2
  let N : ℕ := 2 ^ (t ^ 2 / 12)
  have hKpos : 1 ≤ K := by omega
  have hexp_le : t ^ 2 / 12 ≤ (t / 3) * K := by
    have hq : 3 * (t / 3) + t % 3 = t := Nat.div_add_mod t 3
    have hr : t % 3 < 3 := Nat.mod_lt t (by omega)
    have hKeq : 2 * K + (t - 2) % 2 = t - 2 := Nat.div_add_mod (t - 2) 2
    have hKr : (t - 2) % 2 < 2 := Nat.mod_lt (t - 2) (by omega)
    have ht2 : (t - 2) + 2 = t := by omega
    have hmul : t ^ 2 ≤ 12 * ((t / 3) * K) + 11 := by
      have : t * t ≤ 12 * ((t / 3) * K) + 11 := by nlinarith
      simpa [sq] using this
    omega
  have hN_le : N ≤ Fintype.card (Fin K → Fin M) := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    change 2 ^ (t ^ 2 / 12) ≤ (2 ^ (t / 3)) ^ K
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by omega) hexp_le
  let eFin : (Fin K → Fin M) ≃ Fin (Fintype.card (Fin K → Fin M)) :=
    Fintype.equivFin (Fin K → Fin M)
  let emb : Fin N → (Fin K → Fin M) :=
    fun x => eFin.symm ⟨x.val, lt_of_lt_of_le x.isLt hN_le⟩
  have hemb_inj : Function.Injective emb := by
    intro x y hxy
    have hsub := eFin.symm.injective hxy
    exact Fin.ext (congrArg (Fin.val : Fin (Fintype.card (Fin K → Fin M)) → ℕ) hsub)
  let diffSet (x y : Fin K → Fin M) : Finset (Fin K) :=
    Finset.univ.filter (fun j : Fin K => x j ≠ y j)
  have hdiff_symm : ∀ x y, diffSet x y = diffSet y x := by
    intro x y; ext j; simp [diffSet, ne_comm]
  have hdiff_ne : ∀ x y, x ≠ y → (diffSet x y).Nonempty := by
    intro x y hne
    by_contra hemp
    apply hne
    funext j
    by_contra hj
    exact hemp ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
  let Cprod (x y : Fin K → Fin M) : ℕ :=
    if h : (diffSet x y).Nonempty then
      let j := (diffSet x y).min' h
      2 * j.val + g0 (x j) (y j)
    else 0
  have hCprod_symm : ∀ x y, Cprod x y = Cprod y x := by
    intro x y
    dsimp only [Cprod]
    by_cases h : (diffSet x y).Nonempty
    · have h' : (diffSet y x).Nonempty := hdiff_symm x y ▸ h
      simp only [h, h', ↓reduceDIte]
      have hmin : (diffSet x y).min' h = (diffSet y x).min' h' := by
        congr 1; exact hdiff_symm x y
      rw [hmin, hg0_symm]
    · have h' : ¬ (diffSet y x).Nonempty := hdiff_symm x y ▸ h
      simp only [h, h', ↓reduceDIte]
  have hCprod_lt : ∀ x y, Cprod x y < t - 2 := by
    intro x y
    dsimp only [Cprod]
    by_cases h : (diffSet x y).Nonempty
    · simp only [h, ↓reduceDIte]
      have hj : ((diffSet x y).min' h).val < K := ((diffSet x y).min' h).isLt
      have hg : g0 (x ((diffSet x y).min' h)) (y ((diffSet x y).min' h)) < 2 := hg0_lt _ _
      omega
    · simp only [h, ↓reduceDIte]; omega
  let c : Fin N → Fin N → ℕ := fun u v => Cprod (emb u) (emb v)
  have hcol_eq : ∀ u v : Fin N, col c u v = Cprod (emb u) (emb v) := by
    intro u v
    unfold col
    by_cases huv : u ≤ v
    · rw [min_eq_left huv, max_eq_right huv]
    · have hvu : v ≤ u := le_of_not_ge huv
      rw [min_eq_right hvu, max_eq_left hvu]
      exact hCprod_symm (emb v) (emb u)
  have hcol_lt : ∀ u v : Fin N, col c u v < t - 2 := fun u v => by
    rw [hcol_eq]; exact hCprod_lt (emb u) (emb v)
  obtain ⟨f, hfinj, hcan⟩ := hArr c
  rcases hcan with hMono | hRain | hLex
  · -- Monochromatic K_t contradicts hg0_nomono
    let u0 : Fin t := ⟨0, by omega⟩
    let u1 : Fin t := ⟨1, by omega⟩
    have hu01 : u0 ≠ u1 := by intro h; have := congrArg Fin.val h; simp [u0, u1] at this
    have hne01 : emb (f u0) ≠ emb (f u1) := fun h => hu01 (hfinj (hemb_inj h))
    have hne_set01 := hdiff_ne _ _ hne01
    let j0 : Fin K := (diffSet (emb (f u0)) (emb (f u1))).min' hne_set01
    have hdiv_mod : ∀ (i k : Fin t) (hik : i ≠ k),
        let hne := hdiff_ne (emb (f i)) (emb (f k)) (fun h => hik (hfinj (hemb_inj h)))
        (diffSet (emb (f i)) (emb (f k))).min' hne = j0 ∧
        g0 (emb (f i) j0) (emb (f k) j0) = g0 (emb (f u0) j0) (emb (f u1) j0) := by
      intro i k hik
      dsimp only
      let hne := hdiff_ne (emb (f i)) (emb (f k)) (fun h => hik (hfinj (hemb_inj h)))
      have hEq : col c (f i) (f k) = col c (f u0) (f u1) := hMono i k u0 u1 hik hu01
      rw [hcol_eq, hcol_eq] at hEq
      dsimp only [Cprod] at hEq
      simp only [hne, hne_set01, ↓reduceDIte] at hEq
      set j : Fin K := (diffSet (emb (f i)) (emb (f k))).min' hne
      have hg1 : g0 (emb (f i) j) (emb (f k) j) < 2 := hg0_lt _ _
      have hg2 : g0 (emb (f u0) j0) (emb (f u1) j0) < 2 := hg0_lt _ _
      have hEq' : 2 * j.val + g0 (emb (f i) j) (emb (f k) j) =
          2 * j0.val + g0 (emb (f u0) j0) (emb (f u1) j0) := hEq
      have hjEq : j = j0 := Fin.ext (by omega)
      refine ⟨hjEq, ?_⟩
      rw [hjEq] at hEq'
      omega
    let proj : Fin t → Fin M := fun i => emb (f i) j0
    have hproj_inj : Function.Injective proj := by
      intro i k hik
      by_contra hne_ik
      have hne := hdiff_ne (emb (f i)) (emb (f k)) (fun h => hne_ik (hfinj (hemb_inj h)))
      have hjEq := (hdiv_mod i k hne_ik).1
      have hmem : (diffSet (emb (f i)) (emb (f k))).min' hne ∈ diffSet (emb (f i)) (emb (f k)) :=
        Finset.min'_mem _ hne
      rw [hjEq] at hmem
      exact (Finset.mem_filter.mp hmem).2 hik
    apply hg0_nomono proj hproj_inj
    intro i k r s hik hrs
    rw [(hdiv_mod i k hik).2, (hdiv_mod r s hrs).2]
  · -- Rainbow K_t contradicts < t - 2 colors
    let phi : Fin (t - 1) → Fin (t - 2) := fun i =>
      ⟨col c (f ⟨0, by omega⟩) (f ⟨i.val + 1, by omega⟩), hcol_lt _ _⟩
    have hphi_inj : Function.Injective phi := by
      intro i j hij
      have hEq : col c (f ⟨0, by omega⟩) (f ⟨i.val + 1, by omega⟩) =
          col c (f ⟨0, by omega⟩) (f ⟨j.val + 1, by omega⟩) := congrArg Fin.val hij
      have hpair := hRain ⟨0, by omega⟩ ⟨i.val + 1, by omega⟩ ⟨0, by omega⟩ ⟨j.val + 1, by omega⟩
        (by simp [Fin.lt_def]) (by simp [Fin.lt_def]) hEq
      have hv := congrArg (Fin.val : Fin t → ℕ) hpair.2
      simp at hv
      exact Fin.ext hv
    have hcard := Fintype.card_le_of_injective phi hphi_inj
    simp only [Fintype.card_fin] at hcard
    omega
  · -- Lexicographic K_t contradicts < t - 2 colors
    rcases hLex with ⟨σ, κ, hκinj, hκeq⟩
    let lastIdx : Fin t := ⟨t - 1, by omega⟩
    let phi : Fin (t - 1) → Fin (t - 2) := fun i =>
      ⟨κ ⟨i.val, by omega⟩, by
        have hlt : (⟨i.val, by omega⟩ : Fin t) < lastIdx := by
          simp only [Fin.lt_def, lastIdx]; omega
        rw [← hκeq ⟨i.val, by omega⟩ lastIdx hlt]
        exact hcol_lt _ _⟩
    have hphi_inj : Function.Injective phi := by
      intro i j hij
      have hEq : κ ⟨i.val, by omega⟩ = κ ⟨j.val, by omega⟩ := congrArg Fin.val hij
      have hfin := hκinj hEq
      exact Fin.ext (congrArg (Fin.val : Fin t → ℕ) hfin)
    have hcard := Fintype.card_le_of_injective phi hphi_inj
    simp only [Fintype.card_fin] at hcard
    omega

end MATH_CO_RAM_0056_Lower

theorem BR.solution : Boundless.Problems.Curated.CanonicalRamseyNumbers.Lower :=
  MATH_CO_RAM_0056_Lower.canonical_ramsey_lower
