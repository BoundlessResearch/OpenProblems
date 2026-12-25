import Boundless.Problems.Curated.TranspositionDiameterEighteen
import Mathlib.Data.Finset.Card
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Tactic

namespace CS_J_CB_0018_Lower

open Classical
open Boundless.Problems.Curated.TranspositionDiameterEighteen

private abbrev F19 := Fin 19

private def shift1 : Equiv.Perm F19 where
  toFun x := ⟨(x.val + 1) % 19, Nat.mod_lt _ (by omega)⟩
  invFun x := ⟨(x.val + 18) % 19, Nat.mod_lt _ (by omega)⟩
  left_inv x := by apply Fin.ext; dsimp only; omega
  right_inv x := by apply Fin.ext; dsimp only; omega

private lemma shift1_val (x : F19) : (shift1 x).val = (x.val + 1) % 19 := rfl

private lemma shift1_symm_val (x : F19) : (shift1.symm x).val = (x.val + 18) % 19 := rfl

private def cyc3 (a b c : F19) : Equiv.Perm F19 :=
  Equiv.swap a b * Equiv.swap b c

private lemma cyc3_apply_fst {a b c : F19} (hab : a ≠ b) (hac : a ≠ c) :
    cyc3 a b c a = b := by
  simp [cyc3, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hab hac]

private lemma cyc3_apply_snd {a b c : F19} (hac : a ≠ c) (hbc : b ≠ c) :
    cyc3 a b c b = c := by
  simp [cyc3, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hac.symm hbc.symm]

private lemma cyc3_apply_thd {a b c : F19} :
    cyc3 a b c c = a := by
  simp [cyc3, Equiv.Perm.mul_apply]

private lemma cyc3_apply_other {a b c x : F19} (hxa : x ≠ a) (hxb : x ≠ b) (hxc : x ≠ c) :
    cyc3 a b c x = x := by
  simp [cyc3, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hxb hxc,
    Equiv.swap_apply_of_ne_of_ne hxa hxb]

private lemma cyc3_conj (e : Equiv.Perm F19) (a b c : F19) :
    e * cyc3 a b c * e.symm = cyc3 (e a) (e b) (e c) := by
  refine Equiv.Perm.ext fun x => ?_
  have h1 : ∀ u v y : F19, e (Equiv.swap u v (e.symm y)) = Equiv.swap (e u) (e v) y := by
    intro u v y
    by_cases h1 : y = e u
    · subst h1; simp
    · by_cases h2 : y = e v
      · subst h2; simp
      · have hu : e.symm y ≠ u := fun h => h1 (by rw [← h, e.apply_symm_apply])
        have hv : e.symm y ≠ v := fun h => h2 (by rw [← h, e.apply_symm_apply])
        rw [Equiv.swap_apply_of_ne_of_ne hu hv, e.apply_symm_apply,
          Equiv.swap_apply_of_ne_of_ne h1 h2]
  simp only [cyc3, Equiv.Perm.mul_apply]
  calc
    e (Equiv.swap a b (Equiv.swap b c (e.symm x)))
        = e (Equiv.swap a b (e.symm (e (Equiv.swap b c (e.symm x))))) := by
            rw [e.symm_apply_apply]
    _ = Equiv.swap (e a) (e b) (e (Equiv.swap b c (e.symm x))) := h1 a b _
    _ = Equiv.swap (e a) (e b) (Equiv.swap (e b) (e c) x) := by rw [h1 b c x]

private noncomputable def orb (h : Equiv.Perm F19) (x : F19) : Finset F19 :=
  Finset.univ.filter (fun y => ∃ k : ℕ, (h ^ k) x = y)

private lemma mem_orb_iff (h : Equiv.Perm F19) (x y : F19) :
    y ∈ orb h x ↔ ∃ k : ℕ, (h ^ k) x = y := by
  simp [orb]

private lemma pow_mem_orb (h : Equiv.Perm F19) (x : F19) (k : ℕ) :
    (h ^ k) x ∈ orb h x :=
  (mem_orb_iff h x _).mpr ⟨k, rfl⟩

private lemma self_mem_orb (h : Equiv.Perm F19) (x : F19) : x ∈ orb h x :=
  (mem_orb_iff h x x).mpr ⟨0, rfl⟩

private lemma orb_mem_symm (h : Equiv.Perm F19) {x y : F19} (hy : y ∈ orb h x) :
    x ∈ orb h y := by
  rcases (mem_orb_iff h x y).mp hy with ⟨k, rfl⟩
  have hcycle : ∃ p, 0 < p ∧ (h ^ p) x = x := by
    have hcard : (Finset.univ : Finset (Fin 20)).card > (Finset.univ : Finset F19).card := by simp
    obtain ⟨i, _, j, _, hij, heq⟩ :=
      Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard
        (f := fun r : Fin 20 => (h ^ r.val) x) (fun _ _ => Finset.mem_univ _)
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
    · refine ⟨j.val - i.val, by omega, ?_⟩
      have hadd : i.val + (j.val - i.val) = j.val := by omega
      exact (h ^ i.val).injective
        (by rw [← Equiv.Perm.mul_apply, ← pow_add, hadd]; exact heq.symm)
    · refine ⟨i.val - j.val, by omega, ?_⟩
      have hadd : j.val + (i.val - j.val) = i.val := by omega
      exact (h ^ j.val).injective
        (by rw [← Equiv.Perm.mul_apply, ← pow_add, hadd]; exact heq)
  obtain ⟨p, hp0, hpx⟩ := hcycle
  have hpow_mul : ∀ q : ℕ, (h ^ (p * q)) x = x := by
    intro q
    induction q with
    | zero => simp
    | succ q ih => rw [Nat.mul_succ, pow_add, Equiv.Perm.mul_apply, hpx, ih]
  let r := p * (k + 1) - k
  have hadd : r + k = p * (k + 1) := by
    have : k ≤ p * (k + 1) := by nlinarith
    omega
  refine (mem_orb_iff h ((h ^ k) x) x).mpr ⟨r, ?_⟩
  rw [← Equiv.Perm.mul_apply, ← pow_add, hadd, hpow_mul]

private lemma orb_eq_of_mem (h : Equiv.Perm F19) {x y : F19} (hy : y ∈ orb h x) :
    orb h y = orb h x := by
  ext z
  rw [mem_orb_iff, mem_orb_iff]
  constructor
  · rintro ⟨m, rfl⟩
    rcases (mem_orb_iff h x y).mp hy with ⟨k, rfl⟩
    exact ⟨m + k, by rw [pow_add, Equiv.Perm.mul_apply]⟩
  · rintro ⟨m, rfl⟩
    rcases (mem_orb_iff h y x).mp (orb_mem_symm h hy) with ⟨k, rfl⟩
    exact ⟨m + k, by rw [pow_add, Equiv.Perm.mul_apply]⟩

private lemma orb_disjoint_of_ne (h : Equiv.Perm F19) {x y : F19} (hne : orb h x ≠ orb h y) :
    Disjoint (orb h x) (orb h y) := by
  rw [Finset.disjoint_left]
  intro z hzx hzy
  apply hne
  rw [← orb_eq_of_mem h hzx, orb_eq_of_mem h hzy]

private lemma orb_map_mem (h : Equiv.Perm F19) {x y : F19} (hy : y ∈ orb h x) :
    h y ∈ orb h x := by
  rcases (mem_orb_iff h x y).mp hy with ⟨k, rfl⟩
  exact (mem_orb_iff h x _).mpr ⟨k + 1, by rw [pow_succ', Equiv.Perm.mul_apply]⟩

private lemma orb_symm_mem (h : Equiv.Perm F19) {x y : F19} (hy : y ∈ orb h x) :
    h.symm y ∈ orb h x := by
  have hy' : y ∈ orb h (h.symm y) :=
    (mem_orb_iff h (h.symm y) y).mpr ⟨1, by simp⟩
  have heq : orb h (h.symm y) = orb h y := (orb_eq_of_mem h hy').symm
  rw [← orb_eq_of_mem h hy, ← heq]
  exact self_mem_orb h (h.symm y)

private lemma orb_conj (e h : Equiv.Perm F19) (x : F19) :
    orb (e * h * e.symm) (e x) = (orb h x).image e := by
  have hpow : ∀ m : ℕ, ((e * h * e.symm) ^ m) (e x) = e ((h ^ m) x) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
        rw [pow_succ', pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ih]
        simp [Equiv.Perm.mul_apply]
  ext y
  rw [mem_orb_iff, Finset.mem_image]
  constructor
  · rintro ⟨k, rfl⟩
    exact ⟨(h ^ k) x, pow_mem_orb h x k, (hpow k).symm⟩
  · rintro ⟨z, hz, rfl⟩
    rcases (mem_orb_iff h x z).mp hz with ⟨k, rfl⟩
    exact ⟨k, hpow k⟩

private noncomputable def orbits (h : Equiv.Perm F19) : Finset (Finset F19) :=
  Finset.univ.image (orb h)

private noncomputable def codd (h : Equiv.Perm F19) : ℕ :=
  ((orbits h).filter (fun O => Odd O.card)).card

private lemma codd_conj (e h : Equiv.Perm F19) :
    codd (e * h * e.symm) = codd h := by
  unfold codd orbits
  refine Finset.card_bij (fun O _ => O.image e.symm) ?_ ?_ ?_
  · intro O hO
    rcases Finset.mem_filter.mp hO with ⟨hOorb, hOodd⟩
    rcases Finset.mem_image.mp hOorb with ⟨y, _, rfl⟩
    refine Finset.mem_filter.mpr ⟨?_, ?_⟩
    · refine Finset.mem_image.mpr ⟨e.symm y, Finset.mem_univ _, ?_⟩
      have h1 := orb_conj e h (e.symm y)
      rw [e.apply_symm_apply] at h1
      rw [h1]
      ext z
      simp only [Finset.mem_image]
      constructor
      · intro hz; exact ⟨e z, ⟨z, hz, rfl⟩, e.symm_apply_apply z⟩
      · rintro ⟨w, ⟨z, hz, rfl⟩, rfl⟩; simpa using hz
    · rwa [Finset.card_image_of_injective _ e.symm.injective]
  · intro O₁ _ O₂ _ hEq
    ext y
    have h1 := Finset.ext_iff.mp hEq (e.symm y)
    simp only [Finset.mem_image, e.symm.injective.eq_iff, exists_eq_right] at h1
    exact h1
  · intro O hO
    rcases Finset.mem_filter.mp hO with ⟨hOorb, hOodd⟩
    rcases Finset.mem_image.mp hOorb with ⟨x, _, rfl⟩
    refine ⟨orb (e * h * e.symm) (e x), ?_, ?_⟩
    · refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨e x, Finset.mem_univ _, rfl⟩, ?_⟩
      rw [orb_conj, Finset.card_image_of_injective _ e.injective]
      exact hOodd
    · rw [orb_conj]
      ext z
      simp only [Finset.mem_image]
      constructor
      · rintro ⟨w, ⟨a, ha, rfl⟩, rfl⟩; simpa using ha
      · intro hz; exact ⟨e z, ⟨z, hz, rfl⟩, e.symm_apply_apply z⟩

private lemma codd_one : codd 1 = 19 := by
  have horb : ∀ x : F19, orb 1 x = {x} := by
    intro x; ext y; rw [mem_orb_iff, Finset.mem_singleton]; simp [eq_comm]
  have hcard : orbits 1 = Finset.univ.image (fun x : F19 => ({x} : Finset F19)) := by
    unfold orbits; ext O; simp only [Finset.mem_image, Finset.mem_univ, true_and, horb]
  unfold codd
  rw [hcard]
  have hfilt :
      (Finset.univ.image (fun x : F19 => ({x} : Finset F19))).filter (fun O => Odd O.card) =
        Finset.univ.image (fun x : F19 => ({x} : Finset F19)) := by
    ext O
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and, and_iff_left_iff_imp]
    rintro ⟨x, rfl⟩; simp
  rw [hfilt, Finset.card_image_of_injective _ Finset.singleton_injective]
  simp

private lemma orb_swap_eq_of_not_mem (h : Equiv.Perm F19) (u v x : F19)
    (hu : u ∉ orb h x) (hv : v ∉ orb h x) :
    orb (Equiv.swap u v * h) x = orb h x := by
  have hpow : ∀ k : ℕ, ((Equiv.swap u v * h) ^ k) x = (h ^ k) x := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
        rw [pow_succ', pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ih]
        simp only [Equiv.Perm.mul_apply]
        have hmem : h ((h ^ k) x) ∈ orb h x := orb_map_mem h (pow_mem_orb h x k)
        have h1 : h ((h ^ k) x) ≠ u := fun heq => hu (heq ▸ hmem)
        have h2 : h ((h ^ k) x) ≠ v := fun heq => hv (heq ▸ hmem)
        exact Equiv.swap_apply_of_ne_of_ne h1 h2
  ext y
  rw [mem_orb_iff, mem_orb_iff]
  simp only [hpow]

private lemma swap_merge_orbits (h : Equiv.Perm F19) (u v : F19)
    (hne_orb : orb h u ≠ orb h v) :
    orb (Equiv.swap u v * h) u = orb h u ∪ orb h v ∧
    orb (Equiv.swap u v * h) v = orb h u ∪ orb h v := by
  let h' := Equiv.swap u v * h
  have hdisj : Disjoint (orb h u) (orb h v) := orb_disjoint_of_ne h hne_orb
  have hclosed : ∀ z ∈ orb h u ∪ orb h v, h' z ∈ orb h u ∪ orb h v := by
    intro z hz
    simp only [h', Equiv.Perm.mul_apply]
    rcases Finset.mem_union.mp hz with hzu | hzv
    · have hmz : h z ∈ orb h u := orb_map_mem h hzu
      by_cases h1 : h z = u
      · rw [h1, Equiv.swap_apply_left]; exact Finset.mem_union_right _ (self_mem_orb h v)
      · have h2 : h z ≠ v := fun heq => Finset.disjoint_left.mp hdisj hmz (heq ▸ self_mem_orb h v)
        rw [Equiv.swap_apply_of_ne_of_ne h1 h2]; exact Finset.mem_union_left _ hmz
    · have hmz : h z ∈ orb h v := orb_map_mem h hzv
      by_cases h2 : h z = v
      · rw [h2, Equiv.swap_apply_right]; exact Finset.mem_union_left _ (self_mem_orb h u)
      · have h1 : h z ≠ u := fun heq => Finset.disjoint_left.mp hdisj (heq ▸ self_mem_orb h u) hmz
        rw [Equiv.swap_apply_of_ne_of_ne h1 h2]; exact Finset.mem_union_right _ hmz
  have hpow_sub : ∀ x ∈ orb h u ∪ orb h v, orb h' x ⊆ orb h u ∪ orb h v := by
    intro x hx y hy
    rcases (mem_orb_iff h' x y).mp hy with ⟨k, rfl⟩
    clear hy
    induction k with
    | zero => exact hx
    | succ k ih => rw [pow_succ', Equiv.Perm.mul_apply]; exact hclosed _ ih
  have hu_reach : ∀ z ∈ orb h u, z ∈ orb h' u := by
    intro z hz
    rcases (mem_orb_iff h u z).mp hz with ⟨k, rfl⟩
    let P : ℕ → Prop := fun m => (h ^ m) u = (h ^ k) u
    have hEx : ∃ m, P m := ⟨k, rfl⟩
    let m := Nat.find hEx
    have hmEq : (h ^ m) u = (h ^ k) u := Nat.find_spec hEx
    rw [← hmEq]
    have hstep : ∀ j ≤ m, (h' ^ j) u = (h ^ j) u := by
      intro j
      induction j with
      | zero => intro _; simp
      | succ j ih =>
          intro hjle
          rw [pow_succ', pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ih (by omega)]
          simp only [Equiv.Perm.mul_apply]
          have hmem : h ((h ^ j) u) ∈ orb h u := orb_map_mem h (pow_mem_orb h u j)
          have hneqv : h ((h ^ j) u) ≠ v :=
            fun heq => Finset.disjoint_left.mp hdisj hmem (heq ▸ self_mem_orb h v)
          by_cases hnequ : h ((h ^ j) u) = u
          · exfalso
            have h1 : (h ^ (j + 1)) u = u := by
              rw [pow_succ', Equiv.Perm.mul_apply]; exact hnequ
            have hsub : (h ^ (m - (j + 1))) u = (h ^ k) u := by
              have hadd : (m - (j + 1)) + (j + 1) = m := by omega
              have hspec := hmEq
              rw [← hadd, pow_add, Equiv.Perm.mul_apply, h1] at hspec
              exact hspec
            exact Nat.find_min hEx (by omega : m - (j + 1) < m) hsub
          · exact Equiv.swap_apply_of_ne_of_ne hnequ hneqv
    exact (mem_orb_iff h' u _).mpr ⟨m, hstep m le_rfl⟩
  have hv_mem_u : v ∈ orb h' u := by
    have hpre : h.symm u ∈ orb h u := orb_symm_mem h (self_mem_orb h u)
    have h1 : h.symm u ∈ orb h' u := hu_reach (h.symm u) hpre
    have h2 : h' (h.symm u) ∈ orb h' u := orb_map_mem h' h1
    simpa [h', Equiv.Perm.mul_apply] using h2
  have hv_reach : ∀ z ∈ orb h v, z ∈ orb h' v := by
    intro z hz
    rcases (mem_orb_iff h v z).mp hz with ⟨k, rfl⟩
    let P : ℕ → Prop := fun m => (h ^ m) v = (h ^ k) v
    have hEx : ∃ m, P m := ⟨k, rfl⟩
    let m := Nat.find hEx
    have hmEq : (h ^ m) v = (h ^ k) v := Nat.find_spec hEx
    rw [← hmEq]
    have hstep : ∀ j ≤ m, (h' ^ j) v = (h ^ j) v := by
      intro j
      induction j with
      | zero => intro _; simp
      | succ j ih =>
          intro hjle
          rw [pow_succ', pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ih (by omega)]
          simp only [Equiv.Perm.mul_apply]
          have hmem : h ((h ^ j) v) ∈ orb h v := orb_map_mem h (pow_mem_orb h v j)
          have hnequ : h ((h ^ j) v) ≠ u :=
            fun heq => Finset.disjoint_left.mp hdisj (heq ▸ self_mem_orb h u) hmem
          by_cases hneqv : h ((h ^ j) v) = v
          · exfalso
            have h1 : (h ^ (j + 1)) v = v := by
              rw [pow_succ', Equiv.Perm.mul_apply]; exact hneqv
            have hsub : (h ^ (m - (j + 1))) v = (h ^ k) v := by
              have hadd : (m - (j + 1)) + (j + 1) = m := by omega
              have hspec := hmEq
              rw [← hadd, pow_add, Equiv.Perm.mul_apply, h1] at hspec
              exact hspec
            exact Nat.find_min hEx (by omega : m - (j + 1) < m) hsub
          · exact Equiv.swap_apply_of_ne_of_ne hnequ hneqv
    exact (mem_orb_iff h' v _).mpr ⟨m, hstep m le_rfl⟩
  have heq_uv : orb h' v = orb h' u := orb_eq_of_mem h' hv_mem_u
  have hEq : orb h' u = orb h u ∪ orb h v := by
    apply Finset.Subset.antisymm
    · exact hpow_sub u (Finset.mem_union_left _ (self_mem_orb h u))
    · intro z hz
      rcases Finset.mem_union.mp hz with hzu | hzv
      · exact hu_reach z hzu
      · rw [← heq_uv]; exact hv_reach z hzv
  exact ⟨hEq, heq_uv.trans hEq⟩

private lemma swap_split_orbits (h : Equiv.Perm F19) (u v : F19) (huv : u ≠ v)
    (heq_orb : orb h u = orb h v) :
    Disjoint (orb (Equiv.swap u v * h) u) (orb (Equiv.swap u v * h) v) ∧
    orb (Equiv.swap u v * h) u ∪ orb (Equiv.swap u v * h) v = orb h u := by
  let h' := Equiv.swap u v * h
  have hne' : orb h' u ≠ orb h' v := by
    intro heq'
    have hEx : ∃ k : ℕ, 0 < k ∧ (h ^ k) u = v := by
      rcases (mem_orb_iff h u v).mp (heq_orb ▸ self_mem_orb h v) with ⟨k, hk⟩
      cases k with
      | zero => exact (huv hk).elim
      | succ k => exact ⟨k + 1, Nat.succ_pos k, hk⟩
    let m := Nat.find hEx
    have hm : 0 < m ∧ (h ^ m) u = v := Nat.find_spec hEx
    have hmin_v : ∀ j, 0 < j → j < m → (h ^ j) u ≠ v :=
      fun j hj0 hjm hEq => Nat.find_min hEx hjm ⟨hj0, hEq⟩
    have hmin_u : ∀ j, 0 < j → j < m → (h ^ j) u ≠ u := by
      intro j hj0 hjm hEq
      have hsub : (h ^ (m - j)) u = v := by
        have hadd : (m - j) + j = m := by omega
        have hspec := hm.2
        rw [← hadd, pow_add, Equiv.Perm.mul_apply, hEq] at hspec
        exact hspec
      exact Nat.find_min hEx (by omega : m - j < m) ⟨by omega, hsub⟩
    have hstep : ∀ j < m, (h' ^ j) u = (h ^ j) u := by
      intro j
      induction j with
      | zero => intro _; simp
      | succ j ih =>
          intro hjm
          rw [pow_succ', pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ih (by omega)]
          simp only [Equiv.Perm.mul_apply]
          have h1 : h ((h ^ j) u) ≠ u := by
            have := hmin_u (j + 1) (by omega) hjm
            rwa [pow_succ', Equiv.Perm.mul_apply] at this
          have h2 : h ((h ^ j) u) ≠ v := by
            have := hmin_v (j + 1) (by omega) hjm
            rwa [pow_succ', Equiv.Perm.mul_apply] at this
          exact Equiv.swap_apply_of_ne_of_ne h1 h2
    have hloop : (h' ^ m) u = u := by
      obtain ⟨r, hr⟩ : ∃ r, m = r + 1 := ⟨m - 1, by omega⟩
      rw [hr, pow_succ', Equiv.Perm.mul_apply, hstep r (by omega)]
      simp only [h', Equiv.Perm.mul_apply]
      have hrv : h ((h ^ r) u) = v := by
        have hspec := hm.2
        rw [hr, pow_succ', Equiv.Perm.mul_apply] at hspec
        exact hspec
      rw [hrv, Equiv.swap_apply_right]
    have hv_in : v ∈ orb h' u := heq' ▸ self_mem_orb h' v
    rcases (mem_orb_iff h' u v).mp hv_in with ⟨k, hk⟩
    have hmod : (h' ^ k) u = (h' ^ (k % m)) u := by
      have hdiv : k = m * (k / m) + k % m := (Nat.div_add_mod k m).symm
      have hpm : ∀ q, (h' ^ (m * q)) u = u := by
        intro q
        induction q with
        | zero => simp
        | succ q ih => rw [Nat.mul_succ, pow_add, Equiv.Perm.mul_apply, hloop, ih]
      conv_lhs => rw [hdiv]
      rw [pow_add, Equiv.Perm.mul_apply]
      have hcomm : (h' ^ (m * (k / m))) ((h' ^ (k % m)) u) =
          (h' ^ (k % m)) ((h' ^ (m * (k / m))) u) := by
        rw [← Equiv.Perm.mul_apply, ← Equiv.Perm.mul_apply, ← pow_add, ← pow_add, add_comm]
      rw [hcomm, hpm]
    rw [hmod, hstep (k % m) (Nat.mod_lt k hm.1)] at hk
    by_cases h0 : k % m = 0
    · rw [h0] at hk; exact huv hk
    · exact hmin_v (k % m) (by omega) (Nat.mod_lt k hm.1) hk
  have hmerge := swap_merge_orbits h' u v hne'
  have hback : Equiv.swap u v * h' = h := by
    simp [h', ← mul_assoc]
  rw [hback] at hmerge
  exact ⟨orb_disjoint_of_ne h' hne', hmerge.1.symm⟩

private lemma orbits_swap_diff_eq (h : Equiv.Perm F19) (u v : F19) :
    (orbits (Equiv.swap u v * h)).filter (fun O => u ∉ O ∧ v ∉ O) =
    (orbits h).filter (fun O => u ∉ O ∧ v ∉ O) := by
  let h' := Equiv.swap u v * h
  have hback : Equiv.swap u v * h' = h := by simp [h', ← mul_assoc]
  ext O
  simp only [orbits, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨⟨x, rfl⟩, hu, hv⟩
    have heq := orb_swap_eq_of_not_mem h' u v x hu hv
    rw [hback] at heq
    exact ⟨⟨x, heq⟩, hu, hv⟩
  · rintro ⟨⟨x, rfl⟩, hu, hv⟩
    exact ⟨⟨x, orb_swap_eq_of_not_mem h u v x hu hv⟩, hu, hv⟩

private lemma parity_split_bounds (P1 P2 P3 : Prop) [Decidable P1] [Decidable P2] [Decidable P3]
    (hpar : P1 ↔ (P2 ↔ ¬ P3)) :
    ((if P2 then 1 else 0) + (if P3 then 1 else 0) ≤ (if P1 then 1 else 0) + 2) ∧
    (P1 → (if P2 then 1 else 0) + (if P3 then 1 else 0) ≤ (if P1 then 1 else 0)) ∧
    ((if P1 then 1 else 0) < (if P2 then 1 else 0) + (if P3 then 1 else 0) → P2) := by
  by_cases h1 : P1 <;> by_cases h2 : P2 <;> by_cases h3 : P3 <;> simp_all

private lemma parity_merge_bounds (P1 P2 P3 : Prop) [Decidable P1] [Decidable P2] [Decidable P3]
    (hpar : P1 ↔ (P2 ↔ ¬ P3)) :
    (if P1 then 1 else 0) ≤ (if P2 then 1 else 0) + (if P3 then 1 else 0) := by
  by_cases h1 : P1 <;> by_cases h2 : P2 <;> by_cases h3 : P3 <;> simp_all

private lemma card_filter_partition {α : Type*} (s : Finset α) (p q : α → Prop)
    [DecidablePred p] [DecidablePred q]
    (hdisj : ∀ x, p x → ¬ q x) (hcov : ∀ x, p x ∨ q x) :
    s.card = (s.filter p).card + (s.filter q).card := by
  rw [← Finset.card_union_of_disjoint]
  · congr 1
    ext x
    simp only [Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hx; rcases hcov x with hp | hq
      · exact Or.inl ⟨hx, hp⟩
      · exact Or.inr ⟨hx, hq⟩
    · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
  · rw [Finset.disjoint_left]
    intro x h1 h2
    exact hdisj x (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2

private lemma codd_swap_props (h : Equiv.Perm F19) (u v : F19) (huv : u ≠ v) :
    codd (Equiv.swap u v * h) ≤ codd h + 2 ∧
    (Odd (orb h u).card → codd (Equiv.swap u v * h) ≤ codd h) ∧
    (codd h < codd (Equiv.swap u v * h) → Odd (orb (Equiv.swap u v * h) u).card) := by
  let h' := Equiv.swap u v * h
  have hsplit : ∀ g : Equiv.Perm F19, codd g =
      (((orbits g).filter (fun O => u ∉ O ∧ v ∉ O)).filter (fun O => Odd O.card)).card +
      (((orbits g).filter (fun O => u ∈ O ∨ v ∈ O)).filter (fun O => Odd O.card)).card := by
    intro g
    unfold codd
    rw [card_filter_partition ((orbits g).filter (fun O => Odd O.card))
      (fun O => u ∉ O ∧ v ∉ O) (fun O => u ∈ O ∨ v ∈ O)
      (fun _ ⟨hu, hv⟩ h => h.elim hu hv)
      (fun O => by by_cases hu : u ∈ O; · exact Or.inr (Or.inl hu)
                   · by_cases hv : v ∈ O; · exact Or.inr (Or.inr hv)
                     · exact Or.inl ⟨hu, hv⟩),
      Finset.filter_comm (fun O => Odd O.card) (fun O => u ∉ O ∧ v ∉ O) (orbits g),
      Finset.filter_comm (fun O => Odd O.card) (fun O => u ∈ O ∨ v ∈ O) (orbits g)]
  have hbase_eq :
      (((orbits h').filter (fun O => u ∉ O ∧ v ∉ O)).filter (fun O => Odd O.card)).card =
        (((orbits h).filter (fun O => u ∉ O ∧ v ∉ O)).filter (fun O => Odd O.card)).card := by
    rw [orbits_swap_diff_eq h u v]
  have htouch_eq : ∀ g : Equiv.Perm F19,
      (orbits g).filter (fun O => u ∈ O ∨ v ∈ O) = {orb g u, orb g v} := by
    intro g; ext O
    simp only [orbits, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨x, rfl⟩, hu | hv⟩
      · left; exact (orb_eq_of_mem g hu).symm
      · right; exact (orb_eq_of_mem g hv).symm
    · rintro (rfl | rfl)
      · exact ⟨⟨u, rfl⟩, Or.inl (self_mem_orb g u)⟩
      · exact ⟨⟨v, rfl⟩, Or.inr (self_mem_orb g v)⟩
  set B : ℕ := (((orbits h).filter (fun O => u ∉ O ∧ v ∉ O)).filter (fun O => Odd O.card)).card
  have hcodd_h : codd h = B +
      (({orb h u, orb h v} : Finset (Finset F19)).filter (fun O => Odd O.card)).card := by
    rw [hsplit h, htouch_eq h]
  have hcodd_h' : codd h' = B +
      (({orb h' u, orb h' v} : Finset (Finset F19)).filter (fun O => Odd O.card)).card := by
    rw [hsplit h', hbase_eq, htouch_eq h']
  change codd h' ≤ codd h + 2 ∧
    (Odd (orb h u).card → codd h' ≤ codd h) ∧
    (codd h < codd h' → Odd (orb h' u).card)
  by_cases horb : orb h u = orb h v
  · obtain ⟨hdisj', hunion'⟩ := swap_split_orbits h u v huv horb
    have hcard_sum : (orb h' u).card + (orb h' v).card = (orb h u).card := by
      rw [← Finset.card_union_of_disjoint hdisj', hunion']
    have hne' : orb h' u ≠ orb h' v := by
      intro heq
      exact Finset.disjoint_left.mp hdisj' (self_mem_orb h' u) (heq ▸ self_mem_orb h' u)
    have hpair_h : ({orb h u, orb h v} : Finset (Finset F19)) = {orb h u} := by
      rw [horb, Finset.pair_eq_singleton]
    rw [hpair_h] at hcodd_h
    have hcard_left : (({orb h u} : Finset (Finset F19)).filter (fun O => Odd O.card)).card =
        if Odd (orb h u).card then 1 else 0 := by
      rw [Finset.filter_singleton]
      by_cases ho : Odd (orb h u).card <;> simp [ho]
    have hcard_right :
        (({orb h' u, orb h' v} : Finset (Finset F19)).filter (fun O => Odd O.card)).card =
          (if Odd (orb h' u).card then 1 else 0) + (if Odd (orb h' v).card then 1 else 0) := by
      rw [Finset.filter_insert, Finset.filter_singleton]
      by_cases huo : Odd (orb h' u).card <;> by_cases hvo : Odd (orb h' v).card <;>
        simp [huo, hvo, hne']
    rw [hcard_left] at hcodd_h
    rw [hcard_right] at hcodd_h'
    have hpar_sum : Odd (orb h u).card ↔ (Odd (orb h' u).card ↔ ¬ Odd (orb h' v).card) := by
      simp only [Nat.odd_iff]; omega
    have hb := parity_split_bounds _ _ _ hpar_sum
    exact ⟨by omega, fun h1 => by have := hb.2.1 h1; omega, fun hlt => hb.2.2 (by omega)⟩
  · obtain ⟨hu', hv'⟩ := swap_merge_orbits h u v horb
    have hdisj : Disjoint (orb h u) (orb h v) := orb_disjoint_of_ne h horb
    have hcard_sum : (orb h' u).card = (orb h u).card + (orb h v).card := by
      rw [hu', Finset.card_union_of_disjoint hdisj]
    have hpair_h' : ({orb h' u, orb h' v} : Finset (Finset F19)) = {orb h' u} := by
      rw [hu', hv', Finset.pair_eq_singleton]
    rw [hpair_h'] at hcodd_h'
    have hcard_right : (({orb h' u} : Finset (Finset F19)).filter (fun O => Odd O.card)).card =
        if Odd (orb h' u).card then 1 else 0 := by
      rw [Finset.filter_singleton]
      by_cases ho : Odd (orb h' u).card <;> simp [ho]
    have hcard_left :
        (({orb h u, orb h v} : Finset (Finset F19)).filter (fun O => Odd O.card)).card =
          (if Odd (orb h u).card then 1 else 0) + (if Odd (orb h v).card then 1 else 0) := by
      rw [Finset.filter_insert, Finset.filter_singleton]
      by_cases huo : Odd (orb h u).card <;> by_cases hvo : Odd (orb h v).card <;>
        simp [huo, hvo, horb]
    rw [hcard_left] at hcodd_h
    rw [hcard_right] at hcodd_h'
    have hpar_sum : Odd (orb h' u).card ↔ (Odd (orb h u).card ↔ ¬ Odd (orb h v).card) := by
      simp only [Nat.odd_iff]; omega
    have hb := parity_merge_bounds _ _ _ hpar_sum
    have hle : codd h' ≤ codd h := by omega
    exact ⟨by omega, fun _ => hle, fun hlt => by omega⟩

private lemma codd_cyc3_le (g : Equiv.Perm F19) {a b c : F19}
    (hab : a ≠ b) (hbc : b ≠ c) :
    codd (cyc3 a b c * g) ≤ codd g + 2 := by
  have h1 := codd_swap_props g b c hbc
  let g₁ := Equiv.swap b c * g
  have h2 := codd_swap_props g₁ b a hab.symm
  have hEq : Equiv.swap b a * g₁ = cyc3 a b c * g := by
    simp [g₁, cyc3, Equiv.swap_comm, mul_assoc]
  rw [← hEq]
  by_cases hlt : codd g < codd g₁
  · have hodd : Odd (orb g₁ b).card := h1.2.2 hlt
    have hle2 : codd (Equiv.swap b a * g₁) ≤ codd g₁ := h2.2.1 hodd
    have hle1 : codd g₁ ≤ codd g + 2 := h1.1
    omega
  · omega

private lemma extList_perm {l : List ℕ} (hl : l.Perm (List.range 18)) :
    (18 :: l).Perm (List.range 19) := by
  have h19 : List.range 19 = List.range 18 ++ [18] := List.range_succ
  rw [h19]
  exact (hl.cons 18).trans (List.perm_append_singleton 18 (List.range 18)).symm

private lemma extList_length {l : List ℕ} (hl : l.Perm (List.range 18)) :
    (18 :: l).length = 19 := by
  rw [(extList_perm hl).length_eq, List.length_range]

private lemma extList_nodup {l : List ℕ} (hl : l.Perm (List.range 18)) :
    (18 :: l).Nodup :=
  (extList_perm hl).nodup_iff.mpr List.nodup_range

private lemma extList_get_lt {l : List ℕ} (hl : l.Perm (List.range 18)) (p : F19) :
    (18 :: l)[p.val]'(by rw [extList_length hl]; exact p.isLt) < 19 := by
  have hmem : (18 :: l)[p.val]'(by rw [extList_length hl]; exact p.isLt) ∈ 18 :: l :=
    List.getElem_mem _
  have hmem' : (18 :: l)[p.val]'(by rw [extList_length hl]; exact p.isLt) ∈ List.range 19 :=
    (extList_perm hl).subset hmem
  exact List.mem_range.mp hmem'

private noncomputable def posMap (l : List ℕ) (hl : l.Perm (List.range 18)) : Equiv.Perm F19 :=
  Equiv.ofBijective
    (fun p : F19 => ⟨(18 :: l)[p.val]'(by rw [extList_length hl]; exact p.isLt),
      extList_get_lt hl p⟩)
    (by
      have hinj : Function.Injective (fun p : F19 =>
          (⟨(18 :: l)[p.val]'(by rw [extList_length hl]; exact p.isLt),
            extList_get_lt hl p⟩ : F19)) := by
        intro p q hpq
        have hval : (18 :: l)[p.val]'(by rw [extList_length hl]; exact p.isLt) =
            (18 :: l)[q.val]'(by rw [extList_length hl]; exact q.isLt) :=
          congrArg Fin.val hpq
        have hidx := (List.Nodup.getElem_inj_iff (extList_nodup hl)).mp hval
        exact Fin.ext hidx
      exact Finite.injective_iff_bijective.mp hinj)

private noncomputable def succPerm (l : List ℕ) (hl : l.Perm (List.range 18)) : Equiv.Perm F19 :=
  posMap l hl * shift1 * (posMap l hl).symm

private noncomputable def gammaPerm (l : List ℕ) (hl : l.Perm (List.range 18)) : Equiv.Perm F19 :=
  shift1.symm * succPerm l hl

private lemma posMap_apply_val (l : List ℕ) (hl : l.Perm (List.range 18)) (p : F19) :
    (posMap l hl p).val = (18 :: l)[p.val]'(by rw [extList_length hl]; exact p.isLt) := rfl

private lemma succPerm_posMap (l : List ℕ) (hl : l.Perm (List.range 18)) (p : F19) :
    succPerm l hl (posMap l hl p) = posMap l hl (shift1 p) := by
  simp [succPerm, Equiv.Perm.mul_apply]

private lemma gammaPerm_range : gammaPerm (List.range 18) (List.Perm.refl (List.range 18)) = 1 := by
  have hpos : posMap (List.range 18) (List.Perm.refl (List.range 18)) = shift1.symm := by
    refine Equiv.Perm.ext fun p => ?_
    apply Fin.ext
    rw [posMap_apply_val, shift1_symm_val]
    cases p with
    | mk v hv =>
        cases v with
        | zero => simp
        | succ k =>
            simp only [List.getElem_cons_succ, List.getElem_range]
            omega
  have hsucc : succPerm (List.range 18) (List.Perm.refl (List.range 18)) = shift1 := by
    unfold succPerm
    rw [hpos]
    ext x
    simp [Equiv.Perm.mul_apply]
  unfold gammaPerm
  rw [hsucc]
  ext x
  simp [Equiv.Perm.mul_apply]

private lemma blockMove_perm (l : List ℕ) (i j k : ℕ) (hij : i < j) (hjk : j < k) :
    (blockMove l i j k).Perm l := by
  unfold blockMove
  have h1 : l.take i ++ (l.drop i).take (j - i) ++ (l.drop j).take (k - j) ++ l.drop k = l := by
    have ha : (l.drop i).take (j - i) ++ (l.drop j).take (k - j) ++ l.drop k = l.drop i := by
      have hb : (l.drop j).take (k - j) ++ l.drop k = l.drop j := by
        have hk' : k = j + (k - j) := by omega
        conv_rhs => rw [← List.take_append_drop (k - j) (l.drop j)]
        rw [List.drop_drop, ← hk']
      rw [List.append_assoc, hb]
      have hj' : j = i + (j - i) := by omega
      conv_rhs => rw [← List.take_append_drop (j - i) (l.drop i)]
      rw [List.drop_drop, ← hj']
    rw [List.append_assoc, List.append_assoc, ← List.append_assoc ((l.drop i).take (j - i)), ha,
      List.take_append_drop]
  have hp1 : (l.take i ++ (l.drop j).take (k - j) ++ (l.drop i).take (j - i) ++ l.drop k).Perm
      (l.take i ++ ((l.drop j).take (k - j) ++ (l.drop i).take (j - i)) ++ l.drop k) := by
    rw [List.append_assoc (l.take i)]
  have hp2 : (l.take i ++ ((l.drop j).take (k - j) ++ (l.drop i).take (j - i)) ++ l.drop k).Perm
      (l.take i ++ ((l.drop i).take (j - i) ++ (l.drop j).take (k - j)) ++ l.drop k) :=
    (List.Perm.append_left _ List.perm_append_comm).append_right _
  have hp3 :
      (l.take i ++ ((l.drop i).take (j - i) ++ (l.drop j).take (k - j)) ++ l.drop k) = l := by
    rw [← List.append_assoc (l.take i), h1]
  exact hp1.trans (hp2.trans (List.Perm.of_eq hp3))

private lemma cons_getElem_pos {a : ℕ} {l : List ℕ} {m : ℕ} (hm0 : 0 < m)
    (hm : m < (a :: l).length) :
    (a :: l)[m]'hm = l[m - 1]'(by simp at hm; omega) := by
  cases m with
  | zero => omega
  | succ r => rfl

private lemma blockMove_getElem (l : List ℕ) (hl : l.length = 18) (i j k : ℕ)
    (hij : i < j) (hjk : j < k) (hk : k ≤ 18) :
    ∀ t : ℕ, (ht : t < 18) →
      (blockMove l i j k)[t]'(by rw [(blockMove_perm l i j k hij hjk).length_eq, hl]; exact ht) =
      if _ : t < i then l[t]'(by omega)
      else if _ : t < i + (k - j) then l[j + (t - i)]'(by omega)
      else if _ : t < k then l[i + (t - (i + (k - j)))]'(by omega)
      else l[t]'(by omega) := by
  intro t ht
  unfold blockMove
  have hA : (l.take i).length = i := by simp [hl]; omega
  have hC : ((l.drop j).take (k - j)).length = k - j := by simp [hl]; omega
  have hB : ((l.drop i).take (j - i)).length = j - i := by simp [hl]; omega
  by_cases h1 : t < i
  · simp only [h1, ↓reduceDIte]
    rw [List.getElem_append_left (by simp [hA, hC, hB]; omega),
      List.getElem_append_left (by simp [hA, hC]; omega),
      List.getElem_append_left (by omega)]
    simp
  · simp only [h1, ↓reduceDIte]
    by_cases h2 : t < i + (k - j)
    · simp only [h2, ↓reduceDIte]
      rw [List.getElem_append_left (by simp [hA, hC, hB]; omega),
        List.getElem_append_left (by simp [hA, hC]; omega),
        List.getElem_append_right (by omega)]
      simp [hA]
    · simp only [h2, ↓reduceDIte]
      by_cases h3 : t < k
      · simp only [h3, ↓reduceDIte]
        rw [List.getElem_append_left (by simp [hA, hC, hB]; omega),
          List.getElem_append_right (by simp [hA, hC]; omega)]
        simp [hA, hC]
      · simp only [h3, ↓reduceDIte]
        have hlen3 :
            (l.take i ++ (l.drop j).take (k - j) ++ (l.drop i).take (j - i)).length = k := by
          simp only [List.length_append, hA, hC, hB]; omega
        rw [List.getElem_append_right (by rw [hlen3]; omega)]
        simp only [List.getElem_drop, hlen3]
        congr 1; omega

private lemma succPerm_blockMove (l : List ℕ) (hl : l.Perm (List.range 18))
    (i j k : ℕ) (hij : i < j) (hjk : j < k) (hk : k ≤ 18) :
    let hl' := (blockMove_perm l i j k hij hjk).trans hl
    let x := posMap l hl ⟨i + 1, by omega⟩
    let y := posMap l hl ⟨j + 1, by omega⟩
    let z := posMap l hl ⟨(k + 1) % 19, Nat.mod_lt _ (by omega)⟩
    succPerm (blockMove l i j k) hl' = cyc3 x y z * succPerm l hl := by
  intro hl' x y z
  have hlen : l.length = 18 := by rw [hl.length_eq, List.length_range]
  have hlen' : (blockMove l i j k).length = 18 := by rw [hl'.length_eq, List.length_range]
  have hxy : x ≠ y := by
    intro h; have := congrArg Fin.val ((posMap l hl).injective h); simp at this; omega
  have hxz : x ≠ z := by
    intro h; have := congrArg Fin.val ((posMap l hl).injective h); simp at this; omega
  have hyz : y ≠ z := by
    intro h; have := congrArg Fin.val ((posMap l hl).injective h); simp at this; omega
  let qOfVal (p : ℕ) : ℕ :=
    if p = 0 then 0
    else if p ≤ i then p
    else if p ≤ j then p + (k - j)
    else if p ≤ k then p - (j - i)
    else p
  have hqOfVal_lt : ∀ p : ℕ, p < 19 → qOfVal p < 19 := by
    intro p hp; dsimp only [qOfVal]; split_ifs <;> omega
  let qOf (p : F19) : F19 := ⟨qOfVal p.val, hqOfVal_lt p.val p.isLt⟩
  have hqOf_val : ∀ p : F19, (qOf p).val = qOfVal p.val := fun _ => rfl
  have hpos_eq : ∀ p : F19, posMap (blockMove l i j k) hl' (qOf p) = posMap l hl p := by
    intro p
    apply Fin.ext
    rw [posMap_apply_val, posMap_apply_val]
    by_cases hp0 : p.val = 0
    · have hq0 : (qOf p).val = 0 := by rw [hqOf_val]; dsimp only [qOfVal]; simp [hp0]
      simp [hq0, hp0]
    · have hp_pos : 0 < p.val := by omega
      have hsub1 : p.val - 1 < 18 := by omega
      have hrhs : (18 :: l)[p.val]'(by rw [extList_length hl]; exact p.isLt) =
          l[p.val - 1]'(by rw [hlen]; exact hsub1) := cons_getElem_pos hp_pos _
      have hqlt : (qOf p).val < (18 :: blockMove l i j k).length := by
        rw [extList_length hl']; exact (qOf p).isLt
      by_cases h1 : p.val ≤ i
      · have hq : (qOf p).val = p.val := by rw [hqOf_val]; dsimp only [qOfVal]; simp [hp0, h1]
        have hlhs : (18 :: blockMove l i j k)[(qOf p).val]'hqlt =
            (blockMove l i j k)[p.val - 1]'(by rw [hlen']; exact hsub1) := by
          rw [cons_getElem_pos (by omega)]; congr 1; omega
        rw [hlhs, hrhs, blockMove_getElem l hlen i j k hij hjk hk (p.val - 1) hsub1]
        have ha : p.val - 1 < i := by omega
        simp only [ha, ↓reduceDIte]
      · by_cases h2 : p.val ≤ j
        · have hq : (qOf p).val = p.val + (k - j) := by
            rw [hqOf_val]; dsimp only [qOfVal]; simp [hp0, h1, h2]
          have hidx : p.val + (k - j) - 1 < 18 := by omega
          have hlhs : (18 :: blockMove l i j k)[(qOf p).val]'hqlt =
              (blockMove l i j k)[p.val + (k - j) - 1]'(by rw [hlen']; exact hidx) := by
            rw [cons_getElem_pos (by omega)]; congr 1; omega
          rw [hlhs, hrhs, blockMove_getElem l hlen i j k hij hjk hk (p.val + (k - j) - 1) hidx]
          have ha : ¬ (p.val + (k - j) - 1 < i) := by omega
          have hb : ¬ (p.val + (k - j) - 1 < i + (k - j)) := by omega
          have hc : p.val + (k - j) - 1 < k := by omega
          simp only [ha, hb, hc, ↓reduceDIte]
          congr 1; omega
        · by_cases h3 : p.val ≤ k
          · have hq : (qOf p).val = p.val - (j - i) := by
              rw [hqOf_val]; dsimp only [qOfVal]; simp [hp0, h1, h2, h3]
            have hidx : p.val - (j - i) - 1 < 18 := by omega
            have hlhs : (18 :: blockMove l i j k)[(qOf p).val]'hqlt =
                (blockMove l i j k)[p.val - (j - i) - 1]'(by rw [hlen']; exact hidx) := by
              rw [cons_getElem_pos (by omega)]; congr 1; omega
            rw [hlhs, hrhs, blockMove_getElem l hlen i j k hij hjk hk (p.val - (j - i) - 1) hidx]
            have ha : ¬ (p.val - (j - i) - 1 < i) := by omega
            have hb : p.val - (j - i) - 1 < i + (k - j) := by omega
            simp only [ha, hb, ↓reduceDIte]
            congr 1; omega
          · have hq : (qOf p).val = p.val := by
              rw [hqOf_val]; dsimp only [qOfVal]; simp [hp0, h1, h2, h3]
            have hlhs : (18 :: blockMove l i j k)[(qOf p).val]'hqlt =
                (blockMove l i j k)[p.val - 1]'(by rw [hlen']; exact hsub1) := by
              rw [cons_getElem_pos (by omega)]; congr 1; omega
            rw [hlhs, hrhs, blockMove_getElem l hlen i j k hij hjk hk (p.val - 1) hsub1]
            have ha : ¬ (p.val - 1 < i) := by omega
            have hb : ¬ (p.val - 1 < i + (k - j)) := by omega
            have hc : ¬ (p.val - 1 < k) := by omega
            simp only [ha, hb, hc, ↓reduceDIte]
  refine Equiv.Perm.ext fun v => ?_
  obtain ⟨p, rfl⟩ := (posMap l hl).surjective v
  rw [Equiv.Perm.mul_apply, succPerm_posMap]
  conv_lhs => rw [← hpos_eq p]
  rw [succPerm_posMap]
  by_cases hpi : p.val = i
  · have hsp : shift1 p = ⟨i + 1, by omega⟩ := by apply Fin.ext; rw [shift1_val]; dsimp; omega
    have hsq : shift1 (qOf p) = qOf ⟨j + 1, by omega⟩ := by
      have hq1 : qOfVal p.val = i := by dsimp only [qOfVal]; split_ifs <;> omega
      have hq2 : qOfVal (j + 1) = i + 1 := by dsimp only [qOfVal]; split_ifs <;> omega
      apply Fin.ext
      rw [shift1_val, hqOf_val, hqOf_val]
      change (qOfVal p.val + 1) % 19 = qOfVal (j + 1)
      rw [hq1, hq2]
      omega
    rw [hsp, hsq, hpos_eq, cyc3_apply_fst hxy hxz]
  · by_cases hpj : p.val = j
    · have hsp : shift1 p = ⟨j + 1, by omega⟩ := by apply Fin.ext; rw [shift1_val]; dsimp; omega
      have hsq : shift1 (qOf p) = qOf ⟨(k + 1) % 19, Nat.mod_lt _ (by omega)⟩ := by
        have hq1 : qOfVal p.val = k := by dsimp only [qOfVal]; split_ifs <;> omega
        have hq2 : qOfVal ((k + 1) % 19) = (k + 1) % 19 := by
          dsimp only [qOfVal]; split_ifs <;> omega
        apply Fin.ext
        rw [shift1_val, hqOf_val, hqOf_val]
        change (qOfVal p.val + 1) % 19 = qOfVal ((k + 1) % 19)
        rw [hq1, hq2]
      rw [hsp, hsq, hpos_eq, cyc3_apply_snd hxz hyz]
    · by_cases hpk : p.val = k
      · have hsp : shift1 p = ⟨(k + 1) % 19, Nat.mod_lt _ (by omega)⟩ := by
          apply Fin.ext; rw [shift1_val]; dsimp; omega
        have hsq : shift1 (qOf p) = qOf ⟨i + 1, by omega⟩ := by
          have hq1 : qOfVal p.val = i + (k - j) := by dsimp only [qOfVal]; split_ifs <;> omega
          have hq2 : qOfVal (i + 1) = i + (k - j) + 1 := by dsimp only [qOfVal]; split_ifs <;> omega
          apply Fin.ext
          rw [shift1_val, hqOf_val, hqOf_val]
          change (qOfVal p.val + 1) % 19 = qOfVal (i + 1)
          rw [hq1, hq2]
          omega
        rw [hsp, hsq, hpos_eq, cyc3_apply_thd]
      · have hsq : shift1 (qOf p) = qOf (shift1 p) := by
          apply Fin.ext
          rw [shift1_val, hqOf_val, hqOf_val, shift1_val]
          dsimp only [qOfVal]
          split_ifs <;> omega
        have hnx : posMap l hl (shift1 p) ≠ x := by
          intro h
          have hv := congrArg Fin.val ((posMap l hl).injective h)
          rw [shift1_val] at hv; dsimp [x] at hv; omega
        have hny : posMap l hl (shift1 p) ≠ y := by
          intro h
          have hv := congrArg Fin.val ((posMap l hl).injective h)
          rw [shift1_val] at hv; dsimp [y] at hv; omega
        have hnz : posMap l hl (shift1 p) ≠ z := by
          intro h
          have hv := congrArg Fin.val ((posMap l hl).injective h)
          rw [shift1_val] at hv; dsimp [z] at hv; omega
        rw [hsq, hpos_eq, cyc3_apply_other hnx hny hnz]

private lemma gammaPerm_blockMove (l : List ℕ) (hl : l.Perm (List.range 18))
    (i j k : ℕ) (hij : i < j) (hjk : j < k) (hk : k ≤ 18) :
    let hl' := (blockMove_perm l i j k hij hjk).trans hl
    let x := posMap l hl ⟨i + 1, by omega⟩
    let y := posMap l hl ⟨j + 1, by omega⟩
    let z := posMap l hl ⟨(k + 1) % 19, Nat.mod_lt _ (by omega)⟩
    gammaPerm (blockMove l i j k) hl' =
      cyc3 (shift1.symm x) (shift1.symm y) (shift1.symm z) * gammaPerm l hl := by
  intro hl' x y z
  unfold gammaPerm
  rw [succPerm_blockMove l hl i j k hij hjk hk]
  have hc := cyc3_conj shift1.symm x y z
  rw [← hc]
  refine Equiv.Perm.ext fun u => ?_
  simp only [Equiv.Perm.mul_apply, Equiv.symm_symm, Equiv.apply_symm_apply]
  rfl

private lemma codd_blockMove_le (l : List ℕ) (hl : l.Perm (List.range 18))
    (i j k : ℕ) (hij : i < j) (hjk : j < k) (hk : k ≤ 18) :
    codd (gammaPerm (blockMove l i j k) ((blockMove_perm l i j k hij hjk).trans hl)) ≤
      codd (gammaPerm l hl) + 2 := by
  let x := posMap l hl ⟨i + 1, by omega⟩
  let y := posMap l hl ⟨j + 1, by omega⟩
  let z := posMap l hl ⟨(k + 1) % 19, Nat.mod_lt _ (by omega)⟩
  have hxy : x ≠ y := by
    intro h; have := congrArg Fin.val ((posMap l hl).injective h); simp at this; omega
  have hyz : y ≠ z := by
    intro h; have := congrArg Fin.val ((posMap l hl).injective h); simp at this; omega
  rw [gammaPerm_blockMove l hl i j k hij hjk hk]
  exact codd_cyc3_le (gammaPerm l hl)
    (fun h => hxy (shift1.symm.injective h))
    (fun h => hyz (shift1.symm.injective h))

private lemma codd_sortableIn_bound :
    ∀ (m : ℕ) (l : List ℕ) (hl : l.Perm (List.range 18)),
      SortableIn 18 m l → 19 ≤ codd (gammaPerm l hl) + 2 * m
  | 0, l, hl, hs => by
      subst hs
      rw [gammaPerm_range, codd_one]
  | m + 1, l, hl, hs => by
      rcases hs with rfl | ⟨i, j, k, hij, hjk, hk, hnext⟩
      · rw [gammaPerm_range, codd_one]; omega
      · have hl' := (blockMove_perm l i j k hij hjk).trans hl
        have ih := codd_sortableIn_bound m (blockMove l i j k) hl' hnext
        have hstep := codd_blockMove_le l hl i j k hij hjk hk
        omega

private def pi0 : List ℕ :=
  [6, 13, 1, 8, 15, 3, 10, 17, 5, 12, 0, 7, 14, 2, 9, 16, 4, 11]

private lemma pi0_perm : pi0.Perm (List.range 18) := by
  have h1 : pi0.Nodup := by decide
  have h2 : (List.range 18).Nodup := List.nodup_range
  refine (List.perm_ext_iff_of_nodup h1 h2).mpr ?_
  intro x
  simp only [List.mem_range]
  constructor
  · intro hx
    have hlt : ∀ y ∈ pi0, y < 18 := by decide
    exact hlt x hx
  · intro hx
    interval_cases x <;> decide

private lemma pi0_ne_range : pi0 ≠ List.range 18 := by decide

private lemma codd_cyc3_shift1_symm (a b : F19) (ha : 0 < a.val) (hb : 0 < b.val) (hab : a ≠ b) :
    codd (cyc3 (0 : F19) a b * shift1.symm) =
      if a.val < b.val then
        (if Odd a.val then 1 else 0) +
        (if Odd (b.val - a.val) then 1 else 0) +
        (if Odd (19 - b.val) then 1 else 0)
      else 1 := by
  let g := cyc3 (0 : F19) a b * shift1.symm
  have h0a : (0 : F19) ≠ a := fun h => by have := congrArg Fin.val h; simp at this; omega
  have h0b : (0 : F19) ≠ b := fun h => by have := congrArg Fin.val h; simp at this; omega
  have hg_val : ∀ x : F19, g x =
      if x.val = 1 then a
      else if x.val = (a.val + 1) % 19 then b
      else if x.val = (b.val + 1) % 19 then (0 : F19)
      else shift1.symm x := by
    intro x
    simp only [g, Equiv.Perm.mul_apply]
    by_cases h1 : x.val = 1
    · have hs : shift1.symm x = (0 : F19) := by apply Fin.ext; rw [shift1_symm_val]; simp; omega
      simp only [h1, ↓reduceIte, hs, cyc3_apply_fst h0a h0b]
    · simp only [h1, ↓reduceIte]
      by_cases h2 : x.val = (a.val + 1) % 19
      · have hs : shift1.symm x = a := by apply Fin.ext; rw [shift1_symm_val]; omega
        simp only [h2, ↓reduceIte, hs, cyc3_apply_snd h0b hab]
      · simp only [h2, ↓reduceIte]
        by_cases h3 : x.val = (b.val + 1) % 19
        · have hs : shift1.symm x = b := by apply Fin.ext; rw [shift1_symm_val]; omega
          simp only [h3, ↓reduceIte, hs, cyc3_apply_thd]
        · simp only [h3, ↓reduceIte]
          have hs0 : shift1.symm x ≠ (0 : F19) := by
            intro h; have hv := congrArg Fin.val h; rw [shift1_symm_val] at hv; simp at hv; omega
          have hsa : shift1.symm x ≠ a := by
            intro h; have hv := congrArg Fin.val h; rw [shift1_symm_val] at hv; omega
          have hsb : shift1.symm x ≠ b := by
            intro h; have hv := congrArg Fin.val h; rw [shift1_symm_val] at hv; omega
          exact cyc3_apply_other hs0 hsa hsb
  by_cases hlt : a.val < b.val
  · simp only [hlt, ↓reduceIte]
    let O1 : Finset F19 := Finset.univ.filter (fun x : F19 => 1 ≤ x.val ∧ x.val ≤ a.val)
    let O2 : Finset F19 := Finset.univ.filter (fun x : F19 => a.val + 1 ≤ x.val ∧ x.val ≤ b.val)
    let O3 : Finset F19 := Finset.univ.filter (fun x : F19 => x.val = 0 ∨ b.val + 1 ≤ x.val)
    have hO1_cl : ∀ x ∈ O1, g x ∈ O1 := by
      intro x hx
      simp only [O1, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      rw [hg_val x]; split_ifs <;> simp [shift1_symm_val] <;> omega
    have hO2_cl : ∀ x ∈ O2, g x ∈ O2 := by
      intro x hx
      simp only [O2, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      rw [hg_val x]; split_ifs <;> simp [shift1_symm_val] <;> omega
    have hO3_cl : ∀ x ∈ O3, g x ∈ O3 := by
      intro x hx
      simp only [O3, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      rw [hg_val x]; split_ifs <;> simp [shift1_symm_val] <;> omega
    have hO1_orb : ∀ x ∈ O1, orb g x = O1 := by
      have ha_orb : orb g a = O1 := by
        apply Finset.Subset.antisymm
        · intro y hy
          rcases (mem_orb_iff g a y).mp hy with ⟨k, rfl⟩
          clear hy
          induction k with
          | zero => simp [O1]; omega
          | succ k ih => rw [pow_succ', Equiv.Perm.mul_apply]; exact hO1_cl _ ih
        · intro y hy
          simp only [O1, Finset.mem_filter, Finset.mem_univ, true_and] at hy
          refine (mem_orb_iff g a y).mpr ⟨a.val - y.val, ?_⟩
          have hdec : ∀ d, d < a.val → ((g ^ d) a).val = a.val - d := by
            intro d
            induction d with
            | zero => intro _; simp
            | succ d ih =>
                intro hd
                rw [pow_succ', Equiv.Perm.mul_apply, hg_val]
                have hv := ih (by omega)
                have h1 : ((g ^ d) a).val ≠ 1 := by omega
                have h2 : ((g ^ d) a).val ≠ (a.val + 1) % 19 := by omega
                have h3 : ((g ^ d) a).val ≠ (b.val + 1) % 19 := by omega
                simp only [h1, h2, h3, ↓reduceIte, shift1_symm_val]
                omega
          apply Fin.ext
          rw [hdec (a.val - y.val) (by omega)]
          omega
      intro x hx
      rw [← ha_orb]
      exact orb_eq_of_mem g (ha_orb.symm ▸ hx)
    have hO2_orb : ∀ x ∈ O2, orb g x = O2 := by
      have hb_orb : orb g b = O2 := by
        apply Finset.Subset.antisymm
        · intro y hy
          rcases (mem_orb_iff g b y).mp hy with ⟨k, rfl⟩
          clear hy
          induction k with
          | zero => simp [O2]; omega
          | succ k ih => rw [pow_succ', Equiv.Perm.mul_apply]; exact hO2_cl _ ih
        · intro y hy
          simp only [O2, Finset.mem_filter, Finset.mem_univ, true_and] at hy
          refine (mem_orb_iff g b y).mpr ⟨b.val - y.val, ?_⟩
          have hdec : ∀ d, d < b.val - a.val → ((g ^ d) b).val = b.val - d := by
            intro d
            induction d with
            | zero => intro _; simp
            | succ d ih =>
                intro hd
                rw [pow_succ', Equiv.Perm.mul_apply, hg_val]
                have hv := ih (by omega)
                have h1 : ((g ^ d) b).val ≠ 1 := by omega
                have h2 : ((g ^ d) b).val ≠ (a.val + 1) % 19 := by omega
                have h3 : ((g ^ d) b).val ≠ (b.val + 1) % 19 := by omega
                simp only [h1, h2, h3, ↓reduceIte, shift1_symm_val]
                omega
          apply Fin.ext
          rw [hdec (b.val - y.val) (by omega)]
          omega
      intro x hx
      rw [← hb_orb]
      exact orb_eq_of_mem g (hb_orb.symm ▸ hx)
    have hO3_orb : ∀ x ∈ O3, orb g x = O3 := by
      have h0_orb : orb g (0 : F19) = O3 := by
        apply Finset.Subset.antisymm
        · intro y hy
          rcases (mem_orb_iff g (0 : F19) y).mp hy with ⟨k, rfl⟩
          clear hy
          induction k with
          | zero => simp [O3]
          | succ k ih => rw [pow_succ', Equiv.Perm.mul_apply]; exact hO3_cl _ ih
        · intro y hy
          simp only [O3, Finset.mem_filter, Finset.mem_univ, true_and] at hy
          rcases hy with hy0 | hyb
          · have : y = (0 : F19) := Fin.ext hy0
            rw [this]; exact self_mem_orb g _
          · refine (mem_orb_iff g (0 : F19) y).mpr ⟨19 - y.val, ?_⟩
            have hdec : ∀ d, 1 ≤ d → d ≤ 18 - b.val → ((g ^ d) (0 : F19)).val = 19 - d := by
              intro d hd1 hd2
              induction d with
              | zero => omega
              | succ d ih =>
                  cases d with
                  | zero =>
                      rw [pow_one, hg_val]
                      have hne1 : (0 : ℕ) ≠ 1 := by omega
                      have hnea : (0 : ℕ) ≠ (a.val + 1) % 19 := by omega
                      have hneb : (0 : ℕ) ≠ (b.val + 1) % 19 := by omega
                      simp only [Fin.val_zero, hne1, hnea, hneb, ↓reduceIte]
                      rw [shift1_symm_val]
                      simp
                  | succ d =>
                      rw [pow_succ', Equiv.Perm.mul_apply, hg_val]
                      have hv := ih (by omega) (by omega)
                      have hne1 : ((g ^ (d + 1)) (0 : F19)).val ≠ 1 := by omega
                      have hnea : ((g ^ (d + 1)) (0 : F19)).val ≠ (a.val + 1) % 19 := by omega
                      have hneb : ((g ^ (d + 1)) (0 : F19)).val ≠ (b.val + 1) % 19 := by omega
                      simp only [hne1, hnea, hneb, ↓reduceIte, shift1_symm_val]
                      omega
            apply Fin.ext
            rw [hdec (19 - y.val) (by omega) (by omega)]
            omega
      intro x hx
      rw [← h0_orb]
      exact orb_eq_of_mem g (h0_orb.symm ▸ hx)
    have horbs : orbits g = {O1, O2, O3} := by
      ext O
      simp only [orbits, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · rintro ⟨x, rfl⟩
        by_cases h1 : 1 ≤ x.val ∧ x.val ≤ a.val
        · left; exact hO1_orb x (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩)
        · by_cases h2 : a.val + 1 ≤ x.val ∧ x.val ≤ b.val
          · right; left; exact hO2_orb x (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩)
          · right; right; exact hO3_orb x (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩)
      · rintro (rfl | rfl | rfl)
        · exact ⟨a, hO1_orb a (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩)⟩
        · exact ⟨b, hO2_orb b (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩)⟩
        · exact ⟨(0 : F19),
            hO3_orb (0 : F19) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl rfl⟩)⟩
    have hO12 : O1 ≠ O2 := by intro h; have := Finset.ext_iff.mp h a; simp [O1, O2] at this; omega
    have hO13 : O1 ≠ O3 := by intro h; have := Finset.ext_iff.mp h a; simp [O1, O3] at this; omega
    have hO23 : O2 ≠ O3 := by intro h; have := Finset.ext_iff.mp h b; simp [O2, O3] at this; omega
    have hc1 : O1.card = a.val := by
      have : O1 = (Finset.Icc 1 a.val).attach.image
          (fun x => (⟨x.1, by have := (Finset.mem_Icc.mp x.2).2; omega⟩ : F19)) := by
        ext y
        simp only [O1, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
          Finset.mem_attach, Subtype.exists, Finset.mem_Icc]
        constructor
        · intro hy; exact ⟨y.val, hy, Fin.ext rfl⟩
        · rintro ⟨v, hv, rfl⟩; exact hv
      rw [this, Finset.card_image_of_injective]
      · simp
      · intro x y hxy; exact Subtype.ext (congrArg Fin.val hxy)
    have hc2 : O2.card = b.val - a.val := by
      have : O2 = (Finset.Icc (a.val + 1) b.val).attach.image
          (fun x => (⟨x.1, by have := (Finset.mem_Icc.mp x.2).2; omega⟩ : F19)) := by
        ext y
        simp only [O2, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
          Finset.mem_attach, Subtype.exists, Finset.mem_Icc]
        constructor
        · intro hy; exact ⟨y.val, hy, Fin.ext rfl⟩
        · rintro ⟨v, hv, rfl⟩; exact hv
      rw [this, Finset.card_image_of_injective]
      · simp
      · intro x y hxy; exact Subtype.ext (congrArg Fin.val hxy)
    have hc3 : O3.card = 19 - b.val := by
      have hdisj12 : Disjoint O1 O2 := by
        rw [Finset.disjoint_left]; intro x hx1 hx2
        simp only [O1, O2, Finset.mem_filter, Finset.mem_univ, true_and] at hx1 hx2; omega
      have hdisj123 : Disjoint (O1 ∪ O2) O3 := by
        rw [Finset.disjoint_left]; intro x hx12 hx3
        simp only [O1, O2, O3, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
          true_and] at hx12 hx3
        omega
      have hunion : O1 ∪ O2 ∪ O3 = Finset.univ := by
        ext x
        simp only [O1, O2, O3, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
          iff_true]
        omega
      have htot : O1.card + O2.card + O3.card = 19 := by
        rw [← Finset.card_union_of_disjoint hdisj12, ← Finset.card_union_of_disjoint hdisj123,
          hunion]
        simp
      omega
    unfold codd
    rw [horbs, Finset.filter_insert, Finset.filter_insert, Finset.filter_singleton, hc1, hc2, hc3]
    by_cases h1 : Odd a.val <;> by_cases h2 : Odd (b.val - a.val) <;>
      by_cases h3 : Odd (19 - b.val) <;> simp [h1, h2, h3, hO12, hO13, hO23]
  · simp only [hlt, ↓reduceIte]
    have hgt : b.val < a.val := by
      have := Fin.val_ne_of_ne hab; omega
    have hall : ∀ x : F19, x ∈ orb g (0 : F19) := by
      have hseg1 : ∀ d, d + 1 ≤ 18 - a.val → ((g ^ (d + 1)) (0 : F19)).val = 18 - d := by
        intro d
        induction d with
        | zero =>
            intro hd
            rw [zero_add, pow_one, hg_val]
            have h1 : ((0 : F19).val) ≠ 1 := by simp
            have h2 : ((0 : F19).val) ≠ (a.val + 1) % 19 := by simp; omega
            have h3 : ((0 : F19).val) ≠ (b.val + 1) % 19 := by simp; omega
            simp only [h1, h2, h3, ↓reduceIte]
            rw [shift1_symm_val]
            simp
        | succ d ih =>
            intro hd
            rw [pow_succ', Equiv.Perm.mul_apply, hg_val]
            have hv := ih (by omega)
            have h1 : ((g ^ (d + 1)) (0 : F19)).val ≠ 1 := by omega
            have h2 : ((g ^ (d + 1)) (0 : F19)).val ≠ (a.val + 1) % 19 := by omega
            have h3 : ((g ^ (d + 1)) (0 : F19)).val ≠ (b.val + 1) % 19 := by omega
            simp only [h1, h2, h3, ↓reduceIte, shift1_symm_val]
            omega
      have hb_mem : b ∈ orb g (0 : F19) := by
        by_cases ha18 : a.val = 18
        · have h0b' : g (0 : F19) = b := by
            rw [hg_val]
            simp [ha18]
          exact (mem_orb_iff g _ _).mpr ⟨1, by simpa using h0b'⟩
        · have ha1_mem : (⟨a.val + 1, by omega⟩ : F19) ∈ orb g (0 : F19) := by
            refine (mem_orb_iff g _ _).mpr ⟨18 - a.val, ?_⟩
            have h1 := hseg1 (17 - a.val) (by omega)
            have heq : 17 - a.val + 1 = 18 - a.val := by omega
            rw [heq] at h1
            apply Fin.ext; dsimp only; omega
          have hstep : g ⟨a.val + 1, by omega⟩ = b := by
            rw [hg_val]
            have h1 : a.val + 1 ≠ 1 := by omega
            have h2 : (a.val + 1) % 19 = a.val + 1 := Nat.mod_eq_of_lt (by omega)
            simp only [h2, h1, ↓reduceIte]
          rw [← hstep]
          exact orb_map_mem g ha1_mem
      have hseg2 : ∀ d, d < b.val → ((g ^ d) b).val = b.val - d := by
        intro d
        induction d with
        | zero => intro _; simp
        | succ d ih =>
            intro hd
            rw [pow_succ', Equiv.Perm.mul_apply, hg_val]
            have hv := ih (by omega)
            have h1 : ((g ^ d) b).val ≠ 1 := by omega
            have h2 : ((g ^ d) b).val ≠ (a.val + 1) % 19 := by omega
            have h3 : ((g ^ d) b).val ≠ (b.val + 1) % 19 := by omega
            simp only [h1, h2, h3, ↓reduceIte, shift1_symm_val]
            omega
      have h1_mem : (⟨1, by omega⟩ : F19) ∈ orb g b := by
        refine (mem_orb_iff g b _).mpr ⟨b.val - 1, ?_⟩
        apply Fin.ext
        dsimp only
        rw [hseg2 (b.val - 1) (by omega)]
        omega
      have ha_mem : a ∈ orb g b := by
        have hstep : g ⟨1, by omega⟩ = a := by rw [hg_val]; simp
        rw [← hstep]
        exact orb_map_mem g h1_mem
      have hseg3 : ∀ d, d < a.val - b.val → ((g ^ d) a).val = a.val - d := by
        intro d
        induction d with
        | zero => intro _; simp
        | succ d ih =>
            intro hd
            rw [pow_succ', Equiv.Perm.mul_apply, hg_val]
            have hv := ih (by omega)
            have h1 : ((g ^ d) a).val ≠ 1 := by omega
            have h2 : ((g ^ d) a).val ≠ (a.val + 1) % 19 := by omega
            have h3 : ((g ^ d) a).val ≠ (b.val + 1) % 19 := by omega
            simp only [h1, h2, h3, ↓reduceIte, shift1_symm_val]
            omega
      intro x
      by_cases hx0 : x.val = 0
      · have : x = (0 : F19) := Fin.ext hx0; rw [this]; exact self_mem_orb g _
      · by_cases hxb : x.val ≤ b.val
        · rw [← orb_eq_of_mem g hb_mem]
          refine (mem_orb_iff g b x).mpr ⟨b.val - x.val, ?_⟩
          apply Fin.ext; rw [hseg2 (b.val - x.val) (by omega)]; omega
        · by_cases hxa : x.val ≤ a.val
          · rw [← orb_eq_of_mem g hb_mem, ← orb_eq_of_mem g ha_mem]
            refine (mem_orb_iff g a x).mpr ⟨a.val - x.val, ?_⟩
            apply Fin.ext; rw [hseg3 (a.val - x.val) (by omega)]; omega
          · refine (mem_orb_iff g _ x).mpr ⟨19 - x.val, ?_⟩
            have h1 := hseg1 (18 - x.val) (by omega)
            have heq : 18 - x.val + 1 = 19 - x.val := by omega
            rw [heq] at h1
            apply Fin.ext; omega
    have horb0 : orb g (0 : F19) = Finset.univ := by
      ext y; simp [hall y]
    have horbs : orbits g = {Finset.univ} := by
      ext O
      simp only [orbits, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · rintro ⟨x, rfl⟩
        rw [← horb0]
        exact orb_eq_of_mem g (hall x)
      · rintro rfl
        exact ⟨(0 : F19), horb0⟩
    unfold codd
    rw [horbs, Finset.filter_singleton]
    have hodd19 : Odd (Finset.univ : Finset F19).card := by
      simp only [Finset.card_univ, Fintype.card_fin]
      exact ⟨9, rfl⟩
    simp only [hodd19, ↓reduceIte, Finset.card_singleton]

private lemma mod19_double_parity (i j k : ℕ) (hij : i < j) (hjk : j < k) (hk : k ≤ 18)
    (hlt : (2 * (j - i)) % 19 < (2 * (k - i)) % 19) :
    (if Odd ((2 * (j - i)) % 19) then 1 else 0) +
    (if Odd ((2 * (k - i)) % 19 - (2 * (j - i)) % 19) then 1 else 0) +
    (if Odd (19 - (2 * (k - i)) % 19) then 1 else 0) = 1 := by
  have hm1 : (2 * (j - i)) % 19 = if j - i ≤ 9 then 2 * (j - i) else 2 * (j - i) - 19 := by
    split_ifs <;> omega
  have hm2 : (2 * (k - i)) % 19 = if k - i ≤ 9 then 2 * (k - i) else 2 * (k - i) - 19 := by
    split_ifs <;> omega
  rw [hm1, hm2] at hlt ⊢
  by_cases h1 : j - i ≤ 9 <;> by_cases h2 : k - i ≤ 9
  · simp only [h1, h2, ↓reduceIte] at hlt ⊢
    have ha : ¬ Odd (2 * (j - i)) := by rw [Nat.odd_iff]; omega
    have hb : ¬ Odd (2 * (k - i) - 2 * (j - i)) := by rw [Nat.odd_iff]; omega
    have hc : Odd (19 - 2 * (k - i)) := by rw [Nat.odd_iff]; omega
    simp only [ha, hb, hc, ↓reduceIte]
  · simp only [h1, h2, ↓reduceIte] at hlt ⊢
    have ha : ¬ Odd (2 * (j - i)) := by rw [Nat.odd_iff]; omega
    have hb : Odd (2 * (k - i) - 19 - 2 * (j - i)) := by rw [Nat.odd_iff]; omega
    have hc : ¬ Odd (19 - (2 * (k - i) - 19)) := by rw [Nat.odd_iff]; omega
    simp only [ha, hb, hc, ↓reduceIte]
  · exfalso; omega
  · simp only [h1, h2, ↓reduceIte] at hlt ⊢
    have ha : Odd (2 * (j - i) - 19) := by rw [Nat.odd_iff]; omega
    have hb : ¬ Odd (2 * (k - i) - 19 - (2 * (j - i) - 19)) := by rw [Nat.odd_iff]; omega
    have hc : ¬ Odd (19 - (2 * (k - i) - 19)) := by rw [Nat.odd_iff]; omega
    simp only [ha, hb, hc, ↓reduceIte]

private lemma codd_pi0_after_one (i j k : ℕ) (hij : i < j) (hjk : j < k) (hk : k ≤ 18) :
    codd (gammaPerm (blockMove pi0 i j k)
      ((blockMove_perm pi0 i j k hij hjk).trans pi0_perm)) = 1 := by
  let hl' := (blockMove_perm pi0 i j k hij hjk).trans pi0_perm
  have hpos_pi0 : ∀ p : F19, (posMap pi0 pi0_perm p).val = (18 + 7 * p.val) % 19 := by
    intro p
    rw [posMap_apply_val]
    fin_cases p <;> decide
  let mult2 : Equiv.Perm F19 := {
    toFun := fun t => ⟨(2 * t.val) % 19, Nat.mod_lt _ (by omega)⟩
    invFun := fun t => ⟨(10 * t.val) % 19, Nat.mod_lt _ (by omega)⟩
    left_inv := fun t => by apply Fin.ext; dsimp only; omega
    right_inv := fun t => by apply Fin.ext; dsimp only; omega
  }
  let shiftOff (s : ℕ) : Equiv.Perm F19 := {
    toFun := fun t => ⟨(t.val + s) % 19, Nat.mod_lt _ (by omega)⟩
    invFun := fun t => ⟨(t.val + 19 - s % 19) % 19, Nat.mod_lt _ (by omega)⟩
    left_inv := fun t => by apply Fin.ext; dsimp only; omega
    right_inv := fun t => by apply Fin.ext; dsimp only; omega
  }
  have hmult2_val : ∀ t : F19, (mult2 t).val = (2 * t.val) % 19 := fun _ => rfl
  have hshiftOff_val : ∀ s (t : F19), (shiftOff s t).val = (t.val + s) % 19 := fun _ _ => rfl
  let s0 : ℕ := 19 - (i + 9) % 19
  let e : Equiv.Perm F19 := mult2 * shiftOff s0 * (posMap pi0 pi0_perm).symm
  have hgamma_pi0 : gammaPerm pi0 pi0_perm =
      posMap pi0 pi0_perm * shiftOff 9 * (posMap pi0 pi0_perm).symm := by
    refine Equiv.Perm.ext fun v => ?_
    obtain ⟨p, rfl⟩ := (posMap pi0 pi0_perm).surjective v
    simp only [gammaPerm, Equiv.Perm.mul_apply, succPerm_posMap, Equiv.symm_apply_apply]
    apply Fin.ext
    rw [shift1_symm_val, hpos_pi0, hpos_pi0, shift1_val, hshiftOff_val]
    omega
  have he_gamma : e * gammaPerm pi0 pi0_perm * e.symm = shift1.symm := by
    refine Equiv.Perm.ext fun u => ?_
    obtain ⟨p, rfl⟩ : ∃ p : F19, e (posMap pi0 pi0_perm p) = u := by
      obtain ⟨w, hw⟩ := e.surjective u
      obtain ⟨p, rfl⟩ := (posMap pi0 pi0_perm).surjective w
      exact ⟨p, hw⟩
    rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, e.symm_apply_apply]
    have hg1 : gammaPerm pi0 pi0_perm (posMap pi0 pi0_perm p) =
        posMap pi0 pi0_perm (shiftOff 9 p) := by
      rw [hgamma_pi0]; simp [Equiv.Perm.mul_apply]
    rw [hg1]
    simp only [e, Equiv.Perm.mul_apply, Equiv.symm_apply_apply]
    apply Fin.ext
    rw [hmult2_val, hshiftOff_val, hshiftOff_val, shift1_symm_val, hmult2_val, hshiftOff_val]
    omega
  let x := posMap pi0 pi0_perm ⟨i + 1, by omega⟩
  let y := posMap pi0 pi0_perm ⟨j + 1, by omega⟩
  let z := posMap pi0 pi0_perm ⟨(k + 1) % 19, Nat.mod_lt _ (by omega)⟩
  have hgamma_step := gammaPerm_blockMove pi0 pi0_perm i j k hij hjk hk
  have hshift_pos : ∀ p : F19,
      shift1.symm (posMap pi0 pi0_perm p) = posMap pi0 pi0_perm (shiftOff 8 p) := by
    intro p
    apply Fin.ext
    rw [shift1_symm_val, hpos_pi0, hpos_pi0, hshiftOff_val]
    omega
  have hex : e (shift1.symm x) = (0 : F19) := by
    simp only [e, x, hshift_pos, Equiv.Perm.mul_apply, Equiv.symm_apply_apply]
    apply Fin.ext; rw [hmult2_val, hshiftOff_val, hshiftOff_val]; simp [s0]; omega
  let a : F19 := ⟨(2 * (j - i)) % 19, Nat.mod_lt _ (by omega)⟩
  let b : F19 := ⟨(2 * (k - i)) % 19, Nat.mod_lt _ (by omega)⟩
  have hey : e (shift1.symm y) = a := by
    simp only [e, y, hshift_pos, Equiv.Perm.mul_apply, Equiv.symm_apply_apply]
    apply Fin.ext; rw [hmult2_val, hshiftOff_val, hshiftOff_val]; simp only [a, s0]; omega
  have hez : e (shift1.symm z) = b := by
    simp only [e, z, hshift_pos, Equiv.Perm.mul_apply, Equiv.symm_apply_apply]
    apply Fin.ext; rw [hmult2_val, hshiftOff_val, hshiftOff_val]; simp only [b, s0]; omega
  have hconj_eq :
      e * gammaPerm (blockMove pi0 i j k) hl' * e.symm = cyc3 (0 : F19) a b * shift1.symm := by
    rw [hgamma_step]
    have hsplit_conj :
        e * (cyc3 (shift1.symm x) (shift1.symm y) (shift1.symm z) * gammaPerm pi0 pi0_perm) *
            e.symm =
          (e * cyc3 (shift1.symm x) (shift1.symm y) (shift1.symm z) * e.symm) *
            (e * gammaPerm pi0 pi0_perm * e.symm) := by
      refine Equiv.Perm.ext fun u => ?_
      simp [Equiv.Perm.mul_apply]
    rw [hsplit_conj, cyc3_conj, he_gamma, hex, hey, hez]
  rw [← codd_conj e, hconj_eq]
  have ha0 : 0 < a.val := by simp only [a]; omega
  have hb0 : 0 < b.val := by simp only [b]; omega
  have hab : a ≠ b := by
    intro h; have hv := congrArg Fin.val h; simp only [a, b] at hv; omega
  rw [codd_cyc3_shift1_symm a b ha0 hb0 hab]
  by_cases hlt : a.val < b.val
  · simp only [hlt, ↓reduceIte]
    exact mod19_double_parity i j k hij hjk hk hlt
  · simp only [hlt, ↓reduceIte]

private lemma td18_lower : Lower := by
  intro hdiam
  have hs := hdiam pi0 pi0_perm
  rcases hs with hEq | ⟨i, j, k, hij, hjk, hk, hnext⟩
  · exact pi0_ne_range hEq
  · have hl' := (blockMove_perm pi0 i j k hij hjk).trans pi0_perm
    have hbound := codd_sortableIn_bound 8 (blockMove pi0 i j k) hl' hnext
    have h1 := codd_pi0_after_one i j k hij hjk hk
    omega

end CS_J_CB_0018_Lower

theorem BR.solution : Boundless.Problems.Curated.TranspositionDiameterEighteen.Lower :=
  CS_J_CB_0018_Lower.td18_lower
