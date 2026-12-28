import Boundless.Problems.Curated.FourGeneratedSemigroupRelations
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import Mathlib.Data.Finset.Max

namespace SmallMComb

/-- Points of `ℕ³` are encoded as `100 a + 10 b + c`. -/
def lowers (q : ℕ) : Finset ℕ :=
  (if 100 ≤ q then {q - 100} else ∅) ∪ (if q / 10 % 10 ≠ 0 then {q - 10} else ∅) ∪
    (if q % 10 ≠ 0 then {q - 1} else ∅)

def ups (q : ℕ) : Finset ℕ := {q + 100, q + 10, q + 1}

def cornersF (F : Finset ℕ) : Finset ℕ :=
  (F.biUnion ups).filter (fun q => q ∉ F ∧ lowers q ⊆ F)

def Btab (n : ℕ) : ℕ := if n ≤ 6 then 6 else if n ≤ 8 then 7 else 8

def check (F : Finset ℕ) : Bool := decide ((cornersF F).card ≤ Btab F.card)

def B9 : List ℕ := [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 20, 21, 22, 30, 31, 40, 50, 60, 70,
  80, 100, 101, 102, 103, 110, 111, 120, 130, 200, 201, 202, 210, 220, 300, 301, 310, 400, 500,
  600, 700, 800]

def dfs : ℕ → Finset ℕ → ℕ → Bool
  | 0, D, _ => check D
  | n + 1, D, last => check D && B9.all (fun p =>
      if last < p ∧ p ∉ D ∧ lowers p ⊆ D then dfs n (insert p D) p else true)

def base : Finset ℕ := {0, 1, 10, 100}

theorem dfs_ok : dfs 5 base 0 = true := by decide +kernel

lemma lowers_lt {q l : ℕ} (h : l ∈ lowers q) : l < q := by
  unfold lowers at h
  simp only [Finset.mem_union] at h
  rcases h with (h | h) | h <;> split_ifs at h with h1 <;> simp at h <;> omega

theorem dfs_sound : ∀ n D last, dfs n D last = true → ∀ F : Finset ℕ, D ⊆ F →
    (∀ q ∈ F, q ∈ B9) → (∀ q ∈ F, lowers q ⊆ F) → (∀ q ∈ F, q ∉ D → last < q) →
    (F \ D).card ≤ n → check F = true := by
  intro n
  induction n with
  | zero =>
    intro D last hd F hDF _ _ _ hc
    have hFD : F = D := by
      have : F \ D = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hc)
      exact le_antisymm (Finset.sdiff_eq_empty_iff_subset.mp this) hDF
    subst hFD
    simpa [dfs] using hd
  | succ n ih =>
    intro D last hd F hDF hB hdown hlast hc
    simp only [dfs, Bool.and_eq_true, List.all_eq_true] at hd
    obtain ⟨hcD, hall⟩ := hd
    by_cases he : F \ D = ∅
    · have hFD : F = D := le_antisymm (Finset.sdiff_eq_empty_iff_subset.mp he) hDF
      subst hFD; exact hcD
    have hne : (F \ D).Nonempty := Finset.nonempty_of_ne_empty he
    set p := (F \ D).min' hne with hpdef
    have hp : p ∈ F \ D := Finset.min'_mem _ hne
    have hpF : p ∈ F := (Finset.mem_sdiff.mp hp).1
    have hpD : p ∉ D := (Finset.mem_sdiff.mp hp).2
    have hlow : lowers p ⊆ D := by
      intro l hl
      by_contra hlD
      have hlF : l ∈ F := hdown p hpF hl
      have hle : p ≤ l := Finset.min'_le _ _ (Finset.mem_sdiff.mpr ⟨hlF, hlD⟩)
      have := lowers_lt hl
      omega
    have hcond : last < p ∧ p ∉ D ∧ lowers p ⊆ D := ⟨hlast p hpF hpD, hpD, hlow⟩
    have h1 : dfs n (insert p D) p = true := by
      have h0 := hall p (hB p hpF)
      simpa [hcond] using h0
    refine ih (insert p D) p h1 F (Finset.insert_subset hpF hDF) hB hdown ?_ ?_
    · intro q hq hqn
      have hqD : q ∉ D := fun h => hqn (Finset.mem_insert_of_mem h)
      have hqp : q ≠ p := fun h => hqn (h ▸ Finset.mem_insert_self p D)
      have : p ≤ q := Finset.min'_le _ _ (Finset.mem_sdiff.mpr ⟨hq, hqD⟩)
      omega
    · have : F \ insert p D = (F \ D).erase p := by
        ext q; simp [Finset.mem_sdiff, Finset.mem_erase]; tauto
      rw [this, Finset.card_erase_of_mem hp]
      omega

theorem comb_bound (F : Finset ℕ) (hbase : base ⊆ F) (hB : ∀ q ∈ F, q ∈ B9)
    (hdown : ∀ q ∈ F, lowers q ⊆ F) (hcard : F.card ≤ 9) :
    (cornersF F).card ≤ Btab F.card := by
  have h := dfs_sound 5 base 0 dfs_ok F hbase hB hdown ?_ ?_
  · simpa [check] using h
  · intro q hq hqn
    have : q ≠ 0 := by
      rintro rfl; exact hqn (by simp [base])
    omega
  · have h1 := Finset.card_sdiff_add_card_eq_card hbase
    have : base.card = 4 := by decide
    omega

end SmallMComb

open Boundless.Problems.Curated.FourGeneratedSemigroupRelations

namespace SmallMUpper

lemma phi_add (g a b : Fin 4 → ℕ) : phi g (a + b) = phi g a + phi g b := by
  simp only [phi, Pi.add_apply, add_mul, Finset.sum_add_distrib]

lemma phi_single (g : Fin 4 → ℕ) (j : Fin 4) (c : ℕ) : phi g (Pi.single j c) = c * g j := by
  simp [phi, Pi.single_apply]

structure Perm4 (i0 j1 j2 j3 : Fin 4) : Prop where
  d01 : i0 ≠ j1
  d02 : i0 ≠ j2
  d03 : i0 ≠ j3
  d12 : j1 ≠ j2
  d13 : j1 ≠ j3
  d23 : j2 ≠ j3
  cover : ∀ l, l = i0 ∨ l = j1 ∨ l = j2 ∨ l = j3

lemma perm_exists (i0 : Fin 4) : ∃ j1 j2 j3, Perm4 i0 j1 j2 j3 := by
  fin_cases i0
  · exact ⟨1, 2, 3, by decide, by decide, by decide, by decide, by decide, by decide,
      fun l => by fin_cases l <;> simp⟩
  · exact ⟨0, 2, 3, by decide, by decide, by decide, by decide, by decide, by decide,
      fun l => by fin_cases l <;> simp⟩
  · exact ⟨0, 1, 3, by decide, by decide, by decide, by decide, by decide, by decide,
      fun l => by fin_cases l <;> simp⟩
  · exact ⟨0, 1, 2, by decide, by decide, by decide, by decide, by decide, by decide,
      fun l => by fin_cases l <;> simp⟩

structure Setup (g : Fin 4 → ℕ) (m : ℕ) (i0 j1 j2 j3 : Fin 4) : Prop where
  perm : Perm4 i0 j1 j2 j3
  hm : 0 < m
  hi0 : g i0 = m
  hmin : ∀ i, ¬ ∃ a : Fin 4 → ℕ, a i = 0 ∧ phi g a = g i
  hpos : ∀ i, 0 < g i

def psi (g : Fin 4 → ℕ) (j1 j2 j3 : Fin 4) (a b c : ℕ) : ℕ := a * g j1 + b * g j2 + c * g j3

def mk (i0 j1 j2 j3 : Fin 4) (t a b c : ℕ) : Fin 4 → ℕ :=
  Pi.single i0 t + Pi.single j1 a + Pi.single j2 b + Pi.single j3 c

def lexLT (a b a' b' : ℕ) : Prop := a < a' ∨ (a = a' ∧ b < b')

def Std (g : Fin 4 → ℕ) (m : ℕ) (j1 j2 j3 : Fin 4) (a b c : ℕ) : Prop :=
  ¬ (m ≤ psi g j1 j2 j3 a b c ∧ InSemigroup g (psi g j1 j2 j3 a b c - m)) ∧
    ∀ a' b' c', psi g j1 j2 j3 a' b' c' = psi g j1 j2 j3 a b c → ¬ lexLT a' b' a b

def Corner (g : Fin 4 → ℕ) (m : ℕ) (j1 j2 j3 : Fin 4) (a b c : ℕ) : Prop :=
  ¬ Std g m j1 j2 j3 a b c ∧ (0 < a → Std g m j1 j2 j3 (a - 1) b c) ∧
    (0 < b → Std g m j1 j2 j3 a (b - 1) c) ∧ (0 < c → Std g m j1 j2 j3 a b (c - 1))

lemma psi_add (g : Fin 4 → ℕ) (j1 j2 j3 : Fin 4) (a b c a' b' c' : ℕ) :
    psi g j1 j2 j3 (a + a') (b + b') (c + c') = psi g j1 j2 j3 a b c + psi g j1 j2 j3 a' b' c' := by
  simp only [psi]; ring

lemma psi_s1 {g : Fin 4 → ℕ} {j1 j2 j3 : Fin 4} (a b c : ℕ) : psi g j1 j2 j3 (a + 1) b c = psi g j1 j2 j3 a b c + g j1 := by
  simp only [psi]; ring
lemma psi_s2 {g : Fin 4 → ℕ} {j1 j2 j3 : Fin 4} (a b c : ℕ) : psi g j1 j2 j3 a (b + 1) c = psi g j1 j2 j3 a b c + g j2 := by
  simp only [psi]; ring
lemma psi_s3 {g : Fin 4 → ℕ} {j1 j2 j3 : Fin 4} (a b c : ℕ) : psi g j1 j2 j3 a b (c + 1) = psi g j1 j2 j3 a b c + g j3 := by
  simp only [psi]; ring

section
variable {g : Fin 4 → ℕ} {m : ℕ} {i0 j1 j2 j3 : Fin 4} (H : Setup g m i0 j1 j2 j3)
include H

lemma mk_i0 (t a b c : ℕ) : mk i0 j1 j2 j3 t a b c i0 = t := by
  have := H.perm
  simp [mk, this.d01.symm, this.d02.symm, this.d03.symm]

lemma mk_j1 (t a b c : ℕ) : mk i0 j1 j2 j3 t a b c j1 = a := by
  have := H.perm
  simp [mk, this.d01, this.d12.symm, this.d13.symm]

lemma mk_j2 (t a b c : ℕ) : mk i0 j1 j2 j3 t a b c j2 = b := by
  have := H.perm
  simp [mk, this.d02, this.d12, this.d23.symm]

lemma mk_j3 (t a b c : ℕ) : mk i0 j1 j2 j3 t a b c j3 = c := by
  have := H.perm
  simp [mk, this.d03, this.d13, this.d23]

lemma phi_mk (t a b c : ℕ) : phi g (mk i0 j1 j2 j3 t a b c) = t * m + psi g j1 j2 j3 a b c := by
  simp only [mk, phi_add, phi_single, psi, H.hi0]; ring

lemma decomp (x : Fin 4 → ℕ) : x = mk i0 j1 j2 j3 (x i0) (x j1) (x j2) (x j3) := by
  funext l
  rcases H.perm.cover l with rfl | rfl | rfl | rfl
  · rw [mk_i0 H]
  · rw [mk_j1 H]
  · rw [mk_j2 H]
  · rw [mk_j3 H]

lemma mk_add (t a b c t' a' b' c' : ℕ) :
    mk i0 j1 j2 j3 t a b c + mk i0 j1 j2 j3 t' a' b' c' =
      mk i0 j1 j2 j3 (t + t') (a + a') (b + b') (c + c') := by
  funext l
  rcases H.perm.cover l with rfl | rfl | rfl | rfl
  · simp only [Pi.add_apply, mk_i0 H]
  · simp only [Pi.add_apply, mk_j1 H]
  · simp only [Pi.add_apply, mk_j2 H]
  · simp only [Pi.add_apply, mk_j3 H]

lemma phi_eq (x : Fin 4 → ℕ) : phi g x = x i0 * m + psi g j1 j2 j3 (x j1) (x j2) (x j3) := by
  conv_lhs => rw [decomp H x]
  exact phi_mk H _ _ _ _

lemma inS_iff (n : ℕ) : InSemigroup g n ↔ ∃ t a b c, n = t * m + psi g j1 j2 j3 a b c := by
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨x i0, x j1, x j2, x j3, by rw [← hx, phi_eq H]⟩
  · rintro ⟨t, a, b, c, h⟩
    exact ⟨mk i0 j1 j2 j3 t a b c, by rw [phi_mk H, h]⟩

lemma noFact1 (t b c : ℕ) : g j1 ≠ t * m + psi g j1 j2 j3 0 b c := by
  intro h
  exact H.hmin j1 ⟨mk i0 j1 j2 j3 t 0 b c, mk_j1 H _ _ _ _, by rw [phi_mk H, h]⟩

lemma noFact2 (t a c : ℕ) : g j2 ≠ t * m + psi g j1 j2 j3 a 0 c := by
  intro h
  exact H.hmin j2 ⟨mk i0 j1 j2 j3 t a 0 c, mk_j2 H _ _ _ _, by rw [phi_mk H, h]⟩

lemma noFact3 (t a b : ℕ) : g j3 ≠ t * m + psi g j1 j2 j3 a b 0 := by
  intro h
  exact H.hmin j3 ⟨mk i0 j1 j2 j3 t a b 0, mk_j3 H _ _ _ _, by rw [phi_mk H, h]⟩

lemma std_down1 (a b c : ℕ) (h : Std g m j1 j2 j3 (a + 1) b c) : Std g m j1 j2 j3 a b c := by
  obtain ⟨h1, h2⟩ := h
  constructor
  · rintro ⟨hle, hin⟩
    apply h1
    obtain ⟨t, a', b', c', he⟩ := (inS_iff H _).mp hin
    have e := psi_s1 (g := g) (j1 := j1) (j2 := j2) (j3 := j3) a b c
    have e' := psi_s1 (g := g) (j1 := j1) (j2 := j2) (j3 := j3) a' b' c'
    exact ⟨by omega, (inS_iff H _).mpr ⟨t, a' + 1, b', c', by omega⟩⟩
  · intro a' b' c' hp hlt
    have e := psi_s1 (g := g) (j1 := j1) (j2 := j2) (j3 := j3) a b c
    have e' := psi_s1 (g := g) (j1 := j1) (j2 := j2) (j3 := j3) a' b' c'
    exact h2 (a' + 1) b' c' (by omega) (by unfold lexLT at *; omega)

lemma std_down2 (a b c : ℕ) (h : Std g m j1 j2 j3 a (b + 1) c) : Std g m j1 j2 j3 a b c := by
  obtain ⟨h1, h2⟩ := h
  constructor
  · rintro ⟨hle, hin⟩
    apply h1
    obtain ⟨t, a', b', c', he⟩ := (inS_iff H _).mp hin
    have e := psi_s2 (g := g) (j1 := j1) (j2 := j2) (j3 := j3) a b c
    have e' := psi_s2 (g := g) (j1 := j1) (j2 := j2) (j3 := j3) a' b' c'
    exact ⟨by omega, (inS_iff H _).mpr ⟨t, a', b' + 1, c', by omega⟩⟩
  · intro a' b' c' hp hlt
    have e := psi_s2 (g := g) (j1 := j1) (j2 := j2) (j3 := j3) a b c
    have e' := psi_s2 (g := g) (j1 := j1) (j2 := j2) (j3 := j3) a' b' c'
    exact h2 a' (b' + 1) c' (by omega) (by unfold lexLT at *; omega)

lemma std_down3 (a b c : ℕ) (h : Std g m j1 j2 j3 a b (c + 1)) : Std g m j1 j2 j3 a b c := by
  obtain ⟨h1, h2⟩ := h
  constructor
  · rintro ⟨hle, hin⟩
    apply h1
    obtain ⟨t, a', b', c', he⟩ := (inS_iff H _).mp hin
    have e := psi_s3 (g := g) (j1 := j1) (j2 := j2) (j3 := j3) a b c
    have e' := psi_s3 (g := g) (j1 := j1) (j2 := j2) (j3 := j3) a' b' c'
    exact ⟨by omega, (inS_iff H _).mpr ⟨t, a', b', c' + 1, by omega⟩⟩
  · intro a' b' c' hp hlt
    have e := psi_s3 (g := g) (j1 := j1) (j2 := j2) (j3 := j3) a b c
    have e' := psi_s3 (g := g) (j1 := j1) (j2 := j2) (j3 := j3) a' b' c'
    exact h2 a' b' (c' + 1) (by omega) (by unfold lexLT at *; omega)

lemma std_mono (a b c a' b' c' : ℕ) (h : Std g m j1 j2 j3 a b c) (ha : a' ≤ a) (hb : b' ≤ b)
    (hc : c' ≤ c) : Std g m j1 j2 j3 a' b' c' := by
  obtain ⟨da, rfl⟩ := Nat.exists_eq_add_of_le ha
  obtain ⟨db, rfl⟩ := Nat.exists_eq_add_of_le hb
  obtain ⟨dc, rfl⟩ := Nat.exists_eq_add_of_le hc
  have h1 : ∀ d, Std g m j1 j2 j3 (a' + d) (b' + db) (c' + dc) →
      Std g m j1 j2 j3 a' (b' + db) (c' + dc) := by
    intro d; induction d with
    | zero => exact id
    | succ d ih => exact fun h => ih (std_down1 H _ _ _ (by rwa [← Nat.add_assoc] at h))
  have h2 : ∀ d, Std g m j1 j2 j3 a' (b' + d) (c' + dc) → Std g m j1 j2 j3 a' b' (c' + dc) := by
    intro d; induction d with
    | zero => exact id
    | succ d ih => exact fun h => ih (std_down2 H _ _ _ (by rwa [← Nat.add_assoc] at h))
  have h3 : ∀ d, Std g m j1 j2 j3 a' b' (c' + d) → Std g m j1 j2 j3 a' b' c' := by
    intro d; induction d with
    | zero => exact id
    | succ d ih => exact fun h => ih (std_down3 H _ _ _ (by rwa [← Nat.add_assoc] at h))
  exact h3 _ (h2 _ (h1 _ h))

lemma std_unique (a b c a' b' c' : ℕ) (hs : Std g m j1 j2 j3 a b c)
    (hs' : Std g m j1 j2 j3 a' b' c')
    (hmod : psi g j1 j2 j3 a b c % m = psi g j1 j2 j3 a' b' c' % m) :
    a = a' ∧ b = b' ∧ c = c' := by
  have key : psi g j1 j2 j3 a b c = psi g j1 j2 j3 a' b' c' := by
    have aux : ∀ p p' : ℕ, p < p' → p % m = p' % m →
        m ≤ p' ∧ ∃ k, p' - m = k * m + p := by
      intro p p' hlt hm'
      have hd : m ∣ p' - p := Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq hm'.symm)
      obtain ⟨k, hk⟩ := hd
      rcases k with _ | k
      · omega
      · have e : m * (k + 1) = k * m + m := by ring
        exact ⟨by omega, k, by omega⟩
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
    · obtain ⟨h1, k, hk⟩ := aux _ _ hlt hmod
      exact hs'.1 ⟨h1, (inS_iff H _).mpr ⟨k, a, b, c, hk⟩⟩
    · obtain ⟨h1, k, hk⟩ := aux _ _ hlt hmod.symm
      exact hs.1 ⟨h1, (inS_iff H _).mpr ⟨k, a', b', c', hk⟩⟩
  have hab : a = a' ∧ b = b' := by
    by_contra hne
    have : lexLT a b a' b' ∨ lexLT a' b' a b := by unfold lexLT; omega
    rcases this with h | h
    · exact hs'.2 a b c key h
    · exact hs.2 a' b' c' key.symm h
  obtain ⟨rfl, rfl⟩ := hab
  refine ⟨rfl, rfl, ?_⟩
  have : c * g j3 = c' * g j3 := by unfold psi at key; omega
  exact Nat.eq_of_mul_eq_mul_right (H.hpos j3) this

lemma std0 : Std g m j1 j2 j3 0 0 0 := by
  have := H.hm
  constructor
  · rintro ⟨hle, _⟩; simp [psi] at hle; omega
  · intro a' b' c' _ hlt; unfold lexLT at hlt; omega

lemma std1 : Std g m j1 j2 j3 1 0 0 := by
  have e : psi g j1 j2 j3 1 0 0 = g j1 := by simp [psi]
  constructor
  · rintro ⟨hle, hin⟩
    rw [e] at hle hin
    obtain ⟨t, a, b, c, h⟩ := (inS_iff H _).mp hin
    rcases Nat.eq_zero_or_pos a with ha | ha
    · subst ha
      apply noFact1 H (t + 1) b c
      have : (t + 1) * m = t * m + m := by ring
      omega
    · have h1 : 1 * g j1 ≤ a * g j1 := Nat.mul_le_mul ha le_rfl
      have := H.hm
      unfold psi at h; omega
  · intro a' b' c' hp hlt
    unfold lexLT at hlt
    have ha' : a' = 0 := by omega
    subst ha'
    apply noFact1 H 0 b' c'
    rw [e] at hp; simp only [zero_mul, zero_add]; exact hp.symm

lemma std2 : Std g m j1 j2 j3 0 1 0 := by
  have e : psi g j1 j2 j3 0 1 0 = g j2 := by simp [psi]
  constructor
  · rintro ⟨hle, hin⟩
    rw [e] at hle hin
    obtain ⟨t, a, b, c, h⟩ := (inS_iff H _).mp hin
    rcases Nat.eq_zero_or_pos b with hb | hb
    · subst hb
      apply noFact2 H (t + 1) a c
      have : (t + 1) * m = t * m + m := by ring
      omega
    · have h1 : 1 * g j2 ≤ b * g j2 := Nat.mul_le_mul hb le_rfl
      have := H.hm
      unfold psi at h; omega
  · intro a' b' c' hp hlt
    unfold lexLT at hlt
    have ha' : a' = 0 := by omega
    have hb' : b' = 0 := by omega
    subst ha' hb'
    apply noFact2 H 0 0 c'
    rw [e] at hp; simp only [zero_mul, zero_add]; exact hp.symm

lemma std3 : Std g m j1 j2 j3 0 0 1 := by
  have e : psi g j1 j2 j3 0 0 1 = g j3 := by simp [psi]
  constructor
  · rintro ⟨hle, hin⟩
    rw [e] at hle hin
    obtain ⟨t, a, b, c, h⟩ := (inS_iff H _).mp hin
    rcases Nat.eq_zero_or_pos c with hc | hc
    · subst hc
      apply noFact3 H (t + 1) a b
      have : (t + 1) * m = t * m + m := by ring
      omega
    · have h1 : 1 * g j3 ≤ c * g j3 := Nat.mul_le_mul hc le_rfl
      have := H.hm
      unfold psi at h; omega
  · intro a' b' c' _ hlt
    unfold lexLT at hlt; omega

omit H in
lemma exists_corner : ∀ n a b c, a + b + c = n → ¬ Std g m j1 j2 j3 a b c →
    ∃ a' b' c', a' ≤ a ∧ b' ≤ b ∧ c' ≤ c ∧ Corner g m j1 j2 j3 a' b' c' := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro a b c hn hns
  by_cases ha : 0 < a ∧ ¬ Std g m j1 j2 j3 (a - 1) b c
  · obtain ⟨a', b', c', h1, h2, h3, hc⟩ := ih (a - 1 + b + c) (by omega) (a - 1) b c rfl ha.2
    exact ⟨a', b', c', by omega, h2, h3, hc⟩
  by_cases hb : 0 < b ∧ ¬ Std g m j1 j2 j3 a (b - 1) c
  · obtain ⟨a', b', c', h1, h2, h3, hc⟩ := ih (a + (b - 1) + c) (by omega) a (b - 1) c rfl hb.2
    exact ⟨a', b', c', h1, by omega, h3, hc⟩
  by_cases hc : 0 < c ∧ ¬ Std g m j1 j2 j3 a b (c - 1)
  · obtain ⟨a', b', c', h1, h2, h3, hc⟩ := ih (a + b + (c - 1)) (by omega) a b (c - 1) rfl hc.2
    exact ⟨a', b', c', h1, h2, by omega, hc⟩
  refine ⟨a, b, c, le_rfl, le_rfl, le_rfl, hns, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · by_contra h'; exact ha ⟨h, h'⟩
  · by_contra h'; exact hb ⟨h, h'⟩
  · by_contra h'; exact hc ⟨h, h'⟩

lemma smaller_exists (a b c : ℕ) (h : ¬ Std g m j1 j2 j3 a b c) :
    ∃ y : Fin 4 → ℕ, phi g y = psi g j1 j2 j3 a b c ∧
      (psi g j1 j2 j3 (y j1) (y j2) (y j3) < psi g j1 j2 j3 a b c ∨
        (psi g j1 j2 j3 (y j1) (y j2) (y j3) = psi g j1 j2 j3 a b c ∧ lexLT (y j1) (y j2) a b)) := by
  unfold Std at h
  rw [not_and_or] at h
  rcases h with h | h
  · obtain ⟨hle, hin⟩ := not_not.mp h
    obtain ⟨t, a', b', c', he⟩ := (inS_iff H _).mp hin
    refine ⟨mk i0 j1 j2 j3 (t + 1) a' b' c', ?_, Or.inl ?_⟩
    · rw [phi_mk H]
      have : (t + 1) * m = t * m + m := by ring
      omega
    · rw [mk_j1 H, mk_j2 H, mk_j3 H]
      have := H.hm
      omega
  · simp only [not_forall, not_not] at h
    obtain ⟨a', b', c', hp, hl⟩ := h
    refine ⟨mk i0 j1 j2 j3 0 a' b' c', ?_, Or.inr ?_⟩
    · rw [phi_mk H]; simp [hp]
    · rw [mk_j1 H, mk_j2 H, mk_j3 H]; exact ⟨hp, hl⟩

lemma box_bound (a b c : ℕ) (h : Std g m j1 j2 j3 a b c) : (a + 1) * (b + 1) * (c + 1) ≤ m := by
  have hcard : ((Finset.range (a + 1) ×ˢ Finset.range (b + 1)) ×ˢ Finset.range (c + 1)).card =
      (a + 1) * (b + 1) * (c + 1) := by
    simp [Finset.card_product]
  rw [← hcard, ← Finset.card_range m]
  apply Finset.card_le_card_of_injOn (fun p => psi g j1 j2 j3 p.1.1 p.1.2 p.2 % m)
  · intro p _
    simpa using Nat.mod_lt _ H.hm
  · intro p hp q hq hpq
    simp only [Finset.coe_product, Finset.coe_range, Set.mem_prod, Set.mem_Iio] at hp hq
    have sp := std_mono H a b c p.1.1 p.1.2 p.2 h (by omega) (by omega) (by omega)
    have sq := std_mono H a b c q.1.1 q.1.2 q.2 h (by omega) (by omega) (by omega)
    obtain ⟨e1, e2, e3⟩ := std_unique H _ _ _ _ _ _ sp sq hpq
    exact Prod.ext (Prod.ext e1 e2) e3

end

end SmallMUpper

namespace SmallMUpper
open SmallMComb

lemma B9_bound : ∀ q ∈ B9, q < 900 ∧ q / 100 < 9 ∧ q / 10 % 10 < 9 ∧ q % 10 < 9 := by decide

lemma B9_chk : ((List.range 9).all fun a => (List.range 9).all fun b => (List.range 9).all fun c =>
    !decide ((a + 1) * (b + 1) * (c + 1) ≤ 9) || decide (100 * a + 10 * b + c ∈ B9)) = true := by
  decide +kernel

lemma B9_mem_of (a : ℕ) (ha : a < 9) (b : ℕ) (hb : b < 9) (c : ℕ) (hc : c < 9)
    (h : (a + 1) * (b + 1) * (c + 1) ≤ 9) : 100 * a + 10 * b + c ∈ B9 := by
  have := B9_chk
  simp only [List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not, decide_eq_true_eq] at this
  rcases this a ha b hb c hc with h' | h'
  · exact absurd h h'
  · exact h'

/-- `y` has a smaller triple part than `(a,b,c)` in the `(psi, lex)` order. -/
def Smaller (g : Fin 4 → ℕ) (j1 j2 j3 : Fin 4) (a b c : ℕ) (y : Fin 4 → ℕ) : Prop :=
  psi g j1 j2 j3 (y j1) (y j2) (y j3) < psi g j1 j2 j3 a b c ∨
    (psi g j1 j2 j3 (y j1) (y j2) (y j3) = psi g j1 j2 j3 a b c ∧ lexLT (y j1) (y j2) a b)

/-- The rewriting target of a non-standard triple. -/
noncomputable def Y (g : Fin 4 → ℕ) (j1 j2 j3 : Fin 4) (a b c : ℕ) : Fin 4 → ℕ :=
  Classical.epsilon (fun y : Fin 4 → ℕ => phi g y = psi g j1 j2 j3 a b c ∧
    ((∃ z, phi g z = psi g j1 j2 j3 a b c ∧ Smaller g j1 j2 j3 a b c z) → Smaller g j1 j2 j3 a b c y))

noncomputable def Fset (g : Fin 4 → ℕ) (m : ℕ) (j1 j2 j3 : Fin 4) : Finset ℕ := by
  classical
  exact B9.toFinset.filter (fun q => Std g m j1 j2 j3 (q / 100) (q / 10 % 10) (q % 10))

noncomputable def pres (g : Fin 4 → ℕ) (m : ℕ) (i0 j1 j2 j3 : Fin 4) :
    Finset ((Fin 4 → ℕ) × (Fin 4 → ℕ)) := by
  classical
  exact (cornersF (Fset g m j1 j2 j3)).image (fun q =>
    (mk i0 j1 j2 j3 0 (q / 100) (q / 10 % 10) (q % 10), Y g j1 j2 j3 (q / 100) (q / 10 % 10) (q % 10)))

def kerCon (g : Fin 4 → ℕ) : AddCon (Fin 4 → ℕ) where
  r a b := phi g a = phi g b
  iseqv := ⟨fun _ => rfl, fun h => h.symm, fun h h' => h.trans h'⟩
  add' := fun h h' => by rw [phi_add, phi_add, h, h']

lemma Btab_mono {a b : ℕ} (h : a ≤ b) : Btab a ≤ Btab b := by
  unfold Btab; split_ifs <;> omega

section
variable {g : Fin 4 → ℕ} {m : ℕ} {i0 j1 j2 j3 : Fin 4} (H : Setup g m i0 j1 j2 j3)
include H

lemma Y_spec (a b c : ℕ) : phi g (Y g j1 j2 j3 a b c) = psi g j1 j2 j3 a b c ∧
    ((∃ z, phi g z = psi g j1 j2 j3 a b c ∧ Smaller g j1 j2 j3 a b c z) →
      Smaller g j1 j2 j3 a b c (Y g j1 j2 j3 a b c)) := by
  apply Classical.epsilon_spec (p := fun y : Fin 4 → ℕ => phi g y = psi g j1 j2 j3 a b c ∧
    ((∃ z, phi g z = psi g j1 j2 j3 a b c ∧ Smaller g j1 j2 j3 a b c z) → Smaller g j1 j2 j3 a b c y))
  by_cases hz : ∃ z, phi g z = psi g j1 j2 j3 a b c ∧ Smaller g j1 j2 j3 a b c z
  · obtain ⟨z, hz1, hz2⟩ := hz
    exact ⟨z, hz1, fun _ => hz2⟩
  · exact ⟨mk i0 j1 j2 j3 0 a b c, by rw [phi_mk H]; simp, fun h => absurd h hz⟩

lemma Y_phi (a b c : ℕ) : phi g (Y g j1 j2 j3 a b c) = psi g j1 j2 j3 a b c :=
  (Y_spec H a b c).1

lemma Y_lt (a b c : ℕ) (hs : ¬ Std g m j1 j2 j3 a b c) :
    Smaller g j1 j2 j3 a b c (Y g j1 j2 j3 a b c) :=
  (Y_spec H a b c).2 (smaller_exists H a b c hs)

lemma code_mem (hm9 : m ≤ 9) (a b c : ℕ) (hs : Std g m j1 j2 j3 a b c) :
    100 * a + 10 * b + c ∈ Fset g m j1 j2 j3 ∧ a < 9 ∧ b < 9 ∧ c < 9 := by
  classical
  have hb := box_bound H a b c hs
  have p1 : (a + 1) * 1 * 1 ≤ (a + 1) * (b + 1) * (c + 1) :=
    Nat.mul_le_mul (Nat.mul_le_mul le_rfl (Nat.succ_pos b)) (Nat.succ_pos c)
  have p2 : 1 * (b + 1) * 1 ≤ (a + 1) * (b + 1) * (c + 1) :=
    Nat.mul_le_mul (Nat.mul_le_mul (Nat.succ_pos a) le_rfl) (Nat.succ_pos c)
  have p3 : 1 * 1 * (c + 1) ≤ (a + 1) * (b + 1) * (c + 1) :=
    Nat.mul_le_mul (Nat.mul_le_mul (Nat.succ_pos a) (Nat.succ_pos b)) le_rfl
  simp only [Nat.mul_one, Nat.one_mul] at p1 p2 p3
  have ha9 : a < 9 := by omega
  have hb9 : b < 9 := by omega
  have hc9 : c < 9 := by omega
  refine ⟨?_, ha9, hb9, hc9⟩
  unfold Fset
  rw [Finset.mem_filter, List.mem_toFinset]
  refine ⟨B9_mem_of a ha9 b hb9 c hc9 (by omega), ?_⟩
  have e1 : (100 * a + 10 * b + c) / 100 = a := by omega
  have e2 : (100 * a + 10 * b + c) / 10 % 10 = b := by omega
  have e3 : (100 * a + 10 * b + c) % 10 = c := by omega
  rw [e1, e2, e3]; exact hs

omit H in
lemma Fset_spec {q : ℕ} (hq : q ∈ Fset g m j1 j2 j3) :
    q ∈ B9 ∧ Std g m j1 j2 j3 (q / 100) (q / 10 % 10) (q % 10) := by
  classical
  unfold Fset at hq
  rw [Finset.mem_filter, List.mem_toFinset] at hq
  exact hq

lemma Fset_down (hm9 : m ≤ 9) : ∀ q ∈ Fset g m j1 j2 j3, lowers q ⊆ Fset g m j1 j2 j3 := by
  intro q hq l hl
  obtain ⟨hB, hs⟩ := Fset_spec hq
  obtain ⟨h1, h2, h3, h4⟩ := B9_bound q hB
  unfold lowers at hl
  simp only [Finset.mem_union] at hl
  rcases hl with (hl | hl) | hl <;> split_ifs at hl with hc <;> simp at hl <;> subst hl
  · have := (code_mem H hm9 _ _ _ (std_mono H _ _ _ (q / 100 - 1) (q / 10 % 10) (q % 10) hs
      (by omega) le_rfl le_rfl)).1
    have e : 100 * (q / 100 - 1) + 10 * (q / 10 % 10) + q % 10 = q - 100 := by omega
    rwa [e] at this
  · have := (code_mem H hm9 _ _ _ (std_mono H _ _ _ (q / 100) (q / 10 % 10 - 1) (q % 10) hs
      le_rfl (by omega) le_rfl)).1
    have e : 100 * (q / 100) + 10 * (q / 10 % 10 - 1) + q % 10 = q - 10 := by omega
    rwa [e] at this
  · have := (code_mem H hm9 _ _ _ (std_mono H _ _ _ (q / 100) (q / 10 % 10) (q % 10 - 1) hs
      le_rfl le_rfl (by omega))).1
    have e : 100 * (q / 100) + 10 * (q / 10 % 10) + (q % 10 - 1) = q - 1 := by omega
    rwa [e] at this

lemma Fset_base (hm9 : m ≤ 9) : base ⊆ Fset g m j1 j2 j3 := by
  intro q hq
  simp only [base, Finset.mem_insert, Finset.mem_singleton] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact (code_mem H hm9 0 0 0 (std0 H)).1
  · exact (code_mem H hm9 0 0 1 (std3 H)).1
  · exact (code_mem H hm9 0 1 0 (std2 H)).1
  · exact (code_mem H hm9 1 0 0 (std1 H)).1

lemma Fset_card : (Fset g m j1 j2 j3).card ≤ m := by
  refine le_trans ?_ (Finset.card_range m).le
  apply Finset.card_le_card_of_injOn (fun q => psi g j1 j2 j3 (q / 100) (q / 10 % 10) (q % 10) % m)
  · intro q _
    simpa using Nat.mod_lt _ H.hm
  · intro q hq q' hq' hqq
    obtain ⟨hB, hs⟩ := Fset_spec (Finset.mem_coe.mp hq)
    obtain ⟨hB', hs'⟩ := Fset_spec (Finset.mem_coe.mp hq')
    obtain ⟨e1, e2, e3⟩ := std_unique H _ _ _ _ _ _ hs hs' hqq
    have := (B9_bound q hB).1
    have := (B9_bound q' hB').1
    omega

lemma corner_mem (hm9 : m ≤ 9) (a b c : ℕ) (hc : Corner g m j1 j2 j3 a b c) :
    100 * a + 10 * b + c ∈ cornersF (Fset g m j1 j2 j3) ∧ a ≤ 9 ∧ b ≤ 9 ∧ c ≤ 9 := by
  obtain ⟨hns, ha, hb, hc'⟩ := hc
  -- bounds
  have hpos : 0 < a ∨ 0 < b ∨ 0 < c := by
    by_contra h0
    have : a = 0 ∧ b = 0 ∧ c = 0 := by omega
    obtain ⟨rfl, rfl, rfl⟩ := this
    exact hns (std0 H)
  have bnd : a ≤ 9 ∧ b ≤ 9 ∧ c ≤ 9 := by
    rcases hpos with h | h | h
    · obtain ⟨_, h1, h2, h3⟩ := code_mem H hm9 _ _ _ (ha h); omega
    · obtain ⟨_, h1, h2, h3⟩ := code_mem H hm9 _ _ _ (hb h); omega
    · obtain ⟨_, h1, h2, h3⟩ := code_mem H hm9 _ _ _ (hc' h); omega
  obtain ⟨ba, bb, bc⟩ := bnd
  have hb2 : b < 9 ∨ (0 < b) := by omega
  refine ⟨?_, ba, bb, bc⟩
  unfold cornersF
  rw [Finset.mem_filter, Finset.mem_biUnion]
  refine ⟨?_, ?_, ?_⟩
  · rcases hpos with h | h | h
    · obtain ⟨hm, _⟩ := code_mem H hm9 _ _ _ (ha h)
      refine ⟨_, hm, ?_⟩
      simp only [ups, Finset.mem_insert, Finset.mem_singleton]; left; omega
    · obtain ⟨hm, _⟩ := code_mem H hm9 _ _ _ (hb h)
      refine ⟨_, hm, ?_⟩
      simp only [ups, Finset.mem_insert, Finset.mem_singleton]; right; left; omega
    · obtain ⟨hm, _⟩ := code_mem H hm9 _ _ _ (hc' h)
      refine ⟨_, hm, ?_⟩
      simp only [ups, Finset.mem_insert, Finset.mem_singleton]; right; right; omega
  · intro hin
    obtain ⟨hB, hs⟩ := Fset_spec hin
    have h4 := B9_bound _ hB
    have e1 : (100 * a + 10 * b + c) / 100 = a := by omega
    have e2 : (100 * a + 10 * b + c) / 10 % 10 = b := by omega
    have e3 : (100 * a + 10 * b + c) % 10 = c := by omega
    rw [e1, e2, e3] at hs
    exact hns hs
  · intro l hl
    unfold lowers at hl
    simp only [Finset.mem_union] at hl
    rcases hl with (hl | hl) | hl <;> split_ifs at hl with hcnd <;> simp at hl <;> subst hl
    · have h1 : 0 < a := by
        by_contra h0
        have : a = 0 := by omega
        subst this
        rcases hpos with h | h | h
        · omega
        · have := (code_mem H hm9 _ _ _ (hb h)).2; omega
        · have := (code_mem H hm9 _ _ _ (hc' h)).2; omega
      have := (code_mem H hm9 _ _ _ (ha h1)).1
      have e : 100 * (a - 1) + 10 * b + c = 100 * a + 10 * b + c - 100 := by omega
      rwa [e] at this
    · have h1 : 0 < b := by
        by_contra h0
        have : b = 0 := by omega
        subst this
        rcases hpos with h | h | h
        · have := (code_mem H hm9 _ _ _ (ha h)).2; omega
        · omega
        · have := (code_mem H hm9 _ _ _ (hc' h)).2; omega
      have := (code_mem H hm9 _ _ _ (hb h1)).1
      have h2 := (code_mem H hm9 _ _ _ (hb h1)).2
      have e : 100 * a + 10 * (b - 1) + c = 100 * a + 10 * b + c - 10 := by omega
      rwa [e] at this
    · have h1 : 0 < c := by
        by_contra h0
        have : c = 0 := by omega
        subst this
        omega
      have := (code_mem H hm9 _ _ _ (hc' h1)).1
      have e : 100 * a + 10 * b + (c - 1) = 100 * a + 10 * b + c - 1 := by omega
      rwa [e] at this

lemma pair_mem (hm9 : m ≤ 9) (a b c : ℕ) (hc : Corner g m j1 j2 j3 a b c) :
    (mk i0 j1 j2 j3 0 a b c, Y g j1 j2 j3 a b c) ∈ pres g m i0 j1 j2 j3 := by
  classical
  obtain ⟨hq, ha, hb, hc'⟩ := corner_mem H hm9 a b c hc
  unfold pres
  rw [Finset.mem_image]
  refine ⟨_, hq, ?_⟩
  have e1 : (100 * a + 10 * b + c) / 100 = a := by omega
  have e2 : (100 * a + 10 * b + c) / 10 % 10 = b := by omega
  have e3 : (100 * a + 10 * b + c) % 10 = c := by omega
  simp only [e1, e2, e3]

lemma reduce (hm9 : m ≤ 9) : ∀ s a b (x : Fin 4 → ℕ), psi g j1 j2 j3 (x j1) (x j2) (x j3) = s →
    x j1 = a → x j2 = b → ∃ y, addConGen (fun u v => (u, v) ∈ pres g m i0 j1 j2 j3) x y ∧
      Std g m j1 j2 j3 (y j1) (y j2) (y j3) := by
  intro s
  induction s using Nat.strong_induction_on with
  | _ s ihs =>
  intro a
  induction a using Nat.strong_induction_on with
  | _ a iha =>
  intro b
  induction b using Nat.strong_induction_on with
  | _ b ihb =>
  intro x hs ha hb
  by_cases hstd : Std g m j1 j2 j3 (x j1) (x j2) (x j3)
  · exact ⟨x, AddCon.refl _ x, hstd⟩
  obtain ⟨a', b', c', h1, h2, h3, hc⟩ := exists_corner _ _ _ _ rfl hstd
  have hmem := pair_mem H hm9 a' b' c' hc
  set z := mk i0 j1 j2 j3 (x i0) (x j1 - a') (x j2 - b') (x j3 - c') with hz
  have hx : x = mk i0 j1 j2 j3 0 a' b' c' + z := by
    rw [hz, mk_add H]
    conv_lhs => rw [decomp H x]
    rw [show 0 + x i0 = x i0 by omega, show a' + (x j1 - a') = x j1 by omega,
      show b' + (x j2 - b') = x j2 by omega, show c' + (x j3 - c') = x j3 by omega]
  set R := addConGen (fun u v => (u, v) ∈ pres g m i0 j1 j2 j3) with hR
  have hstep : R x (Y g j1 j2 j3 a' b' c' + z) := by
    have e := R.add (AddConGen.Rel.of _ _ hmem) (R.refl z)
    rwa [← hx] at e
  set y' := Y g j1 j2 j3 a' b' c' + z with hy'
  have hy1 : y' j1 = Y g j1 j2 j3 a' b' c' j1 + (x j1 - a') := by
    rw [hy', Pi.add_apply, hz, mk_j1 H]
  have hy2 : y' j2 = Y g j1 j2 j3 a' b' c' j2 + (x j2 - b') := by
    rw [hy', Pi.add_apply, hz, mk_j2 H]
  have hy3 : y' j3 = Y g j1 j2 j3 a' b' c' j3 + (x j3 - c') := by
    rw [hy', Pi.add_apply, hz, mk_j3 H]
  have hpn : psi g j1 j2 j3 (y' j1) (y' j2) (y' j3) =
      psi g j1 j2 j3 (Y g j1 j2 j3 a' b' c' j1) (Y g j1 j2 j3 a' b' c' j2)
        (Y g j1 j2 j3 a' b' c' j3) + psi g j1 j2 j3 (x j1 - a') (x j2 - b') (x j3 - c') := by
    rw [hy1, hy2, hy3, psi_add]
  have hpo : s = psi g j1 j2 j3 a' b' c' + psi g j1 j2 j3 (x j1 - a') (x j2 - b') (x j3 - c') := by
    rw [← psi_add, ← hs]
    congr 1 <;> omega
  have hlt := Y_lt H a' b' c' hc.1
  unfold Smaller lexLT at hlt
  have key : ∃ y, R y' y ∧ Std g m j1 j2 j3 (y j1) (y j2) (y j3) := by
    rcases hlt with hlt | ⟨heq, hl | ⟨he, hl⟩⟩
    · exact ihs _ (by omega) _ _ y' rfl rfl rfl
    · exact iha (y' j1) (by omega) _ y' (by omega) rfl rfl
    · exact ihb (y' j2) (by omega) y' (by omega) (by omega) rfl
  obtain ⟨y, hy, hys⟩ := key
  exact ⟨y, R.trans hstep hy, hys⟩

lemma std_eq (y y' : Fin 4 → ℕ) (hs : Std g m j1 j2 j3 (y j1) (y j2) (y j3))
    (hs' : Std g m j1 j2 j3 (y' j1) (y' j2) (y' j3)) (he : phi g y = phi g y') : y = y' := by
  rw [phi_eq H, phi_eq H] at he
  have hmod : psi g j1 j2 j3 (y j1) (y j2) (y j3) % m = psi g j1 j2 j3 (y' j1) (y' j2) (y' j3) % m := by
    have e1 := Nat.add_mul_mod_self_right (psi g j1 j2 j3 (y j1) (y j2) (y j3)) (y i0) m
    have e2 := Nat.add_mul_mod_self_right (psi g j1 j2 j3 (y' j1) (y' j2) (y' j3)) (y' i0) m
    rw [← e1, ← e2]
    congr 1
    omega
  obtain ⟨e1, e2, e3⟩ := std_unique H _ _ _ _ _ _ hs hs' hmod
  rw [e1, e2, e3] at he
  have e0 : y i0 * m = y' i0 * m := by omega
  have e0' := Nat.eq_of_mul_eq_mul_right H.hm e0
  rw [decomp H y, decomp H y', e0', e1, e2, e3]

lemma isPres (hm9 : m ≤ 9) : IsPresentation g (pres g m i0 j1 j2 j3) := by
  classical
  have sound : addConGen (fun u v => (u, v) ∈ pres g m i0 j1 j2 j3) ≤ kerCon g := by
    refine AddCon.addConGen_le.mpr ?_
    intro u v huv
    unfold pres at huv
    rw [Finset.mem_image] at huv
    obtain ⟨q, _, hq⟩ := huv
    simp only [Prod.mk.injEq] at hq
    obtain ⟨rfl, rfl⟩ := hq
    show phi g _ = phi g _
    rw [phi_mk H, Y_phi H]
    simp
  intro a b
  constructor
  · intro hab; exact sound hab
  · intro hab
    obtain ⟨y, hay, hy⟩ := reduce H hm9 _ _ _ a rfl rfl rfl
    obtain ⟨y', hby, hy'⟩ := reduce H hm9 _ _ _ b rfl rfl rfl
    have e1 : phi g a = phi g y := sound hay
    have e2 : phi g b = phi g y' := sound hby
    have : y = y' := std_eq H y y' hy hy' (by rw [← e1, ← e2, hab])
    subst this
    exact AddCon.trans _ hay (AddCon.symm _ hby)

lemma pres_card (hm9 : m ≤ 9) : (pres g m i0 j1 j2 j3).card ≤ Btab m := by
  classical
  have h1 : (pres g m i0 j1 j2 j3).card ≤ (cornersF (Fset g m j1 j2 j3)).card := by
    unfold pres; exact Finset.card_image_le
  have h2 := comb_bound (Fset g m j1 j2 j3) (Fset_base H hm9) (fun q hq => (Fset_spec hq).1)
    (Fset_down H hm9) (le_trans (Fset_card H) hm9)
  have h3 := Btab_mono (Fset_card H)
  omega

end

theorem upper_small (m : ℕ) (h4 : 4 ≤ m) (h9 : m ≤ 9) (g : Fin 4 → ℕ)
    (hg : IsNumericalOfMult g m) :
    ∃ P : Finset ((Fin 4 → ℕ) × (Fin 4 → ℕ)), P.card ≤ bound m ∧ IsPresentation g P := by
  obtain ⟨hpos, hmin, _, ⟨i0, hi0⟩, _⟩ := hg
  obtain ⟨j1, j2, j3, hp⟩ := perm_exists i0
  have H : Setup g m i0 j1 j2 j3 := ⟨hp, by omega, hi0, hmin, hpos⟩
  have hb : Btab m ≤ bound m := by
    unfold Btab bound
    interval_cases m
    · rw [show 4 * 4 = 4 * 4 + 0 from rfl, Nat.sqrt_add_eq 4 (by norm_num)]; decide
    · rw [show 4 * 5 = 4 * 4 + 4 from rfl, Nat.sqrt_add_eq 4 (by norm_num)]; decide
    · rw [show 4 * 6 = 4 * 4 + 8 from rfl, Nat.sqrt_add_eq 4 (by norm_num)]; decide
    · rw [show 4 * 7 = 5 * 5 + 3 from rfl, Nat.sqrt_add_eq 5 (by norm_num)]; decide
    · rw [show 4 * 8 = 5 * 5 + 7 from rfl, Nat.sqrt_add_eq 5 (by norm_num)]; decide
    · rw [show 4 * 9 = 6 * 6 + 0 from rfl, Nat.sqrt_add_eq 6 (by norm_num)]; decide
  exact ⟨pres g m i0 j1 j2 j3, le_trans (pres_card H h9) hb, isPres H h9⟩

end SmallMUpper

open Boundless.Problems.Curated.FourGeneratedSemigroupRelations

namespace SmallMLower

lemma phi_add (g a b : Fin 4 → ℕ) : phi g (a + b) = phi g a + phi g b := by
  simp only [phi, Pi.add_apply, add_mul, Finset.sum_add_distrib]

lemma eq_zero_of_phi (g a : Fin 4 → ℕ) (hg : ∀ i, 0 < g i) (h : phi g a = 0) : a = 0 := by
  funext i
  have h2 := hg i
  have h3 : a i * g i = 0 := (Finset.sum_eq_zero_iff.mp h) i (Finset.mem_univ i)
  rcases Nat.mul_eq_zero.mp h3 with h4 | h4
  · simpa using h4
  · omega

/-- If the factorizations of degree `n` split by a predicate `f` that is constant on
factorizations sharing support, then a presentation contains a pair of degree `n`
crossing the split. -/
lemma need_pair (g : Fin 4 → ℕ) (hg : ∀ i, 0 < g i) (n : ℕ) (f : (Fin 4 → ℕ) → Prop)
    (hf : ∀ x y : Fin 4 → ℕ, phi g x = n → phi g y = n → ∀ i, x i ≠ 0 → y i ≠ 0 → (f x ↔ f y))
    (u v : Fin 4 → ℕ) (hu : phi g u = n) (hv : phi g v = n) (hfu : f u) (hfv : ¬ f v)
    (P : Finset ((Fin 4 → ℕ) × (Fin 4 → ℕ))) (hP : IsPresentation g P) :
    ∃ p ∈ P, phi g p.1 = n ∧ ¬ (f p.1 ↔ f p.2) := by
  by_contra hne
  have hne : ∀ p ∈ P, phi g p.1 = n → (f p.1 ↔ f p.2) := by
    intro p hp hpn
    by_contra hh
    exact hne ⟨p, hp, hpn, hh⟩
  let c : AddCon (Fin 4 → ℕ) :=
    { r := fun a b => phi g a = phi g b ∧ (phi g a = n → (f a ↔ f b))
      iseqv := ⟨fun a => ⟨rfl, fun _ => Iff.rfl⟩,
        fun {a b} h => ⟨h.1.symm, fun hb => (h.2 (h.1.trans hb)).symm⟩,
        fun {a b d} h h' => ⟨h.1.trans h'.1, fun ha => (h.2 ha).trans (h'.2 (h.1 ▸ ha))⟩⟩
      add' := by
        intro a b c d h h'
        refine ⟨by rw [phi_add, phi_add, h.1, h'.1], fun hn => ?_⟩
        by_cases ha : phi g a = 0
        · have a0 := eq_zero_of_phi g a hg ha
          have b0 := eq_zero_of_phi g b hg (h.1 ▸ ha)
          subst a0; subst b0
          simp only [zero_add] at hn ⊢
          exact h'.2 hn
        by_cases hc : phi g c = 0
        · have c0 := eq_zero_of_phi g c hg hc
          have d0 := eq_zero_of_phi g d hg (h'.1 ▸ hc)
          subst c0; subst d0
          simp only [add_zero] at hn ⊢
          exact h.2 hn
        have hb : phi g b ≠ 0 := h.1 ▸ ha
        obtain ⟨j, hj⟩ : ∃ j, c j ≠ 0 := by
          by_contra hh; exact hc (by simp [phi, fun i => not_not.mp (not_exists.mp hh i)])
        obtain ⟨k, hk⟩ : ∃ k, b k ≠ 0 := by
          by_contra hh; exact hb (by simp [phi, fun i => not_not.mp (not_exists.mp hh i)])
        have hbc : phi g (b + c) = n := by rw [phi_add, ← h.1, ← phi_add]; exact hn
        have hbd : phi g (b + d) = n := by rw [phi_add, ← h'.1, ← phi_add]; exact hbc
        refine (hf _ _ hn hbc j ?_ ?_).trans (hf _ _ hbc hbd k ?_ ?_)
        · simp only [Pi.add_apply]; omega
        · simp only [Pi.add_apply]; omega
        · simp only [Pi.add_apply]; omega
        · simp only [Pi.add_apply]; omega }
  have hle : addConGen (fun x y => (x, y) ∈ P) ≤ c := by
    refine AddCon.addConGen_le.mpr ?_
    intro x y hxy
    have hk : phi g x = phi g y := (hP x y).mp (AddConGen.Rel.of x y hxy)
    exact ⟨hk, fun hx => hne (x, y) hxy hx⟩
  have huv : addConGen (fun x y => (x, y) ∈ P) u v := (hP u v).mpr (hu.trans hv.symm)
  have := (hle huv).2 hu
  exact hfv (this.mp hfu)

lemma min_m4_0 (a b c d : ℕ) (h : 4 * a + 6 * b + 7 * c + 9 * d = 4) (h0 : a = 0) : False := by
  have h1 : b ≤ 0 := by omega
  have h2 : c ≤ 0 := by omega
  have h3 : d ≤ 0 := by omega
  omega

lemma min_m4_1 (a b c d : ℕ) (h : 4 * a + 6 * b + 7 * c + 9 * d = 6) (h0 : b = 0) : False := by
  have h1 : b ≤ 1 := by omega
  have h2 : c ≤ 0 := by omega
  have h3 : d ≤ 0 := by omega
  interval_cases b <;> omega

lemma min_m4_2 (a b c d : ℕ) (h : 4 * a + 6 * b + 7 * c + 9 * d = 7) (h0 : c = 0) : False := by
  have h1 : b ≤ 1 := by omega
  have h2 : c ≤ 1 := by omega
  have h3 : d ≤ 0 := by omega
  interval_cases b <;> interval_cases c <;> omega

lemma min_m4_3 (a b c d : ℕ) (h : 4 * a + 6 * b + 7 * c + 9 * d = 9) (h0 : d = 0) : False := by
  have h1 : b ≤ 1 := by omega
  have h2 : c ≤ 1 := by omega
  have h3 : d ≤ 1 := by omega
  interval_cases b <;> interval_cases c <;> interval_cases d <;> omega

lemma enum_m4_12 (a b c d : ℕ) (h : 4 * a + 6 * b + 7 * c + 9 * d = 12) :
    (a = 0 ∧ b = 2 ∧ c = 0 ∧ d = 0) ∨ (b = 0) := by
  have h1 : b ≤ 2 := by omega
  have h2 : c ≤ 1 := by omega
  have h3 : d ≤ 1 := by omega
  interval_cases b <;> interval_cases c <;> interval_cases d <;> omega

lemma enum_m4_13 (a b c d : ℕ) (h : 4 * a + 6 * b + 7 * c + 9 * d = 13) :
    (a = 0 ∧ b = 1 ∧ c = 1 ∧ d = 0) ∨ (b = 0 ∧ c = 0) := by
  have h1 : b ≤ 2 := by omega
  have h2 : c ≤ 1 := by omega
  have h3 : d ≤ 1 := by omega
  interval_cases b <;> interval_cases c <;> interval_cases d <;> omega

lemma enum_m4_14 (a b c d : ℕ) (h : 4 * a + 6 * b + 7 * c + 9 * d = 14) :
    (a = 0 ∧ b = 0 ∧ c = 2 ∧ d = 0) ∨ (c = 0) := by
  have h1 : b ≤ 2 := by omega
  have h2 : c ≤ 2 := by omega
  have h3 : d ≤ 1 := by omega
  interval_cases b <;> interval_cases c <;> interval_cases d <;> omega

lemma enum_m4_15 (a b c d : ℕ) (h : 4 * a + 6 * b + 7 * c + 9 * d = 15) :
    (a = 0 ∧ b = 1 ∧ c = 0 ∧ d = 1) ∨ (b = 0 ∧ d = 0) := by
  have h1 : b ≤ 2 := by omega
  have h2 : c ≤ 2 := by omega
  have h3 : d ≤ 1 := by omega
  interval_cases b <;> interval_cases c <;> interval_cases d <;> omega

lemma enum_m4_16 (a b c d : ℕ) (h : 4 * a + 6 * b + 7 * c + 9 * d = 16) :
    (a = 0 ∧ b = 0 ∧ c = 1 ∧ d = 1) ∨ (c = 0 ∧ d = 0) := by
  have h1 : b ≤ 2 := by omega
  have h2 : c ≤ 2 := by omega
  have h3 : d ≤ 1 := by omega
  interval_cases b <;> interval_cases c <;> interval_cases d <;> omega

lemma enum_m4_18 (a b c d : ℕ) (h : 4 * a + 6 * b + 7 * c + 9 * d = 18) :
    (a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 2) ∨ (d = 0) := by
  have h1 : b ≤ 3 := by omega
  have h2 : c ≤ 2 := by omega
  have h3 : d ≤ 2 := by omega
  interval_cases b <;> interval_cases c <;> interval_cases d <;> omega

theorem num_m4 : IsNumericalOfMult ![4, 6, 7, 9] 4 := by
  refine ⟨?_, ?_, ?_, ⟨0, rfl⟩, ?_⟩
  · intro i; fin_cases i <;> simp
  · intro i; fin_cases i <;> rintro ⟨a, h0, h⟩ <;> simp [phi, Fin.sum_univ_four] at h h0
    · exact min_m4_0 (a 0) (a 1) (a 2) (a 3) (by omega) h0
    · exact min_m4_1 (a 0) (a 1) (a 2) (a 3) (by omega) h0
    · exact min_m4_2 (a 0) (a 1) (a 2) (a 3) (by omega) h0
    · exact min_m4_3 (a 0) (a 1) (a 2) (a 3) (by omega) h0
  · refine ⟨5, fun y hy => ?_⟩
    have hr : y % 4 < 4 := Nat.mod_lt _ (by norm_num)
    interval_cases hm : y % 4
    · exact ⟨![0 + (y - 0) / 4, 0, 0, 0], by simp [phi, Fin.sum_univ_four]; omega⟩
    · exact ⟨![0 + (y - 9) / 4, 0, 0, 1], by simp [phi, Fin.sum_univ_four]; omega⟩
    · exact ⟨![0 + (y - 6) / 4, 1, 0, 0], by simp [phi, Fin.sum_univ_four]; omega⟩
    · exact ⟨![0 + (y - 7) / 4, 0, 1, 0], by simp [phi, Fin.sum_univ_four]; omega⟩
  · intro j; fin_cases j <;> simp

lemma deg_m4_12 (P : Finset ((Fin 4 → ℕ) × (Fin 4 → ℕ))) (hP : IsPresentation ![4, 6, 7, 9] P) : ∃ p ∈ P, phi ![4, 6, 7, 9] p.1 = 12 := by
  have hg : ∀ i, 0 < (![4, 6, 7, 9] : Fin 4 → ℕ) i := by intro i; fin_cases i <;> simp
  obtain ⟨p, hp, hq, -⟩ := need_pair _ hg 12 (fun x => x 1 ≠ 0)
    (by
      intro x y hx hy i hxi hyi
      simp [phi, Fin.sum_univ_four] at hx hy
      have ex := enum_m4_12 (x 0) (x 1) (x 2) (x 3) (by omega)
      have ey := enum_m4_12 (y 0) (y 1) (y 2) (y 3) (by omega)
      fin_cases i <;> simp at hxi hyi ⊢ <;> omega)
    ![0, 2, 0, 0] ![3, 0, 0, 0] (by simp [phi, Fin.sum_univ_four]) (by simp [phi, Fin.sum_univ_four]) (by simp) (by simp) P hP
  exact ⟨p, hp, hq⟩

lemma deg_m4_13 (P : Finset ((Fin 4 → ℕ) × (Fin 4 → ℕ))) (hP : IsPresentation ![4, 6, 7, 9] P) : ∃ p ∈ P, phi ![4, 6, 7, 9] p.1 = 13 := by
  have hg : ∀ i, 0 < (![4, 6, 7, 9] : Fin 4 → ℕ) i := by intro i; fin_cases i <;> simp
  obtain ⟨p, hp, hq, -⟩ := need_pair _ hg 13 (fun x => x 1 ≠ 0)
    (by
      intro x y hx hy i hxi hyi
      simp [phi, Fin.sum_univ_four] at hx hy
      have ex := enum_m4_13 (x 0) (x 1) (x 2) (x 3) (by omega)
      have ey := enum_m4_13 (y 0) (y 1) (y 2) (y 3) (by omega)
      fin_cases i <;> simp at hxi hyi ⊢ <;> omega)
    ![0, 1, 1, 0] ![1, 0, 0, 1] (by simp [phi, Fin.sum_univ_four]) (by simp [phi, Fin.sum_univ_four]) (by simp) (by simp) P hP
  exact ⟨p, hp, hq⟩

lemma deg_m4_14 (P : Finset ((Fin 4 → ℕ) × (Fin 4 → ℕ))) (hP : IsPresentation ![4, 6, 7, 9] P) : ∃ p ∈ P, phi ![4, 6, 7, 9] p.1 = 14 := by
  have hg : ∀ i, 0 < (![4, 6, 7, 9] : Fin 4 → ℕ) i := by intro i; fin_cases i <;> simp
  obtain ⟨p, hp, hq, -⟩ := need_pair _ hg 14 (fun x => x 2 ≠ 0)
    (by
      intro x y hx hy i hxi hyi
      simp [phi, Fin.sum_univ_four] at hx hy
      have ex := enum_m4_14 (x 0) (x 1) (x 2) (x 3) (by omega)
      have ey := enum_m4_14 (y 0) (y 1) (y 2) (y 3) (by omega)
      fin_cases i <;> simp at hxi hyi ⊢ <;> omega)
    ![0, 0, 2, 0] ![2, 1, 0, 0] (by simp [phi, Fin.sum_univ_four]) (by simp [phi, Fin.sum_univ_four]) (by simp) (by simp) P hP
  exact ⟨p, hp, hq⟩

lemma deg_m4_15 (P : Finset ((Fin 4 → ℕ) × (Fin 4 → ℕ))) (hP : IsPresentation ![4, 6, 7, 9] P) : ∃ p ∈ P, phi ![4, 6, 7, 9] p.1 = 15 := by
  have hg : ∀ i, 0 < (![4, 6, 7, 9] : Fin 4 → ℕ) i := by intro i; fin_cases i <;> simp
  obtain ⟨p, hp, hq, -⟩ := need_pair _ hg 15 (fun x => x 1 ≠ 0)
    (by
      intro x y hx hy i hxi hyi
      simp [phi, Fin.sum_univ_four] at hx hy
      have ex := enum_m4_15 (x 0) (x 1) (x 2) (x 3) (by omega)
      have ey := enum_m4_15 (y 0) (y 1) (y 2) (y 3) (by omega)
      fin_cases i <;> simp at hxi hyi ⊢ <;> omega)
    ![0, 1, 0, 1] ![2, 0, 1, 0] (by simp [phi, Fin.sum_univ_four]) (by simp [phi, Fin.sum_univ_four]) (by simp) (by simp) P hP
  exact ⟨p, hp, hq⟩

lemma deg_m4_16 (P : Finset ((Fin 4 → ℕ) × (Fin 4 → ℕ))) (hP : IsPresentation ![4, 6, 7, 9] P) : ∃ p ∈ P, phi ![4, 6, 7, 9] p.1 = 16 := by
  have hg : ∀ i, 0 < (![4, 6, 7, 9] : Fin 4 → ℕ) i := by intro i; fin_cases i <;> simp
  obtain ⟨p, hp, hq, -⟩ := need_pair _ hg 16 (fun x => x 2 ≠ 0)
    (by
      intro x y hx hy i hxi hyi
      simp [phi, Fin.sum_univ_four] at hx hy
      have ex := enum_m4_16 (x 0) (x 1) (x 2) (x 3) (by omega)
      have ey := enum_m4_16 (y 0) (y 1) (y 2) (y 3) (by omega)
      fin_cases i <;> simp at hxi hyi ⊢ <;> omega)
    ![0, 0, 1, 1] ![1, 2, 0, 0] (by simp [phi, Fin.sum_univ_four]) (by simp [phi, Fin.sum_univ_four]) (by simp) (by simp) P hP
  exact ⟨p, hp, hq⟩

lemma deg_m4_18 (P : Finset ((Fin 4 → ℕ) × (Fin 4 → ℕ))) (hP : IsPresentation ![4, 6, 7, 9] P) : ∃ p ∈ P, phi ![4, 6, 7, 9] p.1 = 18 := by
  have hg : ∀ i, 0 < (![4, 6, 7, 9] : Fin 4 → ℕ) i := by intro i; fin_cases i <;> simp
  obtain ⟨p, hp, hq, -⟩ := need_pair _ hg 18 (fun x => x 3 ≠ 0)
    (by
      intro x y hx hy i hxi hyi
      simp [phi, Fin.sum_univ_four] at hx hy
      have ex := enum_m4_18 (x 0) (x 1) (x 2) (x 3) (by omega)
      have ey := enum_m4_18 (y 0) (y 1) (y 2) (y 3) (by omega)
      fin_cases i <;> simp at hxi hyi ⊢ <;> omega)
    ![0, 0, 0, 2] ![0, 3, 0, 0] (by simp [phi, Fin.sum_univ_four]) (by simp [phi, Fin.sum_univ_four]) (by simp) (by simp) P hP
  exact ⟨p, hp, hq⟩

theorem lbP_m4 (P : Finset ((Fin 4 → ℕ) × (Fin 4 → ℕ))) (hP : IsPresentation ![4, 6, 7, 9] P) : bound 4 ≤ P.card := by
  have hb : bound 4 = 6 := by
    simp only [bound]; rw [show 4 * 4 = 4 * 4 + 0 from rfl, Nat.sqrt_add_eq 4 (by norm_num)]
  rw [hb]
  obtain ⟨p0, hp0, hq0⟩ := deg_m4_12 P hP
  obtain ⟨p1, hp1, hq1⟩ := deg_m4_13 P hP
  obtain ⟨p2, hp2, hq2⟩ := deg_m4_14 P hP
  obtain ⟨p3, hp3, hq3⟩ := deg_m4_15 P hP
  obtain ⟨p4, hp4, hq4⟩ := deg_m4_16 P hP
  obtain ⟨p5, hp5, hq5⟩ := deg_m4_18 P hP
  have hsub : ({12, 13, 14, 15, 16, 18} : Finset ℕ) ⊆ P.image (fun p => phi ![4, 6, 7, 9] p.1) := by
    intro d hd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
    · exact Finset.mem_image.mpr ⟨p0, hp0, hq0⟩
    · exact Finset.mem_image.mpr ⟨p1, hp1, hq1⟩
    · exact Finset.mem_image.mpr ⟨p2, hp2, hq2⟩
    · exact Finset.mem_image.mpr ⟨p3, hp3, hq3⟩
    · exact Finset.mem_image.mpr ⟨p4, hp4, hq4⟩
    · exact Finset.mem_image.mpr ⟨p5, hp5, hq5⟩
  calc 6 = ({12, 13, 14, 15, 16, 18} : Finset ℕ).card := by rfl
    _ ≤ _ := Finset.card_le_card hsub
    _ ≤ P.card := Finset.card_image_le

theorem lb_m4 : ∃ g, IsNumericalOfMult g 4 ∧ ∀ P : Finset ((Fin 4 → ℕ) × (Fin 4 → ℕ)), IsPresentation g P → bound 4 ≤ P.card :=
  ⟨_, num_m4, lbP_m4⟩

lemma min_m5_0 (a b c d : ℕ) (h : 5 * a + 6 * b + 13 * c + 14 * d = 5) (h0 : a = 0) : False := by
  have h1 : b ≤ 0 := by omega
  have h2 : c ≤ 0 := by omega
  have h3 : d ≤ 0 := by omega
  omega

lemma min_m5_1 (a b c d : ℕ) (h : 5 * a + 6 * b + 13 * c + 14 * d = 6) (h0 : b = 0) : False := by
  have h1 : b ≤ 1 := by omega
  have h2 : c ≤ 0 := by omega
  have h3 : d ≤ 0 := by omega
  interval_cases b <;> omega

lemma min_m5_2 (a b c d : ℕ) (h : 5 * a + 6 * b + 13 * c + 14 * d = 13) (h0 : c = 0) : False := by
  have h1 : b ≤ 2 := by omega
  have h2 : c ≤ 1 := by omega
  have h3 : d ≤ 0 := by omega
  interval_cases b <;> interval_cases c <;> omega

lemma min_m5_3 (a b c d : ℕ) (h : 5 * a + 6 * b + 13 * c + 14 * d = 14) (h0 : d = 0) : False := by
  have h1 : b ≤ 2 := by omega
  have h2 : c ≤ 1 := by omega
  have h3 : d ≤ 1 := by omega
  interval_cases b <;> interval_cases c <;> interval_cases d <;> omega

lemma enum_m5_18 (a b c d : ℕ) (h : 5 * a + 6 * b + 13 * c + 14 * d = 18) :
    (a = 0 ∧ b = 3 ∧ c = 0 ∧ d = 0) ∨ (b = 0) := by
  have h1 : b ≤ 3 := by omega
  have h2 : c ≤ 1 := by omega
  have h3 : d ≤ 1 := by omega
  interval_cases b <;> interval_cases c <;> interval_cases d <;> omega

lemma enum_m5_19 (a b c d : ℕ) (h : 5 * a + 6 * b + 13 * c + 14 * d = 19) :
    (a = 0 ∧ b = 1 ∧ c = 1 ∧ d = 0) ∨ (b = 0 ∧ c = 0) := by
  have h1 : b ≤ 3 := by omega
  have h2 : c ≤ 1 := by omega
  have h3 : d ≤ 1 := by omega
  interval_cases b <;> interval_cases c <;> interval_cases d <;> omega

lemma enum_m5_20 (a b c d : ℕ) (h : 5 * a + 6 * b + 13 * c + 14 * d = 20) :
    (a = 0 ∧ b = 1 ∧ c = 0 ∧ d = 1) ∨ (b = 0 ∧ d = 0) := by
  have h1 : b ≤ 3 := by omega
  have h2 : c ≤ 1 := by omega
  have h3 : d ≤ 1 := by omega
  interval_cases b <;> interval_cases c <;> interval_cases d <;> omega

lemma enum_m5_26 (a b c d : ℕ) (h : 5 * a + 6 * b + 13 * c + 14 * d = 26) :
    (a = 0 ∧ b = 0 ∧ c = 2 ∧ d = 0) ∨ (c = 0) := by
  have h1 : b ≤ 4 := by omega
  have h2 : c ≤ 2 := by omega
  have h3 : d ≤ 1 := by omega
  interval_cases b <;> interval_cases c <;> interval_cases d <;> omega

lemma enum_m5_27 (a b c d : ℕ) (h : 5 * a + 6 * b + 13 * c + 14 * d = 27) :
    (a = 0 ∧ b = 0 ∧ c = 1 ∧ d = 1) ∨ (c = 0 ∧ d = 0) := by
  have h1 : b ≤ 4 := by omega
  have h2 : c ≤ 2 := by omega
  have h3 : d ≤ 1 := by omega
  interval_cases b <;> interval_cases c <;> interval_cases d <;> omega

lemma enum_m5_28 (a b c d : ℕ) (h : 5 * a + 6 * b + 13 * c + 14 * d = 28) :
    (a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 2) ∨ (d = 0) := by
  have h1 : b ≤ 4 := by omega
  have h2 : c ≤ 2 := by omega
  have h3 : d ≤ 2 := by omega
  interval_cases b <;> interval_cases c <;> interval_cases d <;> omega

theorem num_m5 : IsNumericalOfMult ![5, 6, 13, 14] 5 := by
  refine ⟨?_, ?_, ?_, ⟨0, rfl⟩, ?_⟩
  · intro i; fin_cases i <;> simp
  · intro i; fin_cases i <;> rintro ⟨a, h0, h⟩ <;> simp [phi, Fin.sum_univ_four] at h h0
    · exact min_m5_0 (a 0) (a 1) (a 2) (a 3) (by omega) h0
    · exact min_m5_1 (a 0) (a 1) (a 2) (a 3) (by omega) h0
    · exact min_m5_2 (a 0) (a 1) (a 2) (a 3) (by omega) h0
    · exact min_m5_3 (a 0) (a 1) (a 2) (a 3) (by omega) h0
  · refine ⟨9, fun y hy => ?_⟩
    have hr : y % 5 < 5 := Nat.mod_lt _ (by norm_num)
    interval_cases hm : y % 5
    · exact ⟨![0 + (y - 0) / 5, 0, 0, 0], by simp [phi, Fin.sum_univ_four]; omega⟩
    · exact ⟨![0 + (y - 6) / 5, 1, 0, 0], by simp [phi, Fin.sum_univ_four]; omega⟩
    · exact ⟨![0 + (y - 12) / 5, 2, 0, 0], by simp [phi, Fin.sum_univ_four]; omega⟩
    · exact ⟨![0 + (y - 13) / 5, 0, 1, 0], by simp [phi, Fin.sum_univ_four]; omega⟩
    · exact ⟨![0 + (y - 14) / 5, 0, 0, 1], by simp [phi, Fin.sum_univ_four]; omega⟩
  · intro j; fin_cases j <;> simp

lemma deg_m5_18 (P : Finset ((Fin 4 → ℕ) × (Fin 4 → ℕ))) (hP : IsPresentation ![5, 6, 13, 14] P) : ∃ p ∈ P, phi ![5, 6, 13, 14] p.1 = 18 := by
  have hg : ∀ i, 0 < (![5, 6, 13, 14] : Fin 4 → ℕ) i := by intro i; fin_cases i <;> simp
  obtain ⟨p, hp, hq, -⟩ := need_pair _ hg 18 (fun x => x 1 ≠ 0)
    (by
      intro x y hx hy i hxi hyi
      simp [phi, Fin.sum_univ_four] at hx hy
      have ex := enum_m5_18 (x 0) (x 1) (x 2) (x 3) (by omega)
      have ey := enum_m5_18 (y 0) (y 1) (y 2) (y 3) (by omega)
      fin_cases i <;> simp at hxi hyi ⊢ <;> omega)
    ![0, 3, 0, 0] ![1, 0, 1, 0] (by simp [phi, Fin.sum_univ_four]) (by simp [phi, Fin.sum_univ_four]) (by simp) (by simp) P hP
  exact ⟨p, hp, hq⟩

lemma deg_m5_19 (P : Finset ((Fin 4 → ℕ) × (Fin 4 → ℕ))) (hP : IsPresentation ![5, 6, 13, 14] P) : ∃ p ∈ P, phi ![5, 6, 13, 14] p.1 = 19 := by
  have hg : ∀ i, 0 < (![5, 6, 13, 14] : Fin 4 → ℕ) i := by intro i; fin_cases i <;> simp
  obtain ⟨p, hp, hq, -⟩ := need_pair _ hg 19 (fun x => x 1 ≠ 0)
    (by
      intro x y hx hy i hxi hyi
      simp [phi, Fin.sum_univ_four] at hx hy
      have ex := enum_m5_19 (x 0) (x 1) (x 2) (x 3) (by omega)
      have ey := enum_m5_19 (y 0) (y 1) (y 2) (y 3) (by omega)
      fin_cases i <;> simp at hxi hyi ⊢ <;> omega)
    ![0, 1, 1, 0] ![1, 0, 0, 1] (by simp [phi, Fin.sum_univ_four]) (by simp [phi, Fin.sum_univ_four]) (by simp) (by simp) P hP
  exact ⟨p, hp, hq⟩

lemma deg_m5_20 (P : Finset ((Fin 4 → ℕ) × (Fin 4 → ℕ))) (hP : IsPresentation ![5, 6, 13, 14] P) : ∃ p ∈ P, phi ![5, 6, 13, 14] p.1 = 20 := by
  have hg : ∀ i, 0 < (![5, 6, 13, 14] : Fin 4 → ℕ) i := by intro i; fin_cases i <;> simp
  obtain ⟨p, hp, hq, -⟩ := need_pair _ hg 20 (fun x => x 1 ≠ 0)
    (by
      intro x y hx hy i hxi hyi
      simp [phi, Fin.sum_univ_four] at hx hy
      have ex := enum_m5_20 (x 0) (x 1) (x 2) (x 3) (by omega)
      have ey := enum_m5_20 (y 0) (y 1) (y 2) (y 3) (by omega)
      fin_cases i <;> simp at hxi hyi ⊢ <;> omega)
    ![0, 1, 0, 1] ![4, 0, 0, 0] (by simp [phi, Fin.sum_univ_four]) (by simp [phi, Fin.sum_univ_four]) (by simp) (by simp) P hP
  exact ⟨p, hp, hq⟩

lemma deg_m5_26 (P : Finset ((Fin 4 → ℕ) × (Fin 4 → ℕ))) (hP : IsPresentation ![5, 6, 13, 14] P) : ∃ p ∈ P, phi ![5, 6, 13, 14] p.1 = 26 := by
  have hg : ∀ i, 0 < (![5, 6, 13, 14] : Fin 4 → ℕ) i := by intro i; fin_cases i <;> simp
  obtain ⟨p, hp, hq, -⟩ := need_pair _ hg 26 (fun x => x 2 ≠ 0)
    (by
      intro x y hx hy i hxi hyi
      simp [phi, Fin.sum_univ_four] at hx hy
      have ex := enum_m5_26 (x 0) (x 1) (x 2) (x 3) (by omega)
      have ey := enum_m5_26 (y 0) (y 1) (y 2) (y 3) (by omega)
      fin_cases i <;> simp at hxi hyi ⊢ <;> omega)
    ![0, 0, 2, 0] ![0, 2, 0, 1] (by simp [phi, Fin.sum_univ_four]) (by simp [phi, Fin.sum_univ_four]) (by simp) (by simp) P hP
  exact ⟨p, hp, hq⟩

lemma deg_m5_27 (P : Finset ((Fin 4 → ℕ) × (Fin 4 → ℕ))) (hP : IsPresentation ![5, 6, 13, 14] P) : ∃ p ∈ P, phi ![5, 6, 13, 14] p.1 = 27 := by
  have hg : ∀ i, 0 < (![5, 6, 13, 14] : Fin 4 → ℕ) i := by intro i; fin_cases i <;> simp
  obtain ⟨p, hp, hq, -⟩ := need_pair _ hg 27 (fun x => x 2 ≠ 0)
    (by
      intro x y hx hy i hxi hyi
      simp [phi, Fin.sum_univ_four] at hx hy
      have ex := enum_m5_27 (x 0) (x 1) (x 2) (x 3) (by omega)
      have ey := enum_m5_27 (y 0) (y 1) (y 2) (y 3) (by omega)
      fin_cases i <;> simp at hxi hyi ⊢ <;> omega)
    ![0, 0, 1, 1] ![3, 2, 0, 0] (by simp [phi, Fin.sum_univ_four]) (by simp [phi, Fin.sum_univ_four]) (by simp) (by simp) P hP
  exact ⟨p, hp, hq⟩

lemma deg_m5_28 (P : Finset ((Fin 4 → ℕ) × (Fin 4 → ℕ))) (hP : IsPresentation ![5, 6, 13, 14] P) : ∃ p ∈ P, phi ![5, 6, 13, 14] p.1 = 28 := by
  have hg : ∀ i, 0 < (![5, 6, 13, 14] : Fin 4 → ℕ) i := by intro i; fin_cases i <;> simp
  obtain ⟨p, hp, hq, -⟩ := need_pair _ hg 28 (fun x => x 3 ≠ 0)
    (by
      intro x y hx hy i hxi hyi
      simp [phi, Fin.sum_univ_four] at hx hy
      have ex := enum_m5_28 (x 0) (x 1) (x 2) (x 3) (by omega)
      have ey := enum_m5_28 (y 0) (y 1) (y 2) (y 3) (by omega)
      fin_cases i <;> simp at hxi hyi ⊢ <;> omega)
    ![0, 0, 0, 2] ![2, 3, 0, 0] (by simp [phi, Fin.sum_univ_four]) (by simp [phi, Fin.sum_univ_four]) (by simp) (by simp) P hP
  exact ⟨p, hp, hq⟩

theorem lbP_m5 (P : Finset ((Fin 4 → ℕ) × (Fin 4 → ℕ))) (hP : IsPresentation ![5, 6, 13, 14] P) : bound 5 ≤ P.card := by
  have hb : bound 5 = 6 := by
    simp only [bound]; rw [show 4 * 5 = 4 * 4 + 4 from rfl, Nat.sqrt_add_eq 4 (by norm_num)]
  rw [hb]
  obtain ⟨p0, hp0, hq0⟩ := deg_m5_18 P hP
  obtain ⟨p1, hp1, hq1⟩ := deg_m5_19 P hP
  obtain ⟨p2, hp2, hq2⟩ := deg_m5_20 P hP
  obtain ⟨p3, hp3, hq3⟩ := deg_m5_26 P hP
  obtain ⟨p4, hp4, hq4⟩ := deg_m5_27 P hP
  obtain ⟨p5, hp5, hq5⟩ := deg_m5_28 P hP
  have hsub : ({18, 19, 20, 26, 27, 28} : Finset ℕ) ⊆ P.image (fun p => phi ![5, 6, 13, 14] p.1) := by
    intro d hd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
    · exact Finset.mem_image.mpr ⟨p0, hp0, hq0⟩
    · exact Finset.mem_image.mpr ⟨p1, hp1, hq1⟩
    · exact Finset.mem_image.mpr ⟨p2, hp2, hq2⟩
    · exact Finset.mem_image.mpr ⟨p3, hp3, hq3⟩
    · exact Finset.mem_image.mpr ⟨p4, hp4, hq4⟩
    · exact Finset.mem_image.mpr ⟨p5, hp5, hq5⟩
  calc 6 = ({18, 19, 20, 26, 27, 28} : Finset ℕ).card := by rfl
    _ ≤ _ := Finset.card_le_card hsub
    _ ≤ P.card := Finset.card_image_le

theorem lb_m5 : ∃ g, IsNumericalOfMult g 5 ∧ ∀ P : Finset ((Fin 4 → ℕ) × (Fin 4 → ℕ)), IsPresentation g P → bound 5 ≤ P.card :=
  ⟨_, num_m5, lbP_m5⟩

lemma min_m6_0 (a b c d : ℕ) (h : 6 * a + 7 * b + 8 * c + 11 * d = 6) (h0 : a = 0) : False := by
  have h1 : b ≤ 0 := by omega
  have h2 : c ≤ 0 := by omega
  have h3 : d ≤ 0 := by omega
  omega

lemma min_m6_1 (a b c d : ℕ) (h : 6 * a + 7 * b + 8 * c + 11 * d = 7) (h0 : b = 0) : False := by
  have h1 : b ≤ 1 := by omega
  have h2 : c ≤ 0 := by omega
  have h3 : d ≤ 0 := by omega
  interval_cases b <;> omega

lemma min_m6_2 (a b c d : ℕ) (h : 6 * a + 7 * b + 8 * c + 11 * d = 8) (h0 : c = 0) : False := by
  have h1 : b ≤ 1 := by omega
  have h2 : c ≤ 1 := by omega
  have h3 : d ≤ 0 := by omega
  interval_cases b <;> interval_cases c <;> omega

lemma min_m6_3 (a b c d : ℕ) (h : 6 * a + 7 * b + 8 * c + 11 * d = 11) (h0 : d = 0) : False := by
  have h1 : b ≤ 1 := by omega
  have h2 : c ≤ 1 := by omega
  have h3 : d ≤ 1 := by omega
  interval_cases b <;> interval_cases c <;> interval_cases d <;> omega

lemma enum_m6_14 (a b c d : ℕ) (h : 6 * a + 7 * b + 8 * c + 11 * d = 14) :
    (a = 0 ∧ b = 2 ∧ c = 0 ∧ d = 0) ∨ (b = 0) := by
  have h1 : b ≤ 2 := by omega
  have h2 : c ≤ 1 := by omega
  have h3 : d ≤ 1 := by omega
  interval_cases b <;> interval_cases c <;> interval_cases d <;> omega

lemma enum_m6_18 (a b c d : ℕ) (h : 6 * a + 7 * b + 8 * c + 11 * d = 18) :
    (a = 0 ∧ b = 1 ∧ c = 0 ∧ d = 1) ∨ (b = 0 ∧ d = 0) := by
  have h1 : b ≤ 2 := by omega
  have h2 : c ≤ 2 := by omega
  have h3 : d ≤ 1 := by omega
  interval_cases b <;> interval_cases c <;> interval_cases d <;> omega

lemma enum_m6_19 (a b c d : ℕ) (h : 6 * a + 7 * b + 8 * c + 11 * d = 19) :
    (a = 0 ∧ b = 0 ∧ c = 1 ∧ d = 1) ∨ (c = 0 ∧ d = 0) := by
  have h1 : b ≤ 2 := by omega
  have h2 : c ≤ 2 := by omega
  have h3 : d ≤ 1 := by omega
  interval_cases b <;> interval_cases c <;> interval_cases d <;> omega

lemma enum_m6_22 (a b c d : ℕ) (h : 6 * a + 7 * b + 8 * c + 11 * d = 22) :
    (a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 2) ∨ (d = 0) := by
  have h1 : b ≤ 3 := by omega
  have h2 : c ≤ 2 := by omega
  have h3 : d ≤ 2 := by omega
  interval_cases b <;> interval_cases c <;> interval_cases d <;> omega

lemma enum_m6_23 (a b c d : ℕ) (h : 6 * a + 7 * b + 8 * c + 11 * d = 23) :
    (a = 0 ∧ b = 1 ∧ c = 2 ∧ d = 0) ∨ (b = 0 ∧ c = 0) := by
  have h1 : b ≤ 3 := by omega
  have h2 : c ≤ 2 := by omega
  have h3 : d ≤ 2 := by omega
  interval_cases b <;> interval_cases c <;> interval_cases d <;> omega

lemma enum_m6_24 (a b c d : ℕ) (h : 6 * a + 7 * b + 8 * c + 11 * d = 24) :
    (a = 0 ∧ b = 0 ∧ c = 3 ∧ d = 0) ∨ (c = 0) := by
  have h1 : b ≤ 3 := by omega
  have h2 : c ≤ 3 := by omega
  have h3 : d ≤ 2 := by omega
  interval_cases b <;> interval_cases c <;> interval_cases d <;> omega

theorem num_m6 : IsNumericalOfMult ![6, 7, 8, 11] 6 := by
  refine ⟨?_, ?_, ?_, ⟨0, rfl⟩, ?_⟩
  · intro i; fin_cases i <;> simp
  · intro i; fin_cases i <;> rintro ⟨a, h0, h⟩ <;> simp [phi, Fin.sum_univ_four] at h h0
    · exact min_m6_0 (a 0) (a 1) (a 2) (a 3) (by omega) h0
    · exact min_m6_1 (a 0) (a 1) (a 2) (a 3) (by omega) h0
    · exact min_m6_2 (a 0) (a 1) (a 2) (a 3) (by omega) h0
    · exact min_m6_3 (a 0) (a 1) (a 2) (a 3) (by omega) h0
  · refine ⟨10, fun y hy => ?_⟩
    have hr : y % 6 < 6 := Nat.mod_lt _ (by norm_num)
    interval_cases hm : y % 6
    · exact ⟨![0 + (y - 0) / 6, 0, 0, 0], by simp [phi, Fin.sum_univ_four]; omega⟩
    · exact ⟨![0 + (y - 7) / 6, 1, 0, 0], by simp [phi, Fin.sum_univ_four]; omega⟩
    · exact ⟨![0 + (y - 8) / 6, 0, 1, 0], by simp [phi, Fin.sum_univ_four]; omega⟩
    · exact ⟨![0 + (y - 15) / 6, 1, 1, 0], by simp [phi, Fin.sum_univ_four]; omega⟩
    · exact ⟨![0 + (y - 16) / 6, 0, 2, 0], by simp [phi, Fin.sum_univ_four]; omega⟩
    · exact ⟨![0 + (y - 11) / 6, 0, 0, 1], by simp [phi, Fin.sum_univ_four]; omega⟩
  · intro j; fin_cases j <;> simp

lemma deg_m6_14 (P : Finset ((Fin 4 → ℕ) × (Fin 4 → ℕ))) (hP : IsPresentation ![6, 7, 8, 11] P) : ∃ p ∈ P, phi ![6, 7, 8, 11] p.1 = 14 := by
  have hg : ∀ i, 0 < (![6, 7, 8, 11] : Fin 4 → ℕ) i := by intro i; fin_cases i <;> simp
  obtain ⟨p, hp, hq, -⟩ := need_pair _ hg 14 (fun x => x 1 ≠ 0)
    (by
      intro x y hx hy i hxi hyi
      simp [phi, Fin.sum_univ_four] at hx hy
      have ex := enum_m6_14 (x 0) (x 1) (x 2) (x 3) (by omega)
      have ey := enum_m6_14 (y 0) (y 1) (y 2) (y 3) (by omega)
      fin_cases i <;> simp at hxi hyi ⊢ <;> omega)
    ![0, 2, 0, 0] ![1, 0, 1, 0] (by simp [phi, Fin.sum_univ_four]) (by simp [phi, Fin.sum_univ_four]) (by simp) (by simp) P hP
  exact ⟨p, hp, hq⟩

lemma deg_m6_18 (P : Finset ((Fin 4 → ℕ) × (Fin 4 → ℕ))) (hP : IsPresentation ![6, 7, 8, 11] P) : ∃ p ∈ P, phi ![6, 7, 8, 11] p.1 = 18 := by
  have hg : ∀ i, 0 < (![6, 7, 8, 11] : Fin 4 → ℕ) i := by intro i; fin_cases i <;> simp
  obtain ⟨p, hp, hq, -⟩ := need_pair _ hg 18 (fun x => x 1 ≠ 0)
    (by
      intro x y hx hy i hxi hyi
      simp [phi, Fin.sum_univ_four] at hx hy
      have ex := enum_m6_18 (x 0) (x 1) (x 2) (x 3) (by omega)
      have ey := enum_m6_18 (y 0) (y 1) (y 2) (y 3) (by omega)
      fin_cases i <;> simp at hxi hyi ⊢ <;> omega)
    ![0, 1, 0, 1] ![3, 0, 0, 0] (by simp [phi, Fin.sum_univ_four]) (by simp [phi, Fin.sum_univ_four]) (by simp) (by simp) P hP
  exact ⟨p, hp, hq⟩

lemma deg_m6_19 (P : Finset ((Fin 4 → ℕ) × (Fin 4 → ℕ))) (hP : IsPresentation ![6, 7, 8, 11] P) : ∃ p ∈ P, phi ![6, 7, 8, 11] p.1 = 19 := by
  have hg : ∀ i, 0 < (![6, 7, 8, 11] : Fin 4 → ℕ) i := by intro i; fin_cases i <;> simp
  obtain ⟨p, hp, hq, -⟩ := need_pair _ hg 19 (fun x => x 2 ≠ 0)
    (by
      intro x y hx hy i hxi hyi
      simp [phi, Fin.sum_univ_four] at hx hy
      have ex := enum_m6_19 (x 0) (x 1) (x 2) (x 3) (by omega)
      have ey := enum_m6_19 (y 0) (y 1) (y 2) (y 3) (by omega)
      fin_cases i <;> simp at hxi hyi ⊢ <;> omega)
    ![0, 0, 1, 1] ![2, 1, 0, 0] (by simp [phi, Fin.sum_univ_four]) (by simp [phi, Fin.sum_univ_four]) (by simp) (by simp) P hP
  exact ⟨p, hp, hq⟩

lemma deg_m6_22 (P : Finset ((Fin 4 → ℕ) × (Fin 4 → ℕ))) (hP : IsPresentation ![6, 7, 8, 11] P) : ∃ p ∈ P, phi ![6, 7, 8, 11] p.1 = 22 := by
  have hg : ∀ i, 0 < (![6, 7, 8, 11] : Fin 4 → ℕ) i := by intro i; fin_cases i <;> simp
  obtain ⟨p, hp, hq, -⟩ := need_pair _ hg 22 (fun x => x 3 ≠ 0)
    (by
      intro x y hx hy i hxi hyi
      simp [phi, Fin.sum_univ_four] at hx hy
      have ex := enum_m6_22 (x 0) (x 1) (x 2) (x 3) (by omega)
      have ey := enum_m6_22 (y 0) (y 1) (y 2) (y 3) (by omega)
      fin_cases i <;> simp at hxi hyi ⊢ <;> omega)
    ![0, 0, 0, 2] ![0, 2, 1, 0] (by simp [phi, Fin.sum_univ_four]) (by simp [phi, Fin.sum_univ_four]) (by simp) (by simp) P hP
  exact ⟨p, hp, hq⟩

lemma deg_m6_23 (P : Finset ((Fin 4 → ℕ) × (Fin 4 → ℕ))) (hP : IsPresentation ![6, 7, 8, 11] P) : ∃ p ∈ P, phi ![6, 7, 8, 11] p.1 = 23 := by
  have hg : ∀ i, 0 < (![6, 7, 8, 11] : Fin 4 → ℕ) i := by intro i; fin_cases i <;> simp
  obtain ⟨p, hp, hq, -⟩ := need_pair _ hg 23 (fun x => x 1 ≠ 0)
    (by
      intro x y hx hy i hxi hyi
      simp [phi, Fin.sum_univ_four] at hx hy
      have ex := enum_m6_23 (x 0) (x 1) (x 2) (x 3) (by omega)
      have ey := enum_m6_23 (y 0) (y 1) (y 2) (y 3) (by omega)
      fin_cases i <;> simp at hxi hyi ⊢ <;> omega)
    ![0, 1, 2, 0] ![2, 0, 0, 1] (by simp [phi, Fin.sum_univ_four]) (by simp [phi, Fin.sum_univ_four]) (by simp) (by simp) P hP
  exact ⟨p, hp, hq⟩

lemma deg_m6_24 (P : Finset ((Fin 4 → ℕ) × (Fin 4 → ℕ))) (hP : IsPresentation ![6, 7, 8, 11] P) : ∃ p ∈ P, phi ![6, 7, 8, 11] p.1 = 24 := by
  have hg : ∀ i, 0 < (![6, 7, 8, 11] : Fin 4 → ℕ) i := by intro i; fin_cases i <;> simp
  obtain ⟨p, hp, hq, -⟩ := need_pair _ hg 24 (fun x => x 2 ≠ 0)
    (by
      intro x y hx hy i hxi hyi
      simp [phi, Fin.sum_univ_four] at hx hy
      have ex := enum_m6_24 (x 0) (x 1) (x 2) (x 3) (by omega)
      have ey := enum_m6_24 (y 0) (y 1) (y 2) (y 3) (by omega)
      fin_cases i <;> simp at hxi hyi ⊢ <;> omega)
    ![0, 0, 3, 0] ![1, 1, 0, 1] (by simp [phi, Fin.sum_univ_four]) (by simp [phi, Fin.sum_univ_four]) (by simp) (by simp) P hP
  exact ⟨p, hp, hq⟩

theorem lbP_m6 (P : Finset ((Fin 4 → ℕ) × (Fin 4 → ℕ))) (hP : IsPresentation ![6, 7, 8, 11] P) : bound 6 ≤ P.card := by
  have hb : bound 6 = 6 := by
    simp only [bound]; rw [show 4 * 6 = 4 * 4 + 8 from rfl, Nat.sqrt_add_eq 4 (by norm_num)]
  rw [hb]
  obtain ⟨p0, hp0, hq0⟩ := deg_m6_14 P hP
  obtain ⟨p1, hp1, hq1⟩ := deg_m6_18 P hP
  obtain ⟨p2, hp2, hq2⟩ := deg_m6_19 P hP
  obtain ⟨p3, hp3, hq3⟩ := deg_m6_22 P hP
  obtain ⟨p4, hp4, hq4⟩ := deg_m6_23 P hP
  obtain ⟨p5, hp5, hq5⟩ := deg_m6_24 P hP
  have hsub : ({14, 18, 19, 22, 23, 24} : Finset ℕ) ⊆ P.image (fun p => phi ![6, 7, 8, 11] p.1) := by
    intro d hd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
    · exact Finset.mem_image.mpr ⟨p0, hp0, hq0⟩
    · exact Finset.mem_image.mpr ⟨p1, hp1, hq1⟩
    · exact Finset.mem_image.mpr ⟨p2, hp2, hq2⟩
    · exact Finset.mem_image.mpr ⟨p3, hp3, hq3⟩
    · exact Finset.mem_image.mpr ⟨p4, hp4, hq4⟩
    · exact Finset.mem_image.mpr ⟨p5, hp5, hq5⟩
  calc 6 = ({14, 18, 19, 22, 23, 24} : Finset ℕ).card := by rfl
    _ ≤ _ := Finset.card_le_card hsub
    _ ≤ P.card := Finset.card_image_le

theorem lb_m6 : ∃ g, IsNumericalOfMult g 6 ∧ ∀ P : Finset ((Fin 4 → ℕ) × (Fin 4 → ℕ)), IsPresentation g P → bound 6 ≤ P.card :=
  ⟨_, num_m6, lbP_m6⟩

lemma min_m7_0 (a b c d : ℕ) (h : 7 * a + 8 * b + 10 * c + 19 * d = 7) (h0 : a = 0) : False := by
  have h1 : b ≤ 0 := by omega
  have h2 : c ≤ 0 := by omega
  have h3 : d ≤ 0 := by omega
  omega

lemma min_m7_1 (a b c d : ℕ) (h : 7 * a + 8 * b + 10 * c + 19 * d = 8) (h0 : b = 0) : False := by
  have h1 : b ≤ 1 := by omega
  have h2 : c ≤ 0 := by omega
  have h3 : d ≤ 0 := by omega
  interval_cases b <;> omega

lemma min_m7_2 (a b c d : ℕ) (h : 7 * a + 8 * b + 10 * c + 19 * d = 10) (h0 : c = 0) : False := by
  have h1 : b ≤ 1 := by omega
  have h2 : c ≤ 1 := by omega
  have h3 : d ≤ 0 := by omega
  interval_cases b <;> interval_cases c <;> omega

lemma min_m7_3 (a b c d : ℕ) (h : 7 * a + 8 * b + 10 * c + 19 * d = 19) (h0 : d = 0) : False := by
  have h1 : b ≤ 2 := by omega
  have h2 : c ≤ 1 := by omega
  have h3 : d ≤ 1 := by omega
  interval_cases b <;> interval_cases c <;> interval_cases d <;> omega

lemma enum_m7_24 (a b c d : ℕ) (h : 7 * a + 8 * b + 10 * c + 19 * d = 24) :
    (a = 0 ∧ b = 3 ∧ c = 0 ∧ d = 0) ∨ (b = 0) := by
  have h1 : b ≤ 3 := by omega
  have h2 : c ≤ 2 := by omega
  have h3 : d ≤ 1 := by omega
  interval_cases b <;> interval_cases c <;> interval_cases d <;> omega

lemma enum_m7_26 (a b c d : ℕ) (h : 7 * a + 8 * b + 10 * c + 19 * d = 26) :
    (a = 0 ∧ b = 2 ∧ c = 1 ∧ d = 0) ∨ (b = 0 ∧ c = 0) := by
  have h1 : b ≤ 3 := by omega
  have h2 : c ≤ 2 := by omega
  have h3 : d ≤ 1 := by omega
  interval_cases b <;> interval_cases c <;> interval_cases d <;> omega

lemma enum_m7_27 (a b c d : ℕ) (h : 7 * a + 8 * b + 10 * c + 19 * d = 27) :
    (a = 0 ∧ b = 1 ∧ c = 0 ∧ d = 1) ∨ (b = 0 ∧ d = 0) := by
  have h1 : b ≤ 3 := by omega
  have h2 : c ≤ 2 := by omega
  have h3 : d ≤ 1 := by omega
  interval_cases b <;> interval_cases c <;> interval_cases d <;> omega

lemma enum_m7_28 (a b c d : ℕ) (h : 7 * a + 8 * b + 10 * c + 19 * d = 28) :
    (a = 0 ∧ b = 1 ∧ c = 2 ∧ d = 0) ∨ (b = 0 ∧ c = 0) := by
  have h1 : b ≤ 3 := by omega
  have h2 : c ≤ 2 := by omega
  have h3 : d ≤ 1 := by omega
  interval_cases b <;> interval_cases c <;> interval_cases d <;> omega

lemma enum_m7_29 (a b c d : ℕ) (h : 7 * a + 8 * b + 10 * c + 19 * d = 29) :
    (a = 0 ∧ b = 0 ∧ c = 1 ∧ d = 1) ∨ (c = 0 ∧ d = 0) := by
  have h1 : b ≤ 3 := by omega
  have h2 : c ≤ 2 := by omega
  have h3 : d ≤ 1 := by omega
  interval_cases b <;> interval_cases c <;> interval_cases d <;> omega

lemma enum_m7_30 (a b c d : ℕ) (h : 7 * a + 8 * b + 10 * c + 19 * d = 30) :
    (a = 0 ∧ b = 0 ∧ c = 3 ∧ d = 0) ∨ (c = 0) := by
  have h1 : b ≤ 3 := by omega
  have h2 : c ≤ 3 := by omega
  have h3 : d ≤ 1 := by omega
  interval_cases b <;> interval_cases c <;> interval_cases d <;> omega

lemma enum_m7_38 (a b c d : ℕ) (h : 7 * a + 8 * b + 10 * c + 19 * d = 38) :
    (a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 2) ∨ (d = 0) := by
  have h1 : b ≤ 4 := by omega
  have h2 : c ≤ 3 := by omega
  have h3 : d ≤ 2 := by omega
  interval_cases b <;> interval_cases c <;> interval_cases d <;> omega

theorem num_m7 : IsNumericalOfMult ![7, 8, 10, 19] 7 := by
  refine ⟨?_, ?_, ?_, ⟨0, rfl⟩, ?_⟩
  · intro i; fin_cases i <;> simp
  · intro i; fin_cases i <;> rintro ⟨a, h0, h⟩ <;> simp [phi, Fin.sum_univ_four] at h h0
    · exact min_m7_0 (a 0) (a 1) (a 2) (a 3) (by omega) h0
    · exact min_m7_1 (a 0) (a 1) (a 2) (a 3) (by omega) h0
    · exact min_m7_2 (a 0) (a 1) (a 2) (a 3) (by omega) h0
    · exact min_m7_3 (a 0) (a 1) (a 2) (a 3) (by omega) h0
  · refine ⟨13, fun y hy => ?_⟩
    have hr : y % 7 < 7 := Nat.mod_lt _ (by norm_num)
    interval_cases hm : y % 7
    · exact ⟨![0 + (y - 0) / 7, 0, 0, 0], by simp [phi, Fin.sum_univ_four]; omega⟩
    · exact ⟨![0 + (y - 8) / 7, 1, 0, 0], by simp [phi, Fin.sum_univ_four]; omega⟩
    · exact ⟨![0 + (y - 16) / 7, 2, 0, 0], by simp [phi, Fin.sum_univ_four]; omega⟩
    · exact ⟨![0 + (y - 10) / 7, 0, 1, 0], by simp [phi, Fin.sum_univ_four]; omega⟩
    · exact ⟨![0 + (y - 18) / 7, 1, 1, 0], by simp [phi, Fin.sum_univ_four]; omega⟩
    · exact ⟨![0 + (y - 19) / 7, 0, 0, 1], by simp [phi, Fin.sum_univ_four]; omega⟩
    · exact ⟨![0 + (y - 20) / 7, 0, 2, 0], by simp [phi, Fin.sum_univ_four]; omega⟩
  · intro j; fin_cases j <;> simp

lemma deg_m7_24 (P : Finset ((Fin 4 → ℕ) × (Fin 4 → ℕ))) (hP : IsPresentation ![7, 8, 10, 19] P) : ∃ p ∈ P, phi ![7, 8, 10, 19] p.1 = 24 := by
  have hg : ∀ i, 0 < (![7, 8, 10, 19] : Fin 4 → ℕ) i := by intro i; fin_cases i <;> simp
  obtain ⟨p, hp, hq, -⟩ := need_pair _ hg 24 (fun x => x 1 ≠ 0)
    (by
      intro x y hx hy i hxi hyi
      simp [phi, Fin.sum_univ_four] at hx hy
      have ex := enum_m7_24 (x 0) (x 1) (x 2) (x 3) (by omega)
      have ey := enum_m7_24 (y 0) (y 1) (y 2) (y 3) (by omega)
      fin_cases i <;> simp at hxi hyi ⊢ <;> omega)
    ![0, 3, 0, 0] ![2, 0, 1, 0] (by simp [phi, Fin.sum_univ_four]) (by simp [phi, Fin.sum_univ_four]) (by simp) (by simp) P hP
  exact ⟨p, hp, hq⟩

lemma deg_m7_26 (P : Finset ((Fin 4 → ℕ) × (Fin 4 → ℕ))) (hP : IsPresentation ![7, 8, 10, 19] P) : ∃ p ∈ P, phi ![7, 8, 10, 19] p.1 = 26 := by
  have hg : ∀ i, 0 < (![7, 8, 10, 19] : Fin 4 → ℕ) i := by intro i; fin_cases i <;> simp
  obtain ⟨p, hp, hq, -⟩ := need_pair _ hg 26 (fun x => x 1 ≠ 0)
    (by
      intro x y hx hy i hxi hyi
      simp [phi, Fin.sum_univ_four] at hx hy
      have ex := enum_m7_26 (x 0) (x 1) (x 2) (x 3) (by omega)
      have ey := enum_m7_26 (y 0) (y 1) (y 2) (y 3) (by omega)
      fin_cases i <;> simp at hxi hyi ⊢ <;> omega)
    ![0, 2, 1, 0] ![1, 0, 0, 1] (by simp [phi, Fin.sum_univ_four]) (by simp [phi, Fin.sum_univ_four]) (by simp) (by simp) P hP
  exact ⟨p, hp, hq⟩

lemma deg_m7_27 (P : Finset ((Fin 4 → ℕ) × (Fin 4 → ℕ))) (hP : IsPresentation ![7, 8, 10, 19] P) : ∃ p ∈ P, phi ![7, 8, 10, 19] p.1 = 27 := by
  have hg : ∀ i, 0 < (![7, 8, 10, 19] : Fin 4 → ℕ) i := by intro i; fin_cases i <;> simp
  obtain ⟨p, hp, hq, -⟩ := need_pair _ hg 27 (fun x => x 1 ≠ 0)
    (by
      intro x y hx hy i hxi hyi
      simp [phi, Fin.sum_univ_four] at hx hy
      have ex := enum_m7_27 (x 0) (x 1) (x 2) (x 3) (by omega)
      have ey := enum_m7_27 (y 0) (y 1) (y 2) (y 3) (by omega)
      fin_cases i <;> simp at hxi hyi ⊢ <;> omega)
    ![0, 1, 0, 1] ![1, 0, 2, 0] (by simp [phi, Fin.sum_univ_four]) (by simp [phi, Fin.sum_univ_four]) (by simp) (by simp) P hP
  exact ⟨p, hp, hq⟩

lemma deg_m7_28 (P : Finset ((Fin 4 → ℕ) × (Fin 4 → ℕ))) (hP : IsPresentation ![7, 8, 10, 19] P) : ∃ p ∈ P, phi ![7, 8, 10, 19] p.1 = 28 := by
  have hg : ∀ i, 0 < (![7, 8, 10, 19] : Fin 4 → ℕ) i := by intro i; fin_cases i <;> simp
  obtain ⟨p, hp, hq, -⟩ := need_pair _ hg 28 (fun x => x 1 ≠ 0)
    (by
      intro x y hx hy i hxi hyi
      simp [phi, Fin.sum_univ_four] at hx hy
      have ex := enum_m7_28 (x 0) (x 1) (x 2) (x 3) (by omega)
      have ey := enum_m7_28 (y 0) (y 1) (y 2) (y 3) (by omega)
      fin_cases i <;> simp at hxi hyi ⊢ <;> omega)
    ![0, 1, 2, 0] ![4, 0, 0, 0] (by simp [phi, Fin.sum_univ_four]) (by simp [phi, Fin.sum_univ_four]) (by simp) (by simp) P hP
  exact ⟨p, hp, hq⟩

lemma deg_m7_29 (P : Finset ((Fin 4 → ℕ) × (Fin 4 → ℕ))) (hP : IsPresentation ![7, 8, 10, 19] P) : ∃ p ∈ P, phi ![7, 8, 10, 19] p.1 = 29 := by
  have hg : ∀ i, 0 < (![7, 8, 10, 19] : Fin 4 → ℕ) i := by intro i; fin_cases i <;> simp
  obtain ⟨p, hp, hq, -⟩ := need_pair _ hg 29 (fun x => x 2 ≠ 0)
    (by
      intro x y hx hy i hxi hyi
      simp [phi, Fin.sum_univ_four] at hx hy
      have ex := enum_m7_29 (x 0) (x 1) (x 2) (x 3) (by omega)
      have ey := enum_m7_29 (y 0) (y 1) (y 2) (y 3) (by omega)
      fin_cases i <;> simp at hxi hyi ⊢ <;> omega)
    ![0, 0, 1, 1] ![3, 1, 0, 0] (by simp [phi, Fin.sum_univ_four]) (by simp [phi, Fin.sum_univ_four]) (by simp) (by simp) P hP
  exact ⟨p, hp, hq⟩

lemma deg_m7_30 (P : Finset ((Fin 4 → ℕ) × (Fin 4 → ℕ))) (hP : IsPresentation ![7, 8, 10, 19] P) : ∃ p ∈ P, phi ![7, 8, 10, 19] p.1 = 30 := by
  have hg : ∀ i, 0 < (![7, 8, 10, 19] : Fin 4 → ℕ) i := by intro i; fin_cases i <;> simp
  obtain ⟨p, hp, hq, -⟩ := need_pair _ hg 30 (fun x => x 2 ≠ 0)
    (by
      intro x y hx hy i hxi hyi
      simp [phi, Fin.sum_univ_four] at hx hy
      have ex := enum_m7_30 (x 0) (x 1) (x 2) (x 3) (by omega)
      have ey := enum_m7_30 (y 0) (y 1) (y 2) (y 3) (by omega)
      fin_cases i <;> simp at hxi hyi ⊢ <;> omega)
    ![0, 0, 3, 0] ![2, 2, 0, 0] (by simp [phi, Fin.sum_univ_four]) (by simp [phi, Fin.sum_univ_four]) (by simp) (by simp) P hP
  exact ⟨p, hp, hq⟩

lemma deg_m7_38 (P : Finset ((Fin 4 → ℕ) × (Fin 4 → ℕ))) (hP : IsPresentation ![7, 8, 10, 19] P) : ∃ p ∈ P, phi ![7, 8, 10, 19] p.1 = 38 := by
  have hg : ∀ i, 0 < (![7, 8, 10, 19] : Fin 4 → ℕ) i := by intro i; fin_cases i <;> simp
  obtain ⟨p, hp, hq, -⟩ := need_pair _ hg 38 (fun x => x 3 ≠ 0)
    (by
      intro x y hx hy i hxi hyi
      simp [phi, Fin.sum_univ_four] at hx hy
      have ex := enum_m7_38 (x 0) (x 1) (x 2) (x 3) (by omega)
      have ey := enum_m7_38 (y 0) (y 1) (y 2) (y 3) (by omega)
      fin_cases i <;> simp at hxi hyi ⊢ <;> omega)
    ![0, 0, 0, 2] ![0, 1, 3, 0] (by simp [phi, Fin.sum_univ_four]) (by simp [phi, Fin.sum_univ_four]) (by simp) (by simp) P hP
  exact ⟨p, hp, hq⟩

theorem lbP_m7 (P : Finset ((Fin 4 → ℕ) × (Fin 4 → ℕ))) (hP : IsPresentation ![7, 8, 10, 19] P) : bound 7 ≤ P.card := by
  have hb : bound 7 = 7 := by
    simp only [bound]; rw [show 4 * 7 = 5 * 5 + 3 from rfl, Nat.sqrt_add_eq 5 (by norm_num)]
  rw [hb]
  obtain ⟨p0, hp0, hq0⟩ := deg_m7_24 P hP
  obtain ⟨p1, hp1, hq1⟩ := deg_m7_26 P hP
  obtain ⟨p2, hp2, hq2⟩ := deg_m7_27 P hP
  obtain ⟨p3, hp3, hq3⟩ := deg_m7_28 P hP
  obtain ⟨p4, hp4, hq4⟩ := deg_m7_29 P hP
  obtain ⟨p5, hp5, hq5⟩ := deg_m7_30 P hP
  obtain ⟨p6, hp6, hq6⟩ := deg_m7_38 P hP
  have hsub : ({24, 26, 27, 28, 29, 30, 38} : Finset ℕ) ⊆ P.image (fun p => phi ![7, 8, 10, 19] p.1) := by
    intro d hd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Finset.mem_image.mpr ⟨p0, hp0, hq0⟩
    · exact Finset.mem_image.mpr ⟨p1, hp1, hq1⟩
    · exact Finset.mem_image.mpr ⟨p2, hp2, hq2⟩
    · exact Finset.mem_image.mpr ⟨p3, hp3, hq3⟩
    · exact Finset.mem_image.mpr ⟨p4, hp4, hq4⟩
    · exact Finset.mem_image.mpr ⟨p5, hp5, hq5⟩
    · exact Finset.mem_image.mpr ⟨p6, hp6, hq6⟩
  calc 7 = ({24, 26, 27, 28, 29, 30, 38} : Finset ℕ).card := by rfl
    _ ≤ _ := Finset.card_le_card hsub
    _ ≤ P.card := Finset.card_image_le

theorem lb_m7 : ∃ g, IsNumericalOfMult g 7 ∧ ∀ P : Finset ((Fin 4 → ℕ) × (Fin 4 → ℕ)), IsPresentation g P → bound 7 ≤ P.card :=
  ⟨_, num_m7, lbP_m7⟩

lemma min_m8_0 (a b c d : ℕ) (h : 8 * a + 11 * b + 18 * c + 23 * d = 8) (h0 : a = 0) : False := by
  have h1 : b ≤ 0 := by omega
  have h2 : c ≤ 0 := by omega
  have h3 : d ≤ 0 := by omega
  omega

lemma min_m8_1 (a b c d : ℕ) (h : 8 * a + 11 * b + 18 * c + 23 * d = 11) (h0 : b = 0) : False := by
  have h1 : b ≤ 1 := by omega
  have h2 : c ≤ 0 := by omega
  have h3 : d ≤ 0 := by omega
  interval_cases b <;> omega

lemma min_m8_2 (a b c d : ℕ) (h : 8 * a + 11 * b + 18 * c + 23 * d = 18) (h0 : c = 0) : False := by
  have h1 : b ≤ 1 := by omega
  have h2 : c ≤ 1 := by omega
  have h3 : d ≤ 0 := by omega
  interval_cases b <;> interval_cases c <;> omega

lemma min_m8_3 (a b c d : ℕ) (h : 8 * a + 11 * b + 18 * c + 23 * d = 23) (h0 : d = 0) : False := by
  have h1 : b ≤ 2 := by omega
  have h2 : c ≤ 1 := by omega
  have h3 : d ≤ 1 := by omega
  interval_cases b <;> interval_cases c <;> interval_cases d <;> omega

lemma enum_m8_34 (a b c d : ℕ) (h : 8 * a + 11 * b + 18 * c + 23 * d = 34) :
    (a = 0 ∧ b = 1 ∧ c = 0 ∧ d = 1) ∨ (b = 0 ∧ d = 0) := by
  have h1 : b ≤ 3 := by omega
  have h2 : c ≤ 1 := by omega
  have h3 : d ≤ 1 := by omega
  interval_cases b <;> interval_cases c <;> interval_cases d <;> omega

lemma enum_m8_40 (a b c d : ℕ) (h : 8 * a + 11 * b + 18 * c + 23 * d = 40) :
    (a = 0 ∧ b = 2 ∧ c = 1 ∧ d = 0) ∨ (b = 0 ∧ c = 0) := by
  have h1 : b ≤ 3 := by omega
  have h2 : c ≤ 2 := by omega
  have h3 : d ≤ 1 := by omega
  interval_cases b <;> interval_cases c <;> interval_cases d <;> omega

lemma enum_m8_41 (a b c d : ℕ) (h : 8 * a + 11 * b + 18 * c + 23 * d = 41) :
    (a = 0 ∧ b = 0 ∧ c = 1 ∧ d = 1) ∨ (c = 0 ∧ d = 0) := by
  have h1 : b ≤ 3 := by omega
  have h2 : c ≤ 2 := by omega
  have h3 : d ≤ 1 := by omega
  interval_cases b <;> interval_cases c <;> interval_cases d <;> omega

lemma enum_m8_44 (a b c d : ℕ) (h : 8 * a + 11 * b + 18 * c + 23 * d = 44) :
    (a = 0 ∧ b = 4 ∧ c = 0 ∧ d = 0) ∨ (b = 0) := by
  have h1 : b ≤ 4 := by omega
  have h2 : c ≤ 2 := by omega
  have h3 : d ≤ 1 := by omega
  interval_cases b <;> interval_cases c <;> interval_cases d <;> omega

lemma enum_m8_46 (a b c d : ℕ) (h : 8 * a + 11 * b + 18 * c + 23 * d = 46) :
    (a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 2) ∨ (d = 0) := by
  have h1 : b ≤ 4 := by omega
  have h2 : c ≤ 2 := by omega
  have h3 : d ≤ 2 := by omega
  interval_cases b <;> interval_cases c <;> interval_cases d <;> omega

lemma enum_m8_47 (a b c d : ℕ) (h : 8 * a + 11 * b + 18 * c + 23 * d = 47) :
    (a = 0 ∧ b = 1 ∧ c = 2 ∧ d = 0) ∨ (b = 0 ∧ c = 0) := by
  have h1 : b ≤ 4 := by omega
  have h2 : c ≤ 2 := by omega
  have h3 : d ≤ 2 := by omega
  interval_cases b <;> interval_cases c <;> interval_cases d <;> omega

lemma enum_m8_54 (a b c d : ℕ) (h : 8 * a + 11 * b + 18 * c + 23 * d = 54) :
    (a = 0 ∧ b = 0 ∧ c = 3 ∧ d = 0) ∨ (c = 0) := by
  have h1 : b ≤ 4 := by omega
  have h2 : c ≤ 3 := by omega
  have h3 : d ≤ 2 := by omega
  interval_cases b <;> interval_cases c <;> interval_cases d <;> omega

theorem num_m8 : IsNumericalOfMult ![8, 11, 18, 23] 8 := by
  refine ⟨?_, ?_, ?_, ⟨0, rfl⟩, ?_⟩
  · intro i; fin_cases i <;> simp
  · intro i; fin_cases i <;> rintro ⟨a, h0, h⟩ <;> simp [phi, Fin.sum_univ_four] at h h0
    · exact min_m8_0 (a 0) (a 1) (a 2) (a 3) (by omega) h0
    · exact min_m8_1 (a 0) (a 1) (a 2) (a 3) (by omega) h0
    · exact min_m8_2 (a 0) (a 1) (a 2) (a 3) (by omega) h0
    · exact min_m8_3 (a 0) (a 1) (a 2) (a 3) (by omega) h0
  · refine ⟨28, fun y hy => ?_⟩
    have hr : y % 8 < 8 := Nat.mod_lt _ (by norm_num)
    interval_cases hm : y % 8
    · exact ⟨![0 + (y - 0) / 8, 0, 0, 0], by simp [phi, Fin.sum_univ_four]; omega⟩
    · exact ⟨![0 + (y - 33) / 8, 3, 0, 0], by simp [phi, Fin.sum_univ_four]; omega⟩
    · exact ⟨![0 + (y - 18) / 8, 0, 1, 0], by simp [phi, Fin.sum_univ_four]; omega⟩
    · exact ⟨![0 + (y - 11) / 8, 1, 0, 0], by simp [phi, Fin.sum_univ_four]; omega⟩
    · exact ⟨![0 + (y - 36) / 8, 0, 2, 0], by simp [phi, Fin.sum_univ_four]; omega⟩
    · exact ⟨![0 + (y - 29) / 8, 1, 1, 0], by simp [phi, Fin.sum_univ_four]; omega⟩
    · exact ⟨![0 + (y - 22) / 8, 2, 0, 0], by simp [phi, Fin.sum_univ_four]; omega⟩
    · exact ⟨![0 + (y - 23) / 8, 0, 0, 1], by simp [phi, Fin.sum_univ_four]; omega⟩
  · intro j; fin_cases j <;> simp

lemma deg_m8_34 (P : Finset ((Fin 4 → ℕ) × (Fin 4 → ℕ))) (hP : IsPresentation ![8, 11, 18, 23] P) : ∃ p ∈ P, phi ![8, 11, 18, 23] p.1 = 34 := by
  have hg : ∀ i, 0 < (![8, 11, 18, 23] : Fin 4 → ℕ) i := by intro i; fin_cases i <;> simp
  obtain ⟨p, hp, hq, -⟩ := need_pair _ hg 34 (fun x => x 1 ≠ 0)
    (by
      intro x y hx hy i hxi hyi
      simp [phi, Fin.sum_univ_four] at hx hy
      have ex := enum_m8_34 (x 0) (x 1) (x 2) (x 3) (by omega)
      have ey := enum_m8_34 (y 0) (y 1) (y 2) (y 3) (by omega)
      fin_cases i <;> simp at hxi hyi ⊢ <;> omega)
    ![0, 1, 0, 1] ![2, 0, 1, 0] (by simp [phi, Fin.sum_univ_four]) (by simp [phi, Fin.sum_univ_four]) (by simp) (by simp) P hP
  exact ⟨p, hp, hq⟩

lemma deg_m8_40 (P : Finset ((Fin 4 → ℕ) × (Fin 4 → ℕ))) (hP : IsPresentation ![8, 11, 18, 23] P) : ∃ p ∈ P, phi ![8, 11, 18, 23] p.1 = 40 := by
  have hg : ∀ i, 0 < (![8, 11, 18, 23] : Fin 4 → ℕ) i := by intro i; fin_cases i <;> simp
  obtain ⟨p, hp, hq, -⟩ := need_pair _ hg 40 (fun x => x 1 ≠ 0)
    (by
      intro x y hx hy i hxi hyi
      simp [phi, Fin.sum_univ_four] at hx hy
      have ex := enum_m8_40 (x 0) (x 1) (x 2) (x 3) (by omega)
      have ey := enum_m8_40 (y 0) (y 1) (y 2) (y 3) (by omega)
      fin_cases i <;> simp at hxi hyi ⊢ <;> omega)
    ![0, 2, 1, 0] ![5, 0, 0, 0] (by simp [phi, Fin.sum_univ_four]) (by simp [phi, Fin.sum_univ_four]) (by simp) (by simp) P hP
  exact ⟨p, hp, hq⟩

lemma deg_m8_41 (P : Finset ((Fin 4 → ℕ) × (Fin 4 → ℕ))) (hP : IsPresentation ![8, 11, 18, 23] P) : ∃ p ∈ P, phi ![8, 11, 18, 23] p.1 = 41 := by
  have hg : ∀ i, 0 < (![8, 11, 18, 23] : Fin 4 → ℕ) i := by intro i; fin_cases i <;> simp
  obtain ⟨p, hp, hq, -⟩ := need_pair _ hg 41 (fun x => x 2 ≠ 0)
    (by
      intro x y hx hy i hxi hyi
      simp [phi, Fin.sum_univ_four] at hx hy
      have ex := enum_m8_41 (x 0) (x 1) (x 2) (x 3) (by omega)
      have ey := enum_m8_41 (y 0) (y 1) (y 2) (y 3) (by omega)
      fin_cases i <;> simp at hxi hyi ⊢ <;> omega)
    ![0, 0, 1, 1] ![1, 3, 0, 0] (by simp [phi, Fin.sum_univ_four]) (by simp [phi, Fin.sum_univ_four]) (by simp) (by simp) P hP
  exact ⟨p, hp, hq⟩

lemma deg_m8_44 (P : Finset ((Fin 4 → ℕ) × (Fin 4 → ℕ))) (hP : IsPresentation ![8, 11, 18, 23] P) : ∃ p ∈ P, phi ![8, 11, 18, 23] p.1 = 44 := by
  have hg : ∀ i, 0 < (![8, 11, 18, 23] : Fin 4 → ℕ) i := by intro i; fin_cases i <;> simp
  obtain ⟨p, hp, hq, -⟩ := need_pair _ hg 44 (fun x => x 1 ≠ 0)
    (by
      intro x y hx hy i hxi hyi
      simp [phi, Fin.sum_univ_four] at hx hy
      have ex := enum_m8_44 (x 0) (x 1) (x 2) (x 3) (by omega)
      have ey := enum_m8_44 (y 0) (y 1) (y 2) (y 3) (by omega)
      fin_cases i <;> simp at hxi hyi ⊢ <;> omega)
    ![0, 4, 0, 0] ![1, 0, 2, 0] (by simp [phi, Fin.sum_univ_four]) (by simp [phi, Fin.sum_univ_four]) (by simp) (by simp) P hP
  exact ⟨p, hp, hq⟩

lemma deg_m8_46 (P : Finset ((Fin 4 → ℕ) × (Fin 4 → ℕ))) (hP : IsPresentation ![8, 11, 18, 23] P) : ∃ p ∈ P, phi ![8, 11, 18, 23] p.1 = 46 := by
  have hg : ∀ i, 0 < (![8, 11, 18, 23] : Fin 4 → ℕ) i := by intro i; fin_cases i <;> simp
  obtain ⟨p, hp, hq, -⟩ := need_pair _ hg 46 (fun x => x 3 ≠ 0)
    (by
      intro x y hx hy i hxi hyi
      simp [phi, Fin.sum_univ_four] at hx hy
      have ex := enum_m8_46 (x 0) (x 1) (x 2) (x 3) (by omega)
      have ey := enum_m8_46 (y 0) (y 1) (y 2) (y 3) (by omega)
      fin_cases i <;> simp at hxi hyi ⊢ <;> omega)
    ![0, 0, 0, 2] ![3, 2, 0, 0] (by simp [phi, Fin.sum_univ_four]) (by simp [phi, Fin.sum_univ_four]) (by simp) (by simp) P hP
  exact ⟨p, hp, hq⟩

lemma deg_m8_47 (P : Finset ((Fin 4 → ℕ) × (Fin 4 → ℕ))) (hP : IsPresentation ![8, 11, 18, 23] P) : ∃ p ∈ P, phi ![8, 11, 18, 23] p.1 = 47 := by
  have hg : ∀ i, 0 < (![8, 11, 18, 23] : Fin 4 → ℕ) i := by intro i; fin_cases i <;> simp
  obtain ⟨p, hp, hq, -⟩ := need_pair _ hg 47 (fun x => x 1 ≠ 0)
    (by
      intro x y hx hy i hxi hyi
      simp [phi, Fin.sum_univ_four] at hx hy
      have ex := enum_m8_47 (x 0) (x 1) (x 2) (x 3) (by omega)
      have ey := enum_m8_47 (y 0) (y 1) (y 2) (y 3) (by omega)
      fin_cases i <;> simp at hxi hyi ⊢ <;> omega)
    ![0, 1, 2, 0] ![3, 0, 0, 1] (by simp [phi, Fin.sum_univ_four]) (by simp [phi, Fin.sum_univ_four]) (by simp) (by simp) P hP
  exact ⟨p, hp, hq⟩

lemma deg_m8_54 (P : Finset ((Fin 4 → ℕ) × (Fin 4 → ℕ))) (hP : IsPresentation ![8, 11, 18, 23] P) : ∃ p ∈ P, phi ![8, 11, 18, 23] p.1 = 54 := by
  have hg : ∀ i, 0 < (![8, 11, 18, 23] : Fin 4 → ℕ) i := by intro i; fin_cases i <;> simp
  obtain ⟨p, hp, hq, -⟩ := need_pair _ hg 54 (fun x => x 2 ≠ 0)
    (by
      intro x y hx hy i hxi hyi
      simp [phi, Fin.sum_univ_four] at hx hy
      have ex := enum_m8_54 (x 0) (x 1) (x 2) (x 3) (by omega)
      have ey := enum_m8_54 (y 0) (y 1) (y 2) (y 3) (by omega)
      fin_cases i <;> simp at hxi hyi ⊢ <;> omega)
    ![0, 0, 3, 0] ![1, 0, 0, 2] (by simp [phi, Fin.sum_univ_four]) (by simp [phi, Fin.sum_univ_four]) (by simp) (by simp) P hP
  exact ⟨p, hp, hq⟩

theorem lbP_m8 (P : Finset ((Fin 4 → ℕ) × (Fin 4 → ℕ))) (hP : IsPresentation ![8, 11, 18, 23] P) : bound 8 ≤ P.card := by
  have hb : bound 8 = 7 := by
    simp only [bound]; rw [show 4 * 8 = 5 * 5 + 7 from rfl, Nat.sqrt_add_eq 5 (by norm_num)]
  rw [hb]
  obtain ⟨p0, hp0, hq0⟩ := deg_m8_34 P hP
  obtain ⟨p1, hp1, hq1⟩ := deg_m8_40 P hP
  obtain ⟨p2, hp2, hq2⟩ := deg_m8_41 P hP
  obtain ⟨p3, hp3, hq3⟩ := deg_m8_44 P hP
  obtain ⟨p4, hp4, hq4⟩ := deg_m8_46 P hP
  obtain ⟨p5, hp5, hq5⟩ := deg_m8_47 P hP
  obtain ⟨p6, hp6, hq6⟩ := deg_m8_54 P hP
  have hsub : ({34, 40, 41, 44, 46, 47, 54} : Finset ℕ) ⊆ P.image (fun p => phi ![8, 11, 18, 23] p.1) := by
    intro d hd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Finset.mem_image.mpr ⟨p0, hp0, hq0⟩
    · exact Finset.mem_image.mpr ⟨p1, hp1, hq1⟩
    · exact Finset.mem_image.mpr ⟨p2, hp2, hq2⟩
    · exact Finset.mem_image.mpr ⟨p3, hp3, hq3⟩
    · exact Finset.mem_image.mpr ⟨p4, hp4, hq4⟩
    · exact Finset.mem_image.mpr ⟨p5, hp5, hq5⟩
    · exact Finset.mem_image.mpr ⟨p6, hp6, hq6⟩
  calc 7 = ({34, 40, 41, 44, 46, 47, 54} : Finset ℕ).card := by rfl
    _ ≤ _ := Finset.card_le_card hsub
    _ ≤ P.card := Finset.card_image_le

theorem lb_m8 : ∃ g, IsNumericalOfMult g 8 ∧ ∀ P : Finset ((Fin 4 → ℕ) × (Fin 4 → ℕ)), IsPresentation g P → bound 8 ≤ P.card :=
  ⟨_, num_m8, lbP_m8⟩

lemma min_m9_0 (a b c d : ℕ) (h : 9 * a + 11 * b + 14 * c + 15 * d = 9) (h0 : a = 0) : False := by
  have h1 : b ≤ 0 := by omega
  have h2 : c ≤ 0 := by omega
  have h3 : d ≤ 0 := by omega
  omega

lemma min_m9_1 (a b c d : ℕ) (h : 9 * a + 11 * b + 14 * c + 15 * d = 11) (h0 : b = 0) : False := by
  have h1 : b ≤ 1 := by omega
  have h2 : c ≤ 0 := by omega
  have h3 : d ≤ 0 := by omega
  interval_cases b <;> omega

lemma min_m9_2 (a b c d : ℕ) (h : 9 * a + 11 * b + 14 * c + 15 * d = 14) (h0 : c = 0) : False := by
  have h1 : b ≤ 1 := by omega
  have h2 : c ≤ 1 := by omega
  have h3 : d ≤ 0 := by omega
  interval_cases b <;> interval_cases c <;> omega

lemma min_m9_3 (a b c d : ℕ) (h : 9 * a + 11 * b + 14 * c + 15 * d = 15) (h0 : d = 0) : False := by
  have h1 : b ≤ 1 := by omega
  have h2 : c ≤ 1 := by omega
  have h3 : d ≤ 1 := by omega
  interval_cases b <;> interval_cases c <;> interval_cases d <;> omega

lemma enum_m9_29 (a b c d : ℕ) (h : 9 * a + 11 * b + 14 * c + 15 * d = 29) :
    (a = 0 ∧ b = 0 ∧ c = 1 ∧ d = 1) ∨ (c = 0 ∧ d = 0) := by
  have h1 : b ≤ 2 := by omega
  have h2 : c ≤ 2 := by omega
  have h3 : d ≤ 1 := by omega
  interval_cases b <;> interval_cases c <;> interval_cases d <;> omega

lemma enum_m9_33 (a b c d : ℕ) (h : 9 * a + 11 * b + 14 * c + 15 * d = 33) :
    (a = 0 ∧ b = 3 ∧ c = 0 ∧ d = 0) ∨ (b = 0) := by
  have h1 : b ≤ 3 := by omega
  have h2 : c ≤ 2 := by omega
  have h3 : d ≤ 2 := by omega
  interval_cases b <;> interval_cases c <;> interval_cases d <;> omega

lemma enum_m9_36 (a b c d : ℕ) (h : 9 * a + 11 * b + 14 * c + 15 * d = 36) :
    (a = 0 ∧ b = 2 ∧ c = 1 ∧ d = 0) ∨ (b = 0 ∧ c = 0) := by
  have h1 : b ≤ 3 := by omega
  have h2 : c ≤ 2 := by omega
  have h3 : d ≤ 2 := by omega
  interval_cases b <;> interval_cases c <;> interval_cases d <;> omega

lemma enum_m9_37 (a b c d : ℕ) (h : 9 * a + 11 * b + 14 * c + 15 * d = 37) :
    (a = 0 ∧ b = 2 ∧ c = 0 ∧ d = 1) ∨ (b = 0 ∧ d = 0) := by
  have h1 : b ≤ 3 := by omega
  have h2 : c ≤ 2 := by omega
  have h3 : d ≤ 2 := by omega
  interval_cases b <;> interval_cases c <;> interval_cases d <;> omega

lemma enum_m9_39 (a b c d : ℕ) (h : 9 * a + 11 * b + 14 * c + 15 * d = 39) :
    (a = 0 ∧ b = 1 ∧ c = 2 ∧ d = 0) ∨ (b = 0 ∧ c = 0) := by
  have h1 : b ≤ 3 := by omega
  have h2 : c ≤ 2 := by omega
  have h3 : d ≤ 2 := by omega
  interval_cases b <;> interval_cases c <;> interval_cases d <;> omega

lemma enum_m9_41 (a b c d : ℕ) (h : 9 * a + 11 * b + 14 * c + 15 * d = 41) :
    (a = 0 ∧ b = 1 ∧ c = 0 ∧ d = 2) ∨ (b = 0 ∧ d = 0) := by
  have h1 : b ≤ 3 := by omega
  have h2 : c ≤ 2 := by omega
  have h3 : d ≤ 2 := by omega
  interval_cases b <;> interval_cases c <;> interval_cases d <;> omega

lemma enum_m9_42 (a b c d : ℕ) (h : 9 * a + 11 * b + 14 * c + 15 * d = 42) :
    (a = 0 ∧ b = 0 ∧ c = 3 ∧ d = 0) ∨ (c = 0) := by
  have h1 : b ≤ 3 := by omega
  have h2 : c ≤ 3 := by omega
  have h3 : d ≤ 2 := by omega
  interval_cases b <;> interval_cases c <;> interval_cases d <;> omega

lemma enum_m9_45 (a b c d : ℕ) (h : 9 * a + 11 * b + 14 * c + 15 * d = 45) :
    (a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 3) ∨ (d = 0) := by
  have h1 : b ≤ 4 := by omega
  have h2 : c ≤ 3 := by omega
  have h3 : d ≤ 3 := by omega
  interval_cases b <;> interval_cases c <;> interval_cases d <;> omega

theorem num_m9 : IsNumericalOfMult ![9, 11, 14, 15] 9 := by
  refine ⟨?_, ?_, ?_, ⟨0, rfl⟩, ?_⟩
  · intro i; fin_cases i <;> simp
  · intro i; fin_cases i <;> rintro ⟨a, h0, h⟩ <;> simp [phi, Fin.sum_univ_four] at h h0
    · exact min_m9_0 (a 0) (a 1) (a 2) (a 3) (by omega) h0
    · exact min_m9_1 (a 0) (a 1) (a 2) (a 3) (by omega) h0
    · exact min_m9_2 (a 0) (a 1) (a 2) (a 3) (by omega) h0
    · exact min_m9_3 (a 0) (a 1) (a 2) (a 3) (by omega) h0
  · refine ⟨21, fun y hy => ?_⟩
    have hr : y % 9 < 9 := Nat.mod_lt _ (by norm_num)
    interval_cases hm : y % 9
    · exact ⟨![0 + (y - 0) / 9, 0, 0, 0], by simp [phi, Fin.sum_univ_four]; omega⟩
    · exact ⟨![0 + (y - 28) / 9, 0, 2, 0], by simp [phi, Fin.sum_univ_four]; omega⟩
    · exact ⟨![0 + (y - 11) / 9, 1, 0, 0], by simp [phi, Fin.sum_univ_four]; omega⟩
    · exact ⟨![0 + (y - 30) / 9, 0, 0, 2], by simp [phi, Fin.sum_univ_four]; omega⟩
    · exact ⟨![0 + (y - 22) / 9, 2, 0, 0], by simp [phi, Fin.sum_univ_four]; omega⟩
    · exact ⟨![0 + (y - 14) / 9, 0, 1, 0], by simp [phi, Fin.sum_univ_four]; omega⟩
    · exact ⟨![0 + (y - 15) / 9, 0, 0, 1], by simp [phi, Fin.sum_univ_four]; omega⟩
    · exact ⟨![0 + (y - 25) / 9, 1, 1, 0], by simp [phi, Fin.sum_univ_four]; omega⟩
    · exact ⟨![0 + (y - 26) / 9, 1, 0, 1], by simp [phi, Fin.sum_univ_four]; omega⟩
  · intro j; fin_cases j <;> simp

lemma deg_m9_29 (P : Finset ((Fin 4 → ℕ) × (Fin 4 → ℕ))) (hP : IsPresentation ![9, 11, 14, 15] P) : ∃ p ∈ P, phi ![9, 11, 14, 15] p.1 = 29 := by
  have hg : ∀ i, 0 < (![9, 11, 14, 15] : Fin 4 → ℕ) i := by intro i; fin_cases i <;> simp
  obtain ⟨p, hp, hq, -⟩ := need_pair _ hg 29 (fun x => x 2 ≠ 0)
    (by
      intro x y hx hy i hxi hyi
      simp [phi, Fin.sum_univ_four] at hx hy
      have ex := enum_m9_29 (x 0) (x 1) (x 2) (x 3) (by omega)
      have ey := enum_m9_29 (y 0) (y 1) (y 2) (y 3) (by omega)
      fin_cases i <;> simp at hxi hyi ⊢ <;> omega)
    ![0, 0, 1, 1] ![2, 1, 0, 0] (by simp [phi, Fin.sum_univ_four]) (by simp [phi, Fin.sum_univ_four]) (by simp) (by simp) P hP
  exact ⟨p, hp, hq⟩

lemma deg_m9_33 (P : Finset ((Fin 4 → ℕ) × (Fin 4 → ℕ))) (hP : IsPresentation ![9, 11, 14, 15] P) : ∃ p ∈ P, phi ![9, 11, 14, 15] p.1 = 33 := by
  have hg : ∀ i, 0 < (![9, 11, 14, 15] : Fin 4 → ℕ) i := by intro i; fin_cases i <;> simp
  obtain ⟨p, hp, hq, -⟩ := need_pair _ hg 33 (fun x => x 1 ≠ 0)
    (by
      intro x y hx hy i hxi hyi
      simp [phi, Fin.sum_univ_four] at hx hy
      have ex := enum_m9_33 (x 0) (x 1) (x 2) (x 3) (by omega)
      have ey := enum_m9_33 (y 0) (y 1) (y 2) (y 3) (by omega)
      fin_cases i <;> simp at hxi hyi ⊢ <;> omega)
    ![0, 3, 0, 0] ![2, 0, 0, 1] (by simp [phi, Fin.sum_univ_four]) (by simp [phi, Fin.sum_univ_four]) (by simp) (by simp) P hP
  exact ⟨p, hp, hq⟩

lemma deg_m9_36 (P : Finset ((Fin 4 → ℕ) × (Fin 4 → ℕ))) (hP : IsPresentation ![9, 11, 14, 15] P) : ∃ p ∈ P, phi ![9, 11, 14, 15] p.1 = 36 := by
  have hg : ∀ i, 0 < (![9, 11, 14, 15] : Fin 4 → ℕ) i := by intro i; fin_cases i <;> simp
  obtain ⟨p, hp, hq, -⟩ := need_pair _ hg 36 (fun x => x 1 ≠ 0)
    (by
      intro x y hx hy i hxi hyi
      simp [phi, Fin.sum_univ_four] at hx hy
      have ex := enum_m9_36 (x 0) (x 1) (x 2) (x 3) (by omega)
      have ey := enum_m9_36 (y 0) (y 1) (y 2) (y 3) (by omega)
      fin_cases i <;> simp at hxi hyi ⊢ <;> omega)
    ![0, 2, 1, 0] ![4, 0, 0, 0] (by simp [phi, Fin.sum_univ_four]) (by simp [phi, Fin.sum_univ_four]) (by simp) (by simp) P hP
  exact ⟨p, hp, hq⟩

lemma deg_m9_37 (P : Finset ((Fin 4 → ℕ) × (Fin 4 → ℕ))) (hP : IsPresentation ![9, 11, 14, 15] P) : ∃ p ∈ P, phi ![9, 11, 14, 15] p.1 = 37 := by
  have hg : ∀ i, 0 < (![9, 11, 14, 15] : Fin 4 → ℕ) i := by intro i; fin_cases i <;> simp
  obtain ⟨p, hp, hq, -⟩ := need_pair _ hg 37 (fun x => x 1 ≠ 0)
    (by
      intro x y hx hy i hxi hyi
      simp [phi, Fin.sum_univ_four] at hx hy
      have ex := enum_m9_37 (x 0) (x 1) (x 2) (x 3) (by omega)
      have ey := enum_m9_37 (y 0) (y 1) (y 2) (y 3) (by omega)
      fin_cases i <;> simp at hxi hyi ⊢ <;> omega)
    ![0, 2, 0, 1] ![1, 0, 2, 0] (by simp [phi, Fin.sum_univ_four]) (by simp [phi, Fin.sum_univ_four]) (by simp) (by simp) P hP
  exact ⟨p, hp, hq⟩

lemma deg_m9_39 (P : Finset ((Fin 4 → ℕ) × (Fin 4 → ℕ))) (hP : IsPresentation ![9, 11, 14, 15] P) : ∃ p ∈ P, phi ![9, 11, 14, 15] p.1 = 39 := by
  have hg : ∀ i, 0 < (![9, 11, 14, 15] : Fin 4 → ℕ) i := by intro i; fin_cases i <;> simp
  obtain ⟨p, hp, hq, -⟩ := need_pair _ hg 39 (fun x => x 1 ≠ 0)
    (by
      intro x y hx hy i hxi hyi
      simp [phi, Fin.sum_univ_four] at hx hy
      have ex := enum_m9_39 (x 0) (x 1) (x 2) (x 3) (by omega)
      have ey := enum_m9_39 (y 0) (y 1) (y 2) (y 3) (by omega)
      fin_cases i <;> simp at hxi hyi ⊢ <;> omega)
    ![0, 1, 2, 0] ![1, 0, 0, 2] (by simp [phi, Fin.sum_univ_four]) (by simp [phi, Fin.sum_univ_four]) (by simp) (by simp) P hP
  exact ⟨p, hp, hq⟩

lemma deg_m9_41 (P : Finset ((Fin 4 → ℕ) × (Fin 4 → ℕ))) (hP : IsPresentation ![9, 11, 14, 15] P) : ∃ p ∈ P, phi ![9, 11, 14, 15] p.1 = 41 := by
  have hg : ∀ i, 0 < (![9, 11, 14, 15] : Fin 4 → ℕ) i := by intro i; fin_cases i <;> simp
  obtain ⟨p, hp, hq, -⟩ := need_pair _ hg 41 (fun x => x 1 ≠ 0)
    (by
      intro x y hx hy i hxi hyi
      simp [phi, Fin.sum_univ_four] at hx hy
      have ex := enum_m9_41 (x 0) (x 1) (x 2) (x 3) (by omega)
      have ey := enum_m9_41 (y 0) (y 1) (y 2) (y 3) (by omega)
      fin_cases i <;> simp at hxi hyi ⊢ <;> omega)
    ![0, 1, 0, 2] ![3, 0, 1, 0] (by simp [phi, Fin.sum_univ_four]) (by simp [phi, Fin.sum_univ_four]) (by simp) (by simp) P hP
  exact ⟨p, hp, hq⟩

lemma deg_m9_42 (P : Finset ((Fin 4 → ℕ) × (Fin 4 → ℕ))) (hP : IsPresentation ![9, 11, 14, 15] P) : ∃ p ∈ P, phi ![9, 11, 14, 15] p.1 = 42 := by
  have hg : ∀ i, 0 < (![9, 11, 14, 15] : Fin 4 → ℕ) i := by intro i; fin_cases i <;> simp
  obtain ⟨p, hp, hq, -⟩ := need_pair _ hg 42 (fun x => x 2 ≠ 0)
    (by
      intro x y hx hy i hxi hyi
      simp [phi, Fin.sum_univ_four] at hx hy
      have ex := enum_m9_42 (x 0) (x 1) (x 2) (x 3) (by omega)
      have ey := enum_m9_42 (y 0) (y 1) (y 2) (y 3) (by omega)
      fin_cases i <;> simp at hxi hyi ⊢ <;> omega)
    ![0, 0, 3, 0] ![1, 3, 0, 0] (by simp [phi, Fin.sum_univ_four]) (by simp [phi, Fin.sum_univ_four]) (by simp) (by simp) P hP
  exact ⟨p, hp, hq⟩

lemma deg_m9_45 (P : Finset ((Fin 4 → ℕ) × (Fin 4 → ℕ))) (hP : IsPresentation ![9, 11, 14, 15] P) : ∃ p ∈ P, phi ![9, 11, 14, 15] p.1 = 45 := by
  have hg : ∀ i, 0 < (![9, 11, 14, 15] : Fin 4 → ℕ) i := by intro i; fin_cases i <;> simp
  obtain ⟨p, hp, hq, -⟩ := need_pair _ hg 45 (fun x => x 3 ≠ 0)
    (by
      intro x y hx hy i hxi hyi
      simp [phi, Fin.sum_univ_four] at hx hy
      have ex := enum_m9_45 (x 0) (x 1) (x 2) (x 3) (by omega)
      have ey := enum_m9_45 (y 0) (y 1) (y 2) (y 3) (by omega)
      fin_cases i <;> simp at hxi hyi ⊢ <;> omega)
    ![0, 0, 0, 3] ![1, 2, 1, 0] (by simp [phi, Fin.sum_univ_four]) (by simp [phi, Fin.sum_univ_four]) (by simp) (by simp) P hP
  exact ⟨p, hp, hq⟩

theorem lbP_m9 (P : Finset ((Fin 4 → ℕ) × (Fin 4 → ℕ))) (hP : IsPresentation ![9, 11, 14, 15] P) : bound 9 ≤ P.card := by
  have hb : bound 9 = 8 := by
    simp only [bound]; rw [show 4 * 9 = 6 * 6 + 0 from rfl, Nat.sqrt_add_eq 6 (by norm_num)]
  rw [hb]
  obtain ⟨p0, hp0, hq0⟩ := deg_m9_29 P hP
  obtain ⟨p1, hp1, hq1⟩ := deg_m9_33 P hP
  obtain ⟨p2, hp2, hq2⟩ := deg_m9_36 P hP
  obtain ⟨p3, hp3, hq3⟩ := deg_m9_37 P hP
  obtain ⟨p4, hp4, hq4⟩ := deg_m9_39 P hP
  obtain ⟨p5, hp5, hq5⟩ := deg_m9_41 P hP
  obtain ⟨p6, hp6, hq6⟩ := deg_m9_42 P hP
  obtain ⟨p7, hp7, hq7⟩ := deg_m9_45 P hP
  have hsub : ({29, 33, 36, 37, 39, 41, 42, 45} : Finset ℕ) ⊆ P.image (fun p => phi ![9, 11, 14, 15] p.1) := by
    intro d hd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Finset.mem_image.mpr ⟨p0, hp0, hq0⟩
    · exact Finset.mem_image.mpr ⟨p1, hp1, hq1⟩
    · exact Finset.mem_image.mpr ⟨p2, hp2, hq2⟩
    · exact Finset.mem_image.mpr ⟨p3, hp3, hq3⟩
    · exact Finset.mem_image.mpr ⟨p4, hp4, hq4⟩
    · exact Finset.mem_image.mpr ⟨p5, hp5, hq5⟩
    · exact Finset.mem_image.mpr ⟨p6, hp6, hq6⟩
    · exact Finset.mem_image.mpr ⟨p7, hp7, hq7⟩
  calc 8 = ({29, 33, 36, 37, 39, 41, 42, 45} : Finset ℕ).card := by rfl
    _ ≤ _ := Finset.card_le_card hsub
    _ ≤ P.card := Finset.card_image_le

theorem lb_m9 : ∃ g, IsNumericalOfMult g 9 ∧ ∀ P : Finset ((Fin 4 → ℕ) × (Fin 4 → ℕ)), IsPresentation g P → bound 9 ≤ P.card :=
  ⟨_, num_m9, lbP_m9⟩

theorem lower_small : ∀ m : ℕ, 4 ≤ m → m ≤ 9 → ∃ g, IsNumericalOfMult g m ∧
    ∀ P : Finset ((Fin 4 → ℕ) × (Fin 4 → ℕ)), IsPresentation g P → bound m ≤ P.card := by
  intro m h4 h9
  interval_cases m
  · exact lb_m4
  · exact lb_m5
  · exact lb_m6
  · exact lb_m7
  · exact lb_m8
  · exact lb_m9

end SmallMLower

/-- `R(3,m) = ⌊2 + 2√m⌋` for `4 ≤ m ≤ 9`. -/
theorem BR.solution : Boundless.Problems.Curated.FourGeneratedSemigroupRelations.SmallM := by
  intro m h4 h9
  exact ⟨fun g hg => SmallMUpper.upper_small m h4 h9 g hg, SmallMLower.lower_small m h4 h9⟩
