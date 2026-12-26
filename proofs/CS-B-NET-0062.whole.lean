import Boundless.Problems.Curated.KnodelGraphDiameterBound
import Mathlib.Tactic

-- ===== Walks =====

namespace KnodelOP
open Boundless.Problems.Curated.KnodelGraphDiameterBound

/-- offset `2^k - 1` as an integer -/
def off (k : ℕ) : ℤ := 2 ^ k - 1

/-- reduce an integer position into `Fin m` -/
def toFin (m : ℕ) (hm : 0 < m) (z : ℤ) : Fin m :=
  ⟨(z % (m : ℤ)).toNat, by
    have h1 : 0 ≤ z % (m : ℤ) := Int.emod_nonneg _ (by omega)
    have h2 : z % (m : ℤ) < m := Int.emod_lt_of_pos _ (by omega)
    omega⟩

lemma toFin_val_cast (m : ℕ) (hm : 0 < m) (z : ℤ) :
    ((toFin m hm z).val : ℤ) = z % (m : ℤ) := by
  have h1 : 0 ≤ z % (m : ℤ) := Int.emod_nonneg _ (by omega)
  simp [toFin, Int.toNat_of_nonneg h1]

lemma toFin_eq (m : ℕ) (hm : 0 < m) (z : ℤ) (b : Fin m) (h : z % (m : ℤ) = b.val) :
    toFin m hm z = b := by
  apply Fin.ext
  have := toFin_val_cast m hm z
  omega

lemma toFin_self (m : ℕ) (hm : 0 < m) (a : Fin m) : toFin m hm (a.val : ℤ) = a := by
  apply toFin_eq
  exact Int.emod_eq_of_lt (by omega) (by omega)

lemma adj_ft (m Δ : ℕ) (hm : 0 < m) (z : ℤ) (k : ℕ) (hk : k < Δ) :
    knodelAdj m Δ (false, toFin m hm z) (true, toFin m hm (z + off k)) := by
  left
  refine ⟨rfl, rfl, ⟨k, hk⟩, ?_⟩
  have hp : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  have key : (((toFin m hm (z + off k)).val : ℕ) : ℤ) =
      ((((toFin m hm z).val + (2 ^ k - 1)) % m : ℕ) : ℤ) := by
    rw [toFin_val_cast]
    push_cast [Nat.cast_sub hp]
    rw [toFin_val_cast, Int.emod_add_emod]
    simp [off]
  exact_mod_cast key

lemma adj_tf (m Δ : ℕ) (hm : 0 < m) (z : ℤ) (k : ℕ) (hk : k < Δ) :
    knodelAdj m Δ (true, toFin m hm z) (false, toFin m hm (z - off k)) := by
  right
  refine ⟨rfl, rfl, ⟨k, hk⟩, ?_⟩
  have hp : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  have key : (((toFin m hm z).val : ℕ) : ℤ) =
      ((((toFin m hm (z - off k)).val + (2 ^ k - 1)) % m : ℕ) : ℤ) := by
    rw [toFin_val_cast]
    push_cast [Nat.cast_sub hp]
    rw [toFin_val_cast, Int.emod_add_emod]
    simp [off]
  exact_mod_cast key

/-- the walk generated from a start side, a start position and a list of exponents -/
def gw (m : ℕ) (hm : 0 < m) : Bool → ℤ → List ℕ → List (Bool × Fin m)
  | s, z, [] => [(s, toFin m hm z)]
  | s, z, k :: ks => (s, toFin m hm z) :: gw m hm (!s) (if s then z - off k else z + off k) ks

/-- signed displacement of an exponent list -/
def ssum : Bool → List ℕ → ℤ
  | _, [] => 0
  | s, k :: ks => (if s then -off k else off k) + ssum (!s) ks

/-- final side -/
def fs : Bool → List ℕ → Bool
  | s, [] => s
  | s, _ :: ks => fs (!s) ks

lemma gw_length (m : ℕ) (hm : 0 < m) (s : Bool) (z : ℤ) (ks : List ℕ) :
    (gw m hm s z ks).length = ks.length + 1 := by
  induction ks generalizing s z with
  | nil => simp [gw]
  | cons k ks ih => simp [gw, ih]

lemma gw_head (m : ℕ) (hm : 0 < m) (s : Bool) (z : ℤ) (ks : List ℕ) :
    (gw m hm s z ks).head? = some (s, toFin m hm z) := by
  cases ks <;> simp [gw]

lemma gw_last (m : ℕ) (hm : 0 < m) (s : Bool) (z : ℤ) (ks : List ℕ) :
    (gw m hm s z ks).getLast? = some (fs s ks, toFin m hm (z + ssum s ks)) := by
  induction ks generalizing s z with
  | nil => simp [gw, fs, ssum]
  | cons k ks ih =>
    have hne : gw m hm (!s) (if s then z - off k else z + off k) ks ≠ [] := by
      intro h
      have := congrArg List.length h
      rw [gw_length] at this
      simp at this
    simp only [gw]
    rw [List.getLast?_cons, ih]
    simp only [Option.getD_some, fs, ssum]
    congr 2
    cases s <;> simp <;> ring_nf

lemma gw_walk (m Δ : ℕ) (hm : 0 < m) (s : Bool) (z : ℤ) (ks : List ℕ)
    (hk : ∀ k ∈ ks, k < Δ) : IsWalk (knodelAdj m Δ) (gw m hm s z ks) := by
  induction ks generalizing s z with
  | nil => simp [gw, IsWalk]
  | cons k ks ih =>
    have hk0 : k < Δ := hk k (by simp)
    have hks : ∀ j ∈ ks, j < Δ := fun j hj => hk j (by simp [hj])
    cases ks with
    | nil =>
      cases s
      · simp only [gw, IsWalk, and_true]
        simpa using adj_ft m Δ hm z k hk0
      · simp only [gw, IsWalk, and_true]
        simpa using adj_tf m Δ hm z k hk0
    | cons k' ks' =>
      have ih' := ih (!s) (if s then z - off k else z + off k) hks
      simp only [gw] at ih' ⊢
      refine ⟨?_, ih'⟩
      cases s
      · simpa using adj_ft m Δ hm z k hk0
      · simpa using adj_tf m Δ hm z k hk0

/-- Main bridge: an exponent list with the right side parity and displacement gives a walk. -/
theorem walk_of_list (m Δ L : ℕ) (hm : 0 < m) (x y : Bool × Fin m) (ks : List ℕ)
    (hk : ∀ k ∈ ks, k < Δ) (hlen : ks.length ≤ L) (hside : fs x.1 ks = y.1)
    (hpos : ((x.2.val : ℤ) + ssum x.1 ks) % (m : ℤ) = y.2.val) :
    HasWalkWithin (knodelAdj m Δ) x y L := by
  refine ⟨gw m hm x.1 (x.2.val : ℤ) ks, gw_walk m Δ hm _ _ ks hk, ?_, ?_, ?_⟩
  · rw [gw_head, toFin_self]
  · rw [gw_last, hside, toFin_eq m hm _ y.2 hpos]
  · rw [gw_length]; omega

lemma ssum_append (s : Bool) (l1 l2 : List ℕ) :
    ssum s (l1 ++ l2) = ssum s l1 + ssum (fs s l1) l2 := by
  induction l1 generalizing s with
  | nil => simp [ssum, fs]
  | cons k ks ih => simp only [List.cons_append, ssum, fs, ih]; ring_nf

lemma fs_append (s : Bool) (l1 l2 : List ℕ) : fs s (l1 ++ l2) = fs (fs s l1) l2 := by
  induction l1 generalizing s with
  | nil => simp [fs]
  | cons k ks ih => simp only [List.cons_append, fs, ih]

end KnodelOP

-- ===== SL =====

/-! Selection lemma (SL) for the Knödel diameter proof.
Indices `j < L`; even indices are A (ones-runs), odd indices are B (zero-gaps).
Choosing an even index `j` saves `1` on side A and costs `w j` on side B, and symmetrically. -/

namespace KnodelOP
open Finset

def lam (L : ℕ) (w : ℕ → ℕ) : ℤ := (L : ℤ) - ∑ j ∈ range L, (w j : ℤ)

def cA (w : ℕ → ℕ) (j : ℕ) : ℤ := if j % 2 = 0 then 1 else -(w j : ℤ)
def cB (w : ℕ → ℕ) (j : ℕ) : ℤ := if j % 2 = 0 then -(w j : ℤ) else 1

def sA (w : ℕ → ℕ) (S : Finset ℕ) : ℤ := ∑ j ∈ S, cA w j
def sB (w : ℕ → ℕ) (S : Finset ℕ) : ℤ := ∑ j ∈ S, cB w j

def Good (L : ℕ) (S : Finset ℕ) : Prop := S ⊆ range L ∧ ∀ j ∈ S, j + 1 ∉ S

/-! ### Abstract choice of four sub-blocks -/

lemma sum_const_on {s : Finset ℕ} {f : ℕ → ℤ} {c : ℤ} (h : ∀ j ∈ s, f j = c) :
    ∑ j ∈ s, f j = s.card * c := by
  rw [Finset.sum_congr rfl h]; simp

lemma pick4 (X Y Z V : Finset ℕ) (f g : ℕ → ℤ) (u v : ℕ)
    (hX : ∀ j ∈ X, f j = 1 ∧ g j = 0) (hY : ∀ j ∈ Y, f j = 1 ∧ g j = -1)
    (hZ : ∀ j ∈ Z, f j = 0 ∧ g j = 1) (hV : ∀ j ∈ V, f j = -1 ∧ g j = 1)
    (dXY : Disjoint X Y) (dXZ : Disjoint X Z) (dXV : Disjoint X V)
    (dYZ : Disjoint Y Z) (dYV : Disjoint Y V) (dZV : Disjoint Z V)
    (h1 : u + v ≤ X.card + Z.card) (h2 : u ≤ X.card + Y.card) (h3 : v ≤ Z.card + V.card) :
    ∃ T : Finset ℕ, T ⊆ X ∪ Y ∪ Z ∪ V ∧ ∑ j ∈ T, f j = u ∧ ∑ j ∈ T, g j = v := by
  obtain ⟨x0, y1, z0, v1, hx, hy, hz, hv, e1, e2⟩ : ∃ x0 y1 z0 v1 : ℕ, x0 ≤ X.card ∧
      y1 ≤ Y.card ∧ z0 ≤ Z.card ∧ v1 ≤ V.card ∧
      (x0 : ℤ) + y1 - v1 = u ∧ (z0 : ℤ) + v1 - y1 = v := by
    by_cases hb : v ≤ Z.card
    · by_cases ha : u ≤ X.card
      · exact ⟨u, 0, v, 0, ha, by omega, hb, by omega, by push_cast; ring, by push_cast; ring⟩
      · refine ⟨X.card, u - X.card, v + (u - X.card), 0, le_refl _, by omega, by omega,
          by omega, ?_, ?_⟩ <;> push_cast [Nat.cast_sub (show X.card ≤ u by omega)] <;> ring
    · refine ⟨u + (v - Z.card), 0, Z.card, v - Z.card, by omega, by omega, le_refl _,
        by omega, ?_, ?_⟩ <;> push_cast [Nat.cast_sub (show Z.card ≤ v by omega)] <;> ring
  obtain ⟨X', hX', cX⟩ := Finset.exists_subset_card_eq hx
  obtain ⟨Y', hY', cY⟩ := Finset.exists_subset_card_eq hy
  obtain ⟨Z', hZ', cZ⟩ := Finset.exists_subset_card_eq hz
  obtain ⟨V', hV', cV⟩ := Finset.exists_subset_card_eq hv
  have d1 : Disjoint X' Y' := Disjoint.mono hX' hY' dXY
  have d2 : Disjoint X' Z' := Disjoint.mono hX' hZ' dXZ
  have d3 : Disjoint X' V' := Disjoint.mono hX' hV' dXV
  have d4 : Disjoint Y' Z' := Disjoint.mono hY' hZ' dYZ
  have d5 : Disjoint Y' V' := Disjoint.mono hY' hV' dYV
  have d6 : Disjoint Z' V' := Disjoint.mono hZ' hV' dZV
  have dA : Disjoint (X' ∪ Y') Z' := Finset.disjoint_union_left.2 ⟨d2, d4⟩
  have dB : Disjoint (X' ∪ Y' ∪ Z') V' :=
    Finset.disjoint_union_left.2 ⟨Finset.disjoint_union_left.2 ⟨d3, d5⟩, d6⟩
  refine ⟨X' ∪ Y' ∪ Z' ∪ V', ?_, ?_, ?_⟩
  · intro j hj
    simp only [Finset.mem_union] at hj ⊢
    rcases hj with ((h | h) | h) | h
    · exact Or.inl (Or.inl (Or.inl (hX' h)))
    · exact Or.inl (Or.inl (Or.inr (hY' h)))
    · exact Or.inl (Or.inr (hZ' h))
    · exact Or.inr (hV' h)
  · rw [Finset.sum_union dB, Finset.sum_union dA, Finset.sum_union d1,
      sum_const_on (fun j hj => (hX j (hX' hj)).1), sum_const_on (fun j hj => (hY j (hY' hj)).1),
      sum_const_on (fun j hj => (hZ j (hZ' hj)).1), sum_const_on (fun j hj => (hV j (hV' hj)).1),
      cX, cY, cZ, cV]
    linarith
  · rw [Finset.sum_union dB, Finset.sum_union dA, Finset.sum_union d1,
      sum_const_on (fun j hj => (hX j (hX' hj)).2), sum_const_on (fun j hj => (hY j (hY' hj)).2),
      sum_const_on (fun j hj => (hZ j (hZ' hj)).2), sum_const_on (fun j hj => (hV j (hV' hj)).2),
      cX, cY, cZ, cV]
    linarith

/-! ### Orientation lemma: left block of parity `b`, right block of the other parity -/

def blkL (L s b : ℕ) (w : ℕ → ℕ) (wt : ℕ) : Finset ℕ :=
  (range L).filter (fun j => j < s ∧ j % 2 = b ∧ w j = wt)
def blkR (L s b : ℕ) (w : ℕ → ℕ) (wt : ℕ) : Finset ℕ :=
  (range L).filter (fun j => s < j ∧ j % 2 ≠ b ∧ w j = wt)

lemma mem_blkL {L s b : ℕ} {w : ℕ → ℕ} {wt j : ℕ} :
    j ∈ blkL L s b w wt ↔ j < L ∧ j < s ∧ j % 2 = b ∧ w j = wt := by
  simp [blkL]
lemma mem_blkR {L s b : ℕ} {w : ℕ → ℕ} {wt j : ℕ} :
    j ∈ blkR L s b w wt ↔ j < L ∧ s < j ∧ j % 2 ≠ b ∧ w j = wt := by
  simp [blkR]

lemma orient (L s b : ℕ) (hb : b < 2) (w : ℕ → ℕ) (u v : ℕ)
    (h1 : u + v ≤ (blkL L s b w 0).card + (blkR L s b w 0).card)
    (h2 : u ≤ (blkL L s b w 0).card + (blkL L s b w 1).card)
    (h3 : v ≤ (blkR L s b w 0).card + (blkR L s b w 1).card) :
    ∃ S, Good L S ∧ (if b = 0 then (sA w S = u ∧ sB w S = v) else (sB w S = u ∧ sA w S = v)) := by
  set X := blkL L s b w 0 with hXd
  set Y := blkL L s b w 1 with hYd
  set Z := blkR L s b w 0 with hZd
  set V := blkR L s b w 1 with hVd
  let f : ℕ → ℤ := if b = 0 then cA w else cB w
  let g : ℕ → ℤ := if b = 0 then cB w else cA w
  have hX : ∀ j ∈ X, f j = 1 ∧ g j = 0 := by
    intro j hj
    rw [hXd, mem_blkL] at hj
    obtain ⟨_, _, hp, hw⟩ := hj
    by_cases hb0 : b = 0
    · subst hb0; simp [f, g, cA, cB, hw, hp]
    · have : j % 2 = 1 := by omega
      simp [f, g, cA, cB, hw, hb0, this]
  have hY : ∀ j ∈ Y, f j = 1 ∧ g j = -1 := by
    intro j hj
    rw [hYd, mem_blkL] at hj
    obtain ⟨_, _, hp, hw⟩ := hj
    by_cases hb0 : b = 0
    · subst hb0; simp [f, g, cA, cB, hw, hp]
    · have : j % 2 = 1 := by omega
      simp [f, g, cA, cB, hw, hb0, this]
  have hZ : ∀ j ∈ Z, f j = 0 ∧ g j = 1 := by
    intro j hj
    rw [hZd, mem_blkR] at hj
    obtain ⟨_, _, hp, hw⟩ := hj
    by_cases hb0 : b = 0
    · subst hb0
      have : j % 2 = 1 := by omega
      simp [f, g, cA, cB, hw, this]
    · have : j % 2 = 0 := by omega
      simp [f, g, cA, cB, hw, hb0, this]
  have hV : ∀ j ∈ V, f j = -1 ∧ g j = 1 := by
    intro j hj
    rw [hVd, mem_blkR] at hj
    obtain ⟨_, _, hp, hw⟩ := hj
    by_cases hb0 : b = 0
    · subst hb0
      have : j % 2 = 1 := by omega
      simp [f, g, cA, cB, hw, this]
    · have : j % 2 = 0 := by omega
      simp [f, g, cA, cB, hw, hb0, this]
  have dXY : Disjoint X Y := by
    rw [Finset.disjoint_left]; intro j h1 h2; rw [hXd, mem_blkL] at h1; rw [hYd, mem_blkL] at h2
    omega
  have dXZ : Disjoint X Z := by
    rw [Finset.disjoint_left]; intro j h1 h2; rw [hXd, mem_blkL] at h1; rw [hZd, mem_blkR] at h2
    omega
  have dXV : Disjoint X V := by
    rw [Finset.disjoint_left]; intro j h1 h2; rw [hXd, mem_blkL] at h1; rw [hVd, mem_blkR] at h2
    omega
  have dYZ : Disjoint Y Z := by
    rw [Finset.disjoint_left]; intro j h1 h2; rw [hYd, mem_blkL] at h1; rw [hZd, mem_blkR] at h2
    omega
  have dYV : Disjoint Y V := by
    rw [Finset.disjoint_left]; intro j h1 h2; rw [hYd, mem_blkL] at h1; rw [hVd, mem_blkR] at h2
    omega
  have dZV : Disjoint Z V := by
    rw [Finset.disjoint_left]; intro j h1 h2; rw [hZd, mem_blkR] at h1; rw [hVd, mem_blkR] at h2
    omega
  obtain ⟨T, hT, hf, hg⟩ := pick4 X Y Z V f g u v hX hY hZ hV dXY dXZ dXV dYZ dYV dZV h1 h2 h3
  have hmem : ∀ j ∈ T, j < L ∧ ((j < s ∧ j % 2 = b) ∨ (s < j ∧ j % 2 ≠ b)) := by
    intro j hj
    have := hT hj
    simp only [Finset.mem_union] at this
    rcases this with ((h | h) | h) | h
    · rw [hXd, mem_blkL] at h; omega
    · rw [hYd, mem_blkL] at h; omega
    · rw [hZd, mem_blkR] at h; omega
    · rw [hVd, mem_blkR] at h; omega
  refine ⟨T, ⟨fun j hj => Finset.mem_range.2 (hmem j hj).1, ?_⟩, ?_⟩
  · intro j hj hj1
    have a := hmem j hj
    have c := hmem (j + 1) hj1
    omega
  · by_cases hb0 : b = 0
    · subst hb0
      simp only [f, g, ↓reduceIte] at hf hg ⊢
      exact ⟨hf, hg⟩
    · simp only [hb0, f, g, ↓reduceIte] at hf hg ⊢
      exact ⟨hf, hg⟩

/-! ### Counting helpers -/

lemma card_ge_of_image {s : Finset ℕ} {r : ℕ} (φ : ℕ → ℕ) (hφ : Function.Injective φ)
    (h : ∀ i < r, φ i ∈ s) : r ≤ s.card := by
  have hsub : (range r).image φ ⊆ s := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hx
    exact h i (Finset.mem_range.1 hi)
  have := Finset.card_le_card hsub
  rwa [Finset.card_image_of_injective _ hφ, Finset.card_range] at this

def aff (c i : ℕ) : ℕ := c + 2 * i

lemma aff_inj (c : ℕ) : Function.Injective (aff c) := by
  intro a b h; unfold aff at h; omega

/-- with all weights ≤ 1 the free and weight-one parts cover the parity block on the left -/
lemma left_count (L s b : ℕ) (w : ℕ → ℕ) (hw : ∀ j < L, w j ≤ 1) (r c : ℕ)
    (h : ∀ i < r, c + 2 * i < L ∧ c + 2 * i < s ∧ (c + 2 * i) % 2 = b) :
    r ≤ (blkL L s b w 0).card + (blkL L s b w 1).card := by
  have h1 : r ≤ ((range L).filter (fun j => j < s ∧ j % 2 = b)).card :=
    card_ge_of_image (aff c) (aff_inj c) (fun i hi => by
      have := h i hi
      simp only [aff, Finset.mem_filter, Finset.mem_range]; exact ⟨this.1, this.2⟩)
  have h2 : (range L).filter (fun j => j < s ∧ j % 2 = b) ⊆ blkL L s b w 0 ∪ blkL L s b w 1 := by
    intro j hj
    simp only [Finset.mem_filter, Finset.mem_range] at hj
    have := hw j hj.1
    rw [Finset.mem_union, mem_blkL, mem_blkL]
    omega
  exact h1.trans ((Finset.card_le_card h2).trans (Finset.card_union_le _ _))

lemma right_count (L s b : ℕ) (w : ℕ → ℕ) (hw : ∀ j < L, w j ≤ 1) (r c : ℕ)
    (h : ∀ i < r, c + 2 * i < L ∧ s < c + 2 * i ∧ (c + 2 * i) % 2 ≠ b) :
    r ≤ (blkR L s b w 0).card + (blkR L s b w 1).card := by
  have h1 : r ≤ ((range L).filter (fun j => s < j ∧ j % 2 ≠ b)).card :=
    card_ge_of_image (aff c) (aff_inj c) (fun i hi => by
      have := h i hi
      simp only [aff, Finset.mem_filter, Finset.mem_range]; exact ⟨this.1, this.2⟩)
  have h2 : (range L).filter (fun j => s < j ∧ j % 2 ≠ b) ⊆ blkR L s b w 0 ∪ blkR L s b w 1 := by
    intro j hj
    simp only [Finset.mem_filter, Finset.mem_range] at hj
    have := hw j hj.1
    rw [Finset.mem_union, mem_blkR, mem_blkR]
    omega
  exact h1.trans ((Finset.card_le_card h2).trans (Finset.card_union_le _ _))

/-- the four free blocks plus the split index cover all free indices -/
lemma free_split (L s : ℕ) (w : ℕ → ℕ) :
    ((range L).filter (fun j => w j = 0)).card ≤
      (blkL L s 0 w 0).card + (blkR L s 0 w 0).card +
      ((blkL L s 1 w 0).card + (blkR L s 1 w 0).card) + 1 := by
  have hsub : (range L).filter (fun j => w j = 0) ⊆
      blkL L s 0 w 0 ∪ blkR L s 0 w 0 ∪ (blkL L s 1 w 0 ∪ blkR L s 1 w 0) ∪ {s} := by
    intro j hj
    simp only [Finset.mem_filter, Finset.mem_range] at hj
    simp only [Finset.mem_union, mem_blkL, mem_blkR, Finset.mem_singleton]
    omega
  refine (Finset.card_le_card hsub).trans ?_
  refine (Finset.card_union_le _ _).trans ?_
  rw [Finset.card_singleton]
  have a := Finset.card_union_le (blkL L s 0 w 0 ∪ blkR L s 0 w 0) (blkL L s 1 w 0 ∪ blkR L s 1 w 0)
  have b := Finset.card_union_le (blkL L s 0 w 0) (blkR L s 0 w 0)
  have c := Finset.card_union_le (blkL L s 1 w 0) (blkR L s 1 w 0)
  omega

lemma lam_le_free (L : ℕ) (w : ℕ → ℕ) :
    lam L w ≤ (((range L).filter (fun j => w j = 0)).card : ℤ) := by
  unfold lam
  rw [Finset.card_filter]
  push_cast
  have : ∀ j ∈ range L, (1 : ℤ) ≤ (if w j = 0 then 1 else 0) + (w j : ℤ) := by
    intro j _; split_ifs with h <;> omega
  have := Finset.sum_le_sum this
  rw [Finset.sum_add_distrib] at this
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at this
  linarith

lemma free_le_L (L : ℕ) (w : ℕ → ℕ) : ((range L).filter (fun j => w j = 0)).card ≤ L := by
  have := Finset.card_filter_le (range L) (fun j => w j = 0)
  rwa [Finset.card_range] at this

lemma all_free (L : ℕ) (w : ℕ → ℕ) (h : L ≤ ((range L).filter (fun j => w j = 0)).card) :
    ∀ j < L, w j = 0 := by
  intro j hj
  by_contra hne
  have hsub : (range L).filter (fun j => w j = 0) ⊆ (range L).erase j := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_range] at hi
    simp only [Finset.mem_erase, Finset.mem_range]
    exact ⟨fun hij => hne (hij ▸ hi.2), hi.1⟩
  have := Finset.card_le_card hsub
  rw [Finset.card_erase_of_mem (Finset.mem_range.2 hj), Finset.card_range] at this
  omega

/-! ### Base cases (all weights ≤ 1) -/

theorem SL_sym_base (L : ℕ) (w : ℕ → ℕ) (r : ℕ) (hL : L % 2 = 1)
    (hw : ∀ j < L, w j ≤ 1) (hlam : 4 * (r : ℤ) ≤ lam L w) :
    ∃ S, Good L S ∧ sA w S = r ∧ sB w S = r := by
  have hF := lam_le_free L w
  have hFL := free_le_L L w
  have hsplit := free_split L (2 * r) w
  have hL4 : 4 * r + 1 ≤ L := by omega
  have l0 := left_count L (2 * r) 0 w hw r 0 (fun i hi => by omega)
  have r0 := right_count L (2 * r) 0 w hw r (2 * r + 1) (fun i hi => by omega)
  have l1 := left_count L (2 * r) 1 w hw r 1 (fun i hi => by omega)
  have r1 := right_count L (2 * r) 1 w hw r (2 * r + 2) (fun i hi => by omega)
  by_cases hc : r + r ≤ (blkL L (2 * r) 0 w 0).card + (blkR L (2 * r) 0 w 0).card
  · obtain ⟨S, hS, h⟩ := orient L (2 * r) 0 (by norm_num) w r r hc l0 r0
    simp only [↓reduceIte] at h
    exact ⟨S, hS, h.1, h.2⟩
  · have hc' : r + r ≤ (blkL L (2 * r) 1 w 0).card + (blkR L (2 * r) 1 w 0).card := by omega
    obtain ⟨S, hS, h⟩ := orient L (2 * r) 1 (by norm_num) w r r hc' l1 r1
    simp only [one_ne_zero, ↓reduceIte] at h
    exact ⟨S, hS, h.2, h.1⟩

theorem SL_asym_base (L : ℕ) (w : ℕ → ℕ) (r : ℕ) (hL : L % 2 = 0)
    (hw : ∀ j < L, w j ≤ 1) (hlam : 4 * (r : ℤ) + 2 ≤ lam L w) :
    ∃ S, Good L S ∧ sA w S = r + 1 ∧ sB w S = r := by
  have hF := lam_le_free L w
  have hFL := free_le_L L w
  have hsplit := free_split L (2 * r + 1) w
  have hL4 : 4 * r + 2 ≤ L := by omega
  rcases Nat.eq_or_lt_of_le hL4 with hEq | hLt
  · -- all indices free
    have hall := all_free L w (by omega)
    have hw0 : ∀ j < L, w j ≤ 1 := fun j hj => by rw [hall j hj]; omega
    have x0 : r + 1 ≤ (blkL L (2 * r + 1) 0 w 0).card :=
      card_ge_of_image (aff 0) (aff_inj 0) (fun i hi => by
        simp only [aff]; rw [mem_blkL]; refine ⟨by omega, by omega, by omega, hall _ (by omega)⟩)
    have z0 : r ≤ (blkR L (2 * r + 1) 0 w 0).card :=
      card_ge_of_image (aff (2 * r + 3)) (aff_inj _)
        (fun i hi => by
          simp only [aff]; rw [mem_blkR]; refine ⟨by omega, by omega, by omega, hall _ (by omega)⟩)
    obtain ⟨S, hS, h⟩ := orient L (2 * r + 1) 0 (by norm_num) w (r + 1) r (by omega)
      (by omega) (by omega)
    simp only [↓reduceIte] at h
    exact ⟨S, hS, by rw [h.1]; push_cast; ring, h.2⟩
  · have hL5 : 4 * r + 4 ≤ L := by omega
    have l0 := left_count L (2 * r + 1) 0 w hw (r + 1) 0 (fun i hi => by omega)
    have r0 := right_count L (2 * r + 1) 0 w hw r (2 * r + 3) (fun i hi => by omega)
    have l1 := left_count L (2 * r + 1) 1 w hw r 1 (fun i hi => by omega)
    have r1 := right_count L (2 * r + 1) 1 w hw (r + 1) (2 * r + 2) (fun i hi => by omega)
    by_cases hc : (r + 1) + r ≤ (blkL L (2 * r + 1) 0 w 0).card + (blkR L (2 * r + 1) 0 w 0).card
    · obtain ⟨S, hS, h⟩ := orient L (2 * r + 1) 0 (by norm_num) w (r + 1) r hc l0 r0
      simp only [↓reduceIte] at h
      exact ⟨S, hS, by rw [h.1]; push_cast; ring, h.2⟩
    · have hc' : r + (r + 1) ≤ (blkL L (2 * r + 1) 1 w 0).card + (blkR L (2 * r + 1) 1 w 0).card := by
        omega
      obtain ⟨S, hS, h⟩ := orient L (2 * r + 1) 1 (by norm_num) w r (r + 1) hc' l1 r1
      simp only [one_ne_zero, ↓reduceIte] at h
      exact ⟨S, hS, by rw [h.2]; push_cast; ring, h.1⟩

/-! ### Removing heavy indices -/

/-- delete the pair `a, a+1` -/
def wdel (w : ℕ → ℕ) (a : ℕ) : ℕ → ℕ := fun j => if j < a then w j else w (j + 2)

def lift (a : ℕ) (j : ℕ) : ℕ := if j < a then j else j + 2

lemma lift_inj (a : ℕ) : Function.Injective (lift a) := by
  intro x y h
  unfold lift at h
  split_ifs at h <;> omega

lemma sum_wdel (w : ℕ → ℕ) (a R : ℕ) :
    ∑ j ∈ range (a + 2 + R), (w j : ℤ) =
      ∑ j ∈ range (a + R), (wdel w a j : ℤ) + w a + w (a + 1) := by
  have h1 : ∑ j ∈ range a, (wdel w a j : ℤ) = ∑ j ∈ range a, (w j : ℤ) := by
    apply Finset.sum_congr rfl; intro j hj
    simp [wdel, Finset.mem_range.1 hj]
  have h2 : ∑ j ∈ range R, (wdel w a (a + j) : ℤ) = ∑ j ∈ range R, (w (a + 2 + j) : ℤ) := by
    apply Finset.sum_congr rfl; intro j _
    simp only [wdel, show ¬ (a + j < a) by omega, ↓reduceIte]
    congr 2; ring
  have hL : ∑ j ∈ range (a + 2 + R), (w j : ℤ) =
      ∑ j ∈ range a, (w j : ℤ) + w a + w (a + 1) + ∑ j ∈ range R, (w (a + 2 + j) : ℤ) := by
    rw [Finset.sum_range_add (fun j => (w j : ℤ)) (a + 2) R]
    rw [show a + 2 = a + 1 + 1 from rfl, Finset.sum_range_succ, Finset.sum_range_succ]
  have hR : ∑ j ∈ range (a + R), (wdel w a j : ℤ) =
      ∑ j ∈ range a, (w j : ℤ) + ∑ j ∈ range R, (w (a + 2 + j) : ℤ) := by
    rw [Finset.sum_range_add (fun j => (wdel w a j : ℤ)) a R, h1, h2]
  rw [hL, hR]; ring

theorem SL_reduce (thr : ℤ) (hthr : 0 ≤ thr) (u v : ℤ) (k : ℕ)
    (base : ∀ L w, L % 2 = k → (∀ j < L, w j ≤ 1) → thr ≤ lam L w →
      ∃ S, Good L S ∧ sA w S = u ∧ sB w S = v) :
    ∀ L w, L % 2 = k → thr ≤ lam L w → ∃ S, Good L S ∧ sA w S = u ∧ sB w S = v := by
  intro L
  induction L using Nat.strong_induction_on with
  | _ L ih =>
  intro w hk hlam
  by_cases hw : ∀ j < L, w j ≤ 1
  · exact base L w hk hw hlam
  simp only [not_forall, not_le] at hw
  obtain ⟨t, htL, ht⟩ := hw
  -- choose the pair start a with a + 1 < L and a heavy element in the pair
  have hL2 : 2 ≤ L := by
    by_contra hlt
    have hL1 : L = 1 := by omega
    subst hL1
    have : t = 0 := by omega
    subst this
    simp [lam] at hlam
    omega
  obtain ⟨a, haL, hpair⟩ : ∃ a, a + 1 < L ∧ 2 ≤ w a + w (a + 1) := by
    by_cases h : t + 1 < L
    · exact ⟨t, h, by omega⟩
    · exact ⟨t - 1, by omega, by
        have : t - 1 + 1 = t := by omega
        rw [this]; omega⟩
  obtain ⟨R, hR⟩ : ∃ R, L = a + 2 + R := ⟨L - (a + 2), by omega⟩
  have hlam' : thr ≤ lam (a + R) (wdel w a) := by
    have hs := sum_wdel w a R
    unfold lam at hlam ⊢
    rw [hR] at hlam
    rw [hs] at hlam
    push_cast at hlam ⊢
    have : (2 : ℤ) ≤ (w a : ℤ) + (w (a + 1) : ℤ) := by exact_mod_cast hpair
    linarith
  obtain ⟨S', hS', hA, hB⟩ := ih (a + R) (by omega) (wdel w a) (by omega) hlam'
  refine ⟨S'.image (lift a), ⟨?_, ?_⟩, ?_, ?_⟩
  · intro j hj
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hj
    have := Finset.mem_range.1 (hS'.1 hi)
    simp only [lift, Finset.mem_range]
    split_ifs <;> omega
  · intro j hj hj1
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hj
    obtain ⟨i', hi', he⟩ := Finset.mem_image.1 hj1
    unfold lift at he
    split_ifs at he with h1 h2 h2
    · exact hS'.2 i hi (by rw [show i + 1 = i' by omega]; exact hi')
    · omega
    · omega
    · exact hS'.2 i hi (by rw [show i + 1 = i' by omega]; exact hi')
  · unfold sA at hA ⊢
    rw [Finset.sum_image (fun x _ y _ h => lift_inj a h)]
    rw [← hA]
    apply Finset.sum_congr rfl
    intro j _
    simp only [cA, lift, wdel]
    split_ifs <;> first | rfl | omega
  · unfold sB at hB ⊢
    rw [Finset.sum_image (fun x _ y _ h => lift_inj a h)]
    rw [← hB]
    apply Finset.sum_congr rfl
    intro j _
    simp only [cB, lift, wdel]
    split_ifs <;> first | rfl | omega

theorem SL_sym (L : ℕ) (w : ℕ → ℕ) (r : ℕ) (hL : L % 2 = 1) (hlam : 4 * (r : ℤ) ≤ lam L w) :
    ∃ S, Good L S ∧ sA w S = r ∧ sB w S = r :=
  SL_reduce (4 * (r : ℤ)) (by positivity) r r 1
    (fun L w hk hw hl => SL_sym_base L w r hk hw hl) L w hL hlam

theorem SL_asym (L : ℕ) (w : ℕ → ℕ) (r : ℕ) (hL : L % 2 = 0)
    (hlam : 4 * (r : ℤ) + 2 ≤ lam L w) :
    ∃ S, Good L S ∧ sA w S = r + 1 ∧ sB w S = r :=
  SL_reduce (4 * (r : ℤ) + 2) (by positivity) ((r : ℤ) + 1) r 0
    (fun L w hk hw hl => SL_asym_base L w r hk hw hl) L w hL hlam

end KnodelOP

-- ===== Gen =====

/-! Block construction from a run decomposition and a selection `S`.
Runs: index `j` even = ones-run, odd = zero-run; lengths `ℓ j`; the runs start at bit `lo`. -/

namespace KnodelOP
open Finset

def pw (l : List ℕ) : ℤ := (l.map (fun k => (2 : ℤ) ^ k)).sum

lemma pw_nil : pw [] = 0 := rfl
lemma pw_cons (a : ℕ) (l : List ℕ) : pw (a :: l) = 2 ^ a + pw l := by simp [pw]
lemma pw_append (l1 l2 : List ℕ) : pw (l1 ++ l2) = pw l1 + pw l2 := by simp [pw]

def ofs (lo : ℕ) (ℓ : ℕ → ℕ) (j : ℕ) : ℕ := lo + ∑ i ∈ range j, ℓ i

lemma ofs_succ (lo : ℕ) (ℓ : ℕ → ℕ) (j : ℕ) : ofs lo ℓ (j + 1) = ofs lo ℓ j + ℓ j := by
  simp [ofs, Finset.sum_range_succ]; ring

lemma ofs_mono (lo : ℕ) (ℓ : ℕ → ℕ) {i j : ℕ} (h : i ≤ j) : ofs lo ℓ i ≤ ofs lo ℓ j := by
  induction j with
  | zero => have : i = 0 := by omega
            subst this; rfl
  | succ j ih =>
    rcases Nat.eq_or_lt_of_le h with h' | h'
    · rw [h']
    · rw [ofs_succ]; have := ih (by omega); omega

def pblk (o l : ℕ) : List ℕ := (List.range l).map (o + ·)

lemma pw_pblk (o l : ℕ) : pw (pblk o l) = 2 ^ (o + l) - 2 ^ o := by
  induction l with
  | zero => simp [pblk, pw]
  | succ l ih =>
    simp only [pblk, List.range_succ, List.map_append, List.map_cons, List.map_nil] at ih ⊢
    rw [pw_append, ih, pw_cons, pw_nil, pow_add, pow_add, pow_succ]; ring

lemma pblk_length (o l : ℕ) : (pblk o l).length = l := by simp [pblk]

lemma mem_pblk {o l k : ℕ} (h : k ∈ pblk o l) : o ≤ k ∧ k < o + l := by
  simp [pblk] at h; omega

/-- previous index is selected -/
def prv (S : Finset ℕ) (j : ℕ) : Prop := 1 ≤ j ∧ j - 1 ∈ S

instance (S : Finset ℕ) (j : ℕ) : Decidable (prv S j) := by unfold prv; infer_instance

variable (lo : ℕ) (ℓ : ℕ → ℕ) (S : Finset ℕ)

def posL (j : ℕ) : List ℕ :=
  if j % 2 = 0 then (if j ∈ S then pblk (ofs lo ℓ j) (ℓ j) else [])
  else (if j ∉ S ∧ ¬ prv S j then [ofs lo ℓ j] else [])

def negL (j : ℕ) : List ℕ :=
  if j % 2 = 0 then (if j ∉ S ∧ ¬ prv S j then [ofs lo ℓ j] else [])
  else (if j ∈ S then pblk (ofs lo ℓ j) (ℓ j) else [])

/-- the block that is open when entering index `j` -/
def opn (j : ℕ) : Prop := if j % 2 = 0 then prv S j else ¬ prv S j

instance (j : ℕ) : Decidable (opn S j) := by unfold opn; infer_instance

def gterm (j : ℕ) : ℤ := if opn S j then 2 ^ (ofs lo ℓ j) else 0

def tgt (j : ℕ) : ℤ := if j % 2 = 0 then 2 ^ (ofs lo ℓ (j + 1)) - 2 ^ (ofs lo ℓ j) else 0

lemma local_value (j : ℕ) (hna : ¬ (j ∈ S ∧ prv S j)) :
    pw (posL lo ℓ S j) - pw (negL lo ℓ S j) =
      tgt lo ℓ j + gterm lo ℓ S j - gterm lo ℓ S (j + 1) := by
  have hprv1 : prv S (j + 1) ↔ j ∈ S := by simp [prv]
  have ho := ofs_succ lo ℓ j
  by_cases hj : j % 2 = 0
  · have hj1 : ¬ (j + 1) % 2 = 0 := by omega
    by_cases hS : j ∈ S
    · have hp : ¬ prv S j := fun h => hna ⟨hS, h⟩
      simp [posL, negL, tgt, gterm, opn, hj, hj1, hS, hp, hprv1, pw_pblk, pw_nil, ho]
    · by_cases hp : prv S j
      · simp [posL, negL, tgt, gterm, opn, hj, hj1, hS, hp, hprv1, pw_nil, ho]
      · simp [posL, negL, tgt, gterm, opn, hj, hj1, hS, hp, hprv1, pw_cons, pw_nil, ho]
  · have hj1 : (j + 1) % 2 = 0 := by omega
    by_cases hS : j ∈ S
    · have hp : ¬ prv S j := fun h => hna ⟨hS, h⟩
      simp [posL, negL, tgt, gterm, opn, hj, hj1, hS, hp, hprv1, pw_pblk, pw_nil, ho]
    · by_cases hp : prv S j
      · simp [posL, negL, tgt, gterm, opn, hj, hj1, hS, hp, hprv1, pw_nil]
      · simp [posL, negL, tgt, gterm, opn, hj, hj1, hS, hp, hprv1, pw_cons, pw_nil]

def PL (n : ℕ) : List ℕ := (List.range n).flatMap (posL lo ℓ S)
def NL (n : ℕ) : List ℕ := (List.range n).flatMap (negL lo ℓ S)

lemma pw_flatMap (f : ℕ → List ℕ) (n : ℕ) :
    pw ((List.range n).flatMap f) = ∑ j ∈ range n, pw (f j) := by
  induction n with
  | zero => simp [pw]
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, pw_append, ih, Finset.sum_range_succ]
    simp

lemma len_flatMap (f : ℕ → List ℕ) (n : ℕ) :
    ((List.range n).flatMap f).length = ∑ j ∈ range n, (f j).length := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, List.length_append, ih, Finset.sum_range_succ]
    simp

lemma noAdj_prv (hS : ∀ j ∈ S, j + 1 ∉ S) (j : ℕ) : ¬ (j ∈ S ∧ prv S j) := by
  rintro ⟨h1, h2, h3⟩
  exact hS (j - 1) h3 (by rw [show j - 1 + 1 = j by omega]; exact h1)

theorem gen_value (hS : ∀ j ∈ S, j + 1 ∉ S) (n : ℕ) :
    pw (PL lo ℓ S n) - pw (NL lo ℓ S n) = ∑ j ∈ range n, tgt lo ℓ j - gterm lo ℓ S n := by
  unfold PL NL
  rw [pw_flatMap, pw_flatMap, ← Finset.sum_sub_distrib]
  rw [Finset.sum_congr rfl (fun j _ => local_value lo ℓ S j (noAdj_prv S hS j))]
  have h0 : gterm lo ℓ S 0 = 0 := by simp [gterm, opn, prv]
  have tele := Finset.sum_range_sub (gterm lo ℓ S) n
  rw [Finset.sum_sub_distrib] at tele
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
  linarith

/-- counting identities -/
def U (j : ℕ) : ℤ := if j % 2 = 0 ∧ prv S j then 1 else 0
def W (j : ℕ) : ℤ := if j % 2 = 1 ∧ prv S j then 1 else 0

lemma local_countN (j : ℕ) (hna : ¬ (j ∈ S ∧ prv S j)) :
    ((negL lo ℓ S j).length : ℤ) + (if j ∈ S then (if j % 2 = 0 then 1 else 1 - (ℓ j : ℤ)) else 0)
      = (if j % 2 = 0 then 1 else 0) + (U S (j + 1) - U S j) := by
  have hprv1 : prv S (j + 1) ↔ j ∈ S := by simp [prv]
  unfold negL U
  simp only [hprv1]
  by_cases hj : j % 2 = 0
  · have hj1 : (j + 1) % 2 ≠ 0 := by omega
    by_cases hS : j ∈ S
    · have hp : ¬ prv S j := fun h => hna ⟨hS, h⟩
      simp [hj, hj1, hS, hp]
    · by_cases hp : prv S j <;> simp [hj, hj1, hS, hp]
  · have hj1 : (j + 1) % 2 = 0 := by omega
    by_cases hS : j ∈ S
    · have hp : ¬ prv S j := fun h => hna ⟨hS, h⟩
      simp [hj, hj1, hS, hp, pblk_length]
    · by_cases hp : prv S j <;> simp [hj, hj1, hS, hp]

lemma local_countP (j : ℕ) (hna : ¬ (j ∈ S ∧ prv S j)) :
    ((posL lo ℓ S j).length : ℤ) + (if j ∈ S then (if j % 2 = 0 then 1 - (ℓ j : ℤ) else 1) else 0)
      = (if j % 2 = 0 then 0 else 1) + (W S (j + 1) - W S j) := by
  have hprv1 : prv S (j + 1) ↔ j ∈ S := by simp [prv]
  unfold posL W
  simp only [hprv1]
  by_cases hj : j % 2 = 0
  · have hj1 : (j + 1) % 2 = 1 := by omega
    by_cases hS : j ∈ S
    · have hp : ¬ prv S j := fun h => hna ⟨hS, h⟩
      have hj' : j % 2 ≠ 1 := by omega
      simp [hj, hj1, hS, hp, pblk_length]
    · have hj' : j % 2 ≠ 1 := by omega
      by_cases hp : prv S j <;> simp [hj, hj1, hS, hp]
  · have hj1 : (j + 1) % 2 ≠ 1 := by omega
    have hj' : j % 2 = 1 := by omega
    by_cases hS : j ∈ S
    · have hp : ¬ prv S j := fun h => hna ⟨hS, h⟩
      simp [hj1, hS, hp, hj']
    · by_cases hp : prv S j <;> simp [hj1, hS, hp, hj']

lemma sum_mem_ite (n : ℕ) (hsub : S ⊆ range n) (f : ℕ → ℤ) :
    ∑ j ∈ range n, (if j ∈ S then f j else 0) = ∑ j ∈ S, f j := by
  rw [Finset.sum_ite_mem, Finset.inter_eq_right.2 hsub]

theorem gen_countN (hS : ∀ j ∈ S, j + 1 ∉ S) (n : ℕ) (hsub : S ⊆ range n) :
    ((NL lo ℓ S n).length : ℤ) + ∑ j ∈ S, (if j % 2 = 0 then 1 else 1 - (ℓ j : ℤ)) =
      ∑ j ∈ range n, (if j % 2 = 0 then (1 : ℤ) else 0) + U S n := by
  unfold NL
  rw [len_flatMap]
  push_cast
  rw [← sum_mem_ite S n hsub, ← Finset.sum_add_distrib]
  rw [Finset.sum_congr rfl (fun j _ => local_countN lo ℓ S j (noAdj_prv S hS j))]
  rw [Finset.sum_add_distrib, Finset.sum_range_sub (U S) n]
  have : U S 0 = 0 := by simp [U, prv]
  rw [this]; ring

theorem gen_countP (hS : ∀ j ∈ S, j + 1 ∉ S) (n : ℕ) (hsub : S ⊆ range n) :
    ((PL lo ℓ S n).length : ℤ) + ∑ j ∈ S, (if j % 2 = 0 then 1 - (ℓ j : ℤ) else 1) =
      ∑ j ∈ range n, (if j % 2 = 0 then (0 : ℤ) else 1) + W S n := by
  unfold PL
  rw [len_flatMap]
  push_cast
  rw [← sum_mem_ite S n hsub, ← Finset.sum_add_distrib]
  rw [Finset.sum_congr rfl (fun j _ => local_countP lo ℓ S j (noAdj_prv S hS j))]
  rw [Finset.sum_add_distrib, Finset.sum_range_sub (W S) n]
  have : W S 0 = 0 := by simp [W, prv]
  rw [this]; ring

lemma evens_sum (K : ℕ) :
    ∑ j ∈ range (2 * K), (if j % 2 = 0 then (1 : ℤ) else 0) = K ∧
    ∑ j ∈ range (2 * K), (if j % 2 = 0 then (0 : ℤ) else 1) = K := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [show 2 * (K + 1) = 2 * K + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, ih.1, ih.2]
    have h1 : (2 * K) % 2 = 0 := by omega
    have h2 : (2 * K + 1) % 2 = 1 := by omega
    simp [h1, h2]

/-- exponents produced at index `j` lie in `[ofs j, ofs (j+1))` -/
lemma posL_bound (j k : ℕ) (hk : k ∈ posL lo ℓ S j) :
    ofs lo ℓ j ≤ k ∧ k ≤ ofs lo ℓ (j + 1) := by
  rw [ofs_succ]
  unfold posL at hk
  split_ifs at hk
  · have := mem_pblk hk; omega
  · simp at hk
  · simp at hk; omega
  · simp at hk

lemma negL_bound (j k : ℕ) (hk : k ∈ negL lo ℓ S j) :
    ofs lo ℓ j ≤ k ∧ k ≤ ofs lo ℓ (j + 1) := by
  rw [ofs_succ]
  unfold negL at hk
  split_ifs at hk
  · simp at hk; omega
  · simp at hk
  · have := mem_pblk hk; omega
  · simp at hk

lemma PL_bound (n k : ℕ) (hk : k ∈ PL lo ℓ S n) : lo ≤ k ∧ k ≤ ofs lo ℓ n := by
  unfold PL at hk
  rw [List.mem_flatMap] at hk
  obtain ⟨j, hj, hk⟩ := hk
  have hjn := List.mem_range.1 hj
  have := posL_bound lo ℓ S j k hk
  have h1 : lo ≤ ofs lo ℓ j := by simp [ofs]
  have h2 := ofs_mono lo ℓ (show j + 1 ≤ n by omega)
  constructor <;> omega

lemma NL_bound (n k : ℕ) (hk : k ∈ NL lo ℓ S n) : lo ≤ k ∧ k ≤ ofs lo ℓ n := by
  unfold NL at hk
  rw [List.mem_flatMap] at hk
  obtain ⟨j, hj, hk⟩ := hk
  have hjn := List.mem_range.1 hj
  have := negL_bound lo ℓ S j k hk
  have h1 : lo ≤ ofs lo ℓ j := by simp [ofs]
  have h2 := ofs_mono lo ℓ (show j + 1 ≤ n by omega)
  constructor <;> omega

end KnodelOP

-- ===== Runs =====

/-! Every positive `x < 2^n` has a run decomposition. -/

namespace KnodelOP
open Finset

lemma ofs_congr (lo : ℕ) (ℓ ℓ' : ℕ → ℕ) (j : ℕ) (h : ∀ i < j, ℓ' i = ℓ i) :
    ofs lo ℓ' j = ofs lo ℓ j := by
  unfold ofs
  congr 1
  exact Finset.sum_congr rfl (fun i hi => h i (Finset.mem_range.1 hi))

lemma tgt_congr (lo : ℕ) (ℓ ℓ' : ℕ → ℕ) (j : ℕ) (h : ∀ i < j + 1, ℓ' i = ℓ i) :
    tgt lo ℓ' j = tgt lo ℓ j := by
  unfold tgt
  rw [ofs_congr lo ℓ ℓ' (j + 1) h, ofs_congr lo ℓ ℓ' j (fun i hi => h i (by omega))]

theorem runs_exist (n x : ℕ) (hx : x < 2 ^ n) (h0 : 0 < x) :
    ∃ lo : ℕ, ∃ ℓ : ℕ → ℕ, ∃ L : ℕ, L % 2 = 1 ∧ (∀ j < L, 1 ≤ ℓ j) ∧ ofs lo ℓ L ≤ n ∧
      (x : ℤ) = ∑ j ∈ range L, tgt lo ℓ j := by
  induction n generalizing x with
  | zero => simp at hx; omega
  | succ n ih =>
    by_cases hlt : x < 2 ^ n
    · obtain ⟨lo, ℓ, L, h1, h2, h3, h4⟩ := ih x hlt h0
      exact ⟨lo, ℓ, L, h1, h2, by omega, h4⟩
    · have hpow : 2 ^ (n + 1) = 2 * 2 ^ n := by ring
      obtain ⟨x', hxx⟩ : ∃ x', x = 2 ^ n + x' := ⟨x - 2 ^ n, by omega⟩
      have hx'lt : x' < 2 ^ n := by omega
      by_cases hz : x' = 0
      · refine ⟨n, fun _ => 1, 1, rfl, fun _ _ => le_refl _, ?_, ?_⟩
        · simp [ofs]
        · rw [Finset.sum_range_one, hxx, hz]
          simp [tgt, ofs]; ring
      · obtain ⟨lo, ℓ, L, hL, hℓ, hofs, hval⟩ := ih x' hx'lt (by omega)
        obtain ⟨M, rfl⟩ : ∃ M, L = M + 1 := ⟨L - 1, by omega⟩
        have hev : M % 2 = 0 := by omega
        rcases Nat.eq_or_lt_of_le hofs with heq | hlt2
        · -- extend the last ones-run
          let ℓ' := Function.update ℓ M (ℓ M + 1)
          have hagree : ∀ i < M, ℓ' i = ℓ i := by
            intro i hi; simp [ℓ', show i ≠ M by omega]
          have hM : ℓ' M = ℓ M + 1 := by simp [ℓ']
          have e1 : ofs lo ℓ' M = ofs lo ℓ M := ofs_congr lo ℓ ℓ' M hagree
          have e2 : ofs lo ℓ' (M + 1) = ofs lo ℓ (M + 1) + 1 := by
            rw [ofs_succ, ofs_succ, e1, hM]; ring
          refine ⟨lo, ℓ', M + 1, hL, ?_, by omega, ?_⟩
          · intro j hj
            by_cases hjl : j = M
            · rw [hjl, hM]; omega
            · rw [hagree j (by omega)]; exact hℓ j hj
          · rw [Finset.sum_range_succ] at hval ⊢
            have hc : ∑ j ∈ range M, tgt lo ℓ' j = ∑ j ∈ range M, tgt lo ℓ j :=
              Finset.sum_congr rfl (fun j hj => tgt_congr lo ℓ ℓ' j (fun i hi => hagree i (by
                have := Finset.mem_range.1 hj; omega)))
            rw [hc]
            have t1 : tgt lo ℓ' M = 2 ^ (ofs lo ℓ (M + 1) + 1) - 2 ^ (ofs lo ℓ M) := by
              simp only [tgt, hev, ↓reduceIte, e1, e2]
            have t2 : tgt lo ℓ M = 2 ^ (ofs lo ℓ (M + 1)) - 2 ^ (ofs lo ℓ M) := by
              simp only [tgt, hev, ↓reduceIte]
            rw [t1]
            rw [t2] at hval
            rw [hxx]
            push_cast
            rw [hval, heq]; ring
        · -- append a zero-run and a ones-run of length one
          let ℓ' : ℕ → ℕ := fun j => if j < M + 1 then ℓ j else if j = M + 1 then
            n - ofs lo ℓ (M + 1) else 1
          have hagree : ∀ i < M + 1, ℓ' i = ℓ i := by intro i hi; simp only [ℓ', hi, ↓reduceIte]
          have o0 : ofs lo ℓ' (M + 1) = ofs lo ℓ (M + 1) := ofs_congr lo ℓ ℓ' (M + 1) hagree
          have l1 : ℓ' (M + 1) = n - ofs lo ℓ (M + 1) := by simp [ℓ']
          have l2 : ℓ' (M + 1 + 1) = 1 := by
            simp only [ℓ', show ¬ (M + 1 + 1 < M + 1) by omega, show ¬ (M + 1 + 1 = M + 1) by omega,
              ↓reduceIte]
          have o1 : ofs lo ℓ' (M + 1 + 1) = n := by
            rw [ofs_succ, o0, l1]; omega
          have o2 : ofs lo ℓ' (M + 1 + 1 + 1) = n + 1 := by
            rw [ofs_succ, o1, l2]
          refine ⟨lo, ℓ', M + 1 + 1 + 1, by omega, ?_, by omega, ?_⟩
          · intro j hj
            by_cases h1 : j < M + 1
            · rw [hagree j h1]; exact hℓ j h1
            · by_cases h2 : j = M + 1
              · rw [h2, l1]; omega
              · have : j = M + 1 + 1 := by omega
                rw [this, l2]
          · rw [Finset.sum_range_succ, Finset.sum_range_succ]
            have hc : ∑ j ∈ range (M + 1), tgt lo ℓ' j = ∑ j ∈ range (M + 1), tgt lo ℓ j :=
              Finset.sum_congr rfl (fun j hj => tgt_congr lo ℓ ℓ' j (fun i hi => hagree i (by
                have := Finset.mem_range.1 hj; omega)))
            rw [hc, ← hval]
            have hodd : ¬ (M + 1) % 2 = 0 := by omega
            have hev2 : (M + 1 + 1) % 2 = 0 := by omega
            have t1 : tgt lo ℓ' (M + 1) = 0 := by simp only [tgt, hodd, ↓reduceIte]
            have t2 : tgt lo ℓ' (M + 1 + 1) = 2 ^ (n + 1) - 2 ^ n := by
              simp only [tgt, hev2, ↓reduceIte, o1, o2]
            rw [t1, t2, hxx]
            push_cast; rw [pow_succ]; ring

end KnodelOP

-- ===== CL =====

/-! CL(n) (exact counts) and the modular lemma Mod. -/

namespace KnodelOP
open Finset

/-- `x` is a difference of two sums of exactly `P` powers `2^i`, `i ≤ e`. -/
def R (e P : ℕ) (x : ℤ) : Prop :=
  ∃ as bs : List ℕ, as.length = P ∧ bs.length = P ∧ (∀ a ∈ as, a ≤ e) ∧ (∀ b ∈ bs, b ≤ e) ∧
    x = pw as - pw bs

lemma pw_replicate (k a : ℕ) : pw (List.replicate k a) = k * 2 ^ a := by
  induction k with
  | zero => simp [pw]
  | succ k ih => rw [List.replicate_succ, pw_cons, ih]; push_cast; ring

lemma odd_even_count (K : ℕ) (hK : 1 ≤ K) :
    ∑ j ∈ range (2 * K - 1), (if j % 2 = 0 then (1 : ℤ) else 0) = K ∧
    ∑ j ∈ range (2 * K - 1), (if j % 2 = 0 then (0 : ℤ) else 1) = K - 1 := by
  have h := evens_sum K
  have e : 2 * K = 2 * K - 1 + 1 := by omega
  rw [e, Finset.sum_range_succ, Finset.sum_range_succ] at h
  have hodd : (2 * K - 1) % 2 ≠ 0 := by omega
  simp only [hodd, ↓reduceIte] at h
  constructor <;> linarith [h.1, h.2]

/-- the weight sum identity used for `lam` -/
lemma sum_len (lo : ℕ) (ℓ : ℕ → ℕ) (L : ℕ) :
    (ofs lo ℓ L : ℤ) = lo + ∑ j ∈ range L, (ℓ j : ℤ) := by
  simp [ofs]

lemma lam_runs (lo : ℕ) (ℓ : ℕ → ℕ) (L : ℕ) (hℓ : ∀ j < L, 1 ≤ ℓ j) :
    lam L (fun j => ℓ j - 1) = 2 * (L : ℤ) - ((ofs lo ℓ L : ℤ) - lo) := by
  unfold lam
  have hs : ∑ j ∈ range L, ((ℓ j - 1 : ℕ) : ℤ) = ∑ j ∈ range L, (ℓ j : ℤ) - L := by
    rw [show ∑ j ∈ range L, ((ℓ j - 1 : ℕ) : ℤ) = ∑ j ∈ range L, ((ℓ j : ℤ) - 1) from
      Finset.sum_congr rfl (fun j hj => by
        have := hℓ j (Finset.mem_range.1 hj); push_cast [Nat.cast_sub this]; ring)]
    rw [Finset.sum_sub_distrib]; simp
  have ho : (ofs lo ℓ L : ℤ) = lo + ∑ j ∈ range L, (ℓ j : ℤ) := by simp [ofs]
  rw [hs, ho]; ring

theorem CL (n p : ℕ) (hp : n + 2 ≤ 4 * p) (x : ℕ) (hx : x < 2 ^ n) : R n p x := by
  by_cases h0 : x = 0
  · refine ⟨List.replicate p 0, List.replicate p 0, by simp, by simp, by simp, by simp, ?_⟩
    rw [h0]; simp
  obtain ⟨lo, ℓ, L, hL, hℓ, hofs, hval⟩ := runs_exist n x hx (by omega)
  obtain ⟨K, hK1, rfl⟩ : ∃ K, 1 ≤ K ∧ L = 2 * K - 1 := ⟨(L + 1) / 2, by omega, by omega⟩
  have cnt := odd_even_count K hK1
  set L := 2 * K - 1 with hLdef
  let w : ℕ → ℕ := fun j => ℓ j - 1
  have hlam : lam L w = 2 * (L : ℤ) - ((ofs lo ℓ L : ℤ) - lo) := lam_runs lo ℓ L hℓ
  have hodd : L % 2 ≠ 0 := by omega
  have hsubA : ∀ S : Finset ℕ, S ⊆ range L →
      ∑ j ∈ S, (if j % 2 = 0 then 1 else 1 - (ℓ j : ℤ)) = sA w S := by
    intro S hsub
    unfold sA cA
    apply Finset.sum_congr rfl; intro j hj
    have := hℓ j (Finset.mem_range.1 (hsub hj))
    split_ifs
    · rfl
    · simp only [w]; push_cast [Nat.cast_sub this]; ring
  have hsubB : ∀ S : Finset ℕ, S ⊆ range L →
      ∑ j ∈ S, (if j % 2 = 0 then 1 - (ℓ j : ℤ) else 1) = sB w S := by
    intro S hsub
    unfold sB cB
    apply Finset.sum_congr rfl; intro j hj
    have := hℓ j (Finset.mem_range.1 (hsub hj))
    split_ifs
    · simp only [w]; push_cast [Nat.cast_sub this]; ring
    · rfl
  have hU : ∀ S, U S L = 0 := by intro S; simp [U, hodd]
  have hW : ∀ S, W S L + (if opn S L then 1 else 0) = 1 := by
    intro S
    have hodd1 : L % 2 = 1 := by omega
    by_cases hp' : prv S L <;> simp [W, opn, hodd1, hp']
  have counts : ∀ S : Finset ℕ, Good L S →
      ((NL lo ℓ S L).length : ℤ) = K - sA w S ∧
      ((PL lo ℓ S L).length : ℤ) + (if opn S L then 1 else 0) = K - sB w S := by
    intro S hS
    have gN := gen_countN lo ℓ S hS.2 L hS.1
    have gP := gen_countP lo ℓ S hS.2 L hS.1
    rw [hsubA S hS.1, cnt.1, hU] at gN
    rw [hsubB S hS.1, cnt.2] at gP
    have := hW S
    constructor <;> linarith
  have assemble : ∀ S : Finset ℕ, Good L S → sA w S = sB w S → sB w S ≤ K →
      (K : ℤ) - sB w S ≤ p → R n p x := by
    intro S hS hAB hBK hKp
    obtain ⟨hN, hP⟩ := counts S hS
    set P := PL lo ℓ S L ++ (if opn S L then [ofs lo ℓ L] else []) with hPdef
    set N := NL lo ℓ S L with hNdef
    have hPl : (P.length : ℤ) = K - sB w S := by
      have : (P.length : ℤ) = (PL lo ℓ S L).length + (if opn S L then 1 else 0) := by
        rw [hPdef, List.length_append]; push_cast; split_ifs <;> simp
      rw [this, hP]
    have hNl : (N.length : ℤ) = K - sB w S := by rw [hNdef, hN, hAB]
    have hf : pw (if opn S L then [ofs lo ℓ L] else []) = gterm lo ℓ S L := by
      unfold gterm; split_ifs <;> simp [pw]
    have hval2 : (x : ℤ) = pw P - pw N := by
      have g := gen_value lo ℓ S hS.2 L
      rw [hPdef, hNdef, pw_append, hf]
      linarith
    obtain ⟨d, hd⟩ : ∃ d : ℕ, (P.length : ℤ) + d = p :=
      ⟨p - P.length, by
        have : P.length ≤ p := by omega
        push_cast [Nat.cast_sub this]; ring⟩
    refine ⟨P ++ List.replicate d 0, N ++ List.replicate d 0, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [List.length_append, List.length_replicate]; omega
    · simp only [List.length_append, List.length_replicate]; omega
    · intro a ha
      rw [List.mem_append, hPdef, List.mem_append] at ha
      rcases ha with (ha | ha) | ha
      · exact (PL_bound lo ℓ S _ a ha).2.trans hofs
      · split_ifs at ha
        · rw [List.mem_singleton] at ha; omega
        · simp at ha
      · rw [List.mem_replicate] at ha; omega
    · intro b hb
      rw [List.mem_append] at hb
      rcases hb with hb | hb
      · exact (NL_bound lo ℓ S _ b hb).2.trans hofs
      · rw [List.mem_replicate] at hb; omega
    · rw [hval2, pw_append P, pw_append N]; ring
  by_cases hKp : K ≤ p
  · have hG : Good L ∅ := ⟨by simp, by simp⟩
    exact assemble ∅ hG (by simp [sA, sB]) (by simp [sB]) (by simp [sB]; omega)
  · obtain ⟨S, hS, hA, hB⟩ := SL_sym L w (K - p) (by omega) (by
      rw [hlam]
      have : (ofs lo ℓ L : ℤ) ≤ n := by exact_mod_cast hofs
      push_cast [show p ≤ K by omega, show 1 ≤ 2 * K by omega]
      omega)
    exact assemble S hS (by rw [hA, hB]) (by rw [hB]; push_cast [show p ≤ K by omega]; omega)
      (by rw [hB]; push_cast [show p ≤ K by omega]; omega)

/-- Mod: every residue mod `2^e` is `pw as - pw bs` with `|as| = p`, `|bs| = p - 1`. -/
theorem Mod (e p : ℕ) (he : e + 3 ≤ 4 * p) (hp1 : 1 ≤ p) (z : ℕ) (hz : z < 2 ^ e) :
    ∃ as bs : List ℕ, as.length = p ∧ bs.length = p - 1 ∧ (∀ a ∈ as, a ≤ e) ∧
      (∀ b ∈ bs, b ≤ e) ∧ ∃ t : ℤ, pw as - pw bs = z + t * 2 ^ e := by
  have pad : ∀ P N : List ℕ, P.length ≤ p → N.length ≤ p - 1 → (∀ a ∈ P, a ≤ e) →
      (∀ b ∈ N, b ≤ e) → (∃ t : ℤ, pw P - pw N = z + t * 2 ^ e) →
      ∃ as bs : List ℕ, as.length = p ∧ bs.length = p - 1 ∧ (∀ a ∈ as, a ≤ e) ∧
        (∀ b ∈ bs, b ≤ e) ∧ ∃ t : ℤ, pw as - pw bs = z + t * 2 ^ e := by
    intro P N hP hN hPe hNe ⟨t, ht⟩
    refine ⟨P ++ List.replicate (p - P.length) e, N ++ List.replicate (p - 1 - N.length) e,
      ?_, ?_, ?_, ?_, ?_⟩
    · simp only [List.length_append, List.length_replicate]; omega
    · simp only [List.length_append, List.length_replicate]; omega
    · intro a ha; rw [List.mem_append] at ha
      rcases ha with ha | ha
      · exact hPe a ha
      · rw [List.mem_replicate] at ha; omega
    · intro b hb; rw [List.mem_append] at hb
      rcases hb with hb | hb
      · exact hNe b hb
      · rw [List.mem_replicate] at hb; omega
    · refine ⟨t + ((p - P.length : ℕ) : ℤ) - ((p - 1 - N.length : ℕ) : ℤ), ?_⟩
      rw [pw_append, pw_append, pw_replicate, pw_replicate]
      linear_combination ht
  by_cases h0 : z = 0
  · exact pad [] [] (by simp) (by simp) (by simp) (by simp) ⟨0, by simp [pw, h0]⟩
  obtain ⟨lo, ℓ, L, hL, hℓ, hofs, hval⟩ := runs_exist e z hz (by omega)
  obtain ⟨K, hK1, rfl⟩ : ∃ K, 1 ≤ K ∧ L = 2 * K - 1 := ⟨(L + 1) / 2, by omega, by omega⟩
  set L := 2 * K - 1 with hLdef
  have hL2 : L + 1 = 2 * K := by omega
  set τ := e - ofs lo ℓ L with hτ
  let ℓ2 : ℕ → ℕ := fun j => if j < L then ℓ j else τ
  let w2 : ℕ → ℕ := fun j => if j < L then ℓ j - 1 else τ
  have hagree : ∀ i < L, ℓ2 i = ℓ i := by intro i hi; simp [ℓ2, hi]
  have o0 : ofs lo ℓ2 L = ofs lo ℓ L := ofs_congr lo ℓ ℓ2 _ hagree
  have o1 : ofs lo ℓ2 (2 * K) = e := by
    rw [← hL2, ofs_succ, o0]; simp only [ℓ2, lt_self_iff_false, ↓reduceIte]; omega
  have hodd : ¬ L % 2 = 0 := by omega
  have hval2 : (z : ℤ) = ∑ j ∈ range (2 * K), tgt lo ℓ2 j := by
    rw [← hL2, Finset.sum_range_succ, hval]
    have hc : ∑ j ∈ range L, tgt lo ℓ2 j = ∑ j ∈ range L, tgt lo ℓ j :=
      Finset.sum_congr rfl (fun j hj => tgt_congr lo ℓ ℓ2 j (fun i hi => hagree i (by
        have := Finset.mem_range.1 hj; omega)))
    rw [hc]; simp [tgt, hodd]
  have ev := evens_sum K
  have hsubA : ∀ S : Finset ℕ, S ⊆ range (2 * K) →
      ∑ j ∈ S, (if j % 2 = 0 then 1 else 1 - (ℓ2 j : ℤ)) =
        sA w2 S + (if L ∈ S then 1 else 0) := by
    intro S hsub
    have hpt : ∀ j ∈ S, (if j % 2 = 0 then 1 else 1 - (ℓ2 j : ℤ)) =
        cA w2 j + (if j = L then 1 else 0) := by
      intro j hj
      have hj2 := Finset.mem_range.1 (hsub hj)
      by_cases hlt : j < L
      · have h1 := hℓ j hlt
        have hne : j ≠ L := by omega
        simp only [cA, ℓ2, w2, hlt, ↓reduceIte, hne, ↓reduceIte, add_zero]
        split_ifs
        · rfl
        · push_cast [Nat.cast_sub h1]; ring
      · have hjL : j = L := by omega
        rw [hjL]
        simp [cA, ℓ2, w2, hodd]; ring
    rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, Finset.sum_ite_eq']
    rfl
  have hsubB : ∀ S : Finset ℕ, S ⊆ range (2 * K) →
      ∑ j ∈ S, (if j % 2 = 0 then 1 - (ℓ2 j : ℤ) else 1) = sB w2 S := by
    intro S hsub
    unfold sB cB
    apply Finset.sum_congr rfl; intro j hj
    have hj2 := Finset.mem_range.1 (hsub hj)
    by_cases hlt : j < L
    · have h1 := hℓ j hlt
      simp only [ℓ2, w2, hlt, ↓reduceIte]
      split_ifs
      · push_cast [Nat.cast_sub h1]; ring
      · rfl
    · have hjL : j = L := by omega
      rw [hjL]; simp [hodd]
  have hU : ∀ S, U S (2 * K) = if L ∈ S then 1 else 0 := by
    intro S
    have : (2 * K) % 2 = 0 := by omega
    have hK2 : 1 ≤ 2 * K := by omega
    simp only [U, prv, this, true_and, hK2]
    rw [show 2 * K - 1 = L by omega]
  have hW : ∀ S, W S (2 * K) = 0 := by
    intro S
    have : (2 * K) % 2 ≠ 1 := by omega
    simp [W]
  have hgt : ∀ S, gterm lo ℓ2 S (2 * K) = if opn S (2 * K) then 2 ^ e else 0 := by
    intro S; unfold gterm; rw [o1]
  have build : ∀ S : Finset ℕ, Good (2 * K) S →
      ((NL lo ℓ2 S (2 * K)).length : ℤ) = K - sA w2 S →
      ((PL lo ℓ2 S (2 * K)).length : ℤ) = K - sB w2 S →
      (K : ℤ) - sA w2 S ≤ p - 1 → (K : ℤ) - sB w2 S ≤ p →
      ∃ as bs : List ℕ, as.length = p ∧ bs.length = p - 1 ∧ (∀ a ∈ as, a ≤ e) ∧
        (∀ b ∈ bs, b ≤ e) ∧ ∃ t : ℤ, pw as - pw bs = z + t * 2 ^ e := by
    intro S hS hN hP hNp hPp
    apply pad (PL lo ℓ2 S (2 * K)) (NL lo ℓ2 S (2 * K))
    · omega
    · omega
    · intro a ha; have := (PL_bound lo ℓ2 S _ a ha).2; omega
    · intro b hb; have := (NL_bound lo ℓ2 S _ b hb).2; omega
    · refine ⟨if opn S (2 * K) then -1 else 0, ?_⟩
      rw [gen_value lo ℓ2 S hS.2 (2 * K), ← hval2, hgt]
      split_ifs <;> ring
  have counts : ∀ S : Finset ℕ, Good (2 * K) S →
      ((NL lo ℓ2 S (2 * K)).length : ℤ) = K - sA w2 S ∧
      ((PL lo ℓ2 S (2 * K)).length : ℤ) = K - sB w2 S := by
    intro S hS
    have gN := gen_countN lo ℓ2 S hS.2 (2 * K) hS.1
    have gP := gen_countP lo ℓ2 S hS.2 (2 * K) hS.1
    rw [hsubA S hS.1, ev.1, hU] at gN
    rw [hsubB S hS.1, ev.2, hW] at gP
    constructor <;> linarith
  by_cases hKp : K + 1 ≤ p
  · have hG : Good (2 * K) ∅ := ⟨by simp, by simp⟩
    obtain ⟨c1, c2⟩ := counts ∅ hG
    exact build ∅ hG c1 c2 (by simp [sA]; omega) (by simp [sB]; omega)
  · have hlam : lam (2 * K) w2 = 2 * (2 * K : ℤ) - 1 - e + lo := by
      unfold lam
      rw [← hL2, Finset.sum_range_succ]
      have hs : ∑ j ∈ range L, (w2 j : ℤ) = ∑ j ∈ range L, (ℓ j : ℤ) - L := by
        rw [show ∑ j ∈ range L, (w2 j : ℤ) = ∑ j ∈ range L, ((ℓ j : ℤ) - 1) from
          Finset.sum_congr rfl (fun j hj => by
            have hj' := Finset.mem_range.1 hj
            have := hℓ j hj'
            simp only [w2, hj', ↓reduceIte]; push_cast [Nat.cast_sub this]; ring)]
        rw [Finset.sum_sub_distrib]; simp
      have ho : (ofs lo ℓ L : ℤ) = lo + ∑ j ∈ range L, (ℓ j : ℤ) := by simp [ofs]
      have hwL : (w2 L : ℤ) = e - ofs lo ℓ L := by
        simp only [w2, lt_self_iff_false, ↓reduceIte, hτ]; push_cast [Nat.cast_sub hofs]; ring
      have hK' : (L : ℤ) + 1 = 2 * K := by exact_mod_cast hL2
      rw [hs, hwL]; push_cast; linarith
    obtain ⟨S, hS, hA, hB⟩ := SL_asym (2 * K) w2 (K - p) (by omega) (by
      rw [hlam]; push_cast [show p ≤ K by omega]; omega)
    obtain ⟨c1, c2⟩ := counts S hS
    exact build S hS c1 c2 (by rw [hA]; push_cast [show p ≤ K by omega]; omega)
      (by rw [hB]; push_cast [show p ≤ K by omega]; omega)

end KnodelOP

-- ===== Final =====

/-! Assembly: Fine(Δ), interval growth, coverage, and the final `Goal`. -/

namespace KnodelOP
open Boundless.Problems.Curated.KnodelGraphDiameterBound

/-! ### Interleaving exponent lists into walks -/

def inter : List ℕ → List ℕ → List ℕ
  | a :: as, b :: bs => a :: b :: inter as bs
  | _, _ => []

lemma inter_len : ∀ (as bs : List ℕ), as.length = bs.length →
    (inter as bs).length = 2 * as.length
  | [], [], _ => rfl
  | a :: as, b :: bs, h => by
    simp only [inter, List.length_cons]
    rw [inter_len as bs (by simpa using h)]; ring
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h

lemma inter_fs : ∀ (as bs : List ℕ) (s : Bool), fs s (inter as bs) = s
  | [], _, s => rfl
  | _ :: _, [], s => rfl
  | a :: as, b :: bs, s => by simp only [inter, fs, Bool.not_not]; exact inter_fs as bs s

lemma inter_mem : ∀ (as bs : List ℕ) (k : ℕ), k ∈ inter as bs → k ∈ as ∨ k ∈ bs
  | [], _, k, h => absurd h List.not_mem_nil
  | _ :: _, [], k, h => absurd h List.not_mem_nil
  | a :: as, b :: bs, k, h => by
    simp only [inter, List.mem_cons] at h
    rcases h with h | h | h
    · left; simp [h]
    · right; simp [h]
    · rcases inter_mem as bs k h with h' | h'
      · left; simp [h']
      · right; simp [h']

lemma inter_ssum_f : ∀ (as bs : List ℕ), as.length = bs.length →
    ssum false (inter as bs) = pw as - pw bs
  | [], [], _ => by simp [inter, ssum, pw]
  | a :: as, b :: bs, h => by
    simp only [inter, ssum, Bool.not_false, Bool.not_true, ↓reduceIte, Bool.false_eq_true]
    rw [inter_ssum_f as bs (by simpa using h), pw_cons, pw_cons]
    simp only [off]; ring
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h

lemma inter_ssum_t : ∀ (as bs : List ℕ), as.length = bs.length →
    ssum true (inter bs as) = pw as - pw bs
  | [], [], _ => by simp [inter, ssum, pw]
  | a :: as, b :: bs, h => by
    simp only [inter, ssum, Bool.not_false, Bool.not_true, ↓reduceIte, Bool.false_eq_true]
    rw [inter_ssum_t as bs (by simpa using h), pw_cons, pw_cons]
    simp only [off]; ring
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h

/-! ### The representation predicate `R` -/

lemma R_neg {e P : ℕ} {x : ℤ} (h : R e P x) : R e P (-x) := by
  obtain ⟨as, bs, h1, h2, h3, h4, h5⟩ := h
  exact ⟨bs, as, h2, h1, h4, h3, by rw [h5]; ring⟩

lemma R_add {e P Q : ℕ} {x y : ℤ} (hx : R e P x) (hy : R e Q y) : R e (P + Q) (x + y) := by
  obtain ⟨as, bs, h1, h2, h3, h4, h5⟩ := hx
  obtain ⟨as', bs', h1', h2', h3', h4', h5'⟩ := hy
  refine ⟨as ++ as', bs ++ bs', by simp [h1, h1'], by simp [h2, h2'], ?_, ?_, ?_⟩
  · intro a ha; rw [List.mem_append] at ha; rcases ha with ha | ha
    · exact h3 a ha
    · exact h3' a ha
  · intro a ha; rw [List.mem_append] at ha; rcases ha with ha | ha
    · exact h4 a ha
    · exact h4' a ha
  · rw [pw_append, pw_append, h5, h5']; ring

lemma R_zero (e P : ℕ) : R e P 0 :=
  ⟨List.replicate P 0, List.replicate P 0, by simp, by simp, by simp, by simp, by simp⟩

lemma R_pad {e P Q : ℕ} {x : ℤ} (h : R e P x) (hPQ : P ≤ Q) : R e Q x := by
  have := R_add h (R_zero e (Q - P))
  rw [show P + (Q - P) = Q by omega, add_zero] at this
  exact this

lemma R_H (e : ℕ) : R e 1 (2 ^ e - 1) :=
  ⟨[e], [0], rfl, rfl, by simp, by simp, by simp [pw]⟩

lemma R_mono {n e P : ℕ} {x : ℤ} (h : R n P x) (hne : n ≤ e) : R e P x := by
  obtain ⟨as, bs, h1, h2, h3, h4, h5⟩ := h
  exact ⟨as, bs, h1, h2, fun a ha => (h3 a ha).trans hne, fun b hb => (h4 b hb).trans hne, h5⟩

/-- interval growth by multiples of `H` -/
lemma R_grow (e p : ℕ) (ρ : ℤ) (H : ℤ) (hH : H = 2 ^ e - 1) (hρH : H ≤ 2 * ρ + 1)
    (hfine : ∀ d : ℤ, -ρ ≤ d → d ≤ ρ → R e p d) :
    ∀ j : ℕ, ∀ d : ℤ, -(j * H + ρ) ≤ d → d ≤ j * H + ρ → R e (p + j) d := by
  intro j
  induction j with
  | zero => intro d h1 h2; simp at h1 h2; simpa using hfine d h1 h2
  | succ j ih =>
    intro d h1 h2
    push_cast at h1 h2
    have hH0 : (0 : ℤ) ≤ H := by
      rw [hH]; have : (1 : ℤ) ≤ 2 ^ e := one_le_pow₀ (by norm_num); linarith
    have hjH : (0 : ℤ) ≤ j * H := by positivity
    rcases lt_or_ge d (-(j * H + ρ)) with hlt | hge
    · have hR := ih (d + H) (by linarith) (by linarith)
      have := R_add hR (R_neg (R_H e))
      rw [← hH, show d + H + -H = d by ring] at this
      exact this
    · rcases le_or_gt d (j * H + ρ) with hle | hgt
      · exact R_pad (ih d hge hle) (by omega)
      · have hR := ih (d - H) (by linarith) (by linarith)
        have := R_add hR (R_H e)
        rw [← hH, show d - H + H = d by ring] at this
        exact this

/-! ### From representations to walks -/

lemma walk_even (m Δ L e P : ℕ) (hm : 0 < m) (he : e < Δ) (hL : 2 * P ≤ L)
    (x y : Bool × Fin m) (hs : x.1 = y.1) (d : ℤ) (hR : R e P d) (t : ℤ)
    (hd : d = (y.2.val : ℤ) - x.2.val + t * m) :
    HasWalkWithin (knodelAdj m Δ) x y L := by
  obtain ⟨as, bs, h1, h2, h3, h4, h5⟩ := hR
  have hlen : as.length = bs.length := by omega
  have hpos : ∀ v : ℤ, v = d → ((x.2.val : ℤ) + v) % (m : ℤ) = y.2.val := by
    intro v hv
    rw [hv, hd, show (x.2.val : ℤ) + ((y.2.val : ℤ) - x.2.val + t * m) = y.2.val + t * m by ring,
      Int.add_mul_emod_self_right]
    exact Int.emod_eq_of_lt (by omega) (by have := y.2.isLt; omega)
  cases hx : x.1
  · refine walk_of_list m Δ L hm x y (inter as bs) ?_ ?_ ?_ ?_
    · intro k hk; rcases inter_mem as bs k hk with h | h
      · exact lt_of_le_of_lt (h3 k h) he
      · exact lt_of_le_of_lt (h4 k h) he
    · rw [inter_len as bs hlen]; omega
    · rw [inter_fs, ← hs, hx]
    · rw [hx, inter_ssum_f as bs hlen]; exact hpos _ h5.symm
  · refine walk_of_list m Δ L hm x y (inter bs as) ?_ ?_ ?_ ?_
    · intro k hk; rcases inter_mem bs as k hk with h | h
      · exact lt_of_le_of_lt (h4 k h) he
      · exact lt_of_le_of_lt (h3 k h) he
    · rw [inter_len bs as hlen.symm]; omega
    · rw [inter_fs, ← hs, hx]
    · rw [hx, inter_ssum_t as bs hlen]; exact hpos _ h5.symm

/-- odd walks: `v = (2^a0 - 1) + (pw as - pw bs)` realizes displacement `v` from side `false`
and `-v` from side `true` -/
lemma walk_odd (m Δ L e P : ℕ) (hm : 0 < m) (he : e < Δ) (hL : 2 * P + 1 ≤ L)
    (x y : Bool × Fin m) (hs : x.1 ≠ y.1) (a0 : ℕ) (ha0 : a0 ≤ e) (as bs : List ℕ)
    (h1 : as.length = P) (h2 : bs.length = P) (h3 : ∀ a ∈ as, a ≤ e) (h4 : ∀ b ∈ bs, b ≤ e)
    (t : ℤ)
    (hd : (2 ^ a0 - 1) + (pw as - pw bs) =
      (if x.1 then (x.2.val : ℤ) - y.2.val else (y.2.val : ℤ) - x.2.val) + t * m) :
    HasWalkWithin (knodelAdj m Δ) x y L := by
  have hlen : as.length = bs.length := by omega
  have hy := y.2.isLt
  cases hx : x.1
  · have hy1 : y.1 = true := by cases h : y.1 <;> simp_all
    refine walk_of_list m Δ L hm x y (a0 :: inter bs as) ?_ ?_ ?_ ?_
    · intro k hk; simp only [List.mem_cons] at hk
      rcases hk with hk | hk
      · omega
      · rcases inter_mem bs as k hk with h | h
        · exact lt_of_le_of_lt (h4 k h) he
        · exact lt_of_le_of_lt (h3 k h) he
    · simp only [List.length_cons]; rw [inter_len bs as hlen.symm]; omega
    · rw [hx]; simp only [fs, Bool.not_false]; rw [inter_fs, hy1]
    · rw [hx]; simp only [ssum, Bool.not_false, Bool.false_eq_true, ↓reduceIte]
      rw [inter_ssum_t as bs hlen]
      simp only [hx, Bool.false_eq_true, ↓reduceIte] at hd
      have : (x.2.val : ℤ) + (off a0 + (pw as - pw bs)) = y.2.val + t * m := by
        simp only [off]; linarith
      rw [this, Int.add_mul_emod_self_right]
      exact Int.emod_eq_of_lt (by omega) (by omega)
  · have hy1 : y.1 = false := by cases h : y.1 <;> simp_all
    refine walk_of_list m Δ L hm x y (a0 :: inter bs as) ?_ ?_ ?_ ?_
    · intro k hk; simp only [List.mem_cons] at hk
      rcases hk with hk | hk
      · omega
      · rcases inter_mem bs as k hk with h | h
        · exact lt_of_le_of_lt (h4 k h) he
        · exact lt_of_le_of_lt (h3 k h) he
    · simp only [List.length_cons]; rw [inter_len bs as hlen.symm]; omega
    · rw [hx]; simp only [fs, Bool.not_true]; rw [inter_fs, hy1]
    · rw [hx]; simp only [ssum, Bool.not_true, ↓reduceIte]
      rw [inter_ssum_f bs as hlen.symm]
      simp only [hx, ↓reduceIte] at hd
      have : (x.2.val : ℤ) + (-off a0 + (pw bs - pw as)) = y.2.val + (-t) * m := by
        simp only [off]; linarith
      rw [this, Int.add_mul_emod_self_right]
      exact Int.emod_eq_of_lt (by omega) (by omega)

/-- choose a representative of a residue in an interval of length ≥ m -/
lemma pick_rep (m : ℕ) (D lo hi : ℤ) (hD1 : -(m : ℤ) < D) (hD2 : D < m) (hlo : lo ≤ 0)
    (hhi : 0 ≤ hi) (hlen : (m : ℤ) ≤ hi - lo + 1) : ∃ t : ℤ, lo ≤ D + t * m ∧ D + t * m ≤ hi := by
  by_cases h1 : lo ≤ D ∧ D ≤ hi
  · exact ⟨0, by simpa using h1⟩
  · rcases lt_or_ge D lo with h | h
    · exact ⟨1, by omega, by omega⟩
    · exact ⟨-1, by omega, by omega⟩

end KnodelOP

-- ===== Main =====

namespace KnodelOP
open Boundless.Problems.Curated.KnodelGraphDiameterBound

lemma fine_odd (e p : ℕ) (h : e + 2 ≤ 4 * p) :
    ∀ d : ℤ, -(2 ^ e - 1) ≤ d → d ≤ 2 ^ e - 1 → R e p d := by
  intro d h1 h2
  have key : ∀ k : ℕ, (k : ℤ) ≤ 2 ^ e - 1 → R e p k := by
    intro k hk
    apply CL e p h k
    have : (k : ℤ) < 2 ^ e := by linarith
    exact_mod_cast this
  rcases le_or_gt 0 d with hd | hd
  · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hd
    exact key k h2
  · obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -d by linarith)
    have := R_neg (key k (by linarith))
    rwa [← hk, neg_neg] at this

lemma fine_even (e p : ℕ) (he : 1 ≤ e) (h : e + 1 ≤ 4 * p) (hp : 1 ≤ p) :
    ∀ d : ℤ, -(2 ^ (e - 1)) ≤ d → d ≤ 2 ^ (e - 1) → R e p d := by
  have hpow : (2 : ℤ) ^ e = 2 * 2 ^ (e - 1) := by
    rw [← pow_succ']; congr 1; omega
  have top : R e p (2 ^ (e - 1)) := by
    have h1 : R e 1 (2 ^ (e - 1)) :=
      ⟨[e], [e - 1], rfl, rfl, by simp, by simp, by simp [pw]; rw [hpow]; ring⟩
    exact R_pad h1 hp
  have key : ∀ k : ℕ, (k : ℤ) ≤ 2 ^ (e - 1) → R e p k := by
    intro k hk
    rcases lt_or_eq_of_le hk with hlt | heq
    · apply R_mono (CL (e - 1) p (by omega) k (by exact_mod_cast hlt)) (by omega)
    · rw [heq]; exact top
  intro d h1 h2
  rcases le_or_gt 0 d with hd | hd
  · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hd
    exact key k h2
  · obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -d by linarith)
    have := R_neg (key k (by linarith))
    rwa [← hk, neg_neg] at this

theorem solution : Goal := by
  intro Δ m hΔ hm x y
  obtain ⟨e, rfl⟩ : ∃ e, Δ = e + 1 := ⟨Δ - 1, by omega⟩
  have he1 : 1 ≤ e := by omega
  set M := 2 ^ e with hMdef
  have hM2 : 2 ≤ M := by
    have : 2 ^ 1 ≤ 2 ^ e := Nat.pow_le_pow_right (by norm_num) he1
    simpa [hMdef] using this
  have hpowΔ : 2 ^ (e + 1) = 2 * M := by rw [pow_succ]; ring
  rw [hpowΔ] at hm
  have hmM : M ≤ m := by omega
  have hm0 : 0 < m := by omega
  set H := M - 1 with hHdef
  have hH1 : 1 ≤ H := by omega
  set c := (e + 2) / 2 with hcdef
  have hc : ceilDiv (e + 1) 2 = c := by unfold ceilDiv; omega
  set p := (c + 1) / 2 with hpdef
  have hp1 : 1 ≤ p := by omega
  have hden : 2 ^ (e + 1) - 2 = 2 * H := by rw [hpowΔ]; omega
  set q := ceilDiv (2 * m - 2) (2 ^ (e + 1) - 2) with hqdef
  have hq : q = (2 * m - 2 + 2 * H - 1) / (2 * H) := by simp only [hqdef, ceilDiv, hden]
  have hdm := Nat.div_add_mod (2 * m - 2 + 2 * H - 1) (2 * H)
  have hmod := Nat.mod_lt (2 * m - 2 + 2 * H - 1) (show 0 < 2 * H by omega)
  rw [← hq] at hdm
  have hqH : m - 1 ≤ q * H := by
    have e1 : 2 * H * q = 2 * (q * H) := by ring
    rw [e1] at hdm
    generalize q * H = Q at hdm ⊢
    omega
  have hq1 : 1 ≤ q := by
    by_contra hq0
    have h0 : q = 0 := by omega
    rw [h0, mul_zero, zero_add] at hdm
    omega
  have hqM : q = 1 → m = M := by
    intro h1; rw [h1, mul_one] at hdm; omega
  rw [hc]
  have hHz : (H : ℤ) = 2 ^ e - 1 := by
    rw [hHdef, hMdef]; push_cast [show 1 ≤ 2 ^ e from Nat.one_le_two_pow]; ring
  have hH0 : (0 : ℤ) ≤ H := by positivity
  have hqH' : (m : ℤ) - 1 ≤ q * H := by
    have h3 : ((m - 1 : ℕ) : ℤ) ≤ ((q * H : ℕ) : ℤ) := by exact_mod_cast hqH
    push_cast [show 1 ≤ m by omega] at h3
    linarith
  -- generic coverage
  have cover_even : ∀ (P : ℕ) (I : ℤ), (∀ d : ℤ, -I ≤ d → d ≤ I → R e P d) → 0 ≤ I →
      (m : ℤ) ≤ 2 * I + 1 → 2 * P ≤ c + q → x.1 = y.1 →
      HasWalkWithin (knodelAdj m (e + 1)) x y (c + q) := by
    intro P I hR hI0 hIm hPL hs
    have hx := x.2.isLt
    have hy := y.2.isLt
    obtain ⟨t, ht1, ht2⟩ := pick_rep m ((y.2.val : ℤ) - x.2.val) (-I) I
      (by omega) (by omega) (by linarith) hI0 (by linarith)
    exact walk_even m (e + 1) (c + q) e P hm0 (by omega) hPL x y hs _ (hR _ ht1 ht2) t rfl
  have cover_odd : ∀ (P : ℕ) (I : ℤ), (∀ d : ℤ, -I ≤ d → d ≤ I → R e P d) → 0 ≤ I →
      (H : ℤ) ≤ 2 * I + 1 → (m : ℤ) ≤ H + 2 * I + 1 → 2 * P + 1 ≤ c + q → x.1 ≠ y.1 →
      HasWalkWithin (knodelAdj m (e + 1)) x y (c + q) := by
    intro P I hR hI0 hHI hIm hPL hs
    have hx := x.2.isLt
    have hy := y.2.isLt
    set D : ℤ := if x.1 then (x.2.val : ℤ) - y.2.val else (y.2.val : ℤ) - x.2.val with hD
    have hD1 : -(m : ℤ) < D := by rw [hD]; split_ifs <;> omega
    have hD2 : D < m := by rw [hD]; split_ifs <;> omega
    obtain ⟨t, ht1, ht2⟩ := pick_rep m D (-I) (H + I) hD1 hD2 (by linarith) (by linarith)
      (by linarith)
    by_cases hv : D + t * m ≤ I
    · obtain ⟨as, bs, h1, h2, h3, h4, h5⟩ := hR (D + t * m) ht1 hv
      exact walk_odd m (e + 1) (c + q) e P hm0 (by omega) hPL x y hs 0 (by omega) as bs
        h1 h2 h3 h4 t (by rw [← hD, pow_zero]; linarith)
    · obtain ⟨as, bs, h1, h2, h3, h4, h5⟩ := hR (D + t * m - H) (by linarith) (by linarith)
      exact walk_odd m (e + 1) (c + q) e P hm0 (by omega) hPL x y hs e (le_refl _) as bs
        h1 h2 h3 h4 t (by rw [← hD, ← hHz]; linarith)
  by_cases hcodd : c % 2 = 1
  · -- ρ = H
    have hfine : ∀ d : ℤ, -(H : ℤ) ≤ d → d ≤ H → R e p d := by
      intro d h1 h2
      exact fine_odd e p (by omega) d (by rw [← hHz]; exact h1) (by rw [← hHz]; exact h2)
    have grow := R_grow e p H H hHz (by linarith) (fun d h1 h2 => hfine d h1 h2)
    by_cases hs : x.1 = y.1
    · set j := (q - 1) / 2 with hjdef
      have hj : q ≤ 2 * j + 2 := by omega
      have hjH : (0 : ℤ) ≤ j * H := by positivity
      have hmul : (q : ℤ) * H ≤ (2 * j + 2) * H :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hj) hH0
      exact cover_even (p + j) (j * H + H) (grow j) (by positivity) (by linarith) (by omega) hs
    · by_cases hq1' : q = 1
      · have hmM' := hqM hq1'
        set D : ℤ := if x.1 then (x.2.val : ℤ) - y.2.val else (y.2.val : ℤ) - x.2.val with hD
        have hMpos : (0 : ℤ) < M := by positivity
        have hz0 : 0 ≤ (D + 1) % (M : ℤ) := Int.emod_nonneg _ (by omega)
        have hzlt : (D + 1) % (M : ℤ) < M := Int.emod_lt_of_pos _ hMpos
        set z : ℕ := ((D + 1) % (M : ℤ)).toNat with hz
        have hzz : (z : ℤ) = (D + 1) % (M : ℤ) := by rw [hz]; exact Int.toNat_of_nonneg hz0
        have hzM : z < 2 ^ e := by
          have : (z : ℤ) < M := by rw [hzz]; exact hzlt
          have : z < M := by exact_mod_cast this
          simpa [hMdef] using this
        obtain ⟨as, bs, h1, h2, h3, h4, t, ht⟩ := Mod e p (by omega) hp1 z hzM
        obtain ⟨a0, as', rfl⟩ : ∃ a0 as', as = a0 :: as' := by
          cases as with
          | nil => simp at h1; omega
          | cons a as' => exact ⟨a, as', rfl⟩
        have hdiv := Int.emod_add_mul_ediv (D + 1) (M : ℤ)
        have hMz : ((2 : ℤ) ^ e) = (M : ℤ) := by simp [hMdef]
        have hMm : (m : ℤ) = M := by exact_mod_cast hmM'
        refine walk_odd m (e + 1) (c + q) e (p - 1) hm0 (by omega) (by omega) x y hs a0
          (h3 a0 (by simp)) as' bs (by simp at h1; omega) h2
          (fun a ha => h3 a (by simp [ha])) h4 (t - (D + 1) / (M : ℤ)) ?_
        rw [← hD, hMm]
        rw [pw_cons, hMz] at ht
        linear_combination ht + hzz + hdiv
      · set j := q / 2 - 1 with hjdef
        have hj : q ≤ 2 * j + 3 := by omega
        have hj2 : 2 * j + 2 ≤ q := by omega
        have hjH : (0 : ℤ) ≤ j * H := by positivity
        have hmul : (q : ℤ) * H ≤ (2 * j + 3) * H :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hj) hH0
        exact cover_odd (p + j) (j * H + H) (grow j) (by positivity) (by linarith)
          (by linarith) (by omega) hs
  · -- c even, ρ = 2^(e-1), H = 2ρ - 1
    have hρ : (2 : ℤ) * 2 ^ (e - 1) = H + 1 := by
      rw [hHz, ← pow_succ']; rw [show e - 1 + 1 = e by omega]; ring
    have hfine : ∀ d : ℤ, -(2 ^ (e - 1) : ℤ) ≤ d → d ≤ 2 ^ (e - 1) → R e p d :=
      fine_even e p he1 (by omega) hp1
    have grow := R_grow e p (2 ^ (e - 1)) H hHz (by linarith) hfine
    have hρ0 : (0 : ℤ) ≤ 2 ^ (e - 1) := by positivity
    by_cases hs : x.1 = y.1
    · set j := q / 2 with hjdef
      have hj : q ≤ 2 * j + 1 := by omega
      have hjH : (0 : ℤ) ≤ j * H := by positivity
      have hmul : (q : ℤ) * H ≤ (2 * j + 1) * H :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hj) hH0
      exact cover_even (p + j) (j * H + 2 ^ (e - 1)) (grow j) (by positivity) (by linarith)
        (by omega) hs
    · set j := (q - 1) / 2 with hjdef
      have hj : q ≤ 2 * j + 2 := by omega
      have hjH : (0 : ℤ) ≤ j * H := by positivity
      have hmul : (q : ℤ) * H ≤ (2 * j + 2) * H :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hj) hH0
      exact cover_odd (p + j) (j * H + 2 ^ (e - 1)) (grow j) (by positivity) (by linarith)
        (by linarith) (by omega) hs

end KnodelOP

theorem BR.solution : Boundless.Problems.Curated.KnodelGraphDiameterBound.Goal :=
  KnodelOP.solution

