import Boundless.Problems.Curated.DoesTheFlipGraphOfRSignotopesHaveMinimum

/-!
A 4-signotope on 8 elements with only 4 flip-neighbours, refuting the minimum-degree part
of the Felsner–Weil conjecture (`n - r + 1 = 5` for `r = 4`, `n = 8`).

The signotope `σ₀` is `+` exactly on the 18 four-subsets
`0124 0134 0234 1234 0125 0135 0235 1235 0145 2456 3456 2457 3457 2367 2467 3467 2567 3567`
of `{0,…,7}`; its only flippable four-subsets are `0123`, `0145`, `2367`, `4567`.
Subsets of `Fin 8` are encoded by their bit codes (sum of `2^i` over the elements).
-/

namespace SignotopeFlipCex

open Boundless.Problems.Curated.SignotopeFlipGraphConnectivity

/-- Bit code of a subset of `Fin 8`. -/
def code (s : Finset (Fin 8)) : ℕ :=
  ((List.finRange 8).filter (fun i => decide (i ∈ s))).foldr (fun i acc => 2 ^ (i : ℕ) + acc) 0

/-- Codes of the four-subsets on which `σ₀` is `+`. -/
def plusCodes : List ℕ :=
  [23, 27, 29, 30, 39, 43, 45, 46, 51, 116, 120, 180, 184, 204, 212, 216, 228, 232]

/-- The sign function of `σ₀` on finsets. -/
def f0 (s : Finset (Fin 8)) : Bool := plusCodes.contains (code s)

/-- `f0` with the sign of `X` changed. -/
def gflip (X t : Finset (Fin 8)) : Bool := if t = X then !f0 t else f0 t

/-- A decidable restatement of the signotope condition for sign functions on finsets. -/
def SigOK (g : Finset (Fin 8) → Bool) : Prop :=
  ∀ T ∈ (Finset.univ : Finset (Finset (Fin 8))).filter (fun T => T.card = 5),
    ∀ a ∈ T, ∀ b ∈ T, ∀ c ∈ T, a < b → b < c →
      ¬ (g (T.erase a) = g (T.erase c) ∧ g (T.erase a) ≠ g (T.erase b))

instance (g : Finset (Fin 8) → Bool) : Decidable (SigOK g) := by
  unfold SigOK; infer_instance

/-- Codes of the four flippable subsets `0123`, `0145`, `2367`, `4567`. -/
def flipCodes : List ℕ := [15, 51, 204, 240]

theorem f0_ok : SigOK f0 := by decide +kernel

/-- For each non-flippable four-set `X` (by code): an element `y ∉ X` and `a < b < c` in
`X ∪ {y}` witnessing that the flip of `σ₀` at `X` violates the signotope condition. -/
def witTable : List (ℕ × Fin 8 × Fin 8 × Fin 8 × Fin 8) :=
  [(23, 5, 0, 2, 5), (39, 4, 0, 2, 4), (71, 3, 0, 3, 6), (135, 3, 0, 3, 7), (27, 2, 0, 2, 3), (43, 2, 0, 2, 3),
   (75, 2, 0, 2, 3), (139, 2, 0, 2, 3), (83, 2, 0, 2, 4), (147, 2, 0, 2, 4), (99, 2, 0, 2, 5), (163, 2, 0, 2, 5),
   (195, 2, 0, 2, 6), (29, 1, 0, 1, 2), (45, 1, 0, 1, 2), (77, 1, 0, 1, 2), (141, 1, 0, 1, 2), (53, 6, 0, 2, 6),
   (85, 1, 0, 1, 2), (149, 1, 0, 1, 2), (101, 1, 0, 1, 2), (165, 1, 0, 1, 2), (197, 1, 0, 1, 2), (57, 2, 0, 2, 3),
   (89, 1, 0, 1, 3), (153, 1, 0, 1, 3), (105, 1, 0, 1, 3), (169, 1, 0, 1, 3), (201, 1, 0, 1, 3), (113, 1, 0, 1, 4),
   (177, 1, 0, 1, 4), (209, 1, 0, 1, 4), (225, 1, 0, 1, 5), (30, 0, 0, 1, 4), (46, 0, 0, 1, 5), (78, 7, 1, 2, 7),
   (142, 6, 1, 2, 6), (54, 0, 0, 1, 2), (86, 0, 0, 1, 6), (150, 0, 0, 1, 7), (102, 0, 0, 1, 6), (166, 0, 0, 1, 7),
   (198, 3, 1, 2, 3), (58, 0, 0, 1, 3), (90, 0, 0, 1, 6), (154, 0, 0, 1, 7), (106, 0, 0, 1, 6), (170, 0, 0, 1, 7),
   (202, 4, 1, 3, 4), (114, 0, 0, 1, 6), (178, 0, 0, 1, 7), (210, 5, 1, 5, 6), (226, 4, 1, 4, 5), (60, 0, 0, 2, 4),
   (92, 0, 0, 2, 6), (156, 0, 0, 2, 7), (108, 0, 0, 2, 6), (172, 0, 0, 2, 7), (116, 7, 2, 4, 7), (180, 6, 2, 4, 6),
   (212, 3, 2, 3, 4), (228, 3, 2, 3, 5), (120, 2, 2, 3, 4), (184, 2, 2, 3, 4), (216, 2, 2, 3, 6), (232, 2, 2, 3, 6)]

/-- Look up the witness for a code. -/
def wit (k : ℕ) : Fin 8 × Fin 8 × Fin 8 × Fin 8 :=
  ((witTable.find? (fun e => e.1 == k)).map (·.2)).getD (0, 0, 0, 0)

/-- `T, a, b, c` violate the signotope condition for `g`. -/
def Viol (g : Finset (Fin 8) → Bool) (T : Finset (Fin 8)) (a b c : Fin 8) : Prop :=
  T.card = 5 ∧ a ∈ T ∧ b ∈ T ∧ c ∈ T ∧ a < b ∧ b < c ∧
    g (T.erase a) = g (T.erase c) ∧ g (T.erase a) ≠ g (T.erase b)

instance (g : Finset (Fin 8) → Bool) (T : Finset (Fin 8)) (a b c : Fin 8) :
    Decidable (Viol g T a b c) := by
  unfold Viol; infer_instance

theorem flips_ok : ∀ X ∈ (Finset.univ : Finset (Finset (Fin 8))).filter (fun X => X.card = 4),
    flipCodes.contains (code X) = true ∨
      Viol (gflip X) (insert (wit (code X)).1 X) (wit (code X)).2.1 (wit (code X)).2.2.1
        (wit (code X)).2.2.2 := by
  decide +kernel

lemma not_sig_of_viol {g : Finset (Fin 8) → Bool} {T : Finset (Fin 8)} {a b c : Fin 8}
    (h : Viol g T a b c) : ¬ IsSignotope (fun s : RSub 8 4 => g s.1) := by
  obtain ⟨hT, ha, hb, hc, hab, hbc, h1, h2⟩ := h
  intro hs
  exact hs T hT a b c ha hb hc hab hbc ⟨h1, h2⟩

/-- The four-subsets whose code is a flippable code. -/
def L : Finset (Finset (Fin 8)) :=
  (Finset.univ : Finset (Finset (Fin 8))).filter
    (fun X => X.card = 4 ∧ flipCodes.contains (code X) = true)

theorem L_card : L.card = 4 := by decide +kernel

lemma isSig_of {g : Finset (Fin 8) → Bool} (h : SigOK g) :
    IsSignotope (fun s : RSub 8 4 => g s.1) := by
  intro T hT a b c ha hb hc hab hbc
  exact h T (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hT⟩) a ha b hb c hc hab hbc

lemma sigOK_of {g : Finset (Fin 8) → Bool} (h : IsSignotope (fun s : RSub 8 4 => g s.1)) :
    SigOK g := by
  intro T hT a ha b hb c hc hab hbc
  exact h T (Finset.mem_filter.mp hT).2 a b c ha hb hc hab hbc

/-- The counterexample signotope. -/
def S0 : Signotope 8 4 := ⟨fun s => f0 s.1, isSig_of f0_ok⟩

section Degree

open Classical

/-- Change the sign of `f` at the single subset `s`. -/
def flipAt {n r : ℕ} (f : RSub n r → Bool) (s : RSub n r) : RSub n r → Bool :=
  Function.update f s (!f s)

lemma diff_flipAt {n r : ℕ} (f : RSub n r → Bool) (s : RSub n r) :
    (Finset.univ.filter fun t => f t ≠ flipAt f s t) = {s} := by
  rw [Finset.eq_singleton_iff_unique_mem]
  refine ⟨?_, ?_⟩
  · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    unfold flipAt
    rw [Function.update_self]
    exact (by decide : ∀ b : Bool, b ≠ !b) (f s)
  · intro t ht
    by_contra h
    have ht' := (Finset.mem_filter.mp ht).2
    unfold flipAt at ht'
    rw [Function.update_of_ne h] at ht'
    exact ht' rfl

lemma flipAdj_iff {n r : ℕ} (σ τ : Signotope n r) :
    FlipAdj σ τ ↔ ∃ s, τ.1 = flipAt σ.1 s := by
  constructor
  · intro h
    unfold FlipAdj at h
    obtain ⟨s, hs⟩ := Finset.card_eq_one.mp h
    refine ⟨s, funext fun t => ?_⟩
    have hmem : t ∈ Finset.univ.filter (fun s : RSub n r => σ.1 s ≠ τ.1 s) ↔ t = s := by
      rw [hs]; simp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
    by_cases ht : t = s
    · subst ht
      have h1 := hmem.2 rfl
      simp only [flipAt, Function.update_self]
      cases h2 : σ.1 t <;> cases h3 : τ.1 t <;> simp_all
    · have h1 : σ.1 t = τ.1 t := by
        by_contra hc; exact ht (hmem.1 hc)
      simp [flipAt, ht, h1]
  · rintro ⟨s, hs⟩
    unfold FlipAdj
    rw [hs, diff_flipAt]
    simp

/-- The degree of `σ` in `G_n^r` equals its number of flippable `r`-subsets. -/
theorem degree_eq_card_flippable {n r : ℕ} (σ : Signotope n r) :
    (Finset.univ.filter (fun τ : Signotope n r => FlipAdj σ τ)).card =
      (Finset.univ.filter (fun s : RSub n r => IsSignotope (flipAt σ.1 s))).card := by
  symm
  apply Finset.card_bij (fun s hs => (⟨flipAt σ.1 s, (Finset.mem_filter.mp hs).2⟩ : Signotope n r))
  · intro s _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact (flipAdj_iff _ _).2 ⟨s, rfl⟩
  · intro s1 _ s2 _ heq
    by_contra hne
    have e1 : flipAt σ.1 s1 s1 = !σ.1 s1 := by simp [flipAt]
    have e2 : flipAt σ.1 s2 s1 = σ.1 s1 := by simp [flipAt, hne]
    have h3 : flipAt σ.1 s1 s1 = flipAt σ.1 s2 s1 :=
      congrArg (fun x : Signotope n r => x.1 s1) heq
    rw [e1, e2] at h3
    cases h : σ.1 s1 <;> simp [h] at h3
  · intro τ hτ
    obtain ⟨s, hs⟩ := (flipAdj_iff σ τ).1 (Finset.mem_filter.mp hτ).2
    refine ⟨s, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [← hs]; exact τ.2
    · exact Subtype.ext hs.symm

lemma flipAt_S0 (X : RSub 8 4) : flipAt S0.1 X = fun s => gflip X.1 s.1 := by
  funext s
  by_cases h : s = X
  · subst h
    simp [flipAt, gflip, S0]
  · have h' : s.1 ≠ X.1 := fun e => h (Subtype.ext e)
    simp [flipAt, gflip, S0, Function.update_of_ne h, h']

theorem deg_S0 : (Finset.univ.filter (fun τ : Signotope 8 4 => FlipAdj S0 τ)).card ≤ 4 := by
  rw [degree_eq_card_flippable]
  calc (Finset.univ.filter (fun s : RSub 8 4 => IsSignotope (flipAt S0.1 s))).card
      ≤ L.card := by
        apply Finset.card_le_card_of_injOn (fun s => s.1)
        · intro s hs
          have hs' := (Finset.mem_filter.mp hs).2
          have hsig : IsSignotope (fun t : RSub 8 4 => gflip s.1 t.1) := by
            rw [← flipAt_S0 s]
            exact hs'
          rcases flips_ok s.1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, s.2⟩) with h | h
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, s.2, h⟩
          · exact absurd hsig (not_sig_of_viol h)
        · intro a _ b _ hab
          exact Subtype.ext hab
    _ = 4 := L_card

end Degree

end SignotopeFlipCex

open SignotopeFlipCex in
theorem BR.solution : ¬ Boundless.Problems.Curated.SignotopeFlipGraphConnectivity.Goal := by
  intro h
  have h1 := (h 4 8 (by decide) (by decide)).1 S0
  have h2 := deg_S0
  omega
