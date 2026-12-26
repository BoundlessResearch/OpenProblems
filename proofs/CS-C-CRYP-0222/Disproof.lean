/-
Kernel-verified Lean 4 disproof of CS-C-CRYP-0222
(Boura–Canteaut–Jean–Suder Conjecture 1, DCC 2019 / IACR ePrint 2018/617 / Carlet 2021 p. 408).

Constructs explicit involutive permutations `F₆, G₆ : (Fin 6 → Bool) → (Fin 6 → Bool)` from two
6-element Sidon sets (quadratic bent indicator functions) in `𝔽₂⁴`,
  `S₀ = {0, 1, 2, 4, 8, 15}` and `S₁ = {0, 1, 3, 6, 8, 12}`,
lifted to `𝔽₂⁶ = 𝔽₂⁴ × 𝔽₂ × 𝔽₂` via `F₆(u, z, t) = (u, z, t ⊕ 1_{u ∈ S₀ ∧ z = 0})` and
`G₆(u, z, t) = (u, z, t ⊕ 1_{u ∈ S₁ ∧ z = 0})`.
Proves:
  1. `F₆` and `G₆` are involutions, hence bijective.
  2. `DDT(F₆) = DDT(G₆)` everywhere (`IsDDTEquivalent F₆ G₆`).
  3. All 64 DDT rows of `F₆` are pairwise distinct (`HasPairwiseDistinctDDTRows F₆`).
  4. `G₆` is not of the form `x ↦ F₆(x ⊕ c) ⊕ d` for any `c, d : Fin 6 → Bool`
     (`¬ IsTrivialDDTShift F₆ G₆`).

Therefore `theorem BR.solution : ¬ Boundless.Problems.Curated.DDTEquivalenceTriviality.Goal`.
-/
import Boundless.Problems.Curated.DDTEquivalenceTriviality

namespace CS_C_CRYP_0222_Disproof

open Boundless.Problems.Curated.DDTEquivalenceTriviality

/-- Local alias for `Boundless.Problems.Curated.DDTEquivalenceTriviality.BitVec 6`. -/
private abbrev V6 := Fin 6 → Bool

private def b2n (b : Bool) : Nat := if b then 1 else 0

/-- Pack the lower 5 coordinates `(x 0, ..., x 4)` of `V6` into `Fin 32`. -/
private def lo5 (x : V6) : Fin 32 :=
  ⟨b2n (x 0) + 2 * b2n (x 1) + 4 * b2n (x 2) + 8 * b2n (x 3) + 16 * b2n (x 4), by
    cases x 0 <;> cases x 1 <;> cases x 2 <;> cases x 3 <;> cases x 4 <;> decide⟩

/-- Reconstruct a `V6` vector from its lower 5 bits `k : Fin 32` and top bit `t : Bool`. -/
private def mkVec (k : Fin 32) (t : Bool) : V6 := fun i =>
  match i.1 with
  | 0 => k.1.testBit 0
  | 1 => k.1.testBit 1
  | 2 => k.1.testBit 2
  | 3 => k.1.testBit 3
  | 4 => k.1.testBit 4
  | _ => t

/-- Bitwise XOR on `Fin 32`. -/
private def xor32 (u v : Fin 32) : Fin 32 :=
  ⟨(u.1 ^^^ v.1) % 32, Nat.mod_lt _ (by decide)⟩

private lemma lo5_mkVec (k : Fin 32) (t : Bool) : lo5 (mkVec k t) = k := by
  have h : ∀ u : Fin 32, lo5 (mkVec u false) = u := by decide
  simpa [lo5, mkVec] using h k

private lemma mkVec_lo5 (x : V6) : mkVec (lo5 x) (x 5) = x := by
  have h5 : ∀ b0 b1 b2 b3 b4 : Bool,
      let n := b2n b0 + 2 * b2n b1 + 4 * b2n b2 + 8 * b2n b3 + 16 * b2n b4
      n.testBit 0 = b0 ∧ n.testBit 1 = b1 ∧ n.testBit 2 = b2 ∧ n.testBit 3 = b3 ∧ n.testBit 4 = b4 := by
    decide
  obtain ⟨t0, t1, t2, t3, t4⟩ := h5 (x 0) (x 1) (x 2) (x 3) (x 4)
  funext i
  match i with
  | ⟨0, _⟩ => exact t0
  | ⟨1, _⟩ => exact t1
  | ⟨2, _⟩ => exact t2
  | ⟨3, _⟩ => exact t3
  | ⟨4, _⟩ => exact t4
  | ⟨5, _⟩ => rfl

private def equiv32x2 : V6 ≃ Fin 32 × Bool where
  toFun x := (lo5 x, x 5)
  invFun p := mkVec p.1 p.2
  left_inv x := mkVec_lo5 x
  right_inv p := Prod.ext (lo5_mkVec p.1 p.2) rfl

private lemma lo5_xorVec (x y : V6) : lo5 (xorVec x y) = xor32 (lo5 x) (lo5 y) := by
  have h : ∀ u v : Fin 32, lo5 (xorVec (mkVec u false) (mkVec v false)) = xor32 u v := by decide
  have hx := mkVec_lo5 x
  have hy := mkVec_lo5 y
  have hlo : lo5 (xorVec x y) = lo5 (xorVec (mkVec (lo5 x) false) (mkVec (lo5 y) false)) := by
    apply Fin.ext
    change b2n (xor (x 0) (y 0)) + 2 * b2n (xor (x 1) (y 1)) + 4 * b2n (xor (x 2) (y 2)) +
        8 * b2n (xor (x 3) (y 3)) + 16 * b2n (xor (x 4) (y 4)) =
      b2n (xor (mkVec (lo5 x) false 0) (mkVec (lo5 y) false 0)) +
      2 * b2n (xor (mkVec (lo5 x) false 1) (mkVec (lo5 y) false 1)) +
      4 * b2n (xor (mkVec (lo5 x) false 2) (mkVec (lo5 y) false 2)) +
      8 * b2n (xor (mkVec (lo5 x) false 3) (mkVec (lo5 y) false 3)) +
      16 * b2n (xor (mkVec (lo5 x) false 4) (mkVec (lo5 y) false 4))
    rw [← congrFun hx 0, ← congrFun hx 1, ← congrFun hx 2, ← congrFun hx 3, ← congrFun hx 4,
        ← congrFun hy 0, ← congrFun hy 1, ← congrFun hy 2, ← congrFun hy 3, ← congrFun hy 4]
    rfl
  rw [hlo, h (lo5 x) (lo5 y)]

private lemma xor32_cancel_left (u v : Fin 32) : xor32 (xor32 u v) u = v := by
  revert u v; decide

/-- Indicator of `S₀ × {0} ⊆ 𝔽₂⁴ × 𝔽₂` where `S₀ = {0, 1, 2, 4, 8, 15}`. -/
private def h0 (k : Fin 32) : Bool :=
  k.1 == 0 || k.1 == 1 || k.1 == 2 || k.1 == 4 || k.1 == 8 || k.1 == 15

/-- Indicator of `S₁ × {0} ⊆ 𝔽₂⁴ × 𝔽₂` where `S₁ = {0, 1, 3, 6, 8, 12}`. -/
private def h1 (k : Fin 32) : Bool :=
  k.1 == 0 || k.1 == 1 || k.1 == 3 || k.1 == 6 || k.1 == 8 || k.1 == 12

/-- Feistel-like involution `Φ h (u, z, t) = (u, z, t ⊕ h(u, z))` on `V6`. -/
private def liftMap (h : Fin 32 → Bool) (x : V6) : V6 := fun i =>
  if i = 5 then xor (x 5) (h (lo5 x)) else x i

private lemma lo5_liftMap (h : Fin 32 → Bool) (x : V6) : lo5 (liftMap h x) = lo5 x := rfl

private lemma liftMap_involutive (h : Fin 32 → Bool) : Function.Involutive (liftMap h) := by
  intro x
  funext i
  by_cases hi : i = 5
  · subst hi
    simp only [liftMap, ↓reduceIte, lo5_liftMap]
    cases x 5 <;> cases h (lo5 x) <;> rfl
  · simp only [liftMap, hi, ↓reduceIte]

private lemma liftMap_bijective (h : Fin 32 → Bool) : Function.Bijective (liftMap h) :=
  (liftMap_involutive h).bijective

/-- Exact derivative count on `Fin 32` for indicator `h`. -/
private def derivCount (h : Fin 32 → Bool) (α : Fin 32) (flag : Bool) : Nat :=
  ((List.finRange 32).filter (fun u => xor (h (xor32 u α)) (h u) == flag)).length

private lemma card_fin32_filter (p : Fin 32 → Bool) :
    (Finset.univ.filter (fun u : Fin 32 => p u = true)).card =
      ((List.finRange 32).filter p).length := by
  have hset : (Finset.univ.filter (fun u : Fin 32 => p u = true)) =
      ((List.finRange 32).filter p).toFinset := by
    ext u
    simp
  rw [hset, List.toFinset_card_of_nodup ((List.nodup_finRange 32).filter p)]

private lemma ddtEntry_liftMap_ne (h : Fin 32 → Bool) (a b : V6) (hne : lo5 a ≠ lo5 b) :
    ddtEntry (liftMap h) a b = 0 := by
  unfold ddtEntry
  convert Finset.card_empty
  rw [Finset.filter_eq_empty_iff]
  intro x _ heq
  have hlo := congrArg lo5 heq
  rw [lo5_xorVec, lo5_liftMap, lo5_liftMap, lo5_xorVec, xor32_cancel_left] at hlo
  exact hne hlo

private lemma ddtEntry_liftMap_eq (h : Fin 32 → Bool) (a b : V6) (heq : lo5 a = lo5 b) :
    ddtEntry (liftMap h) a b = 2 * derivCount h (lo5 a) (xor (a 5) (b 5)) := by
  classical
  unfold ddtEntry
  let A : Finset V6 := Finset.univ.filter (fun x : V6 =>
    xorVec (liftMap h (xorVec x a)) (liftMap h x) = b)
  let S : Finset (Fin 32) := Finset.univ.filter
    (fun u : Fin 32 => (xor (h (xor32 u (lo5 a))) (h u) == xor (a 5) (b 5)) = true)
  have hslice : ∀ t : Bool, (A.filter (fun x : V6 => x 5 = t)).card = S.card := by
    intro t
    refine Finset.card_bij (fun x _ => lo5 x) ?_ ?_ ?_
    · intro x hx
      have hxA := (Finset.mem_filter.mp hx).1
      have hxeq := (Finset.mem_filter.mp hxA).2
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      have h5 := congrFun hxeq 5
      simp only [xorVec, liftMap, ↓reduceIte, lo5_xorVec] at h5
      cases hx5 : x 5 <;> cases ha5 : a 5 <;> cases hb5 : b 5 <;>
        cases hh1 : h (xor32 (lo5 x) (lo5 a)) <;> cases hh2 : h (lo5 x) <;> simp_all
    · intro x₁ hx₁ x₂ hx₂ hlo
      have ht₁ := (Finset.mem_filter.mp hx₁).2
      have ht₂ := (Finset.mem_filter.mp hx₂).2
      exact equiv32x2.injective (Prod.ext hlo (ht₁.trans ht₂.symm))
    · intro u hu
      have huS := (Finset.mem_filter.mp hu).2
      refine ⟨mkVec u t, ?_, lo5_mkVec u t⟩
      rw [Finset.mem_filter]
      refine ⟨?_, rfl⟩
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      apply equiv32x2.injective
      apply Prod.ext
      · change lo5 (xorVec (liftMap h (xorVec (mkVec u t) a)) (liftMap h (mkVec u t))) = lo5 b
        rw [lo5_xorVec, lo5_liftMap, lo5_liftMap, lo5_xorVec, xor32_cancel_left, heq]
      · change xorVec (liftMap h (xorVec (mkVec u t) a)) (liftMap h (mkVec u t)) 5 = b 5
        simp only [xorVec, liftMap, ↓reduceIte, lo5_xorVec, lo5_mkVec]
        change xor (xor (xor t (a 5)) (h (xor32 u (lo5 a)))) (xor t (h u)) = b 5
        cases ht : t <;> cases ha5 : a 5 <;> cases hb5 : b 5 <;>
          cases hh1 : h (xor32 u (lo5 a)) <;> cases hh2 : h u <;> simp_all
  have hsplit : A.card =
      (A.filter (fun x : V6 => x 5 = true)).card + (A.filter (fun x : V6 => x 5 = false)).card := by
    have hnot : A.filter (fun x : V6 => ¬ x 5 = true) = A.filter (fun x : V6 => x 5 = false) := by
      ext x
      simp only [Finset.mem_filter]
      cases x 5 <;> simp
    rw [← hnot]
    exact (Finset.card_filter_add_card_filter_not (s := A) (p := fun x : V6 => x 5 = true)).symm
  have hcard : A.card = 2 * S.card := by
    rw [hsplit, hslice true, hslice false]
    omega
  have hS : S.card = derivCount h (lo5 a) (xor (a 5) (b 5)) :=
    card_fin32_filter (fun u => xor (h (xor32 u (lo5 a))) (h u) == xor (a 5) (b 5))
  have hA : (Finset.univ.filter (fun x : V6 =>
      xorVec (liftMap h (xorVec x a)) (liftMap h x) = b)).card = A.card := by
    congr 1
  rw [hA, hcard, hS]

private lemma derivCount_h0_eq_h1 :
    ∀ α : Fin 32, ∀ flag : Bool, derivCount h0 α flag = derivCount h1 α flag := by
  decide

private lemma derivCount_h0_gap :
    ∀ α : Fin 32, derivCount h0 α true < derivCount h0 α false := by
  decide

private lemma no_affine_shift_h0_h1 :
    ∀ α : Fin 32, ∀ e : Bool,
      (List.finRange 32).any (fun u => h1 u != xor (h0 (xor32 u α)) e) = true := by
  decide

private abbrev F6 : V6 → V6 := liftMap h0
private abbrev G6 : V6 → V6 := liftMap h1

private lemma F6_G6_ddt_equiv : IsDDTEquivalent F6 G6 := by
  intro a b
  by_cases hlo : lo5 a = lo5 b
  · rw [ddtEntry_liftMap_eq h0 a b hlo, ddtEntry_liftMap_eq h1 a b hlo, derivCount_h0_eq_h1]
  · rw [ddtEntry_liftMap_ne h0 a b hlo, ddtEntry_liftMap_ne h1 a b hlo]

private lemma F6_distinct_rows : HasPairwiseDistinctDDTRows F6 := by
  intro a₁ a₂ hrow
  have hpos : 0 < ddtEntry F6 a₁ a₁ := by
    rw [ddtEntry_liftMap_eq h0 a₁ a₁ rfl]
    have hgap := derivCount_h0_gap (lo5 a₁)
    have hxf : xor (a₁ 5) (a₁ 5) = false := Bool.xor_self (a₁ 5)
    rw [hxf]
    omega
  have hlo : lo5 a₂ = lo5 a₁ := by
    by_contra hne
    have hz : ddtEntry F6 a₂ a₁ = 0 := ddtEntry_liftMap_ne h0 a₂ a₁ hne
    have heq := hrow a₁
    omega
  have h5 : a₁ 5 = a₂ 5 := by
    by_contra hne
    have h1 := hrow a₁
    rw [ddtEntry_liftMap_eq h0 a₁ a₁ rfl, ddtEntry_liftMap_eq h0 a₂ a₁ hlo, hlo] at h1
    have hxf : xor (a₁ 5) (a₁ 5) = false := Bool.xor_self (a₁ 5)
    have hxt : xor (a₂ 5) (a₁ 5) = true := by
      cases ha1 : a₁ 5 <;> cases ha2 : a₂ 5 <;> simp_all
    rw [hxf, hxt] at h1
    have hgap := derivCount_h0_gap (lo5 a₁)
    omega
  exact equiv32x2.injective (Prod.ext hlo.symm h5)

private lemma F6_G6_not_trivial : ¬ IsTrivialDDTShift F6 G6 := by
  rintro ⟨c, d, hcd⟩
  have hany := no_affine_shift_h0_h1 (lo5 c) (xor (c 5) (d 5))
  rw [List.any_eq_true] at hany
  obtain ⟨u, _, hne⟩ := hany
  simp only [bne_iff_ne] at hne
  have h5 := congrFun (hcd (mkVec u false)) 5
  simp only [F6, G6, xorVec, liftMap, ↓reduceIte, lo5_xorVec, lo5_mkVec] at h5
  change xor false (h1 u) = xor (xor (xor false (c 5)) (h0 (xor32 u (lo5 c)))) (d 5) at h5
  have h5' : h1 u = xor (h0 (xor32 u (lo5 c))) (xor (c 5) (d 5)) := by
    cases ha : h1 u <;> cases hb : h0 (xor32 u (lo5 c)) <;> cases hc : c 5 <;> cases hd : d 5 <;>
      simp_all
  exact hne h5'

end CS_C_CRYP_0222_Disproof

theorem BR.solution : ¬ Boundless.Problems.Curated.DDTEquivalenceTriviality.Goal := by
  intro hGoal
  exact CS_C_CRYP_0222_Disproof.F6_G6_not_trivial
    (hGoal 6 (by decide) CS_C_CRYP_0222_Disproof.F6 CS_C_CRYP_0222_Disproof.G6
      (CS_C_CRYP_0222_Disproof.liftMap_bijective _)
      (CS_C_CRYP_0222_Disproof.liftMap_bijective _)
      CS_C_CRYP_0222_Disproof.F6_distinct_rows
      CS_C_CRYP_0222_Disproof.F6_G6_ddt_equiv)
