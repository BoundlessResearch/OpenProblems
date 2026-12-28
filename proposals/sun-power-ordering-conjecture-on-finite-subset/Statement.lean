import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.TypeTags.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.ZMod.Basic

/-!
# FM566: Sun Power-Ordering Conjecture on Finite Subsets of Groups Without Small Torsion

Primary source:
  Zhi-Wei Sun, "On permutations of {1, ..., n} and related topics",
  J. Algebraic Combin. (2021), Conjecture 4.1; arXiv:1811.10503v6 [math.CO].
  Also Kourovka Notebook Problem 20.100.
  URL: https://arxiv.org/abs/1811.10503

Follow-up status source:
  Dingying Ma, "On Distinct Powers in Finite Groups",
  arXiv:2611.13582v1 [math.GR] (November 10, 2026).
  URL: https://arxiv.org/abs/2611.13582

Verbatim Conjecture 4.1:
  "Let $n$ be a positive integer, and let $G$ be a group containing no element of order among
  $2,\ldots,n+1$. Then, for any $A\subseteq G$ with $|A|=n$, we may write
  $A=\{a_{1},\ldots,a_{n}\}$ with $a_{1},a_{2}^{2},\ldots,a_{n}^{n}$ pairwise distinct."

Formalization notes:
  - Universe-polymorphic `HasExactOrder {G : Type*} [Group G]` avoids the Lean 4 `BEq` mismatch
    (`!=` replaced with `≠`).
  - `SunPowerOrderingConjecture` directly encodes the universal statement over groups `G` with no
    elements of exact order in `2 .. n + 1` and `n`-element subsets `A : Finset G`.
  - Proved sanity theorems establish `not_hasExactOrder_one`, the universal `n = 1` base case
    `sunPowerOrdering_one`, torsion avoidance for `Multiplicative (ZMod 5)` in orders `2..4`
    (`multiplicative_zmod5_no_small_order`), and an explicit `n = 2` witness in
    `Multiplicative (ZMod 5)` (`multiplicative_zmod5_pair_example`).
-/

namespace DriveCurated.Batch185.FM566

/-- Element `g` of a group `G` has exact multiplicative order `k`. -/
def HasExactOrder {G : Type*} [Group G] (g : G) (k : ℕ) : Prop :=
  1 ≤ k ∧ g ^ k = 1 ∧ ∀ j : ℕ, 1 ≤ j → j < k → g ^ j ≠ 1

/--
**Sun Power-Ordering Conjecture** (Zhi-Wei Sun, `arXiv:1811.10503`, Conjecture 4.1;
Kourovka Notebook 20.100):
For every group `G` and positive integer `n ≥ 1`, if `G` contains no element of exact
multiplicative order in `{2, ..., n + 1}`, then every `n`-element subset `A ⊆ G` can be
ordered as `a 0, ..., a (n - 1)` such that `(a i) ^ (i.val + 1)` are pairwise distinct.
(Known for `n ≤ 3`, torsion-free abelian groups, and finite groups with `n = 4, 5, 6` via
`arXiv:2611.13582`; open for finite groups with `n ≥ 7` and general groups with `n ≥ 4`.)
-/
def SunPowerOrderingConjecture : Prop :=
  ∀ (G : Type) [Group G] (n : ℕ),
    1 ≤ n →
    (∀ (g : G) (k : ℕ), 2 ≤ k → k ≤ n + 1 → ¬ HasExactOrder g k) →
    ∀ (A : Finset G),
      A.card = n →
      ∃ (a : Fin n → G),
        (∀ i : Fin n, a i ∈ A) ∧
        Function.Injective a ∧
        Function.Injective (fun i : Fin n => (a i) ^ (i.val + 1))

/-! ### Sanity Theorems -/

/-- Sanity check 1: the identity element never has exact order `k ≥ 2`. -/
theorem not_hasExactOrder_one {G : Type*} [Group G] {k : ℕ} (hk : 2 ≤ k) :
    ¬ HasExactOrder (1 : G) k := by
  rintro ⟨_, _, hne⟩
  exact hne 1 le_rfl hk (one_pow 1)

/-- Sanity check 2: the `n = 1` base case holds unconditionally for every group `G`. -/
theorem sunPowerOrdering_one {G : Type*} [Group G] (A : Finset G) (hA : A.card = 1) :
    ∃ (a : Fin 1 → G),
      (∀ i : Fin 1, a i ∈ A) ∧
      Function.Injective a ∧
      Function.Injective (fun i : Fin 1 => (a i) ^ (i.val + 1)) := by
  rcases Finset.card_eq_one.mp hA with ⟨x, rfl⟩
  refine ⟨fun _ => x, fun _ => Finset.mem_singleton_self x, ?_, ?_⟩
  · intro i j _
    exact Subsingleton.elim i j
  · intro i j _
    exact Subsingleton.elim i j

/-- Sanity check 3: `Multiplicative (ZMod 5)` contains no element of exact order in `2..4`. -/
theorem multiplicative_zmod5_no_small_order (g : Multiplicative (ZMod 5)) (k : ℕ)
    (hk2 : 2 ≤ k) (hk4 : k ≤ 4) : ¬ HasExactOrder g k := by
  rintro ⟨_, hgk, hne⟩
  have hg1 : g ^ 1 ≠ 1 := hne 1 le_rfl (by omega)
  rw [pow_one] at hg1
  have hadd : (k : ℕ) • g.toAdd = (0 : ZMod 5) := by
    have h := congrArg Multiplicative.toAdd hgk
    rw [_root_.toAdd_pow, _root_.toAdd_one] at h
    exact h
  have hmul : (k : ZMod 5) * g.toAdd = 0 := by
    rwa [nsmul_eq_mul] at hadd
  have hval : k % 5 * g.toAdd.val % 5 = 0 := by
    have h := congrArg ZMod.val hmul
    rw [ZMod.val_mul, ZMod.val_natCast, ZMod.val_zero] at h
    exact h
  rw [Nat.mod_eq_of_lt (by omega : k < 5)] at hval
  have hlt : g.toAdd.val < 5 := ZMod.val_lt g.toAdd
  have hk_cases : k = 2 ∨ k = 3 ∨ k = 4 := by omega
  have hv0 : g.toAdd.val = 0 := by
    rcases hk_cases with rfl | rfl | rfl <;> omega
  have hx0 : g.toAdd = 0 := ZMod.val_injective 5 (hv0.trans ZMod.val_zero.symm)
  exact hg1 (Multiplicative.ext hx0)

/-- Sanity check 4: concrete `n = 2` distinct-power ordering on `{ofAdd 1, ofAdd 2}` in
`Multiplicative (ZMod 5)`. -/
theorem multiplicative_zmod5_pair_example :
    let a0 : Multiplicative (ZMod 5) := Multiplicative.ofAdd 1
    let a1 : Multiplicative (ZMod 5) := Multiplicative.ofAdd 2
    let A : Finset (Multiplicative (ZMod 5)) := {a0, a1}
    A.card = 2 ∧
    ∃ (a : Fin 2 → Multiplicative (ZMod 5)),
      (∀ i : Fin 2, a i ∈ A) ∧
      Function.Injective a ∧
      Function.Injective (fun i : Fin 2 => (a i) ^ (i.val + 1)) := by
  intro a0 a1 A
  have hne12 : a0 ≠ a1 := by
    intro h
    have hval : (1 : ZMod 5).val = (2 : ZMod 5).val :=
      congrArg (fun g : Multiplicative (ZMod 5) => g.toAdd.val) h
    rw [ZMod.val_one_eq_one_mod 5, ZMod.val_ofNat 5 2] at hval
    exact absurd hval (by decide)
  constructor
  · rw [Finset.card_insert_of_notMem (by simpa [Finset.mem_singleton] using hne12),
      Finset.card_singleton]
  · refine ⟨fun i => if i.val = 0 then a0 else a1, ?_, ?_, ?_⟩
    · intro i
      rcases i with ⟨i, hi⟩
      have hi2 : i = 0 ∨ i = 1 := by omega
      rcases hi2 with rfl | rfl
      · exact Finset.mem_insert_self a0 {a1}
      · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self a1)
    · intro i j hij
      rcases i with ⟨i, hi⟩
      rcases j with ⟨j, hj⟩
      have hi2 : i = 0 ∨ i = 1 := by omega
      have hj2 : j = 0 ∨ j = 1 := by omega
      rcases hi2 with rfl | rfl <;> rcases hj2 with rfl | rfl
      · rfl
      · simp at hij; exact False.elim (hne12 hij)
      · simp at hij; exact False.elim (hne12 hij.symm)
      · rfl
    · intro i j hij
      have hne14 : a0 ^ 1 ≠ a1 ^ 2 := by
        intro h
        have hval : (a0 ^ 1).toAdd.val = (a1 ^ 2).toAdd.val :=
          congrArg (fun g : Multiplicative (ZMod 5) => g.toAdd.val) h
        simp only [_root_.toAdd_pow, nsmul_eq_mul, ZMod.val_mul, ZMod.val_natCast] at hval
        exact absurd hval (by decide)
      rcases i with ⟨i, hi⟩
      rcases j with ⟨j, hj⟩
      have hi2 : i = 0 ∨ i = 1 := by omega
      have hj2 : j = 0 ∨ j = 1 := by omega
      rcases hi2 with rfl | rfl <;> rcases hj2 with rfl | rfl
      · rfl
      · simp at hij; exact False.elim (hne14 hij)
      · simp at hij; exact False.elim (hne14 hij.symm)
      · rfl

end DriveCurated.Batch185.FM566
