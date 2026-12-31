/-
Copyright (c) 2026 Boundless. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# SC1612: Infinitely Many Composite Fermat Numbers

Source: N. Tokareva, A. Gorodilova, S. Agievich, V. Idrisova, N. Kolomeec, A. Kutsenko,
A. Oblaukhov, and G. Shushuev, "Mathematical methods in solutions of the problems from the
Third International Students' Olympiad in Cryptography" (`arXiv:1710.05873v1`, Oct 16, 2017),
Section 4.16, Problem "Big Fermat numbers" (NSUCRYPTO-2016, Unsolved).

Let `F_k = 2^(2^k) + 1` be the `k`-th Fermat number (`k : Nat`). Euler proved in 1732 that
`F_5 = 4294967297 = 641 * 6700417` is composite, and `F_k` is known to be composite for
`5 ≤ k ≤ 32` (and for isolated larger indices up to `k = 18233954`). Open Problem SC1612
asks whether there are infinitely many composite Fermat numbers: for every `N : Nat`, does
there exist a composite Fermat number `F_k > N`?
-/

namespace DriveCurated.Batch212.SC1612

/-- The `k`-th Fermat number `F_k = 2^(2^k) + 1`. -/
def fermatNumber (k : Nat) : Nat :=
  2 ^ (2 ^ k) + 1

/-- A natural number `n` is composite if it factors as `a * b` with `1 < a` and `1 < b`. -/
def IsComposite (n : Nat) : Prop :=
  ∃ a b : Nat, 1 < a ∧ 1 < b ∧ n = a * b

/-- **Open Problem SC1612** (`arXiv:1710.05873v1`, Section 4.16 "Big Fermat numbers"):
    For every natural number `N`, there exists a composite Fermat number `F_k > N`
    (equivalently, infinitely many Fermat numbers are composite). -/
def SC1612_InfinitelyManyCompositeFermatNumbers : Prop :=
  ∀ N : Nat, ∃ k : Nat, N < fermatNumber k ∧ IsComposite (fermatNumber k)

private theorem pow2_pos : ∀ n : Nat, 0 < 2 ^ n
  | 0 => by decide
  | n + 1 => by
    have h := pow2_pos n
    change 0 < (2 ^ n) * 2
    omega

private theorem lt_pow2 : ∀ n : Nat, n < 2 ^ n
  | 0 => by decide
  | n + 1 => by
    have h := lt_pow2 n
    change n + 1 < (2 ^ n) * 2
    omega

private theorem pow2_mono : ∀ {a b : Nat}, a ≤ b → 2 ^ a ≤ 2 ^ b
  | a, 0, h => by
    have ha : a = 0 := by omega
    subst ha
    exact Nat.le_refl _
  | a, b + 1, h => by
    by_cases hab : a ≤ b
    · have ih := pow2_mono hab
      have hpos := pow2_pos b
      change 2 ^ a ≤ (2 ^ b) * 2
      omega
    · have ha : a = b + 1 := by omega
      subst ha
      exact Nat.le_refl _

/-- Strict lower bound `k < F_k` for every `k : Nat`. -/
theorem lt_fermatNumber (k : Nat) : k < fermatNumber k := by
  have h1 : k < 2 ^ k := lt_pow2 k
  have h2 : 2 ^ k < 2 ^ (2 ^ k) := lt_pow2 (2 ^ k)
  dsimp [fermatNumber]
  omega

/-- Monotonicity of the Fermat sequence `k ↦ F_k`. -/
theorem fermatNumber_mono {a b : Nat} (h : a ≤ b) :
    fermatNumber a ≤ fermatNumber b := by
  have h1 : 2 ^ a ≤ 2 ^ b := pow2_mono h
  have h2 : 2 ^ (2 ^ a) ≤ 2 ^ (2 ^ b) := pow2_mono h1
  dsimp [fermatNumber]
  omega

/-- Equivalence between `F_k > N` and index-unbounded compositeness `k > M`. -/
theorem infinitelyMany_iff_unbounded_index :
    SC1612_InfinitelyManyCompositeFermatNumbers ↔
      ∀ M : Nat, ∃ k : Nat, M < k ∧ IsComposite (fermatNumber k) := by
  constructor
  · intro h M
    rcases h (fermatNumber M) with ⟨k, hk, hcomp⟩
    refine ⟨k, ?_, hcomp⟩
    by_cases hmk : M < k
    · exact hmk
    · have hkm : k ≤ M := by omega
      have hle : fermatNumber k ≤ fermatNumber M := fermatNumber_mono hkm
      omega
  · intro h N
    rcases h N with ⟨k, hk, hcomp⟩
    have hlt := lt_fermatNumber k
    exact ⟨k, by omega, hcomp⟩

/-- Every composite number is at least `4`. -/
theorem isComposite_ge_four {n : Nat} (h : IsComposite n) : 4 ≤ n := by
  rcases h with ⟨a, b, ha, hb, rfl⟩
  have hmul : 2 * 2 ≤ a * b := Nat.mul_le_mul (by omega : 2 ≤ a) (by omega : 2 ≤ b)
  omega

/-- `F_0 = 3` is not composite. -/
theorem fermat0_not_composite : ¬ IsComposite (fermatNumber 0) := by
  intro h
  have h4 := isComposite_ge_four h
  have hval : fermatNumber 0 = 3 := rfl
  omega

/-- Small Fermat numbers `F_0 = 3`, `F_1 = 5`, `F_2 = 17`, `F_3 = 257`, `F_4 = 65537`,
    and Euler's (1732) composite witness `F_5 = 4294967297 = 641 * 6700417`. -/
theorem fermat_sanity_witnesses :
    fermatNumber 0 = 3 ∧
    fermatNumber 1 = 5 ∧
    fermatNumber 2 = 17 ∧
    fermatNumber 3 = 257 ∧
    fermatNumber 4 = 65537 ∧
    IsComposite (fermatNumber 5) :=
  ⟨rfl, rfl, rfl, rfl, rfl, ⟨641, 6700417, by decide, by decide, rfl⟩⟩

end DriveCurated.Batch212.SC1612
