import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FinCases

/-!
# Open Problem TC1178: Odd-Order Tightness of the Generalized Dihedral Bound for Reduced URS(n, 2)

Primary source: Enrico Iurlano and Günther R. Raidl,
"Pairwise Reflection Symmetry in Frequency Rectangles",
`arXiv:2606.28315v2` [cs.DM], Section 4 (and Proposition 3 / equation (2)), November 2026.

For odd `n ≥ 3`, every labeled abelian group `A` of order `n` with fixed identity `0`
yields a generalized dihedral permutation group `Dih(A) ≤ S_n` of order `2n` whose
matrix representation belongs to `URS_red(n, 2)` (Corollary 6, Proposition 3).
Conjecture (Section 4): this lower bound is tight for all odd `n ≥ 3`, i.e.,
`|URS_red(n, 2)| = L(n)` where `L(n)` is the number of labeled abelian group structures
on `[n]` with a prescribed identity element.
-/

namespace DriveCurated.Batch230.TC1178

/-- Lexicographical non-strict ordering on `Fin n`-tuples. -/
def TupleLE {n : ℕ} (r s : Fin n → Fin n) : Prop :=
  r = s ∨ ∃ j : Fin n, (∀ k : Fin n, k < j → r k = s k) ∧ r j < s j

instance instDecidableTupleLE {n : ℕ} (r s : Fin n → Fin n) :
    Decidable (TupleLE r s) :=
  inferInstanceAs (Decidable (r = s ∨ ∃ j : Fin n, (∀ k : Fin n, k < j → r k = s k) ∧ r j < s j))

/-- `A ∈ URS(n, 2)` in reduced form (Definitions 1–4 of `arXiv:2606.28315v2`):
    1. Every row is a permutation of `Fin n`.
    2. Every symbol appears twice in every column.
    3. Every distinct pair of columns satisfies pairwise reflection-symmetry.
    4. If `n > 0`, row `0` is the identity tuple `fun j => j` and rows are
       non-decreasing in lexicographical order. -/
def IsReducedURS2 (n : ℕ) (A : Fin (2 * n) → Fin n → Fin n) : Prop :=
  (∀ i : Fin (2 * n), Function.Bijective (A i)) ∧
  (∀ j q : Fin n, (Finset.univ.filter (fun i : Fin (2 * n) => A i j = q)).card = 2) ∧
  (∀ j₁ j₂ : Fin n, j₁ ≠ j₂ → ∀ p q : Fin n, p ≠ q →
    (Finset.univ.filter (fun i : Fin (2 * n) => A i j₁ = p ∧ A i j₂ = q)).card =
    (Finset.univ.filter (fun i : Fin (2 * n) => A i j₁ = q ∧ A i j₂ = p)).card) ∧
  (∀ h0 : 0 < 2 * n, A ⟨0, h0⟩ = id) ∧
  (∀ i₁ i₂ : Fin (2 * n), i₁ ≤ i₂ → TupleLE (A i₁) (A i₂))

instance instDecidableIsReducedURS2 (n : ℕ) :
    DecidablePred (IsReducedURS2 n) := fun A =>
  inferInstanceAs (Decidable
    ((∀ i : Fin (2 * n), Function.Bijective (A i)) ∧
     (∀ j q : Fin n, (Finset.univ.filter (fun i : Fin (2 * n) => A i j = q)).card = 2) ∧
     (∀ j₁ j₂ : Fin n, j₁ ≠ j₂ → ∀ p q : Fin n, p ≠ q →
       (Finset.univ.filter (fun i : Fin (2 * n) => A i j₁ = p ∧ A i j₂ = q)).card =
       (Finset.univ.filter (fun i : Fin (2 * n) => A i j₁ = q ∧ A i j₂ = p)).card) ∧
     (∀ h0 : 0 < 2 * n, A ⟨0, h0⟩ = id) ∧
     (∀ i₁ i₂ : Fin (2 * n), i₁ ≤ i₂ → TupleLE (A i₁) (A i₂))))

/-- A binary operation `op` on `Fin n` making `(Fin n, op, ⟨0, hpos⟩)` an abelian group
    with fixed identity element `0`. Since addition uniquely determines inverses in a group,
    the valid `op`s are in bijection with labeled abelian groups of order `n` having fixed
    identity (`L(n)`, OEIS A058162). -/
def IsAbelianGroupWithZero {n : ℕ} (hpos : 0 < n) (op : Fin n → Fin n → Fin n) : Prop :=
  (∀ x y z : Fin n, op (op x y) z = op x (op y z)) ∧
  (∀ x y : Fin n, op x y = op y x) ∧
  (∀ x : Fin n, op ⟨0, hpos⟩ x = x) ∧
  (∀ x : Fin n, ∃ y : Fin n, op x y = ⟨0, hpos⟩)

instance instDecidableIsAbelianGroupWithZero {n : ℕ} (hpos : 0 < n) :
    DecidablePred (IsAbelianGroupWithZero hpos) := fun op =>
  inferInstanceAs (Decidable
    ((∀ x y z : Fin n, op (op x y) z = op x (op y z)) ∧
     (∀ x y : Fin n, op x y = op y x) ∧
     (∀ x : Fin n, op ⟨0, hpos⟩ x = x) ∧
     (∀ x : Fin n, ∃ y : Fin n, op x y = ⟨0, hpos⟩)))

/-- **Open Problem TC1178** (Iurlano and Raidl `arXiv:2606.28315v2`, Section 4):
    For every odd `n ≥ 3`, the number of reduced pairwise reflection-symmetric
    frequency rectangles in `URS_red(n, 2)` equals `L(n)`, the number of labeled
    abelian groups of order `n` with fixed identity. -/
def OddOrderURS2DihedralTightnessConjecture : Prop :=
  ∀ (n : ℕ) (h3 : 3 ≤ n), n % 2 = 1 →
    (Finset.univ.filter (IsReducedURS2 n)).card =
    (Finset.univ.filter (IsAbelianGroupWithZero (n := n) (by omega))).card

/-- Concrete cyclic group operation on `Fin 3` (`ℤ/3ℤ`). -/
def addMod3 (a b : Fin 3) : Fin 3 :=
  ⟨(a.1 + b.1) % 3, Nat.mod_lt _ (by decide)⟩

/-- Helper building a `Fin 3 → Fin 3` tuple. -/
def triple (a b c : Fin 3) : Fin 3 → Fin 3
  | 0 => a
  | 1 => b
  | 2 => c

/-- Concrete reduced `URS(3, 2)` matrix `Mat[Dih(ℤ/3ℤ)]` listing all 6 permutations of `Fin 3`
    in lexicographical order. -/
def matDihZMod3 : Fin (2 * 3) → Fin 3 → Fin 3
  | 0 => triple 0 1 2
  | 1 => triple 0 2 1
  | 2 => triple 1 0 2
  | 3 => triple 1 2 0
  | 4 => triple 2 0 1
  | 5 => triple 2 1 0

/-- Sanity check for `n = 3`: `addMod3` is an abelian group operation on `Fin 3` with zero `0`,
    and `matDihZMod3` is a reduced member of `URS(3, 2)` realizing its dihedral group rows. -/
theorem sanity_n3_example :
    IsAbelianGroupWithZero (by decide : 0 < 3) addMod3 ∧
    IsReducedURS2 3 matDihZMod3 ∧
    (∀ i : Fin 6, ∃ c : Fin 3,
      (∀ a : Fin 3, matDihZMod3 i a = addMod3 a c) ∨
      (∀ a : Fin 3, addMod3 a (matDihZMod3 i a) = c)) := by
  decide

end DriveCurated.Batch230.TC1178
