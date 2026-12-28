import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Factors
import Mathlib.GroupTheory.Subgroup.Simple

/-!
# FM596: The Minimal Logarithmic Signature (MLS) Conjecture for Finite Simple Groups

Primary source:
  A. R. Rahimipour and A. R. Ashrafi,
  "The Existence of Minimal Logarithmic Signatures for some Finite Simple Unitary Groups",
  `arXiv:1908.04125v1` [math.GR] (12 Aug 2019), Abstract, Section 1, Section 3, and Section 5.
  URL: https://arxiv.org/abs/1908.04125

Verbatim open quote (Abstract):
  "As a consequence, the MLS conjecture is still open."
(Section 3, Question 3.1: "Is there an MLS for simple unitary groups?")

Mathematical statement:
  A logarithmic signature (LS) of a finite group `G` is an ordered tuple `[A₁, ..., Aₛ]` of
  subsets `Aᵢ ⊆ G` such that every `g ∈ G` has a unique representation `g = a₁ * ... * aₛ`
  with `aᵢ ∈ Aᵢ`. By González Vasco and Steinwandt (2002), for `|G| = ∏ pⱼ ^ βⱼ`,
  every LS satisfies `∑ |Aᵢ| ≥ ∑ βⱼ pⱼ`, and an LS attaining equality is called minimal (MLS).
  The MLS Conjecture states that every finite simple group possesses an MLS.

Formalization notes:
  - Adapted cleanly from `Batch200Deep10.Mod05` to Mathlib `v4.36.0` (replacing non-existent
    `Mathlib.GroupTheory.Simple` with `Mathlib.GroupTheory.Subgroup.Simple` and importing
    `Mathlib.Data.Nat.Factors` for `Nat.primeFactorsList`).
  - `IsSimpleGroup G` in Mathlib `v4.36.0` extends `Nontrivial G`, ensuring `Fintype.card G ≥ 2`.
    In any nontrivial finite group, a block of size `1` forces `sigLength > minimalSigBound`, so
    requiring `2 ≤ b.length` for every block `b ∈ blocks` is faithful for all finite simple groups
    (including cyclic groups of prime order `p`, via a single block `[G]` of length `p`).
-/

namespace DriveCurated.Batch200.FM596

/-- Ordered product list `a₁ * ... * aₛ` of all choices across a sequence of blocks. -/
def blockProducts {G : Type*} [Group G] : List (List G) → List G
  | [] => [1]
  | b :: bs => b.flatMap (fun x => (blockProducts bs).map (fun y => x * y))

/-- A list of blocks forms a logarithmic signature of a finite group `G` if each block is a
    duplicate-free subset of size at least `2` and every `g : G` appears with exact multiplicity `1`
    in `blockProducts blocks`. -/
def IsLogarithmicSignature (G : Type*) [Group G] [Fintype G] [DecidableEq G]
    (blocks : List (List G)) : Prop :=
  (∀ b ∈ blocks, b.Nodup ∧ 2 ≤ b.length) ∧
  (∀ g : G, (blockProducts blocks).count g = 1)

/-- Total length `∑ᵢ |Aᵢ|` of a logarithmic signature. -/
def sigLength {G : Type*} (blocks : List (List G)) : ℕ :=
  (blocks.map List.length).sum

/-- Lower bound `∑ⱼ βⱼ pⱼ` on logarithmic signature length for `|G| = ∏ⱼ pⱼ ^ βⱼ`. -/
def minimalSigBound (n : ℕ) : ℕ :=
  n.primeFactorsList.sum

/--
**The Minimal Logarithmic Signature (MLS) Conjecture** (`arXiv:1908.04125v1`, Abstract & §1):
Every finite simple group `G` possesses a logarithmic signature whose total length equals
`minimalSigBound (Fintype.card G)`.
-/
def MLSConjecture : Prop :=
  ∀ (G : Type) [Group G] [Fintype G] [DecidableEq G],
    IsSimpleGroup G →
    ∃ blocks : List (List G),
      IsLogarithmicSignature G blocks ∧
      sigLength blocks = minimalSigBound (Fintype.card G)

/-- Sanity check 1: for any prime `p`, the minimal length bound equals `p`. -/
theorem sanity_minimalSigBound_prime {p : ℕ} (hp : Nat.Prime p) :
    minimalSigBound p = p := by
  calc
    minimalSigBound p = p.primeFactorsList.sum := rfl
    _ = ([p] : List ℕ).sum := by rw [Nat.primeFactorsList_prime hp]
    _ = p + ([] : List ℕ).sum := List.sum_cons
    _ = p + 0 := rfl
    _ = p := Nat.add_zero p

/-- Sanity check 2: `minimalSigBound 4 = 4` (reflecting that blocks of size `4` meet `2 + 2`). -/
theorem sanity_minimalSigBound_four : minimalSigBound 4 = 4 := by
  calc
    minimalSigBound 4 = (2 ^ 2).primeFactorsList.sum := rfl
    _ = (List.replicate 2 2).sum := by rw [Nat.Prime.primeFactorsList_pow Nat.prime_two 2]
    _ = 2 * 2 := List.sum_const_nat 2 2
    _ = 4 := rfl

/-- Sanity check 3: the product list of a single-block signature `[b]` is `b` itself. -/
theorem sanity_blockProducts_singleton {G : Type*} [Group G] (b : List G) :
    blockProducts [b] = b := by
  induction b with
  | nil => exact List.flatMap_nil
  | cons x xs ih =>
    have hnil : blockProducts ([] : List (List G)) = [1] := rfl
    calc
      blockProducts [x :: xs]
          = (x :: xs).flatMap
              (fun a => (blockProducts ([] : List (List G))).map (fun y => a * y)) := rfl
      _ = (blockProducts ([] : List (List G))).map (fun y => x * y) ++
              blockProducts [xs] := List.flatMap_cons
      _ = [x * 1] ++ xs := by rw [hnil, List.map_cons, List.map_nil, ih]
      _ = x :: xs := by rw [mul_one, List.cons_append, List.nil_append]

/-- Sanity check 4: the length of a single-block signature `[b]` is `b.length`. -/
theorem sanity_sigLength_singleton {G : Type*} (b : List G) :
    sigLength [b] = b.length := by
  calc
    sigLength [b] = ([b].map List.length).sum := rfl
    _ = b.length + ([] : List ℕ).sum := rfl
    _ = b.length + 0 := rfl
    _ = b.length := Nat.add_zero b.length

end DriveCurated.Batch200.FM596
