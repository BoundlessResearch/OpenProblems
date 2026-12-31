import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.SDiff
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# TC1196: 1-Lipschitz Bid Monotonicity of Winning Buyer Payments in Vickrey-Nearest Core-Selecting Combinatorial Auctions

Primary source:
  Vineet Abhishek and Bruce Hajek,
  "On the Incentive to Deviate in Core Selecting Combinatorial Auctions",
  Workshop on Telecom Economics, Engineering and Policy (2012); arXiv:1209.2131v1 (Sep 10, 2012),
  Abstract, Section 1, and Section 2.
  URL: https://arxiv.org/abs/1209.2131

Verbatim open quote (arXiv:1209.2131v1, Abstract & Section 1):
  "Still, we conjecture that the price paid by a winning buyer increases no faster than
   the bid, as in a first price auction."

Formalization notes:
  - Re-formalized faithfully against arXiv:1209.2131v1 (§2 eqs. (1)–(2) and Quadratic rule),
    fixing the fatal defect in Batch 234 `Domain6_TheoryCS.lean`, where `pVCG` and `pVCG'`
    were left as arbitrary unconstrained vectors instead of being pinned to the actual VCG
    payments (making the supplied statement provably false on 3 bidders and 2 items).
  - Sanity theorem proves that raising a winning bidder's bid by `delta > 0` preserves
    efficiency of the winning coalition `W`.
-/

namespace DriveCurated.Batch234.TC1196

/-- Bundle requested by each single-minded buyer out of `m` indivisible items. -/
abbrev Bundle (m : Nat) := Finset (Fin m)

/-- A single-minded combinatorial auction with `n` buyers and `m` items. -/
structure AuctionSpec (n m : Nat) where
  bundle : Fin n → Bundle m

/-- A coalition `C ⊆ Fin n` is feasible iff its members' bundles are pairwise disjoint. -/
def FeasibleCoalition {n m : Nat} (A : AuctionSpec n m) (C : Finset (Fin n)) : Prop :=
  ∀ i ∈ C, ∀ j ∈ C, i ≠ j → Disjoint (A.bundle i) (A.bundle j)

/-- Reported social welfare `∑_{j ∈ C} b_j` of coalition `C`. -/
def coalitionWelfare {n : Nat} (b : Fin n → ℝ) (C : Finset (Fin n)) : ℝ :=
  ∑ i ∈ C, b i

/-- Winner determination (`arXiv:1209.2131v1`, §2 eq. (1)):
    `W` is a feasible coalition maximizing reported social welfare. -/
def IsEfficientWinners {n m : Nat} (A : AuctionSpec n m)
    (b : Fin n → ℝ) (W : Finset (Fin n)) : Prop :=
  FeasibleCoalition A W ∧
    ∀ C : Finset (Fin n), FeasibleCoalition A C → coalitionWelfare b C ≤ coalitionWelfare b W

/-- Vickrey-Clarke-Groves payment vector (`arXiv:1209.2131v1`, §2 eq. (2)):
    for every `j ∈ W`, `v_j = max_{T ∈ T : j ∉ T} ∑_{i ∈ T} b_i - ∑_{i ∈ W \ {j}} b_i`,
    and `v_j = 0` for `j ∉ W`. -/
def IsVCGPaymentVector {n m : Nat} (A : AuctionSpec n m)
    (b : Fin n → ℝ) (W : Finset (Fin n)) (v : Fin n → ℝ) : Prop :=
  (∀ j ∉ W, v j = 0) ∧
  ∀ j ∈ W, ∃ wmax : ℝ,
    (∃ T : Finset (Fin n), FeasibleCoalition A T ∧ j ∉ T ∧ coalitionWelfare b T = wmax) ∧
    (∀ T : Finset (Fin n), FeasibleCoalition A T → j ∉ T → coalitionWelfare b T ≤ wmax) ∧
    v j = wmax - coalitionWelfare b (W.erase j)

/-- Core polytope (`arXiv:1209.2131v1`, §2):
    losing bidders pay `0`, winning bidders satisfy individual rationality `p_i ≤ b_i`,
    and no feasible coalition `C` blocks `(W, p)`: `∑_{i ∈ C \ W} b_i ≤ ∑_{i ∈ W \ C} p_i`. -/
def InCore {n m : Nat} (A : AuctionSpec n m)
    (b : Fin n → ℝ) (W : Finset (Fin n)) (p : Fin n → ℝ) : Prop :=
  (∀ i ∉ W, p i = 0) ∧
  (∀ i ∈ W, p i ≤ b i) ∧
  (∀ C : Finset (Fin n), FeasibleCoalition A C →
    ∑ i ∈ C \ W, b i ≤ ∑ i ∈ W \ C, p i)

/-- Vickrey-nearest (quadratic) core-selecting payment rule (`QUADRATIC(A, b, v, β)`):
    `p` lies in `InCore A b W` and minimizes squared Euclidean distance `∑_{i ∈ W} (p_i - v_i)^2`
    to the true VCG payment vector `v`. -/
def IsVickreyNearestPayment {n m : Nat} (A : AuctionSpec n m)
    (b : Fin n → ℝ) (W : Finset (Fin n)) (p : Fin n → ℝ) : Prop :=
  InCore A b W p ∧
    ∃ v : Fin n → ℝ, IsVCGPaymentVector A b W v ∧
      ∀ q : Fin n → ℝ, InCore A b W q →
        ∑ i ∈ W, (p i - v i) ^ 2 ≤ ∑ i ∈ W, (q i - v i) ^ 2

/--
**Abhishek–Hajek Conjecture (`arXiv:1209.2131v1`, Abstract & Section 1)**:
Under the Vickrey-nearest core-selecting payment rule in any single-minded combinatorial
auction, increasing a winning buyer `i ∈ W`'s bid by `delta > 0` increases buyer `i`'s
payment by at most `delta` (i.e., the marginal incentive to deviate is at most `1`).
-/
def VickreyNearestMIDLeOneConjecture : Prop :=
  ∀ (n m : Nat) (A : AuctionSpec n m) (b : Fin n → ℝ),
    (∀ j : Fin n, 0 ≤ b j) →
    ∀ (W : Finset (Fin n)) (i : Fin n),
      i ∈ W → IsEfficientWinners A b W →
      ∀ delta : ℝ, 0 < delta →
        let b' : Fin n → ℝ := fun j => if j = i then b i + delta else b j
        ∀ p p' : Fin n → ℝ,
          IsVickreyNearestPayment A b W p →
          IsVickreyNearestPayment A b' W p' →
          p' i - p i ≤ delta

/-- Sanity check: increasing a winning buyer `i ∈ W`'s bid by `delta > 0` preserves
    efficiency of `W`. -/
theorem tc1196_sanity_winner_stays_efficient {n m : Nat}
    (A : AuctionSpec n m) (b : Fin n → ℝ) (W : Finset (Fin n)) (i : Fin n)
    (hiW : i ∈ W) (hW : IsEfficientWinners A b W) (delta : ℝ) (hdelta : 0 < delta) :
    IsEfficientWinners A (fun j => if j = i then b i + delta else b j) W := by
  refine ⟨hW.1, ?_⟩
  intro C hC
  let b' : Fin n → ℝ := fun j => if j = i then b i + delta else b j
  have hsplit : ∀ S : Finset (Fin n),
      coalitionWelfare b' S = coalitionWelfare b S + (if i ∈ S then delta else 0) := by
    intro S
    have hsum :
        coalitionWelfare b' S =
          (∑ j ∈ S, b j) + ∑ j ∈ S, (if j = i then delta else 0) := by
      simp only [coalitionWelfare, b', ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl ?_
      intro j _
      split_ifs with hji
      · subst hji; ring
      · ring
    rw [hsum, Finset.sum_ite_eq']
    rfl
  rw [hsplit C, hsplit W]
  have hle : coalitionWelfare b C ≤ coalitionWelfare b W := hW.2 C hC
  by_cases hiC : i ∈ C <;> simp [hiW, hiC] <;> linarith

end DriveCurated.Batch234.TC1196
