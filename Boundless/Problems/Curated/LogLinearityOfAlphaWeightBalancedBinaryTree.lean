/-!
# DB1048: Log-Linearity of alpha-Weight-Balanced Binary Trees (Hypersuccinct Trees)

Munro, Nicholson, Seelbach Benkner & Wild (ESA 2021 / arXiv:2104.13457v2, App. F, Ex. F.1):
"Unfortunately, we are not aware of a counting result for these trees, and so it remains a
conjecture that alpha-weight-balanced binary trees are log-linear and thus amenable to the same
treatment."
-/

namespace DriveCurated.Batch252.DB1048

/-- Unlabeled rooted binary trees. -/
inductive BinTree : Type where
  | leaf : BinTree
  | node (l r : BinTree) : BinTree
  deriving DecidableEq

/-- Number of internal nodes in a binary tree. -/
def BinTree.size : BinTree → Nat
  | .leaf => 0
  | .node l r => 1 + l.size + r.size

/-- A binary tree is `(a / b)`-weight-balanced (`alpha = a / b` with `0 < a` and `3 * a <= b`)
iff at every internal node `node l r`, both `l.size + 1` and `r.size + 1` are at least
`(a / b) * (l.size + r.size + 2)`. -/
def BinTree.isWeightBalanced (a b : Nat) : BinTree → Prop
  | .leaf => True
  | .node l r =>
      a * (l.size + r.size + 2) ≤ b * (l.size + 1) ∧
      a * (l.size + r.size + 2) ≤ b * (r.size + 1) ∧
      l.isWeightBalanced a b ∧ r.isWeightBalanced a b

/-- Pure term-mode decidability instance for `BinTree.isWeightBalanced`. -/
instance instDecidableIsWeightBalanced (a b : Nat) :
    ∀ t : BinTree, Decidable (t.isWeightBalanced a b)
  | .leaf => isTrue trivial
  | .node l r =>
      match Nat.decLe (a * (l.size + r.size + 2)) (b * (l.size + 1)),
            Nat.decLe (a * (l.size + r.size + 2)) (b * (r.size + 1)),
            instDecidableIsWeightBalanced a b l,
            instDecidableIsWeightBalanced a b r with
      | isTrue h1, isTrue h2, isTrue h3, isTrue h4 => isTrue ⟨h1, h2, h3, h4⟩
      | isFalse h1, _, _, _ => isFalse (fun h => h1 h.1)
      | _, isFalse h2, _, _ => isFalse (fun h => h2 h.2.1)
      | _, _, isFalse h3, _ => isFalse (fun h => h3 h.2.2.1)
      | _, _, _, isFalse h4 => isFalse (fun h => h4 h.2.2.2)

/-- Structurally recursive enumeration of all `(a / b)`-weight-balanced binary trees of size `n`
using explicit fuel `fuel >= n`. -/
def weightBalancedTreesAux (a b : Nat) : Nat → Nat → List BinTree
  | _, 0 => [.leaf]
  | 0, _ + 1 => []
  | fuel + 1, n + 1 =>
      (List.range (n + 1)).flatMap fun lSize =>
        let rSize := n - lSize
        if a * (n + 2) ≤ b * (lSize + 1) ∧ a * (n + 2) ≤ b * (rSize + 1) then
          (weightBalancedTreesAux a b fuel lSize).flatMap fun l =>
            (weightBalancedTreesAux a b fuel rSize).map fun r => BinTree.node l r
        else
          []

/-- Constructive enumeration of all `(a / b)`-weight-balanced binary trees with `n` internal nodes. -/
def weightBalancedTrees (a b n : Nat) : List BinTree :=
  weightBalancedTreesAux a b n n

/-- Exact count `|T_n(W_{a/b})|` of `(a / b)`-weight-balanced binary trees with `n` internal nodes. -/
def countWeightBalanced (a b n : Nat) : Nat :=
  (weightBalancedTrees a b n).length

/-- Log-linearity of a positive integer sequence `f` (`lg f(n) = c * n + o(n)` with `c > 0`):
there exists a Cauchy sequence of rational approximations `p_q / d_q` (`d_q >= 1`) converging to
a strictly positive constant `c > 0` (`p_{q0}/d_{q0} > 2/q0` ensures `c >= p_{q0}/d_{q0} - 2/q0 > 0`)
such that for every precision `1 / q` (`q >= 1`), eventually `f(n) >= 1` and
`p_q / d_q - 1 / q <= (log_2 f(n)) / n <= p_q / d_q + 1 / q`, expressed in exact integer arithmetic
as `2^((p_q * q) * n) <= f(n)^(d_q * q) * 2^(d_q * n)` and
`f(n)^(d_q * q) <= 2^((p_q * q + d_q) * n)`. -/
def IsLogLinear (f : Nat → Nat) : Prop :=
  ∃ (approx : Nat → Nat × Nat),
    (∀ q, q ≥ 1 → (approx q).2 ≥ 1) ∧
    (∃ q0 : Nat, q0 ≥ 1 ∧ (approx q0).1 * q0 > 2 * (approx q0).2) ∧
    (∀ q1 q2, q1 ≥ 1 → q2 ≥ q1 →
      let (p1, d1) := approx q1
      let (p2, d2) := approx q2
      p1 * d2 * q1 ≤ p2 * d1 * q1 + 2 * d1 * d2 ∧
      p2 * d1 * q1 ≤ p1 * d2 * q1 + 2 * d1 * d2) ∧
    ∀ q : Nat, q ≥ 1 →
      let (p, d) := approx q
      ∃ N0 : Nat, ∀ n ≥ N0,
        f n ≥ 1 ∧
        2 ^ ((p * q) * n) ≤ (f n) ^ (d * q) * 2 ^ (d * n) ∧
        (f n) ^ (d * q) ≤ 2 ^ ((p * q + d) * n)

/-- **DB1048 (Munro, Nicholson, Seelbach Benkner & Wild, arXiv:2104.13457v2, App. F, Ex. F.1)**:
For every rational balance parameter `alpha = a / b` in `(0, 1/3]` (the maximal range in which
`alpha`-weight-balanced binary trees exist for all sizes `n`), is the family `T_n(W_alpha)`
log-linear, i.e., `lg |T_n(W_alpha)| = c_alpha * n + o(n)` for some constant `c_alpha > 0`? -/
def WeightBalancedTreesLogLinear : Prop :=
  ∀ a b : Nat, a ≥ 1 → 3 * a ≤ b → IsLogLinear (countWeightBalanced a b)

private theorem two_pow_pos : ∀ n : Nat, 2 ^ n ≥ 1
  | 0 => Nat.le_refl 1
  | n + 1 => by
      have ih := two_pow_pos n
      change 2 ^ n * 2 ≥ 1
      omega

private theorem pow_add_eq (x a : Nat) : ∀ b : Nat, x ^ (a + b) = x ^ a * x ^ b
  | 0 => (Nat.mul_one (x ^ a)).symm
  | b + 1 => by
      change x ^ ((a + b) + 1) = x ^ a * (x ^ b * x)
      change x ^ (a + b) * x = x ^ a * (x ^ b * x)
      rw [pow_add_eq x a b, Nat.mul_assoc]

private theorem pow_mul_eq (x a : Nat) : ∀ b : Nat, x ^ (a * b) = (x ^ a) ^ b
  | 0 => rfl
  | b + 1 => by
      change x ^ (a * b + a) = (x ^ a) ^ b * x ^ a
      rw [pow_add_eq x (a * b) a, pow_mul_eq x a b]

private theorem le_mul_of_pos (x : Nat) : ∀ {m : Nat}, m ≥ 1 → x ≤ x * m
  | 0, hm => by omega
  | m + 1, _ => by
      change x ≤ x * m + x
      omega

private theorem mul_le_right {a b : Nat} (h : a ≤ b) : ∀ n : Nat, a * n ≤ b * n
  | 0 => Nat.le_refl 0
  | n + 1 => by
      have ih := mul_le_right h n
      change a * n + a ≤ b * n + b
      omega

private theorem two_pow_le_succ (a : Nat) : 2 ^ a ≤ 2 ^ (a + 1) := by
  have h := two_pow_pos a
  change 2 ^ a ≤ 2 ^ a * 2
  omega

private theorem two_pow_mono : ∀ {a b : Nat}, a ≤ b → 2 ^ a ≤ 2 ^ b
  | a, 0, h => by
      have ha : a = 0 := by omega
      subst ha
      exact Nat.le_refl 1
  | a, b + 1, h => by
      by_cases heq : a = b + 1
      · subst heq
        exact Nat.le_refl _
      · have hab : a ≤ b := by omega
        exact Nat.le_trans (two_pow_mono hab) (two_pow_le_succ b)

/-- Non-vacuity witness 1: concrete enumeration counts for `alpha = 1/4` and `alpha = 1/3`,
and balance check on the 3-node complete binary tree. -/
theorem db1048_sanity_counts :
    countWeightBalanced 1 4 1 = 1 ∧
    countWeightBalanced 1 4 2 = 2 ∧
    countWeightBalanced 1 4 3 = 5 ∧
    countWeightBalanced 1 3 2 = 2 ∧
    (BinTree.node (BinTree.node .leaf .leaf) (BinTree.node .leaf .leaf)).isWeightBalanced 1 4 := by
  decide

/-- Non-vacuity witness 2: `fun n => 2 ^ n` satisfies `IsLogLinear` (with limit `c = 1 > 0`). -/
theorem db1048_sanity_isLogLinear_pow2 : IsLogLinear (fun n => 2 ^ n) := by
  refine ⟨fun _ => (1, 1), ?_, ⟨3, by decide⟩, ?_, ?_⟩
  · intro q _
    exact Nat.le_refl 1
  · intro q1 q2 _ _
    exact ⟨by omega, by omega⟩
  · intro q hq
    refine ⟨0, fun n _ => ?_⟩
    have h1 : (2 ^ n) ^ (1 * q) = 2 ^ ((1 * q) * n) := by
      rw [← pow_mul_eq 2 n (1 * q), Nat.mul_comm n (1 * q)]
    refine ⟨two_pow_pos n, ?_, ?_⟩
    · rw [h1]
      exact le_mul_of_pos (2 ^ ((1 * q) * n)) (two_pow_pos (1 * n))
    · rw [h1]
      exact two_pow_mono (mul_le_right (by omega : 1 * q ≤ 1 * q + 1) n)

end DriveCurated.Batch252.DB1048
