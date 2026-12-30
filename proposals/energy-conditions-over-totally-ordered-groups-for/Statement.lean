/-!
# SE1131: Energy Conditions over Totally Ordered Groups for Bi-Positional Winning Conditions

Source: Alexander Kozachinskiy, "Energy Games over Totally Ordered Groups",
32nd EACSL Annual Conference on Computer Science Logic (CSL 2024),
LIPIcs Vol. 288, Article 34, pp. 34:1-34:18 (arXiv:2205.04508).

Conjecture 1 (Section 1, p. 34:3) and its equivalent reformulation Conjecture 9
(Section 6, p. 34:14):
Every prefix-independent winning condition that is bi-positional over finite arenas
coincides on periodic sequences with some energy condition over a totally ordered
(bi-ordered) group. Equivalently, for every non-empty finite color set `C = Fin k`
and every `P ⊆ C^+` such that both `P` and `C^+ \ P` are closed under concatenation
and cyclic shifts, there exist a totally ordered group `G` and a color valuation
`val : Fin k -> G` such that `P = {w in C^+ | val(w) < 0}`.
-/

namespace Boundless.Problems.Curated.SE1131

/-- A totally ordered (bi-ordered) group `(G, op, zero, inv, le)` whose order is
    invariant under both left and right translations. -/
structure TotallyOrderedGroup where
  Carrier : Type
  zero : Carrier
  op : Carrier → Carrier → Carrier
  inv : Carrier → Carrier
  le : Carrier → Carrier → Prop
  op_assoc : ∀ a b c, op (op a b) c = op a (op b c)
  zero_op : ∀ a, op zero a = a
  op_zero : ∀ a, op a zero = a
  inv_op : ∀ a, op (inv a) a = zero
  op_inv : ∀ a, op a (inv a) = zero
  le_refl : ∀ a, le a a
  le_trans : ∀ a b c, le a b → le b c → le a c
  le_antisymm : ∀ a b, le a b → le b a → a = b
  le_total : ∀ a b, le a b ∨ le b a
  le_left_compat : ∀ a b c, le a b → le (op c a) (op c b)
  le_right_compat : ∀ a b c, le a b → le (op a c) (op b c)

/-- Strict order induced by `G.le`. -/
def TotallyOrderedGroup.lt (G : TotallyOrderedGroup) (a b : G.Carrier) : Prop :=
  G.le a b ∧ a ≠ b

/-- Group valuation of a finite word over `Fin k` under `val : Fin k -> G.Carrier`. -/
def wordVal (G : TotallyOrderedGroup) {k : Nat} (val : Fin k → G.Carrier) :
    List (Fin k) → G.Carrier
  | [] => G.zero
  | c :: cs => G.op (val c) (wordVal G val cs)

/-- A predicate on non-empty words over `Fin k` is closed under concatenation and cyclic shifts. -/
def ClosedUnderConcatAndShift {k : Nat} (P : List (Fin k) → Prop) : Prop :=
  (∀ u v, u ≠ [] → v ≠ [] → P u → P v → P (u ++ v)) ∧
  (∀ u v, u ++ v ≠ [] → P (u ++ v) → P (v ++ u))

/--
**SE1131 (Kozachinskiy, CSL 2024, Conjecture 9, equivalent to Conjecture 1)**:
For every non-empty finite color set `Fin k` (`k >= 1`) and every subset `P` of non-empty
words such that both `P` and its complement among non-empty words are closed under
concatenation and cyclic shifts, there exist a totally ordered group `G` and a color
valuation `val : Fin k -> G` such that `P` is precisely the set of non-empty words with
strictly negative valuation.
-/
def se1131_energy_conditions_totally_ordered_groups : Prop :=
  ∀ (k : Nat), k ≥ 1 →
    ∀ (P : List (Fin k) → Prop),
      ClosedUnderConcatAndShift P →
      ClosedUnderConcatAndShift (fun w => w ≠ [] ∧ ¬ P w) →
      ∃ (G : TotallyOrderedGroup) (val : Fin k → G.Carrier),
        ∀ w : List (Fin k), w ≠ [] → (P w ↔ G.lt (wordVal G val w) G.zero)

/-- Concrete totally ordered additive group of integers `Int`. -/
def intTOG : TotallyOrderedGroup where
  Carrier := Int
  zero := 0
  op := Int.add
  inv := Int.neg
  le := fun a b => a ≤ b
  op_assoc := Int.add_assoc
  zero_op := Int.zero_add
  op_zero := Int.add_zero
  inv_op := Int.add_left_neg
  op_inv := Int.add_right_neg
  le_refl := Int.le_refl
  le_trans := fun _ _ _ => Int.le_trans
  le_antisymm := fun _ _ => Int.le_antisymm
  le_total := Int.le_total
  le_left_compat := fun _ _ c h => Int.add_le_add_left h c
  le_right_compat := fun _ _ c h => Int.add_le_add_right h c

private theorem wordVal_intTOG_negOne (w : List (Fin 1)) :
    wordVal intTOG (fun _ => (-1 : Int)) w = (-((w.length : Int)) : intTOG.Carrier) := by
  induction w with
  | nil => rfl
  | cons _ cs ih =>
    simp only [wordVal, ih]
    change (-1 : Int) + (-((cs.length : Int))) = -(((cs.length + 1 : Nat) : Int))
    omega

/-- Sanity witness: over 1 color, the all-negative language is realized by `Int` with `val 0 = -1`. -/
theorem se1131_sanity_witness :
    ∃ (G : TotallyOrderedGroup) (val : Fin 1 → G.Carrier),
      ∀ w : List (Fin 1), w ≠ [] → G.lt (wordVal G val w) G.zero := by
  refine ⟨intTOG, fun _ => (-1 : Int), ?_⟩
  intro w hw
  have hlen : w.length ≥ 1 := by
    cases w with
    | nil => contradiction
    | cons _ _ => exact Nat.succ_le_succ (Nat.zero_le _)
  have hval := wordVal_intTOG_negOne w
  dsimp [TotallyOrderedGroup.lt]
  rw [hval]
  change (-((w.length : Int)) : Int) ≤ 0 ∧ (-((w.length : Int)) : Int) ≠ 0
  exact ⟨by omega, by omega⟩

end Boundless.Problems.Curated.SE1131
