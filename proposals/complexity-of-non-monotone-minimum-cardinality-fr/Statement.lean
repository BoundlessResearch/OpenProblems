import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Data.Fin.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# TC1209 — Complexity of Non-Monotone Minimum-Cardinality Free Translation

Source: Wouter Meulemans, Arjen Simons, and Kevin Verbeek (2024),
"Visual Complexity of Point Set Mappings" (SOFSEM 2025 / arXiv:2411.17920v1),
Section 5 ("Optimizing Cardinality").

Verbatim quote:
  "However, the complexity of the non-monotone version of the problem remains an open
  problem."
-/

namespace DriveCurated.Batch238.TC1209

/-! ### Minimal self-contained Turing machine & Karp-reduction model -/

abbrev Language := List Bool → Prop
abbrev Cell := Option Bool

structure Tape where
  left : List Cell
  right : List Cell

def move (t : Tape) (write : Cell) (goRight : Bool) : Tape :=
  if goRight then ⟨write :: t.left, t.right.tail⟩
  else ⟨t.left.tail, t.left.head?.join :: write :: t.right.tail⟩

inductive Instruction (q : Nat) where
  | accept | reject
  | step (next : Fin (q + 1)) (write : Cell) (goRight : Bool)

abbrev Table (q : Nat) := Fin (q + 1) → Cell → Bool → Instruction q

def run {q : Nat} (m : Table q) (choose : Nat → Bool) :
    Nat → Fin (q + 1) → Tape → Bool
  | 0, _, _ => false
  | fuel + 1, state, tape =>
      match m state tape.right.head?.join (choose fuel) with
      | .accept => true
      | .reject => false
      | .step next write dir => run m choose fuel next (move tape write dir)

def initTape (x : List Bool) : Tape := ⟨[], x.map some⟩

def TimeRecognized (branching : Bool) (T : Nat → Nat) (L : Language) : Prop :=
  ∃ (q : Nat) (m : Table q), ∀ x,
    L x ↔ ∃ choices : Nat → Bool,
      run m (fun i => branching && choices i) (T x.length) 0 (initTape x) = true

def polyBound (c k n : Nat) : Nat := c * (n + 1) ^ k
def P (L : Language) : Prop := ∃ c k, TimeRecognized false (polyBound c k) L
def NP (L : Language) : Prop := ∃ c k, TimeRecognized true (polyBound c k) L

def pair (x y : List Bool) : List Bool := List.replicate x.length true ++ [false] ++ x ++ y
def encodeNat (k : Nat) : List Bool := List.replicate k true ++ [false]

def binary : Nat → List Bool
  | 0 => []
  | n + 1 => ((n + 1) % 2 == 1) :: binary ((n + 1) / 2)
decreasing_by omega

def lengthLang (f : List Bool → List Bool) : Language :=
  fun z => ∃ x i, z = pair x (binary i) ∧ i < (f x).length

def bitLang (f : List Bool → List Bool) : Language :=
  fun z => ∃ x i, z = pair x (binary i) ∧ (f x).getD i false = true

def PolyLength (f : List Bool → List Bool) : Prop :=
  ∃ c k, ∀ x, (f x).length ≤ polyBound c k x.length

def FP (f : List Bool → List Bool) : Prop :=
  PolyLength f ∧ P (lengthLang f) ∧ P (bitLang f)

def KarpReduces (A B : Language) : Prop :=
  ∃ f, FP f ∧ ∀ x, A x ↔ B (f x)

/-! ### Binary encoding and Non-Monotone MCFT formalization -/

/-- Prefix-free binary encoding of natural numbers (`O(log n)` bits). -/
def encodeNatBin (n : Nat) : List Bool :=
  let b := binary n
  encodeNat b.length ++ b

/-- Prefix-free binary encoding of integers. -/
def encodeIntBin (z : Int) : List Bool :=
  if 0 ≤ z then true :: encodeNatBin z.natAbs else false :: encodeNatBin z.natAbs

/-- Prefix-free binary encoding of rationals. -/
def encodeRatBin (q : ℚ) : List Bool :=
  encodeIntBin q.num ++ encodeNatBin q.den

/-- Prefix-free binary encoding of a vector in `ℚ^d`. -/
def encodeVecBin {d : Nat} (v : Fin d → ℚ) : List Bool :=
  (List.finRange d).flatMap fun i => encodeRatBin (v i)

/-- An instance of the decision version of Minimum-Cardinality Free Translation (MCFT):
`n` displacement vectors `delta_i ∈ ℚ^d` (`δ_i = b_i - a_i`), and a cardinality budget `budget`. -/
structure MCFTInstance where
  n : Nat
  d : Nat
  delta : Fin n → Fin d → ℚ
  budget : Nat

/-- Total displacement applied to point `i` along coordinate `j` by a family of group translations. -/
def sumGroupVec {n d : Nat} (groups : List ((Fin n → Bool) × (Fin d → ℚ)))
    (i : Fin n) (j : Fin d) : ℚ :=
  groups.foldl (fun acc g => if g.1 i then acc + g.2 j else acc) 0

/-- A family of at most `I.budget` group translations `(S_r, τ(S_r))` (`τ(S_r) ∈ ℚ^d`)
is valid for `I` iff for every point `i` the translations of groups containing `i` sum to `I.delta i`.
By Theorem 11 of Meulemans et al. (2024), rational translations in `ℚ^d` suffice whenever `I.delta`
has rational coordinates. -/
def ValidFreeTranslation (I : MCFTInstance)
    (groups : List ((Fin I.n → Bool) × (Fin I.d → ℚ))) : Prop :=
  groups.length ≤ I.budget ∧
  ∀ (i : Fin I.n) (j : Fin I.d), sumGroupVec groups i j = I.delta i j

/-- `I` admits a valid free translation using at most `I.budget` groups. -/
def HasFreeTranslation (I : MCFTInstance) : Prop :=
  ∃ groups, ValidFreeTranslation I groups

/-- Binary string encoding of an MCFT instance. -/
def encodeMCFT (I : MCFTInstance) : List Bool :=
  encodeNatBin I.n ++ encodeNatBin I.d ++ encodeNatBin I.budget ++
  (List.finRange I.n).flatMap fun i => encodeVecBin (I.delta i)

/-- Decision language for non-monotone Minimum-Cardinality Free Translation. -/
def MCFTLanguage : Language :=
  fun x => ∃ I : MCFTInstance, x = encodeMCFT I ∧ HasFreeTranslation I

/--
**Open Problem (`arXiv:2411.17920v1`, Section 5):**
Is the non-monotone Minimum-Cardinality Free Translation (MCFT) problem NP-hard
when the ambient dimension `d` is part of the input?
-/
def NonMonotoneMCFTNPHard : Prop :=
  ∀ L : Language, NP L → KarpReduces L MCFTLanguage

private def witnessInst : MCFTInstance where
  n := 2
  d := 1
  delta := fun i _ => if i == 0 then 1 else -1
  budget := 2

/-- Sanity check: a non-monotone 1D instance with displacements `+1` and `-1` admits a valid
free translation of cardinality `2`. -/
theorem tc1209_sanity_witness :
    HasFreeTranslation witnessInst := by
  refine ⟨[(fun i => i.val == 0, fun _ => 1), (fun i => i.val == 1, fun _ => -1)], ?_⟩
  constructor
  · simp [witnessInst]
  · intro i j
    rcases i with ⟨iv, hiv⟩
    rcases j with ⟨jv, hjv⟩
    match iv, jv with
    | 0, 0 =>
        dsimp [sumGroupVec, witnessInst]
        norm_num
    | 1, 0 =>
        dsimp [sumGroupVec, witnessInst]
        norm_num
    | _ + 2, _ => exfalso; dsimp [witnessInst] at hiv; omega
    | _, _ + 1 => exfalso; dsimp [witnessInst] at hjv; omega

end DriveCurated.Batch238.TC1209
