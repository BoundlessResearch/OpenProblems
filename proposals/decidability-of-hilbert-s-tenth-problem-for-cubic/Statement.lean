import Mathlib.Data.Fin.Basic
import Mathlib.Data.Int.Notation
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# SE960: Decidability of Cubic Integer Hilbert's Tenth Problem

Primary source:
  Jonas Bayer and Marco David,
  "A Formal Proof of Complexity Bounds on Diophantine Equations",
  arXiv:2505.16963v2 [math.LO] (22 May 2025; v2 29 Sep 2025), Abstract & Section 8 (Outlook).
  URL: https://arxiv.org/abs/2505.16963

Subsequent / companion context:
  Jonas Bayer, Marco David, Malte Haßler, Yuri Matiyasevich, and Dierk Schleicher,
  arXiv:2506.20909v3 [math.NT] (updated 22 Oct 2026), Section 0.7 & Section 6.3, noting
  Zhi-Wei Sun's improvement (`arXiv:2609.01594`) establishing undecidability for `ν = 10`
  integer unknowns without degree bound, while leaving `2 ≤ ν ≤ 9` and cubic (`δ = 3`) open.

Verbatim open quote (arXiv:2505.16963v2, Section 8, Outlook):
  "Hilbert’s Tenth Problem has been proven to be solvable for δ ≤ 2 or alternatively ν = 1 [8],
  but remains largely open for δ = 3 and for the whole range 2 ≤ ν ≤ 10."

Formalization notes:
  - Standalone deterministic one-tape halting Turing machine (`TM`, `Decides`, `IsDecidable`)
    operating on binary strings `List Bool`.
  - `CubicDiophantinePoly` models finite sums of monomials `c * v_i * v_j * v_k` in `numVars`
    integer variables `x_0, ..., x_{numVars - 1}`, where index `⟨numVars, _⟩` evaluates to `1`,
    so every polynomial of total degree `δ ≤ 3` over `ℤ` is represented without needing degree `= 3`
    monomials exclusively.
  - `encodeCubicPoly` provides a self-delimiting binary encoding built from `encodeNatPF`,
    `encodeIntPF`, and `encodeListPF`, proved injective in `encodeCubicPoly_injective`.
  - `CubicIntegerH10Decidable` formalizes decidability of `CubicH10Lang`, i.e., Hilbert's Tenth
    Problem restricted to cubic integer Diophantine equations (`δ = 3`).
  - Sanity theorems prove `encodeCubicPoly_injective`, `polyXCubeMinus8_hasIntRoot` (`x^3 - 8 = 0`
    at `x = 2`), `polyXSqPlus1_noIntRoot` (`x^2 + 1 = 0` has no integer root), and
    `encodeCubicPoly_distinguishes_examples`.
-/

namespace DriveCurated.Batch223.SE960

/-! ### Standalone Deterministic One-Tape Halting Turing Machine -/

/-- Binary decision language over `List Bool`. -/
abbrev Language := List Bool → Prop

/-- Single-tape cell alphabet. -/
inductive Cell where
  | blank
  | bit (b : Bool)
  deriving DecidableEq

/-- Two-way infinite tape represented by cells left of head, head cell, and cells right of head. -/
structure Tape where
  left : List Cell
  head : Cell
  right : List Cell

/-- Head movement direction. -/
inductive Dir where
  | stay
  | left
  | right
  deriving DecidableEq

/-- Move tape head by one step after writing the current cell. -/
def move (d : Dir) (t : Tape) : Tape :=
  match d with
  | .stay => t
  | .left =>
      match t.left with
      | [] => { left := [], head := .blank, right := t.head :: t.right }
      | c :: cs => { left := cs, head := c, right := t.head :: t.right }
  | .right =>
      match t.right with
      | [] => { left := t.head :: t.left, head := .blank, right := [] }
      | c :: cs => { left := t.head :: t.left, head := c, right := cs }

/-- Transition instruction for a deterministic `k`-state Turing machine. -/
structure Instruction (k : ℕ) where
  nextState : Fin k
  write : Cell
  dir : Dir

/-- Transition table indexed by state and scanned tape symbol. -/
abbrev Table (k : ℕ) := Fin k → Cell → Instruction k

/-- Deterministic one-tape Turing machine with distinct accept and reject halting states. -/
structure TM where
  numStates : ℕ
  start : Fin numStates
  accept : Fin numStates
  reject : Fin numStates
  accept_ne_reject : accept ≠ reject
  step : Table numStates

/-- Execute `M` for at most `fuel` steps, returning `some true` on accept and `some false` on reject. -/
def run (M : TM) : ℕ → Fin M.numStates → Tape → Option Bool
  | 0, _, _ => none
  | fuel + 1, s, t =>
      if s = M.accept then some true
      else if s = M.reject then some false
      else
        let ins := M.step s t.head
        run M fuel ins.nextState (move ins.dir { t with head := ins.write })

/-- Initial tape holding input `x : List Bool` starting at the first bit (or blank if empty). -/
def initTape (x : List Bool) : Tape :=
  match x with
  | [] => { left := [], head := .blank, right := [] }
  | b :: bs => { left := [], head := .bit b, right := bs.map .bit }

/-- `M` halts and decides language `L` on every binary input string. -/
def Decides (M : TM) (L : Language) : Prop :=
  ∀ x : List Bool,
    (L x → ∃ k : ℕ, run M k M.start (initTape x) = some true) ∧
    (¬ L x → ∃ k : ℕ, run M k M.start (initTape x) = some false)

/-- A binary language is Turing decidable if some deterministic halting `TM` decides it. -/
def IsDecidable (L : Language) : Prop :=
  ∃ M : TM, Decides M L

/-! ### Self-Delimiting Binary Encoding of Cubic Diophantine Polynomials -/

/-- A binary encoding `enc` is prefix-injective if `enc a ++ r₁ = enc b ++ r₂` forces `a = b` and `r₁ = r₂`. -/
def PrefixInj {α : Type*} (enc : α → List Bool) : Prop :=
  ∀ a b : α, ∀ r₁ r₂ : List Bool, enc a ++ r₁ = enc b ++ r₂ → a = b ∧ r₁ = r₂

/-- Self-delimiting binary encoding of a natural number (`0 ↦ [true]`, `n + 1 ↦ [false, lsb] ++ enc((n+1)/2)`). -/
def encodeNatPF : ℕ → List Bool
  | 0 => [true]
  | n + 1 => false :: ((n + 1) % 2 == 1) :: encodeNatPF ((n + 1) / 2)
decreasing_by omega

/-- Prefix decoder inverse to `encodeNatPF`. -/
def decodeNatPF : List Bool → Option (ℕ × List Bool)
  | true :: rest => some (0, rest)
  | false :: b :: rest =>
      match decodeNatPF rest with
      | some (q, tail) => some (2 * q + (if b then 1 else 0), tail)
      | none => none
  | _ => none

theorem decodeNatPF_encodeNatPF (k : ℕ) (rest : List Bool) :
    decodeNatPF (encodeNatPF k ++ rest) = some (k, rest) := by
  refine Nat.strong_induction_on k fun k ih => ?_
  cases k with
  | zero =>
      simp [encodeNatPF, decodeNatPF]
  | succ n =>
      have ihm := ih ((n + 1) / 2) (by omega)
      have heq : encodeNatPF (n + 1) ++ rest =
          false :: ((n + 1) % 2 == 1) :: (encodeNatPF ((n + 1) / 2) ++ rest) := by
        rw [encodeNatPF]
        rfl
      rw [heq, decodeNatPF, ihm]
      dsimp only
      by_cases hmod : (n + 1) % 2 = 1
      · simp [hmod]
        omega
      · have hmod0 : (n + 1) % 2 = 0 := by omega
        simp [hmod0]
        omega

theorem prefixInj_encodeNatPF : PrefixInj encodeNatPF := by
  intro a b r₁ r₂ h
  have ha := congrArg decodeNatPF h
  rw [decodeNatPF_encodeNatPF a r₁, decodeNatPF_encodeNatPF b r₂] at ha
  simp only [Option.some.injEq, Prod.mk.injEq] at ha
  exact ha

/-- Signed self-delimiting binary encoding of an integer (`false` for non-negative, `true` for negative). -/
def encodeIntPF : ℤ → List Bool
  | Int.ofNat n => false :: encodeNatPF n
  | Int.negSucc n => true :: encodeNatPF n

theorem prefixInj_encodeIntPF : PrefixInj encodeIntPF := by
  intro a b r₁ r₂ heq
  cases a with
  | ofNat m =>
      cases b with
      | ofNat n =>
          simp only [encodeIntPF, List.cons_append, List.cons.injEq, true_and] at heq
          have h := prefixInj_encodeNatPF m n r₁ r₂ heq
          exact ⟨congrArg Int.ofNat h.1, h.2⟩
      | negSucc n =>
          simp [encodeIntPF] at heq
  | negSucc m =>
      cases b with
      | ofNat n =>
          simp [encodeIntPF] at heq
      | negSucc n =>
          simp only [encodeIntPF, List.cons_append, List.cons.injEq, true_and] at heq
          have h := prefixInj_encodeNatPF m n r₁ r₂ heq
          exact ⟨congrArg Int.negSucc h.1, h.2⟩

/-- Prefix-free encoding of a list using `false` for `[]` and `true` for `::`. -/
def encodeListPF {α : Type*} (enc : α → List Bool) : List α → List Bool
  | [] => [false]
  | x :: xs => true :: (enc x ++ encodeListPF enc xs)

theorem prefixInj_encodeListPF {α : Type*} {enc : α → List Bool} (h : PrefixInj enc) :
    PrefixInj (encodeListPF enc) := by
  intro xs
  induction xs with
  | nil =>
      intro ys r₁ r₂ heq
      cases ys with
      | nil =>
          simp only [encodeListPF, List.cons_append, List.nil_append, List.cons.injEq,
            true_and] at heq
          exact ⟨rfl, heq⟩
      | cons y ys =>
          simp [encodeListPF] at heq
  | cons x xs ih =>
      intro ys r₁ r₂ heq
      cases ys with
      | nil =>
          simp [encodeListPF] at heq
      | cons y ys =>
          simp only [encodeListPF, List.cons_append, List.cons.injEq, true_and] at heq
          rw [List.append_assoc, List.append_assoc] at heq
          have hxy := h x y _ _ heq
          have hxs := ih ys r₁ r₂ hxy.2
          exact ⟨congrArg₂ List.cons hxy.1 hxs.1, hxs.2⟩

/-- Prefix-free encoding of a cubic monomial term `(c, i, j, k)`. -/
def encodeCubicTerm (n : ℕ) (t : ℤ × Fin (n + 1) × Fin (n + 1) × Fin (n + 1)) : List Bool :=
  encodeIntPF t.1 ++ encodeNatPF t.2.1.val ++ encodeNatPF t.2.2.1.val ++ encodeNatPF t.2.2.2.val

theorem prefixInj_encodeCubicTerm (n : ℕ) : PrefixInj (encodeCubicTerm n) := by
  intro a b r₁ r₂ heq
  simp only [encodeCubicTerm, List.append_assoc] at heq
  have hc := prefixInj_encodeIntPF a.1 b.1 _ _ heq
  rcases hc with ⟨hc1, hrest1⟩
  have hi := prefixInj_encodeNatPF a.2.1.val b.2.1.val _ _ hrest1
  rcases hi with ⟨hi1, hrest2⟩
  have hj := prefixInj_encodeNatPF a.2.2.1.val b.2.2.1.val _ _ hrest2
  rcases hj with ⟨hj1, hrest3⟩
  have hk := prefixInj_encodeNatPF a.2.2.2.val b.2.2.2.val r₁ r₂ hrest3
  rcases hk with ⟨hk1, hrest4⟩
  have h1 : a.2.1 = b.2.1 := Fin.ext hi1
  have h2 : a.2.2.1 = b.2.2.1 := Fin.ext hj1
  have h3 : a.2.2.2 = b.2.2.2 := Fin.ext hk1
  exact ⟨Prod.ext hc1 (Prod.ext h1 (Prod.ext h2 h3)), hrest4⟩

/-! ### Cubic Integer Diophantine Equations (`arXiv:2505.16963v2` §8, `δ = 3`) -/

/-- Integer polynomial of total degree at most `3` in `numVars` integer unknowns.
Each term `(c, i, j, k)` represents the product `c * v_i * v_j * v_k`, where index `numVars`
evaluates to the constant `1` (covering degree `≤ 2` and constant terms as well). -/
structure CubicDiophantinePoly where
  numVars : ℕ
  terms : List (ℤ × Fin (numVars + 1) × Fin (numVars + 1) × Fin (numVars + 1))

/-- Evaluate variable index `idx : Fin (n + 1)` at integer assignment `x : Fin n → ℤ`, mapping `n` to `1`. -/
def evalVarOrOne {n : ℕ} (x : Fin n → ℤ) (idx : Fin (n + 1)) : ℤ :=
  if h : idx.val < n then x ⟨idx.val, h⟩ else 1

/-- Evaluate a cubic integer polynomial `P` at integer assignment `x : Fin P.numVars → ℤ`. -/
def evalCubic (P : CubicDiophantinePoly) (x : Fin P.numVars → ℤ) : ℤ :=
  (P.terms.map fun t =>
    t.1 * evalVarOrOne x t.2.1 * evalVarOrOne x t.2.2.1 * evalVarOrOne x t.2.2.2).sum

/-- `P` admits an integer solution `x ∈ ℤ^{P.numVars}` to `P(x) = 0`. -/
def HasIntRoot (P : CubicDiophantinePoly) : Prop :=
  ∃ x : Fin P.numVars → ℤ, evalCubic P x = 0

/-- Self-delimiting binary encoding of a `CubicDiophantinePoly`. -/
def encodeCubicPoly (P : CubicDiophantinePoly) : List Bool :=
  encodeNatPF P.numVars ++ encodeListPF (encodeCubicTerm P.numVars) P.terms

theorem prefixInj_encodeCubicPoly : PrefixInj encodeCubicPoly := by
  intro P Q r₁ r₂ heq
  rcases P with ⟨n₁, t₁⟩
  rcases Q with ⟨n₂, t₂⟩
  dsimp only [encodeCubicPoly] at heq
  rw [List.append_assoc, List.append_assoc] at heq
  have hn := prefixInj_encodeNatPF n₁ n₂ _ _ heq
  rcases hn with ⟨hn1, hrest⟩
  subst n₂
  have ht := prefixInj_encodeListPF (prefixInj_encodeCubicTerm n₁) t₁ t₂ r₁ r₂ hrest
  rcases ht with ⟨ht1, hrest2⟩
  subst t₂
  exact ⟨rfl, hrest2⟩

theorem encodeCubicPoly_injective {P Q : CubicDiophantinePoly}
    (h : encodeCubicPoly P = encodeCubicPoly Q) : P = Q := by
  have h' : encodeCubicPoly P ++ [] = encodeCubicPoly Q ++ [] := by
    rw [List.append_nil, List.append_nil]
    exact h
  exact (prefixInj_encodeCubicPoly P Q [] [] h').1

/-- Binary decision language of solvable cubic integer Diophantine equations. -/
def CubicH10Lang : Language := fun inp =>
  ∃ P : CubicDiophantinePoly, inp = encodeCubicPoly P ∧ HasIntRoot P

/-- Target open question (`arXiv:2505.16963v2`, Section 8 Outlook, `δ = 3`):
Is Hilbert's Tenth Problem restricted to cubic integer Diophantine equations decidable? -/
def CubicIntegerH10Decidable : Prop :=
  IsDecidable CubicH10Lang

/-! ### Sanity Theorems -/

/-- Polynomial `x_0^3 - 8`. -/
abbrev polyXCubeMinus8 : CubicDiophantinePoly where
  numVars := 1
  terms := [(1, 0, 0, 0), (-8, 1, 1, 1)]

/-- Polynomial `x_0^2 + 1`. -/
abbrev polyXSqPlus1 : CubicDiophantinePoly where
  numVars := 1
  terms := [(1, 0, 0, 1), (1, 1, 1, 1)]

/-- `x_0^3 - 8 = 0` has the integer root `x_0 = 2`. -/
theorem polyXCubeMinus8_hasIntRoot : HasIntRoot polyXCubeMinus8 := by
  refine ⟨fun _ => 2, ?_⟩
  have h0 : evalVarOrOne (fun _ : Fin 1 => (2 : ℤ)) (0 : Fin 2) = 2 := by
    simp [evalVarOrOne]
  have h1 : evalVarOrOne (fun _ : Fin 1 => (2 : ℤ)) (1 : Fin 2) = 1 := by
    simp [evalVarOrOne]
  simp only [evalCubic, polyXCubeMinus8, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [h0, h1]
  norm_num

/-- `x_0^2 + 1 = 0` has no integer root. -/
theorem polyXSqPlus1_noIntRoot : ¬ HasIntRoot polyXSqPlus1 := by
  rintro ⟨x, hx⟩
  have h0 : evalVarOrOne x (0 : Fin 2) = x 0 := by
    simp [evalVarOrOne]
  have h1 : evalVarOrOne x (1 : Fin 2) = 1 := by
    simp [evalVarOrOne]
  simp only [evalCubic, polyXSqPlus1, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at hx
  rw [h0, h1] at hx
  have hsum : 1 * x 0 * x 0 * 1 + (1 * 1 * 1 * 1 + 0) = (x 0) ^ 2 + 1 := by ring
  rw [hsum] at hx
  have hsq : 0 ≤ (x 0) ^ 2 := by positivity
  omega

/-- Binary encoding distinguishes the solvable cubic `x^3 - 8` from the unsolvable `x^2 + 1`. -/
theorem encodeCubicPoly_distinguishes_examples :
    encodeCubicPoly polyXCubeMinus8 ≠ encodeCubicPoly polyXSqPlus1 := by
  intro h
  have hp : polyXCubeMinus8 = polyXSqPlus1 := encodeCubicPoly_injective h
  have hroot : HasIntRoot polyXSqPlus1 := hp ▸ polyXCubeMinus8_hasIntRoot
  exact polyXSqPlus1_noIntRoot hroot

end DriveCurated.Batch223.SE960
