import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fin.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# TC1139: Complexity of Packing Equal Unit Disks into a Rectangle

Primary source:
  Fedor V. Fomin, Petr A. Golovach, Tanmay Inamdar, Saket Saurabh, and Meirav Zehavi,
  "(Re)packing Equal Disks into Rectangle",
  ICALP 2022 / Discrete & Computational Geometry 72(4):1596–1629 (2024),
  arXiv:2211.09603v1 [cs.CG] (November 17, 2022), Abstract & Sections 1–2.
  URL: https://arxiv.org/abs/2211.09603

Verbatim open quote (Abstract):
  "While the computational complexity of packing equal disks into a rectangle remains open, we
  prove that the repacking problem is NP-hard already for h = 0."

Introduction (Section 1):
  "The computational complexity of packing of equal circles (NP-hardness or membership in NP)
  remains elusive."

Formalization notes:
  - Standalone deterministic one-tape Turing machine (`TM`, `TimeRecognized`, `InP`) decides
    binary strings over `{false, true}`.
  - `encodeNatPF` / `decodeNatPF` and `encodeTriple` give a self-delimiting binary encoding
    of positive integer triples `(a, b, k)`, proved prefix-injective (`encodeTriple_injective`),
    so input length grows as `Θ(log a + log b + log k)`.
  - `CanPackEqualDisks a b k` formalizes Section 2 (`arXiv:2211.09603` §2): `k` open unit disks
    centered at real points `c i : ℝ × ℝ` inside `[0, a] × [0, b]` (boundary margins `1 ≤ x ≤ a - 1`,
    `1 ≤ y ≤ b - 1`) with pairwise center distance at least `2` (`(x_i - x_j)^2 + (y_i - y_j)^2 ≥ 4`).
  - `EqualDiskPackingInP` states polynomial-time decidability (`InP EqualDiskPackingLang`). Note
    that even membership in `NP` vs `∃ℝ`-completeness and `P` vs `NP`-hardness remain open.
  - Sanity theorems prove `encodeTriple_injective`, positive packings `canPack_2_2_1` and
    `canPack_4_2_2`, and impossibilities `not_canPack_1_2_1` and `not_canPack_2_2_2`.
-/

namespace DriveCurated.Batch220.TC1139

/-! ### Standalone Deterministic One-Tape Turing Machine (`InP`) -/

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

/-- Execute `M` for at most `fuel` steps. -/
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

/-- `M` decides language `L` within time bound `T`. -/
def TimeRecognized (M : TM) (T : ℕ → ℕ) (L : Language) : Prop :=
  ∀ x : List Bool,
    (L x → run M (T x.length) M.start (initTape x) = some true) ∧
    (¬ L x → run M (T x.length) M.start (initTape x) = some false)

/-- Polynomial time bound `T(n) ≤ c * (n + 1)^k`. -/
def polyBound (T : ℕ → ℕ) : Prop :=
  ∃ c k : ℕ, ∀ n : ℕ, T n ≤ c * (n + 1) ^ k

/-- Polynomial-time decidable languages (`P`). -/
def InP (L : Language) : Prop :=
  ∃ (M : TM) (T : ℕ → ℕ), polyBound T ∧ TimeRecognized M T L

/-! ### Self-Delimiting Binary Encoding of `(a, b, k)` -/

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

/-- Prefix-free binary encoding of an instance triple `(a, b, k)`. -/
def encodeTriple (a b k : ℕ) : List Bool :=
  encodeNatPF a ++ encodeNatPF b ++ encodeNatPF k

theorem prefixInj_encodeTriple :
    PrefixInj (fun t : ℕ × ℕ × ℕ => encodeTriple t.1 t.2.1 t.2.2) := by
  intro p q r₁ r₂ heq
  dsimp only [encodeTriple] at heq
  rw [List.append_assoc, List.append_assoc, List.append_assoc, List.append_assoc] at heq
  have ha := prefixInj_encodeNatPF p.1 q.1 _ _ heq
  have hb := prefixInj_encodeNatPF p.2.1 q.2.1 _ _ ha.2
  have hk := prefixInj_encodeNatPF p.2.2 q.2.2 r₁ r₂ hb.2
  exact ⟨Prod.ext ha.1 (Prod.ext hb.1 hk.1), hk.2⟩

theorem encodeTriple_injective (a₁ b₁ k₁ a₂ b₂ k₂ : ℕ)
    (h : encodeTriple a₁ b₁ k₁ = encodeTriple a₂ b₂ k₂) :
    a₁ = a₂ ∧ b₁ = b₂ ∧ k₁ = k₂ := by
  have h' : encodeTriple a₁ b₁ k₁ ++ [] = encodeTriple a₂ b₂ k₂ ++ [] := by
    rw [List.append_nil, List.append_nil]
    exact h
  have hp := prefixInj_encodeTriple (a₁, b₁, k₁) (a₂, b₂, k₂) [] [] h'
  simp only [Prod.mk.injEq] at hp
  exact hp.1

/-! ### Equal-Disk Packing in a Rectangle (`arXiv:2211.09603` §2) -/

/-- `k` open unit disks (radius `1`) can be packed inside `[0, a] × [0, b]` with real centers
`c : Fin k → ℝ × ℝ`: every center lies in `[1, a - 1] × [1, b - 1]` and distinct centers have
Euclidean distance at least `2`. -/
def CanPackEqualDisks (a b k : ℕ) : Prop :=
  ∃ c : Fin k → ℝ × ℝ,
    (∀ i : Fin k,
      (1 : ℝ) ≤ (c i).1 ∧ (c i).1 ≤ (a : ℝ) - 1 ∧
      (1 : ℝ) ≤ (c i).2 ∧ (c i).2 ≤ (b : ℝ) - 1) ∧
    (∀ i j : Fin k, i ≠ j →
      ((c i).1 - (c j).1) ^ 2 + ((c i).2 - (c j).2) ^ 2 ≥ 4)

/-- Binary decision language for Equal Disk Packing in `[0, a] × [0, b]`. -/
def EqualDiskPackingLang : Language := fun inp =>
  ∃ a b k : ℕ, 1 ≤ a ∧ 1 ≤ b ∧ 1 ≤ k ∧
    inp = encodeTriple a b k ∧ CanPackEqualDisks a b k

/-- Target open question (`arXiv:2211.09603`, Abstract & Section 1):
Is Equal Disk Packing into an integer rectangle solvable in deterministic polynomial time? -/
def EqualDiskPackingInP : Prop :=
  InP EqualDiskPackingLang

/-! ### Sanity Theorems -/

/-- One open unit disk fits inside the `2 × 2` square centered at `(1, 1)`. -/
theorem canPack_2_2_1 : CanPackEqualDisks 2 2 1 := by
  refine ⟨fun _ => ((1 : ℝ), (1 : ℝ)), ?_, ?_⟩
  · intro _
    norm_num
  · intro i j hij
    exact absurd (Subsingleton.elim i j) hij

/-- Two disjoint open unit disks fit inside `[0, 4] × [0, 2]` at `(1, 1)` and `(3, 1)`. -/
theorem canPack_4_2_2 : CanPackEqualDisks 4 2 2 := by
  refine ⟨fun i => if i.val = 0 then ((1 : ℝ), (1 : ℝ)) else ((3 : ℝ), (1 : ℝ)), ?_, ?_⟩
  · intro i
    rcases i with ⟨_ | _ | m, hm⟩
    · simp
      norm_num
    · simp
      norm_num
    · omega
  · intro i j hij
    rcases i with ⟨_ | _ | m, hm⟩ <;> rcases j with ⟨_ | _ | n, hn⟩
    · exact absurd rfl hij
    · simp
      norm_num
    · omega
    · simp
      norm_num
    · exact absurd rfl hij
    · omega
    · omega
    · omega
    · omega

/-- No open unit disk fits inside `[0, 1] × [0, 2]`. -/
theorem not_canPack_1_2_1 : ¬ CanPackEqualDisks 1 2 1 := by
  rintro ⟨c, hbox, _⟩
  have h0 := hbox (0 : Fin 1)
  have h1 : (1 : ℝ) ≤ (c (0 : Fin 1)).1 := h0.1
  have h2 : (c (0 : Fin 1)).1 ≤ ((1 : ℕ) : ℝ) - 1 := h0.2.1
  norm_num at h2
  linarith

/-- Two open unit disks cannot fit inside `[0, 2] × [0, 2]`. -/
theorem not_canPack_2_2_2 : ¬ CanPackEqualDisks 2 2 2 := by
  rintro ⟨c, hbox, hsep⟩
  have h0 := hbox (0 : Fin 2)
  have h1 := hbox (1 : Fin 2)
  have hne : (0 : Fin 2) ≠ (1 : Fin 2) := by decide
  have hd := hsep (0 : Fin 2) (1 : Fin 2) hne
  norm_num at h0 h1
  have hx : (c (0 : Fin 2)).1 - (c (1 : Fin 2)).1 = 0 := by linarith [h0.1, h0.2.1, h1.1, h1.2.1]
  have hy : (c (0 : Fin 2)).2 - (c (1 : Fin 2)).2 = 0 := by linarith [h0.2.2.1, h0.2.2.2, h1.2.2.1, h1.2.2.2]
  rw [hx, hy] at hd
  norm_num at hd

end DriveCurated.Batch220.TC1139
