/-!
# TC1225 — Complexity of Multiset Equality of GapP Values Under Linear Cut Regimes

Primary source:
  Sebastian Ben Daniel (2026),
  "Causal distance: comparing randomized computations that must be matched in time",
  arXiv:2612.12703v1 [cs.CC] (December 2026), Section 5 (Theorem 5.4) and Section 7, Problem 2.
  URL: https://arxiv.org/abs/2612.12703

Verbatim open quote (`causal_distance_overview.tex` L635-637):
  "Let f(p) = #{y : A(p,y)} - #{y : B(p,y)} and g(p) likewise, for polynomial-time witness
   predicates A,B given as circuits, with p ∈ {0,1}^t and y of polynomial length. Decide
   whether the multisets {{f(p)}} and {{g(p)}} coincide. Single-cut equivalence is the case of
   subtree weights. ... With t and N-t both linear, is the problem in C_=P, or hard for a
   class above it? By Theorem 5.4(c), membership in C_=P would need a non-relativizing argument."

Formalization notes:
  - Zero-import standalone Lean 4 `v4.36.0` formalization.
  - Eliminates Batch 242 `Domain6_TheoryCS.lean` uncomputable `EncodesGapPMultiset` oracle
    and uses finite-state (`Fin (q + 1)`) branching Turing machines for `InCEqP` (`= 2^(F-1)`
    exact acceptance threshold).
  - Uses a concrete self-delimiting prefix-free binary encoder `encodeGapPMultisetInst`
    proved injective in `encodeGapPMultisetInst_injective`.
  - Formalizes the core complexity classification question (`InCEqP` membership for linear
    cut slopes `N ≤ qSlope * t ∧ N ≤ qSlope * (N - t)`, whose falsification or hardness for
    any class strictly above `C_=P` refutes `InCEqP` under non-collapse).
  - Sanity theorems prove `encodeGapPMultisetInst_injective` and exhibit distinct `(A₁, B₁)`
    and `(A₂, B₂)` circuits at `t = 1, N - t = 1` with matching GapP multisets `{{2, 0}}`.
-/

namespace DriveCurated.Batch242.TC1225

/-! ### Standalone Finite-State Machine Model (`C_=P`) -/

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

def initTape (x : List Bool) : Tape := ⟨[], x.map some⟩

def acceptCount {q : Nat} (m : Table q) : Nat → Fin (q + 1) → Tape → Nat
  | 0, _, _ => 0
  | f + 1, s, t =>
      let count := fun b =>
        match m s t.right.head?.join b with
        | .accept => 2 ^ f
        | .reject => 0
        | .step next w d => acceptCount m f next (move t w d)
      count false + count true

def polyBound (c k n : Nat) : Nat := c * (n + 1) ^ k

/-- Complexity class `C_=P`: a nondeterministic polynomial-time machine has exactly half of
    its `2 ^ F` computation paths accepting (`2 * acceptCount = 2 ^ F`) iff `x ∈ L`. -/
def InCEqP (L : Language) : Prop :=
  ∃ (q : Nat) (m : Table q) (c k : Nat), ∀ x : List Bool,
    let F := polyBound c k x.length + 1
    L x ↔ 2 * acceptCount m F ⟨0, Nat.zero_lt_succ q⟩ (initTape x) = 2 ^ F

/-! ### Boolean Circuits and `GapP` Multiset Equality -/

inductive Gate where
  | input (i : Nat)
  | const (b : Bool)
  | not (a : Nat)
  | and (a b : Nat)
  | or (a b : Nat)

def Gate.value (x : List Bool) (vals : List Bool) : Gate → Bool
  | .input i => x.getD i false
  | .const b => b
  | .not a => !(vals.getD a false)
  | .and a b => vals.getD a false && vals.getD b false
  | .or a b => vals.getD a false || vals.getD b false

abbrev Circuit := List Gate

def evalAll (C : Circuit) (x : List Bool) : List Bool :=
  C.foldl (fun vals g => vals ++ [g.value x vals]) []

def evalCircuit (C : Circuit) (x : List Bool) : Bool :=
  ((evalAll C x).getLast?).getD false

def bitsOfNat : Nat → Nat → List Bool
  | 0, _ => []
  | m + 1, s => (s % 2 == 1) :: bitsOfNat m (s / 2)

def countAcceptsSuffix (C : Circuit) (t m : Nat) (p : Fin (2 ^ t)) : Nat :=
  let pBits := bitsOfNat t p.val
  ((List.finRange (2 ^ m)).filter fun y => evalCircuit C (pBits ++ bitsOfNat m y.val)).length

def gapVal (A B : Circuit) (t m : Nat) (p : Fin (2 ^ t)) : Int :=
  Int.ofNat (countAcceptsSuffix A t m p) - Int.ofNat (countAcceptsSuffix B t m p)

def SameMultiset {n : Nat} (f g : Fin n → Int) : Prop :=
  ∃ σ : Fin n → Fin n, Function.Injective σ ∧ ∀ i : Fin n, f i = g (σ i)

/-! ### Prefix-Free Injective Encoding of `GapP` Multiset-Equality Instances -/

def PrefixInj {α : Type} (enc : α → List Bool) : Prop :=
  ∀ a b : α, ∀ r₁ r₂ : List Bool, enc a ++ r₁ = enc b ++ r₂ → a = b ∧ r₁ = r₂

def encodeNatPF : Nat → List Bool
  | 0 => [true]
  | n + 1 => false :: ((n + 1) % 2 == 1) :: encodeNatPF ((n + 1) / 2)
decreasing_by omega

def decodeNatPF : List Bool → Option (Nat × List Bool)
  | true :: rest => some (0, rest)
  | false :: b :: rest =>
      match decodeNatPF rest with
      | some (q, tail) => some (2 * q + (if b then 1 else 0), tail)
      | none => none
  | _ => none

theorem decodeNatPF_encodeNatPF (k : Nat) (rest : List Bool) :
    decodeNatPF (encodeNatPF k ++ rest) = some (k, rest) := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    cases k with
    | zero => simp [encodeNatPF, decodeNatPF]
    | succ n =>
        have ihm := ih ((n + 1) / 2) (by omega)
        have heq : encodeNatPF (n + 1) ++ rest =
            false :: ((n + 1) % 2 == 1) :: (encodeNatPF ((n + 1) / 2) ++ rest) := by
          rw [encodeNatPF]
          rfl
        rw [heq, decodeNatPF, ihm]
        dsimp only
        by_cases hmod : (n + 1) % 2 = 1
        · rw [hmod]
          have hb : (if (1 == 1 : Bool) then (1 : Nat) else 0) = 1 := by decide
          rw [hb]
          exact congrArg (fun x => some (x, rest)) (by omega)
        · have hmod0 : (n + 1) % 2 = 0 := by omega
          rw [hmod0]
          have hb : (if (0 == 1 : Bool) then (1 : Nat) else 0) = 0 := by decide
          rw [hb]
          exact congrArg (fun x => some (x, rest)) (by omega)

theorem prefixInj_encodeNatPF : PrefixInj encodeNatPF := by
  intro a b r₁ r₂ h
  have ha := congrArg decodeNatPF h
  rw [decodeNatPF_encodeNatPF a r₁, decodeNatPF_encodeNatPF b r₂] at ha
  injection ha with hpair
  injection hpair with hnum htail
  exact ⟨hnum, htail⟩

def encodeBoolPF (b : Bool) : List Bool := [b]

theorem prefixInj_encodeBoolPF : PrefixInj encodeBoolPF := by
  intro a b r₁ r₂ h
  injection h with hb hr
  exact ⟨hb, hr⟩

def encodeGatePF : Gate → List Bool
  | .input i => false :: false :: encodeNatPF i
  | .const b => false :: true :: encodeBoolPF b
  | .not a => true :: false :: false :: encodeNatPF a
  | .and a b => true :: false :: true :: (encodeNatPF a ++ encodeNatPF b)
  | .or a b => true :: true :: (encodeNatPF a ++ encodeNatPF b)

theorem prefixInj_encodeGatePF : PrefixInj encodeGatePF := by
  intro a b r₁ r₂ heq
  cases a with
  | input i1 =>
      cases b with
      | input i2 =>
          injection heq with _ h1
          injection h1 with _ h2
          obtain ⟨rfl, rfl⟩ := prefixInj_encodeNatPF i1 i2 r₁ r₂ h2
          exact ⟨rfl, rfl⟩
      | const _ => injection heq with _ h1; cases h1
      | not _ => cases heq
      | and _ _ => cases heq
      | or _ _ => cases heq
  | const b1 =>
      cases b with
      | input _ => injection heq with _ h1; cases h1
      | const b2 =>
          injection heq with _ h1
          injection h1 with _ h2
          obtain ⟨rfl, rfl⟩ := prefixInj_encodeBoolPF b1 b2 r₁ r₂ h2
          exact ⟨rfl, rfl⟩
      | not _ => cases heq
      | and _ _ => cases heq
      | or _ _ => cases heq
  | not a1 =>
      cases b with
      | input _ => cases heq
      | const _ => cases heq
      | not a2 =>
          injection heq with _ h1
          injection h1 with _ h2
          injection h2 with _ h3
          obtain ⟨rfl, rfl⟩ := prefixInj_encodeNatPF a1 a2 r₁ r₂ h3
          exact ⟨rfl, rfl⟩
      | and _ _ => injection heq with _ h1; injection h1 with _ h2; cases h2
      | or _ _ => injection heq with _ h1; cases h1
  | and a1 b1 =>
      cases b with
      | input _ => cases heq
      | const _ => cases heq
      | not _ => injection heq with _ h1; injection h1 with _ h2; cases h2
      | and a2 b2 =>
          injection heq with _ h1
          injection h1 with _ h2
          injection h2 with _ h3
          change (encodeNatPF a1 ++ encodeNatPF b1) ++ r₁ = (encodeNatPF a2 ++ encodeNatPF b2) ++ r₂ at h3
          rw [List.append_assoc, List.append_assoc] at h3
          obtain ⟨rfl, h4⟩ := prefixInj_encodeNatPF a1 a2 _ _ h3
          obtain ⟨rfl, hr⟩ := prefixInj_encodeNatPF b1 b2 r₁ r₂ h4
          exact ⟨rfl, hr⟩
      | or _ _ => injection heq with _ h1; cases h1
  | or a1 b1 =>
      cases b with
      | input _ => cases heq
      | const _ => cases heq
      | not _ => injection heq with _ h1; cases h1
      | and _ _ => injection heq with _ h1; cases h1
      | or a2 b2 =>
          injection heq with _ h1
          injection h1 with _ h2
          change (encodeNatPF a1 ++ encodeNatPF b1) ++ r₁ = (encodeNatPF a2 ++ encodeNatPF b2) ++ r₂ at h2
          rw [List.append_assoc, List.append_assoc] at h2
          obtain ⟨rfl, h3⟩ := prefixInj_encodeNatPF a1 a2 _ _ h2
          obtain ⟨rfl, hr⟩ := prefixInj_encodeNatPF b1 b2 r₁ r₂ h3
          exact ⟨rfl, hr⟩

def encodeListPF {α : Type} (enc : α → List Bool) : List α → List Bool
  | [] => [false]
  | x :: xs => true :: (enc x ++ encodeListPF enc xs)

theorem prefixInj_encodeListPF {α : Type} {enc : α → List Bool} (h : PrefixInj enc) :
    PrefixInj (encodeListPF enc) := by
  intro a b r₁ r₂ heq
  induction a generalizing b r₁ r₂ with
  | nil =>
      cases b with
      | nil =>
          injection heq with _ htail
          exact ⟨rfl, htail⟩
      | cons _ _ => cases heq
  | cons x xs ih =>
      cases b with
      | nil => cases heq
      | cons y ys =>
          injection heq with _ htail
          change (enc x ++ encodeListPF enc xs) ++ r₁ = (enc y ++ encodeListPF enc ys) ++ r₂ at htail
          rw [List.append_assoc, List.append_assoc] at htail
          obtain ⟨rfl, htail2⟩ := h x y _ _ htail
          obtain ⟨rfl, hr⟩ := ih ys r₁ r₂ htail2
          exact ⟨rfl, hr⟩

structure GapPMultisetInst where
  t : Nat
  m : Nat
  A1 : Circuit
  B1 : Circuit
  A2 : Circuit
  B2 : Circuit

def encodeGapPMultisetInst (inst : GapPMultisetInst) : List Bool :=
  encodeNatPF inst.t ++
  encodeNatPF inst.m ++
  encodeListPF encodeGatePF inst.A1 ++
  encodeListPF encodeGatePF inst.B1 ++
  encodeListPF encodeGatePF inst.A2 ++
  encodeListPF encodeGatePF inst.B2

theorem encodeGapPMultisetInst_injective : Function.Injective encodeGapPMultisetInst := by
  intro a b heq
  rcases a with ⟨ta, ma, a1, b1, a2, b2⟩
  rcases b with ⟨tb, mb, a1', b1', a2', b2'⟩
  dsimp only [encodeGapPMultisetInst] at heq
  have ha : encodeNatPF ta ++ encodeNatPF ma ++ encodeListPF encodeGatePF a1 ++
      encodeListPF encodeGatePF b1 ++ encodeListPF encodeGatePF a2 ++
      encodeListPF encodeGatePF b2 ++ [] =
      encodeNatPF tb ++ encodeNatPF mb ++ encodeListPF encodeGatePF a1' ++
      encodeListPF encodeGatePF b1' ++ encodeListPF encodeGatePF a2' ++
      encodeListPF encodeGatePF b2' ++ [] := by
    rw [List.append_nil, List.append_nil]
    exact heq
  rw [List.append_assoc, List.append_assoc, List.append_assoc,
      List.append_assoc, List.append_assoc] at ha
  rw [List.append_assoc, List.append_assoc, List.append_assoc,
      List.append_assoc, List.append_assoc] at ha
  obtain ⟨rfl, h1⟩ := prefixInj_encodeNatPF ta tb _ _ ha
  obtain ⟨rfl, h2⟩ := prefixInj_encodeNatPF ma mb _ _ h1
  obtain ⟨rfl, h3⟩ := prefixInj_encodeListPF prefixInj_encodeGatePF a1 a1' _ _ h2
  obtain ⟨rfl, h4⟩ := prefixInj_encodeListPF prefixInj_encodeGatePF b1 b1' _ _ h3
  obtain ⟨rfl, h5⟩ := prefixInj_encodeListPF prefixInj_encodeGatePF a2 a2' _ _ h4
  obtain ⟨rfl, _⟩ := prefixInj_encodeListPF prefixInj_encodeGatePF b2 b2' [] [] h5
  rfl

/-- Concrete binary language for GapP multiset equality with linear split `N = t + m ≥ 1`,
    `N ≤ qSlope * t`, and `N ≤ qSlope * m`. -/
def GapPMultisetEqLang (qSlope : Nat) : Language :=
  fun w => ∃ inst : GapPMultisetInst,
    w = encodeGapPMultisetInst inst ∧
    1 ≤ inst.t + inst.m ∧
    inst.t + inst.m ≤ qSlope * inst.t ∧
    inst.t + inst.m ≤ qSlope * inst.m ∧
    SameMultiset (gapVal inst.A1 inst.B1 inst.t inst.m)
                 (gapVal inst.A2 inst.B2 inst.t inst.m)

/--
**TC1225 (`arXiv:2612.12703v1`, Section 7, Problem 2):**
When both `t` and `N - t` are linear in `N = t + m`, is multiset equality of `GapP` values
`{{#{y : A₁(p,y)} - #{y : B₁(p,y)}}} = {{#{y : A₂(p,y)} - #{y : B₂(p,y)}}}` in `C_=P`?
-/
def GapPMultisetEqLinearInCEqP : Prop :=
  ∀ qSlope : Nat, 2 ≤ qSlope → InCEqP (GapPMultisetEqLang qSlope)

/-! ### Non-Vacuity Sanity Witness -/

/-- Sanity theorem: at `t = 1, m = 1`, `A₁(p, y) = p` and `A₂(p, y) = ¬p` (`B₁ = B₂ = 0`)
    yield distinct `(A₁, B₁)` and `(A₂, B₂)` with identical `GapP` multisets `{{0, 2}}`
    belonging to `GapPMultisetEqLang 2`. -/
theorem tc1225_sanity_witness :
    let inst : GapPMultisetInst := {
      t := 1
      m := 1
      A1 := [.input 0]
      B1 := []
      A2 := [.input 0, .not 0]
      B2 := []
    }
    GapPMultisetEqLang 2 (encodeGapPMultisetInst inst) := by
  intro inst
  have h1t : 1 ≤ inst.t + inst.m := by dsimp only [inst]; omega
  have h2t : inst.t + inst.m ≤ 2 * inst.t := by dsimp only [inst]; omega
  have h3t : inst.t + inst.m ≤ 2 * inst.m := by dsimp only [inst]; omega
  refine ⟨inst, rfl, h1t, h2t, h3t, ?_⟩
  let σ : Fin (2 ^ 1) → Fin (2 ^ 1) := fun i => ⟨1 - i.val, by omega⟩
  refine ⟨σ, ?_, ?_⟩
  · intro i j h
    have hi : i.val < 2 := i.isLt
    have hj : j.val < 2 := j.isLt
    have hv : 1 - i.val = 1 - j.val := congrArg Fin.val h
    exact Fin.ext (by omega)
  · intro i
    have hi : i = ⟨0, by dsimp only [inst]; omega⟩ ∨ i = ⟨1, by dsimp only [inst]; omega⟩ := by
      rcases i with ⟨v, hv⟩
      change v < 2 at hv
      have : v = 0 ∨ v = 1 := by omega
      rcases this with rfl | rfl <;> simp
    rcases hi with rfl | rfl <;> dsimp only [inst] <;> decide

end DriveCurated.Batch242.TC1225
