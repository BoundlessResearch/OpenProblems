/-!
# DB1017 — Membership of Unbounded-Cost Second-Stage Recoverable Assignment in RNC

Primary source:
  Dennis Fischer, Tim A. Hartmann, Stefan Lendl, and Gerhard J. Woeginger (2020),
  "An Investigation of the Recoverable Robust Assignment Problem",
  arXiv:2010.11456v1 [cs.DS] (October 2020), Section 1 and Section 5.
  URL: https://arxiv.org/abs/2010.11456

Verbatim open quote (`recov-matching.tex` L1095-1098):
  "The case with costs c_2 that are not polynomially bounded remains open. But note,
   that a RNC algorithm for this problem would imply an RNC algorithm for the special
   case of obtaining a minimum cost perfect matching, which is a long standing open problem."

Formalization notes:
  - Zero-import standalone Lean 4 `v4.36.0` formalization.
  - Eliminates Batch 242 `Domain5_DatabasesDMIR.lean` issues:
    1. Credits all four authors accurately (including Tim A. Hartmann).
    2. Defines logspace-uniform poly-size polylog-depth randomized circuits `InRNC`
       directly with finite-state (`Fin (q + 1)`) space-bounded Turing machines for
       `LOGSPACE` / `LogspaceUniform`.
    3. Uses a concrete self-delimiting prefix-free binary encoder `encodeRecovAPInst`
       proved injective in `encodeRecovAPInst_injective`, eliminating the uncomputable
       `EncodesRecovAP` decoder parameter.
    4. Quantifies over arbitrary integer costs `c2 : Fin n → Fin n → Int` (`2S-RecovAP` on
       `K_{n,n}` with frozen perfect matching `m1`, common-edge threshold `|M₁ ∩ M₂| ≥ k`,
       and cost bound `c₂(M₂) ≤ Z`).
  - Sanity theorems verify `encodeRecovAPInst_injective` and a concrete feasible `K_{2,2}`
    instance (`db1017_sanity_feasible_K22`).
-/

namespace DriveCurated.Batch242.DB1017

/-! ### Standalone Logspace-Uniform RNC Machine & Circuit Model -/

abbrev Language := List Bool → Prop

abbrev Cell := Option Bool

structure Tape where
  left : List Cell
  right : List Cell

def move (t : Tape) (write : Cell) (goRight : Bool) : Tape :=
  if goRight then ⟨write :: t.left, t.right.tail⟩
  else ⟨t.left.tail, t.left.head?.join :: write :: t.right.tail⟩

inductive Shift where
  | left | stay | right

inductive SInstruction (q : Nat) where
  | accept | reject
  | step (next : Fin (q + 1)) (write : Cell) (workRight : Bool) (input : Shift)

abbrev STable (q : Nat) :=
  Fin (q + 1) → Cell → Cell → Bool → SInstruction q

def inputCell (x : List Bool) (pos : Nat) : Cell :=
  if pos = 0 then none else x[pos - 1]?

def shiftPos (n pos : Nat) : Shift → Nat
  | .left => pos - 1
  | .stay => pos
  | .right => min (pos + 1) (n + 1)

def span (t : Tape) : Nat := t.left.length + max 1 t.right.length

def srun {q : Nat} (m : STable q) (x : List Bool) (width : Nat) (choose : Nat → Bool) :
    Nat → Fin (q + 1) → Nat → Tape → Bool
  | 0, _, _, _ => false
  | f + 1, s, pos, t =>
      if width < span t then false else
      match m s (inputCell x pos) t.right.head?.join (choose f) with
      | .accept => true
      | .reject => false
      | .step next w d sh => srun m x width choose f next (shiftPos x.length pos sh) (move t w d)

def polyBound (c k n : Nat) : Nat := c * (n + 1) ^ k

def logBound (c n : Nat) : Nat := c * (Nat.log2 (n + 1) + 1)

def LOGSPACE (L : Language) : Prop :=
  ∃ (c q : Nat) (m : STable q), ∀ x : List Bool,
    L x ↔ ∃ fuel : Nat,
      srun m x (logBound c x.length) (fun _ => false) fuel ⟨0, Nat.zero_lt_succ q⟩ 0 ⟨[], []⟩ = true

def pairBits (x y : List Bool) : List Bool :=
  List.replicate x.length true ++ [false] ++ x ++ y

def binary : Nat → List Bool
  | 0 => []
  | n + 1 => ((n + 1) % 2 == 1) :: binary ((n + 1) / 2)
decreasing_by omega

def lengthLang (f : List Bool → List Bool) : Language :=
  fun z => ∃ x i, z = pairBits x (binary i) ∧ i < (f x).length

def bitLang (f : List Bool → List Bool) : Language :=
  fun z => ∃ x i, z = pairBits x (binary i) ∧ (f x).getD i false = true

def PolyLength (f : List Bool → List Bool) : Prop :=
  ∃ c k : Nat, ∀ x : List Bool, (f x).length ≤ polyBound c k x.length

def LogspaceFunction (f : List Bool → List Bool) : Prop :=
  PolyLength f ∧ LOGSPACE (lengthLang f) ∧ LOGSPACE (bitLang f)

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

def Gate.depthWith (ds : List Nat) : Gate → Nat
  | .input _ | .const _ => 0
  | .not a => ds.getD a 0 + 1
  | .and a b | .or a b => max (ds.getD a 0) (ds.getD b 0) + 1

abbrev Circuit := List Gate

def evalAll (C : Circuit) (x : List Bool) : List Bool :=
  C.foldl (fun vals g => vals ++ [g.value x vals]) []

def evalCircuit (C : Circuit) (x : List Bool) : Bool :=
  ((evalAll C x).getLast?).getD false

def depthCircuit (C : Circuit) : Nat :=
  (C.foldl (fun ds g => ds ++ [g.depthWith ds]) []).foldl max 0

def unaryNat (k : Nat) : List Bool := List.replicate k true ++ [false]

def encodeGate : Gate → List Bool
  | .input i => unaryNat 0 ++ unaryNat i
  | .const b => unaryNat 1 ++ [b]
  | .not a => unaryNat 2 ++ unaryNat a
  | .and a b => unaryNat 3 ++ unaryNat a ++ unaryNat b
  | .or a b => unaryNat 4 ++ unaryNat a ++ unaryNat b

def encodeCircuit (C : Circuit) : List Bool := C.flatMap encodeGate

def LogspaceUniform (C : Nat → Circuit) : Prop :=
  LogspaceFunction (fun z => encodeCircuit (C z.length))

def bitsOfNat : Nat → Nat → List Bool
  | 0, _ => []
  | m + 1, s => (s % 2 == 1) :: bitsOfNat m (s / 2)

def countTrueFrom (p : Nat → Bool) : Nat → Nat
  | 0 => 0
  | k + 1 => countTrueFrom p k + (if p k then 1 else 0)

/-- Randomized NC (`RNC`): logspace-uniform Boolean circuit family of polynomial size
    and polylogarithmic depth reading input `x` and `rLen = polyBound cr kr |x|` random coins,
    accepting members with probability `≥ 2/3` and non-members with probability `≤ 1/3`. -/
def InRNC (L : Language) : Prop :=
  ∃ (C : Nat → Circuit) (c k cr kr : Nat),
    LogspaceUniform C ∧
    (∀ n, (C n).length ≤ polyBound c k n ∧ depthCircuit (C n) ≤ logBound c n ^ k) ∧
    ∀ x : List Bool,
      let rLen := polyBound cr kr x.length
      let acc := countTrueFrom (fun r => evalCircuit (C x.length) (x ++ bitsOfNat rLen r)) (2 ^ rLen)
      (L x → 2 * 2 ^ rLen ≤ 3 * acc) ∧
      (¬ L x → 3 * acc ≤ 2 ^ rLen)

/-! ### Prefix-Free Injective Binary Encoding of `2S-RecovAP` Instances -/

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

def encodeIntPF : Int → List Bool
  | .ofNat n => false :: encodeNatPF n
  | .negSucc n => true :: encodeNatPF n

theorem prefixInj_encodeIntPF : PrefixInj encodeIntPF := by
  intro a b r₁ r₂ heq
  cases a with
  | ofNat m =>
      cases b with
      | ofNat n =>
          injection heq with _ htail
          obtain ⟨rfl, rfl⟩ := prefixInj_encodeNatPF m n r₁ r₂ htail
          exact ⟨rfl, rfl⟩
      | negSucc _ => cases heq
  | negSucc m =>
      cases b with
      | ofNat _ => cases heq
      | negSucc n =>
          injection heq with _ htail
          obtain ⟨rfl, rfl⟩ := prefixInj_encodeNatPF m n r₁ r₂ htail
          exact ⟨rfl, rfl⟩

def encodeFinValPF (n : Nat) (v : Fin n) : List Bool := encodeNatPF v.val

theorem prefixInj_encodeFinValPF (n : Nat) : PrefixInj (encodeFinValPF n) := by
  intro a b r₁ r₂ h
  obtain ⟨hv, hr⟩ := prefixInj_encodeNatPF a.val b.val r₁ r₂ h
  exact ⟨Fin.ext hv, hr⟩

def encodeFinFun {α : Type} (enc : α → List Bool) : ∀ n : Nat, (Fin n → α) → List Bool
  | 0, _ => []
  | n + 1, f =>
      enc (f ⟨0, Nat.zero_lt_succ n⟩) ++
      encodeFinFun enc n (fun i => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)

theorem prefixInj_encodeFinFun {α : Type} {enc : α → List Bool} (h : PrefixInj enc) :
    ∀ n : Nat, PrefixInj (encodeFinFun enc n)
  | 0, _, _, r₁, r₂, heq => by
      dsimp only [encodeFinFun, List.nil_append] at heq
      exact ⟨funext fun i => Fin.elim0 i, heq⟩
  | n + 1, f, g, r₁, r₂, heq => by
      dsimp only [encodeFinFun] at heq
      rw [List.append_assoc, List.append_assoc] at heq
      have h0 := h (f ⟨0, Nat.zero_lt_succ n⟩) (g ⟨0, Nat.zero_lt_succ n⟩) _ _ heq
      have hrest := prefixInj_encodeFinFun h n
        (fun i => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)
        (fun i => g ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) r₁ r₂ h0.2
      refine ⟨funext fun i => ?_, hrest.2⟩
      rcases i with ⟨_ | m, hv⟩
      · exact h0.1
      · exact congrFun hrest.1 ⟨m, Nat.lt_of_succ_lt_succ hv⟩

/-! ### Second-Stage Recoverable Assignment Problem (`2S-RecovAP`) -/

def sumInt : List Int → Int
  | [] => 0
  | x :: xs => x + sumInt xs

/-- An instance `(K_{n,n}, M₁, c₂, k, Z)` of `2S-RecovAP` with frozen perfect matching `m1`
    and arbitrary integer second-stage edge costs `c2`. -/
structure RecovAPInst where
  n : Nat
  nPos : 1 ≤ n
  m1 : Fin n → Fin n
  m1Inj : Function.Injective m1
  c2 : Fin n → Fin n → Int
  k : Nat
  Z : Int

def commonEdges {n : Nat} (m1 m2 : Fin n → Fin n) : Nat :=
  ((List.finRange n).filter (fun i => decide (m1 i = m2 i))).length

def matchingCost {n : Nat} (c2 : Fin n → Fin n → Int) (m2 : Fin n → Fin n) : Int :=
  sumInt ((List.finRange n).map fun i => c2 i (m2 i))

/-- Feasibility of `2S-RecovAP`: existence of a perfect matching `m2` in `K_{n,n}` sharing at
    least `k` edges with `m1` and having second-stage cost at most `Z`. -/
def HasValidRecoveryMatching (inst : RecovAPInst) : Prop :=
  ∃ m2 : Fin inst.n → Fin inst.n,
    Function.Injective m2 ∧
    inst.k ≤ commonEdges inst.m1 m2 ∧
    matchingCost inst.c2 m2 ≤ inst.Z

def encodeRecovAPInst (inst : RecovAPInst) : List Bool :=
  encodeNatPF inst.n ++
  encodeFinFun (encodeFinValPF inst.n) inst.n inst.m1 ++
  encodeFinFun (encodeFinFun encodeIntPF inst.n) inst.n inst.c2 ++
  encodeNatPF inst.k ++
  encodeIntPF inst.Z

theorem encodeRecovAPInst_injective : Function.Injective encodeRecovAPInst := by
  intro a b heq
  rcases a with ⟨na, hna, m1a, hm1a, c2a, ka, za⟩
  rcases b with ⟨nb, hnb, m1b, hm1b, c2b, kb, zb⟩
  dsimp only [encodeRecovAPInst] at heq
  have ha : encodeNatPF na ++ encodeFinFun (encodeFinValPF na) na m1a ++
      encodeFinFun (encodeFinFun encodeIntPF na) na c2a ++ encodeNatPF ka ++
      encodeIntPF za ++ [] =
      encodeNatPF nb ++ encodeFinFun (encodeFinValPF nb) nb m1b ++
      encodeFinFun (encodeFinFun encodeIntPF nb) nb c2b ++ encodeNatPF kb ++
      encodeIntPF zb ++ [] := by
    rw [List.append_nil, List.append_nil]
    exact heq
  rw [List.append_assoc, List.append_assoc, List.append_assoc, List.append_assoc] at ha
  rw [List.append_assoc, List.append_assoc, List.append_assoc, List.append_assoc] at ha
  obtain ⟨rfl, h1⟩ := prefixInj_encodeNatPF na nb _ _ ha
  obtain ⟨rfl, h2⟩ := prefixInj_encodeFinFun (prefixInj_encodeFinValPF na) na m1a m1b _ _ h1
  obtain ⟨rfl, h3⟩ :=
    prefixInj_encodeFinFun (prefixInj_encodeFinFun prefixInj_encodeIntPF na) na c2a c2b _ _ h2
  obtain ⟨rfl, h4⟩ := prefixInj_encodeNatPF ka kb _ _ h3
  obtain ⟨rfl, _⟩ := prefixInj_encodeIntPF za zb [] [] h4
  rfl

def TwoStageRecovAPLang : Language :=
  fun w => ∃ inst : RecovAPInst, w = encodeRecovAPInst inst ∧ HasValidRecoveryMatching inst

/--
**DB1017 (`arXiv:2010.11456v1`, Section 5):**
Is the second-stage recoverable assignment problem `2S-RecovAP` with unbounded binary
integer costs `c₂` contained in `RNC`?
-/
def TwoStageRecovAPInRNC : Prop :=
  InRNC TwoStageRecovAPLang

/-! ### Non-Vacuity Sanity Witness -/

private theorem finRange_two : List.finRange 2 = [⟨0, by omega⟩, ⟨1, by omega⟩] := by
  decide

/-- Sanity theorem: a concrete `K_{2,2}` instance with `M₁ = id`, diagonal cost `10`,
    off-diagonal costs `(1, 2)`, `k = 0`, and budget `Z = 3` admits the anti-diagonal recovery
    matching `M₂`. -/
theorem db1017_sanity_feasible_K22 :
    let inst : RecovAPInst := {
      n := 2
      nPos := by omega
      m1 := id
      m1Inj := fun _ _ h => h
      c2 := fun i j => if i = j then 10 else if i.val = 0 then 1 else 2
      k := 0
      Z := 3
    }
    HasValidRecoveryMatching inst := by
  intro inst
  let m2 : Fin 2 → Fin 2 := fun i => ⟨1 - i.val, by omega⟩
  refine ⟨m2, ?_, Nat.zero_le _, ?_⟩
  · intro i j h
    have hi : i.val < 2 := i.isLt
    have hj : j.val < 2 := j.isLt
    have hv : 1 - i.val = 1 - j.val := congrArg Fin.val h
    exact Fin.ext (by omega)
  · have hcost : matchingCost inst.c2 m2 = 3 := by
      dsimp only [matchingCost, inst, m2]
      rw [finRange_two]
      decide
    rw [hcost]
    decide

end DriveCurated.Batch242.DB1017
