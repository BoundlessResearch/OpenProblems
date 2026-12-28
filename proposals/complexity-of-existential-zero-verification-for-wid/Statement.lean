import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Rat.Cast.Defs
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Rat.Defs
import Mathlib.Order.Interval.Set.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# TC1129: NP-Completeness of Width-3 ReLU Zero Verification over the Unit Interval

Primary source:
  Olivier Bournez, Johanne Cohen, Laura Cohen, and Adrian Wurm,
  "Fractal Gadgets for Neural Networks: The Complexity of the Narrow Regime",
  arXiv:2610.06092v1 [cs.CC] (5 Oct 2026), Definition 2.1, Remark 5.15 & Section 6(iii).
  URL: https://arxiv.org/abs/2610.06092

Follow-up context:
  Olivier Bournez, Johanne Cohen, and Adrian Wurm,
  "Iterated Narrow Networks: Turing Completeness at Width 4 on Convex Input Spaces
  and the Complexity of Verification", arXiv:2611.02840 (Nov 2026).

Verbatim open quote (Abstract & Section 6(iii)):
  "The NP, coNP and inapproximability results lift to all of [0,1] at width 4; lifting
  counting and majority, and lifting at width 3, remain open."
  "(iii) whether the lifting to [0,1] can be carried out at width 3."

Formalization notes:
  - `Width3ReLUNet` models the rational feedforward class `NN^{ReLU}_{1, 1, 3}` (Definition 2.1):
    rational input affine map `(aIn, bIn) : ℝ → ℝ³`, a list of width-3 hidden ReLU layers
    `R_ℓ(v)_i = max 0 (b_{ℓ,i} + ∑_j W_{ℓ,i,j} v_j)`, and rational output affine map `(aOut, bOut)`.
  - `encodeWidth3Net` gives a canonical prefix-free binary encoding proved injective in
    `encodeWidth3Net_injective`.
  - Standalone one-tape Turing machine (`InP`, `InNP`) and polynomial-time transducer
    (`PolyTimeManyOneReducible`, `NPComplete`) define `Width3UnitIntervalReLUZeroNPComplete`.
  - Sanity theorems verify `encodeWidth3Net_injective`, `inP_subset_inNP`, and concrete
    width-3 ReLU networks inside (`tentZeroNet`) and outside (`posShiftNet`) the language.
-/

namespace DriveCurated.Batch218.TC1129

/-! ### Standalone One-Tape Turing Machine and Transducer Complexity Prefix -/

/-- Languages over the binary alphabet. -/
abbrev Language := List Bool → Prop

/-- A tape cell; `none` represents blank. -/
abbrev Cell := Option Bool

/-- Two-way infinite tape: cells strictly left of the head (nearest first) and from the head
rightward. -/
structure Tape where
  left : List Cell
  right : List Cell

/-- Read the cell currently under the tape head. -/
def headCell (t : Tape) : Cell :=
  match t.right with
  | [] => none
  | c :: _ => c

/-- Write `write` under the head and move one cell left (`false`) or right (`true`). -/
def move (t : Tape) (write : Cell) (goRight : Bool) : Tape :=
  if goRight then ⟨write :: t.left, t.right.tail⟩
  else
    let c := match t.left with
      | [] => none
      | a :: _ => a
    ⟨t.left.tail, c :: write :: t.right.tail⟩

/-- Decision TM instruction with `q + 1` control states. -/
inductive Instruction (q : ℕ) where
  | accept
  | reject
  | step (next : Fin (q + 1)) (write : Cell) (goRight : Bool)

/-- Transition table reading state, scanned cell, and nondeterministic choice bit. -/
abbrev Table (q : ℕ) :=
  Fin (q + 1) → Cell → Bool → Instruction q

/-- Execute a decision TM with step budget `fuel` and choice stream `choose`. -/
def run {q : ℕ} (m : Table q) (choose : ℕ → Bool) :
    ℕ → Fin (q + 1) → Tape → Bool
  | 0, _, _ => false
  | fuel + 1, state, tape =>
      match m state (headCell tape) (choose fuel) with
      | .accept => true
      | .reject => false
      | .step next write dir => run m choose fuel next (move tape write dir)

/-- Initial work tape holding input `x : List Bool`. -/
def initTape (x : List Bool) : Tape := ⟨[], x.map some⟩

/-- Standard polynomial time bound `c * (n + 1) ^ k`. -/
def polyBound (c k n : ℕ) : ℕ := c * (n + 1) ^ k

/-- Language recognition within time bound `T` (deterministic when `branching = false`). -/
def TimeRecognized (branching : Bool) (T : ℕ → ℕ) (L : Language) : Prop :=
  ∃ (q : ℕ) (m : Table q), ∀ x : List Bool,
    L x ↔ ∃ choices : ℕ → Bool,
      run m (fun i => branching && choices i) (T x.length) 0 (initTape x) = true

/-- Deterministic polynomial time (`P`). -/
def InP (L : Language) : Prop :=
  ∃ c k : ℕ, TimeRecognized false (polyBound c k) L

/-- Nondeterministic polynomial time (`NP`). -/
def InNP (L : Language) : Prop :=
  ∃ c k : ℕ, TimeRecognized true (polyBound c k) L

/-- Deterministic transducer instruction for polynomial-time reductions. -/
inductive TransInstr (q : ℕ) where
  | halt
  | step (next : Fin (q + 1)) (write : Cell) (goRight : Bool)

/-- Deterministic transducer transition table. -/
abbrev TransTable (q : ℕ) :=
  Fin (q + 1) → Cell → TransInstr q

/-- Read contiguous output bits rightward from the head until the first blank cell `none`. -/
def readTapeOutput : List Cell → List Bool
  | some b :: rest => b :: readTapeOutput rest
  | _ => []

/-- Execute a deterministic transducer for up to `fuel` steps. -/
def runTransducer {q : ℕ} (m : TransTable q) :
    ℕ → Fin (q + 1) → Tape → Option (List Bool)
  | 0, _, _ => none
  | fuel + 1, state, tape =>
      match m state (headCell tape) with
      | .halt => some (readTapeOutput tape.right)
      | .step next write dir => runTransducer m fuel next (move tape write dir)

/-- A string function `f : List Bool → List Bool` is computable in deterministic polynomial
time (`FP`). -/
def PolyTimeComputable (f : List Bool → List Bool) : Prop :=
  ∃ (q c k : ℕ) (m : TransTable q),
    ∀ x : List Bool,
      runTransducer m (polyBound c k x.length) 0 (initTape x) = some (f x)

/-- Polynomial-time many-one reduction `L₁ ≤_p L₂`. -/
def PolyTimeManyOneReducible (L₁ L₂ : Language) : Prop :=
  ∃ f : List Bool → List Bool,
    PolyTimeComputable f ∧ ∀ x : List Bool, L₁ x ↔ L₂ (f x)

/-- `L` is `NP`-complete under polynomial-time many-one reductions. -/
def NPComplete (L : Language) : Prop :=
  InNP L ∧ ∀ L' : Language, InNP L' → PolyTimeManyOneReducible L' L

/-! ### Width-3 Rational ReLU Neural Networks (`NN^{ReLU}_{1, 1, 3}`) -/

/-- A feedforward rational ReLU network of width `3` with scalar real input and output. -/
structure Width3ReLUNet where
  aIn : Fin 3 → ℚ
  bIn : Fin 3 → ℚ
  layers : List (Fin 3 → (Fin 3 → ℚ) × ℚ)
  aOut : Fin 3 → ℚ
  bOut : ℚ

/-- Evaluate a single width-3 ReLU layer `v ↦ (max 0 (b_i + ∑_j W_{i,j} v_j))_{i : Fin 3}`. -/
noncomputable def evalLayer (layer : Fin 3 → (Fin 3 → ℚ) × ℚ) (v : Fin 3 → ℝ) : Fin 3 → ℝ :=
  fun i => max (0 : ℝ) (((layer i).2 : ℝ) + ∑ j : Fin 3, ((layer i).1 j : ℝ) * v j)

/-- Exact real evaluation `Width3ReLUNet.eval net x` for `x : ℝ`. -/
noncomputable def Width3ReLUNet.eval (net : Width3ReLUNet) (x : ℝ) : ℝ :=
  let v0 : Fin 3 → ℝ := fun i => (net.aIn i : ℝ) * x + (net.bIn i : ℝ)
  let vL : Fin 3 → ℝ := net.layers.foldl (fun v layer => evalLayer layer v) v0
  (net.bOut : ℝ) + ∑ j : Fin 3, (net.aOut j : ℝ) * vL j

/-! ### Prefix-Free Canonical Binary Encoding and Injective Verification -/

/-- Prefix-free property: `enc a` uniquely determines `a` and any trailing suffix. -/
def PrefixInj {α : Type*} (enc : α → List Bool) : Prop :=
  ∀ a b : α, ∀ r₁ r₂ : List Bool, enc a ++ r₁ = enc b ++ r₂ → a = b ∧ r₁ = r₂

/-- Self-delimiting binary encoding of `ℕ`. -/
def encodeNatPF : ℕ → List Bool
  | 0 => [true]
  | n + 1 => false :: ((n + 1) % 2 == 1) :: encodeNatPF ((n + 1) / 2)
decreasing_by omega

/-- Decode a self-delimiting `ℕ` from the front of a bitstring. -/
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
  intro a b r₁ r₂ heq
  have h := congrArg decodeNatPF heq
  rw [decodeNatPF_encodeNatPF, decodeNatPF_encodeNatPF] at h
  simp only [Option.some.injEq, Prod.mk.injEq] at h
  exact h

/-- Prefix-free encoding of `ℤ` via `Int.ofNat` / `Int.negSucc`. -/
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

/-- Prefix-free encoding of a reduced rational `q : ℚ` as `(q.num, q.den)`. -/
def encodeRatPF (q : ℚ) : List Bool :=
  encodeIntPF q.num ++ encodeNatPF q.den

theorem prefixInj_encodeRatPF : PrefixInj encodeRatPF := by
  intro a b r₁ r₂ heq
  dsimp only [encodeRatPF] at heq
  rw [List.append_assoc, List.append_assoc] at heq
  have hnum := prefixInj_encodeIntPF a.num b.num _ _ heq
  have hden := prefixInj_encodeNatPF a.den b.den r₁ r₂ hnum.2
  have hq : a = b := Rat.ext hnum.1 hden.1
  exact ⟨hq, hden.2⟩

theorem prefixInj_append {α β : Type*} {enc₁ : α → List Bool} {enc₂ : β → List Bool}
    (h₁ : PrefixInj enc₁) (h₂ : PrefixInj enc₂) :
    PrefixInj (fun p : α × β => enc₁ p.1 ++ enc₂ p.2) := by
  intro p q r₁ r₂ heq
  dsimp only at heq
  rw [List.append_assoc, List.append_assoc] at heq
  have hp := h₁ p.1 q.1 _ _ heq
  have hq := h₂ p.2 q.2 r₁ r₂ hp.2
  exact ⟨Prod.ext hp.1 hq.1, hq.2⟩

/-- Prefix-free encoding of a length-3 vector `Fin 3 → α`. -/
def encodeFin3 {α : Type*} (enc : α → List Bool) (f : Fin 3 → α) : List Bool :=
  enc (f 0) ++ enc (f 1) ++ enc (f 2)

theorem prefixInj_encodeFin3 {α : Type*} {enc : α → List Bool} (h : PrefixInj enc) :
    PrefixInj (encodeFin3 enc) := by
  intro f g r₁ r₂ heq
  dsimp only [encodeFin3] at heq
  rw [List.append_assoc, List.append_assoc, List.append_assoc, List.append_assoc] at heq
  have h0 := h (f 0) (g 0) _ _ heq
  have h1 := h (f 1) (g 1) _ _ h0.2
  have h2 := h (f 2) (g 2) r₁ r₂ h1.2
  refine ⟨funext fun i => ?_, h2.2⟩
  rcases i with ⟨i, hi⟩
  rcases i with _ | _ | _ | i
  · exact h0.1
  · exact h1.1
  · exact h2.1
  · omega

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

/-- Prefix-free binary encoding of one hidden-layer neuron row `(w : Fin 3 → ℚ, b : ℚ)`. -/
def encodeLayerRow (row : (Fin 3 → ℚ) × ℚ) : List Bool :=
  encodeFin3 encodeRatPF row.1 ++ encodeRatPF row.2

theorem prefixInj_encodeLayerRow : PrefixInj encodeLayerRow :=
  prefixInj_append (prefixInj_encodeFin3 prefixInj_encodeRatPF) prefixInj_encodeRatPF

/-- Prefix-free binary encoding of one hidden ReLU layer. -/
def encodeLayer (layer : Fin 3 → (Fin 3 → ℚ) × ℚ) : List Bool :=
  encodeFin3 encodeLayerRow layer

theorem prefixInj_encodeLayer : PrefixInj encodeLayer :=
  prefixInj_encodeFin3 prefixInj_encodeLayerRow

/-- Canonical prefix-free binary encoding of a `Width3ReLUNet`. -/
def encodeWidth3Net (net : Width3ReLUNet) : List Bool :=
  encodeFin3 encodeRatPF net.aIn ++
  (encodeFin3 encodeRatPF net.bIn ++
  (encodeListPF encodeLayer net.layers ++
  (encodeFin3 encodeRatPF net.aOut ++ encodeRatPF net.bOut)))

theorem prefixInj_encodeWidth3Net : PrefixInj encodeWidth3Net := by
  intro net₁ net₂ r₁ r₂ heq
  dsimp only [encodeWidth3Net] at heq
  simp only [List.append_assoc] at heq
  have haIn := prefixInj_encodeFin3 prefixInj_encodeRatPF net₁.aIn net₂.aIn _ _ heq
  have hbIn := prefixInj_encodeFin3 prefixInj_encodeRatPF net₁.bIn net₂.bIn _ _ haIn.2
  have hlayers := prefixInj_encodeListPF prefixInj_encodeLayer net₁.layers net₂.layers _ _ hbIn.2
  have haOut := prefixInj_encodeFin3 prefixInj_encodeRatPF net₁.aOut net₂.aOut _ _ hlayers.2
  have hbOut := prefixInj_encodeRatPF net₁.bOut net₂.bOut r₁ r₂ haOut.2
  have hnet : net₁ = net₂ := by
    cases net₁
    cases net₂
    dsimp only at haIn hbIn hlayers haOut hbOut
    cases haIn.1
    cases hbIn.1
    cases hlayers.1
    cases haOut.1
    cases hbOut.1
    rfl
  exact ⟨hnet, hbOut.2⟩

/-- `encodeWidth3Net` is injective on `Width3ReLUNet`. -/
theorem encodeWidth3Net_injective : Function.Injective encodeWidth3Net := by
  intro net₁ net₂ heq
  have h := prefixInj_encodeWidth3Net net₁ net₂ [] [] (by simpa using heq)
  exact h.1

/-! ### Open Decision Problem: Width-3 ReLU Zero Verification on `[0, 1]` -/

/-- Existential zero-verification language for width-3 rational ReLU networks on `[0, 1]`. -/
def Width3UnitIntervalZeroLang : Language :=
  fun s => ∃ net : Width3ReLUNet,
    encodeWidth3Net net = s ∧ ∃ x ∈ Set.Icc (0 : ℝ) 1, net.eval x = 0

/--
**Open Problem (Bournez, Cohen, Cohen, and Wurm, `arXiv:2610.06092`, Remark 5.15 & Section 6(iii)):**
Is existential zero verification on `[0, 1]` for rational feedforward ReLU networks of width `3`
(`Width3UnitIntervalZeroLang`) `NP`-complete under polynomial-time many-one reductions?
-/
def Width3UnitIntervalReLUZeroNPComplete : Prop :=
  NPComplete Width3UnitIntervalZeroLang

/-! ### Sanity Theorems -/

private theorem run_det_eq {q : ℕ} (m : Table q) (choices : ℕ → Bool) :
    ∀ (fuel : ℕ) (st : Fin (q + 1)) (tape : Tape),
      run (fun s c _ => m s c false) choices fuel st tape =
        run m (fun _ => false) fuel st tape
  | 0, _, _ => rfl
  | fuel + 1, st, tape => by
      dsimp only [run]
      cases h : m st (headCell tape) false with
      | accept => rfl
      | reject => rfl
      | step next write dir =>
          exact run_det_eq m choices fuel next (move tape write dir)

/-- Sanity check 1: `InP L → InNP L` for every binary language `L`. -/
theorem inP_subset_inNP {L : Language} (h : InP L) : InNP L := by
  rcases h with ⟨c, k, q, m, hm⟩
  refine ⟨c, k, q, fun s c _ => m s c false, fun x => ?_⟩
  constructor
  · intro hLx
    rcases (hm x).1 hLx with ⟨choices, hrun⟩
    simp only [Bool.false_and] at hrun
    refine ⟨choices, ?_⟩
    rw [run_det_eq]
    exact hrun
  · rintro ⟨choices, hrun⟩
    rw [run_det_eq] at hrun
    have hrun' : run m (fun i => false && choices i) (polyBound c k x.length) 0 (initTape x) = true := by
      simp only [Bool.false_and]
      exact hrun
    exact (hm x).2 ⟨choices, hrun'⟩

/-- Identity width-3 ReLU layer `v ↦ (max 0 (v 0), max 0 (v 1), max 0 (v 2))`. -/
def idLayer : Fin 3 → (Fin 3 → ℚ) × ℚ :=
  ![(![1, 0, 0], 0), (![0, 1, 0], 0), (![0, 0, 1], 0)]

/-- Concrete 1-hidden-layer width-3 ReLU network computing `|2x - 1| = ReLU(2x - 1) + ReLU(1 - 2x)`. -/
def tentZeroNet : Width3ReLUNet where
  aIn := ![2, -2, 0]
  bIn := ![-1, 1, 0]
  layers := [idLayer]
  aOut := ![1, 1, 0]
  bOut := 0

/-- Sanity check 2: `tentZeroNet` evaluates to `0` at `x = 1 / 2 ∈ [0, 1]`. -/
theorem tentZeroNet_eval_half : tentZeroNet.eval (1 / 2 : ℝ) = 0 := by
  unfold Width3ReLUNet.eval evalLayer
  dsimp only [tentZeroNet, List.foldl_cons, List.foldl_nil]
  rw [Fin.sum_univ_three]
  simp only [Fin.sum_univ_three, idLayer, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  simp only [Rat.cast_neg, Rat.cast_ofNat, Rat.cast_one, Rat.cast_zero]
  norm_num

/-- Sanity check 3: the canonical encoding of `tentZeroNet` belongs to
`Width3UnitIntervalZeroLang`. -/
theorem tentZeroNet_in_lang :
    Width3UnitIntervalZeroLang (encodeWidth3Net tentZeroNet) :=
  ⟨tentZeroNet, rfl, 1 / 2, ⟨by norm_num, by norm_num⟩, tentZeroNet_eval_half⟩

/-- Concrete 1-hidden-layer width-3 ReLU network computing `1 + max 0 x`. -/
def posShiftNet : Width3ReLUNet where
  aIn _ := 1
  bIn _ := 0
  layers := [idLayer]
  aOut := ![1, 0, 0]
  bOut := 1

theorem evalLayer_nonneg (layer : Fin 3 → (Fin 3 → ℚ) × ℚ) (v : Fin 3 → ℝ) (i : Fin 3) :
    0 ≤ evalLayer layer v i :=
  le_max_left 0 _

/-- Sanity check 4: `posShiftNet` is strictly positive (`≥ 1`) on all real inputs. -/
theorem posShiftNet_eval_ge_one (x : ℝ) : 1 ≤ posShiftNet.eval x := by
  unfold Width3ReLUNet.eval
  dsimp only [posShiftNet, List.foldl_cons, List.foldl_nil]
  rw [Fin.sum_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, Rat.cast_one, Rat.cast_zero,
    one_mul, zero_mul, add_zero]
  have h0 : 0 ≤ evalLayer idLayer (fun _ => x) 0 :=
    evalLayer_nonneg idLayer (fun _ => x) 0
  linarith

/-- Sanity check 5: the canonical encoding of `posShiftNet` does not belong to
`Width3UnitIntervalZeroLang`. -/
theorem posShiftNet_not_in_lang :
    ¬ Width3UnitIntervalZeroLang (encodeWidth3Net posShiftNet) := by
  rintro ⟨net, henc, x, _, heval⟩
  have hnet : net = posShiftNet := encodeWidth3Net_injective henc
  subst hnet
  have hge := posShiftNet_eval_ge_one x
  linarith

end DriveCurated.Batch218.TC1129
