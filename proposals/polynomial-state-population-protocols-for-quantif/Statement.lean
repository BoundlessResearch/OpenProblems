/-!
Open Problem TC1323 (`LIPIcs.STACS.2020.40`, Section 7; `arXiv:1910.04600v2`):
Does there exist a polynomial `p` such that every Presburger arithmetic formula `phi`
(possibly with quantifiers) over `k >= 1` free variables is computed on all populations
of size at least 2 by a leaderless population protocol with at most `p(|phi|)` states?

Primary Source:
- Michael Blondin, Javier Esparza, Blaise Genest, Martin Helfrich, and Stefan Jaax,
  "Succinct Population Protocols for Presburger Arithmetic",
  37th International Symposium on Theoretical Aspects of Computer Science (STACS 2020),
  LIPIcs Vol. 154, pp. 40:1-40:15 (`10.4230/LIPIcs.STACS.2020.40`),
  Section 2, Section 3, Section 7, and Appendix A.
-/

namespace DriveCurated.Batch266.TC1323

-- =========================================================================
-- Quantified Presburger Arithmetic Formulas over Nat
-- =========================================================================

/-- Syntax of (possibly quantified) Presburger arithmetic formulas over `Nat`. -/
inductive PAFormula : Type where
  | atom : List Int → Int → PAFormula
  | neg : PAFormula → PAFormula
  | conj : PAFormula → PAFormula → PAFormula
  | existsVar : PAFormula → PAFormula
  deriving DecidableEq

/-- Binary bit-length helper for natural numbers (`>= 1`). -/
def natBitLenAux : Nat → Nat → Nat
  | 0, _ => 1
  | _ + 1, 0 => 1
  | fuel + 1, n + 1 => 1 + natBitLenAux fuel ((n + 1) / 2)

def natBitLen (n : Nat) : Nat :=
  natBitLenAux (n + 1) n

/-- Binary bit-length of a signed integer. -/
def intBitLen : Int → Nat
  | Int.ofNat n => natBitLen n + 1
  | Int.negSucc n => natBitLen (n + 1) + 1

def coeffsBitLen : List Int → Nat
  | [] => 0
  | c :: cs => intBitLen c + coeffsBitLen cs

/-- Syntactic size of a Presburger formula (operators, quantifiers, and binary
    bit-lengths of coefficients). -/
def PAFormula.size : PAFormula → Nat
  | .atom cs b => coeffsBitLen cs + intBitLen b + 1
  | .neg φ => φ.size + 1
  | .conj φ ψ => φ.size + ψ.size + 1
  | .existsVar φ => φ.size + 1

/-- Formula bit-length `|phi|` over `k` free variables (`|phi| = size + |X|`). -/
def formulaBitLen (k : Nat) (φ : PAFormula) : Nat :=
  φ.size + k

/-- Evaluate `sum_i c_i * env(i)` starting at variable index `idx`. -/
def evalLinAux (cs : List Int) (env : Nat → Nat) (idx : Nat) : Int :=
  match cs with
  | [] => 0
  | c :: rest => c * Int.ofNat (env idx) + evalLinAux rest env (idx + 1)

def evalLin (cs : List Int) (env : Nat → Nat) : Int :=
  evalLinAux cs env 0

/-- Standard Tarski semantics of Presburger arithmetic over `Nat` (with de Bruijn
    variable shifting under existential quantification). -/
def PAFormula.eval (env : Nat → Nat) : PAFormula → Prop
  | .atom cs b => evalLin cs env ≤ b
  | .neg φ => ¬ φ.eval env
  | .conj φ ψ => φ.eval env ∧ ψ.eval env
  | .existsVar φ => ∃ v : Nat, φ.eval (fun i => if i = 0 then v else env (i - 1))

-- =========================================================================
-- Leaderless 2-Way Population Protocols (`|v| >= 2`)
-- =========================================================================

/-- A leaderless 2-way population protocol over `k` input variables with `numStates` states,
    input assignment `inputState`, pairwise transition relation `trans`, and output `out`. -/
structure PopProtocol (k : Nat) : Type where
  numStates : Nat
  statesPos : 0 < numStates
  inputState : Fin k → Fin numStates
  trans : Fin numStates → Fin numStates → Fin numStates → Fin numStates → Prop
  out : Fin numStates → Bool

abbrev PopConfig (q : Nat) := Fin q → Nat

/-- One pairwise interaction `p + q -> p' + q'` preserving total agent count. -/
def PopStep {k : Nat} (P : PopProtocol k) (c₁ c₂ : PopConfig P.numStates) : Prop :=
  ∃ p q p' q' : Fin P.numStates,
    P.trans p q p' q' ∧
    (if p = q then 2 ≤ c₁ p else 1 ≤ c₁ p ∧ 1 ≤ c₁ q) ∧
    ∀ s : Fin P.numStates,
      c₂ s + (if s = p then 1 else 0) + (if s = q then 1 else 0) =
      c₁ s + (if s = p' then 1 else 0) + (if s = q' then 1 else 0)

inductive PopStar {k : Nat} (P : PopProtocol k) :
    PopConfig P.numStates → PopConfig P.numStates → Prop where
  | refl (c : PopConfig P.numStates) : PopStar P c c
  | step {c₁ c₂ c₃} : PopStep P c₁ c₂ → PopStar P c₂ c₃ → PopStar P c₁ c₃

/-- Stability to consensus output `b` from configuration `c`. -/
def StableOutput {k : Nat} (P : PopProtocol k) (c : PopConfig P.numStates) (b : Bool) : Prop :=
  ∀ c', PopStar P c c' → ∀ s : Fin P.numStates, 0 < c' s → P.out s = b

def initPopCountAux (k q : Nat) (inp : Fin k → Fin q) (x : Fin k → Nat) (s : Fin q) :
    (i : Nat) → i ≤ k → Nat
  | 0, _ => 0
  | i + 1, hi =>
    initPopCountAux k q inp x s i (Nat.le_of_succ_le hi) +
    (if inp ⟨i, hi⟩ = s then x ⟨i, hi⟩ else 0)

/-- Initial configuration encoding input vector `x : Fin k -> Nat`. -/
def initPopConfig {k : Nat} (P : PopProtocol k) (x : Fin k → Nat) : PopConfig P.numStates :=
  fun s => initPopCountAux k P.numStates P.inputState x s k (Nat.le_refl k)

def sumInputAux (k : Nat) (x : Fin k → Nat) : (i : Nat) → i ≤ k → Nat
  | 0, _ => 0
  | i + 1, hi => sumInputAux k x i (Nat.le_of_succ_le hi) + x ⟨i, hi⟩

def sumInput {k : Nat} (x : Fin k → Nat) : Nat :=
  sumInputAux k x k (Nat.le_refl k)

/-- `P` stably computes `pred` on all initial populations of size at least 2
    (`LIPIcs.STACS.2020.40`, Sec. 3 & Appendix A). -/
def ComputesPred {k : Nat} (P : PopProtocol k) (pred : (Fin k → Nat) → Prop) : Prop :=
  ∀ x : Fin k → Nat,
    2 ≤ sumInput x →
    ∃ b : Bool, (b = true ↔ pred x) ∧
      ∀ c, PopStar P (initPopConfig P x) c →
        ∃ c', PopStar P c c' ∧ StableOutput P c' b

/-- Open Problem TC1323 (`LIPIcs.STACS.2020.40`, Section 7):
    Does there exist a polynomial `c * (|phi| + 1)^d` such that every Presburger arithmetic
    formula `phi` (possibly with quantifiers) over `k >= 1` free variables is computed by a
    leaderless population protocol with at most `c * (|phi| + 1)^d` states? -/
def QuantifiedPASuccinctProtocols : Prop :=
  ∃ c d : Nat,
    ∀ (k : Nat) (φ : PAFormula), 1 ≤ k →
      ∃ P : PopProtocol k,
        P.numStates ≤ c * (formulaBitLen k φ + 1) ^ d ∧
        ComputesPred P (fun x => φ.eval (fun i => if h : i < k then x ⟨i, h⟩ else 0))

-- =========================================================================
-- Sanity Witness: 2-State Protocol Deciding `x_0 >= 1` on `x_0 + x_1 >= 2`
-- =========================================================================

private def s0 : Fin 2 := ⟨0, by decide⟩
private def s1 : Fin 2 := ⟨1, by decide⟩

private theorem s0_ne_s1 : s0 ≠ s1 := by
  intro h
  have hv := congrArg Fin.val h
  cases hv

private theorem fin2_cases (i : Fin 2) : i = s0 ∨ i = s1 := by
  rcases i with ⟨iv, hi⟩
  have h : iv = 0 ∨ iv = 1 := by omega
  rcases h with rfl | rfl
  · exact Or.inl (Fin.ext rfl)
  · exact Or.inr (Fin.ext rfl)

private theorem ite_pos_val {α : Type} {P : Prop} [Decidable P] (h : P) (a b : α) :
    (if P then a else b) = a := by
  split
  · rfl
  · contradiction

private theorem ite_neg_val {α : Type} {P : Prop} [Decidable P] (h : ¬ P) (a b : α) :
    (if P then a else b) = b := by
  split
  · contradiction
  · rfl

/-- Two-state epidemic presence protocol deciding `x_0 >= 1` over `x_0, x_1`. -/
@[reducible] def witnessProto : PopProtocol 2 where
  numStates := 2
  statesPos := by decide
  inputState := fun i => if i = s0 then s1 else s0
  trans := fun p q p' q' =>
    ((p = s1 ∧ q = s0) ∨ (p = s0 ∧ q = s1)) ∧ p' = s1 ∧ q' = s1
  out := fun s => if s = s1 then true else false

private theorem witness_init_s0 (x : Fin 2 → Nat) :
    initPopConfig witnessProto x s0 = x s1 := by
  dsimp [initPopConfig, initPopCountAux, witnessProto, s0, s1]
  simp

private theorem witness_init_s1 (x : Fin 2 → Nat) :
    initPopConfig witnessProto x s1 = x s0 := by
  dsimp [initPopConfig, initPopCountAux, witnessProto, s0, s1]
  simp

private theorem witness_eval_iff (x : Fin 2 → Nat) :
    (PAFormula.neg (PAFormula.atom [1] 0)).eval
      (fun i => if h : i < 2 then x ⟨i, h⟩ else 0) ↔ 1 ≤ x s0 := by
  dsimp [PAFormula.eval, evalLin, evalLinAux]
  have hs0 : (0 : Fin 2) = s0 := rfl
  rw [hs0]
  omega

private theorem witness_step_from_zero {c₁ c₂ : PopConfig witnessProto.numStates}
    (hst : PopStep witnessProto c₁ c₂) (hz : c₁ s1 = 0) : False := by
  rcases hst with ⟨p, q, p', q', htr, hpos, _⟩
  dsimp [witnessProto] at htr
  rcases htr with ⟨hpq, _, _⟩
  rcases fin2_cases p with rfl | rfl <;> rcases fin2_cases q with rfl | rfl
  · rcases hpq with ⟨h, _⟩ | ⟨_, h⟩ <;> exact absurd h s0_ne_s1
  · simp [s0_ne_s1] at hpos
    omega
  · simp [s0_ne_s1.symm] at hpos
    omega
  · rcases hpq with ⟨_, h⟩ | ⟨h, _⟩ <;> exact absurd h.symm s0_ne_s1

private theorem witness_no_s1_star {c₀ c : PopConfig witnessProto.numStates}
    (h : PopStar witnessProto c₀ c) (hz : c₀ s1 = 0) : c s1 = 0 := by
  induction h with
  | refl => exact hz
  | step hst _ _ => exact False.elim (witness_step_from_zero hst hz)

private theorem witness_step_one {c₁ c₂ : PopConfig witnessProto.numStates}
    (hst : PopStep witnessProto c₁ c₂) :
    c₂ s0 + 1 = c₁ s0 ∧ c₂ s1 = c₁ s1 + 1 := by
  rcases hst with ⟨p, q, p', q', htr, _, hcon⟩
  dsimp [witnessProto] at htr
  rcases htr with ⟨hpq, rfl, rfl⟩
  have hc0 := hcon s0
  have hc1 := hcon s1
  rcases fin2_cases p with rfl | rfl <;> rcases fin2_cases q with rfl | rfl
  · rcases hpq with ⟨h, _⟩ | ⟨_, h⟩ <;> exact absurd h s0_ne_s1
  · simp [s0_ne_s1, s0_ne_s1.symm] at hc0 hc1
    omega
  · simp [s0_ne_s1, s0_ne_s1.symm] at hc0 hc1
    omega
  · rcases hpq with ⟨_, h⟩ | ⟨h, _⟩ <;> exact absurd h.symm s0_ne_s1

private theorem witness_keep_s1_star {c₀ c : PopConfig witnessProto.numStates}
    (h : PopStar witnessProto c₀ c) (h1 : 1 ≤ c₀ s1) : 1 ≤ c s1 := by
  induction h with
  | refl => exact h1
  | step hst _ ih =>
    have hs := witness_step_one hst
    exact ih (by omega)

private theorem witness_no_s0_star {c₀ c : PopConfig witnessProto.numStates}
    (h : PopStar witnessProto c₀ c) (hz : c₀ s0 = 0) : c s0 = 0 := by
  induction h with
  | refl => exact hz
  | step hst _ _ =>
    have hs := witness_step_one hst
    omega

private theorem witness_reach_all_one :
    ∀ (n : Nat) (c : PopConfig witnessProto.numStates), c s0 = n → 1 ≤ c s1 →
      ∃ c', PopStar witnessProto c c' ∧ c' s0 = 0 := by
  intro n
  induction n with
  | zero =>
    intro c hc0 _
    exact ⟨c, @PopStar.refl 2 witnessProto c, hc0⟩
  | succ k ih =>
    intro c hc0 hc1
    let cNext : PopConfig witnessProto.numStates := fun s => if s = s0 then k else c s1 + 1
    have hstep : PopStep witnessProto c cNext := by
      refine ⟨s1, s0, s1, s1, ?_, ?_, ?_⟩
      · dsimp [witnessProto]
        exact ⟨Or.inl ⟨rfl, rfl⟩, rfl, rfl⟩
      · simp [s0_ne_s1.symm]
        omega
      · intro s
        rcases fin2_cases s with rfl | rfl
        · dsimp [cNext]
          simp [s0_ne_s1]
          omega
        · dsimp [cNext]
          simp [s0_ne_s1.symm]
    have hcNext0 : cNext s0 = k := by
      simp [cNext]
    have hcNext1 : 1 ≤ cNext s1 := by
      simp [cNext, s0_ne_s1.symm]
    rcases ih cNext hcNext0 hcNext1 with ⟨c', hstar, hc'0⟩
    exact ⟨c', PopStar.step hstep hstar, hc'0⟩

/-- Non-vacuity witness: `witnessProto` uses 2 states and stably decides `x_0 >= 1`
    on all populations `(x_0, x_1)` of size `x_0 + x_1 >= 2`. -/
theorem tc1323_sanity_witness :
    ∃ P : PopProtocol 2, P.numStates = 2 ∧
      ComputesPred P (fun x =>
        (PAFormula.neg (PAFormula.atom [1] 0)).eval
          (fun i => if h : i < 2 then x ⟨i, h⟩ else 0)) := by
  refine ⟨witnessProto, rfl, fun x _ => ?_⟩
  by_cases hx : x s0 = 0
  · refine ⟨false, ?_, ?_⟩
    · have hev := witness_eval_iff x
      constructor
      · intro hf; cases hf
      · intro hp
        have h1 : 1 ≤ x s0 := hev.mp hp
        omega
    · intro c hc
      have hcs1 : c s1 = 0 := witness_no_s1_star hc (by rw [witness_init_s1]; exact hx)
      refine ⟨c, @PopStar.refl 2 witnessProto c, ?_⟩
      intro c' hc' s hs
      have hc's1 : c' s1 = 0 := witness_no_s1_star hc' hcs1
      rcases fin2_cases s with rfl | rfl
      · simp [s0_ne_s1]
      · omega
  · have hxPos : 1 ≤ x s0 := by omega
    refine ⟨true, ?_, ?_⟩
    · have hev := witness_eval_iff x
      exact ⟨fun _ => hev.mpr hxPos, fun _ => rfl⟩
    · intro c hc
      have hcs1 : 1 ≤ c s1 := witness_keep_s1_star hc (by rw [witness_init_s1]; exact hxPos)
      rcases witness_reach_all_one (c s0) c rfl hcs1 with ⟨c', hc', hc'0⟩
      refine ⟨c', hc', ?_⟩
      intro c'' hc'' s hs
      have hc''0 : c'' s0 = 0 := witness_no_s0_star hc'' hc'0
      rcases fin2_cases s with rfl | rfl
      · omega
      · simp

end DriveCurated.Batch266.TC1323
