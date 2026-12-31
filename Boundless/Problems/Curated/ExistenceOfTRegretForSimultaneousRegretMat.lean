import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fin.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# DB1016 — Existence of Ω(√T) Regret for Simultaneous Regret Matching+ in Finite Potential Games

Primary source:
  Ioannis Anagnostides, Emanuel Tewolde, Brian Hu Zhang, Ioannis Panageas, Vincent Conitzer,
  and Tuomas Sandholm (2026),
  "Convergence of Regret Matching in Potential Games and Constrained Optimization",
  ICLR 2026 / arXiv:2510.17067v2 [cs.GT] (November 2025), Section 3 and Section 5.
  URL: https://arxiv.org/abs/2510.17067

Verbatim open quote (`conclusions.tex` L5 & `RM+.tex` L65):
  "It would be interesting to understand whether RM^+, with or without alternation, can
   experience \Omega(\sqrt{T}) regret in potential games; this is known to be the case in
   zero-sum games, but remains unclear for the class of potential games."

Resolution status of the alternating vs. simultaneous branches:
  - Under alternating updates, RM+ always incurs O(1) regret in any finite exact potential game
    via the exact conservation identity `‖r'‖₂² - ‖r‖₂² = 2‖r'‖₁ ⟨x' - x, u⟩ - ‖r' - r‖₂²`,
    yielding `‖r'‖₂ - ‖r‖₂ ≤ 2√m (Φ_after - Φ_before)` and telescoping to `O(1)` regret.
  - Under simultaneous updates ("without alternation"), whether Ω(√T) regret can arise in
    a finite exact potential game remains open.

Formalization notes:
  - Standalone Lean 4 `v4.36.0` + Mathlib formalization over `ℝ` (`noncomputable`) without
    custom rational-approximation hacks.
  - Represents arbitrary `n`-player finite normal-form exact potential games with arbitrary
    per-player action counts `m i ≥ 1` and utilities in `[0, 1]`.
  - Models simultaneous RM+ (`prels.tex`, Algorithm 2) directly: at each round, all players
    simultaneously observe multilinear utilities `u_i(x_{-i}^{(t)})`, update cumulative
    nonnegative regrets `r_i^{(t)} = max(0, r_i^{(t-1)} + u_i^{(t)} - ⟨x_i^{(t)}, u_i^{(t)}⟩ 1)`,
    and normalize `x_i^{(t+1)} = r_i^{(t)} / ‖r_i^{(t)}‖₁` when nonzero (else hold `x_i^{(t)}`).
  - Avoids `Real.sqrt` by writing `0 ≤ reg ∧ c^2 * (T : ℝ) ≤ reg^2`.
  - Sanity theorem proves uniform-init simultaneous RM+ on a 1-player 2-action game (`u = [1, 0]`)
    converges at round 1 and incurs constant regret `1/2` for all `T ≥ 1`.
-/

namespace DriveCurated.Batch242.DB1016

section
open Classical

/-- Real-valued maximum avoiding external order-lemma dependencies. -/
noncomputable def maxR (a b : ℝ) : ℝ :=
  if a ≤ b then b else a

/-- Finite sum over `Fin k → ℝ` defined structurally. -/
noncomputable def sumFin : {k : Nat} → (Fin k → ℝ) → ℝ
  | 0, _ => 0
  | k + 1, f => f ⟨0, Nat.zero_lt_succ k⟩ + sumFin (fun i => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)

private lemma sumFin_two (f : Fin 2 → ℝ) :
    sumFin f = f ⟨0, by omega⟩ + f ⟨1, by omega⟩ := by
  change f ⟨0, by omega⟩ + (f ⟨1, by omega⟩ + 0) = f ⟨0, by omega⟩ + f ⟨1, by omega⟩
  linarith

/-- Finite maximum over nonempty `Fin k → ℝ` (`0 < k`) defined structurally. -/
noncomputable def maxFinAux : (k : Nat) → (Fin k → ℝ) → ℝ → ℝ
  | 0, _, acc => acc
  | k + 1, f, acc =>
      maxFinAux k (fun i => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)
        (maxR acc (f ⟨0, Nat.zero_lt_succ k⟩))

noncomputable def maxFin {k : Nat} (hk : 0 < k) (f : Fin k → ℝ) : ℝ :=
  match k, hk, f with
  | m + 1, _, f =>
      maxFinAux m (fun i => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) (f ⟨0, Nat.zero_lt_succ m⟩)

private lemma maxFin_two (f : Fin 2 → ℝ) :
    maxFin (by omega) f = maxR (f ⟨0, by omega⟩) (f ⟨1, by omega⟩) :=
  rfl

/-- An `n`-player finite exact potential game with per-player action counts `m i ≥ 1`
    and utilities bounded in `[0, 1]`. -/
structure PotentialGame (n : Nat) (m : Fin n → Nat) where
  nPos : 1 ≤ n
  mPos : ∀ i : Fin n, 1 ≤ m i
  u : Fin n → (Fin n → Nat) → ℝ
  uBounded : ∀ (i : Fin n) (prof : Fin n → Nat),
    (∀ j : Fin n, prof j < m j) → 0 ≤ u i prof ∧ u i prof ≤ 1
  potential : (Fin n → Nat) → ℝ
  isPotential : ∀ (i : Fin n) (prof : Fin n → Nat) (a' : Nat),
    (∀ j : Fin n, prof j < m j) → a' < m i →
    potential (fun j => if j = i then a' else prof j) - potential prof =
      u i (fun j => if j = i then a' else prof j) - u i prof

/-- A mixed strategy profile `x_i ∈ Δ(A_i)` for every player `i`. -/
def IsValidProfile {n : Nat} {m : Fin n → Nat}
    (x : (i : Fin n) → Fin (m i) → ℝ) : Prop :=
  ∀ i : Fin n, (∀ a : Fin (m i), 0 ≤ x i a) ∧ sumFin (x i) = 1

/-- Recursive multilinear expectation of player `i`'s utility when player `i` plays pure
    action `ai` and opponents randomize according to `x`. -/
noncomputable def expectedUtilAux {n : Nat} {m : Fin n → Nat} (G : PotentialGame n m)
    (i : Fin n) (x : (j : Fin n) → Fin (m j) → ℝ) : Nat → (Fin n → Nat) → ℝ
  | 0, prof => G.u i prof
  | k + 1, prof =>
      if hk : k < n then
        let j : Fin n := ⟨k, hk⟩
        if j = i then expectedUtilAux G i x k prof
        else sumFin (fun a : Fin (m j) =>
          x j a * expectedUtilAux G i x k (fun l => if l = j then a.val else prof l))
      else expectedUtilAux G i x k prof

noncomputable def expectedUtilAt {n : Nat} {m : Fin n → Nat} (G : PotentialGame n m)
    (i : Fin n) (x : (j : Fin n) → Fin (m j) → ℝ) (ai : Fin (m i)) : ℝ :=
  expectedUtilAux G i x n (fun l => if l = i then ai.val else 0)

/-- Execution state of simultaneous RM+ tracking current strategies `x`, nonnegative
    regret vectors `r`, and true cumulative pure-action regret sums `gain`. -/
structure RMPlusState (n : Nat) (m : Fin n → Nat) where
  x : (i : Fin n) → Fin (m i) → ℝ
  r : (i : Fin n) → Fin (m i) → ℝ
  gain : (i : Fin n) → Fin (m i) → ℝ

/-- Initial state at `t = 0`: `r^{(0)} = 0` and chosen initial profile `xInit`. -/
noncomputable def initRMPlus {n : Nat} {m : Fin n → Nat}
    (xInit : (i : Fin n) → Fin (m i) → ℝ) : RMPlusState n m :=
  { x := xInit, r := fun _ _ => 0, gain := fun _ _ => 0 }

/-- One simultaneous RM+ round (`arXiv:2510.17067v2`, Algorithm 2). -/
noncomputable def stepRMPlus {n : Nat} {m : Fin n → Nat} (G : PotentialGame n m)
    (st : RMPlusState n m) : RMPlusState n m :=
  let nextR : (i : Fin n) → Fin (m i) → ℝ := fun i a =>
    let uVec := expectedUtilAt G i st.x
    let val := sumFin (fun b => st.x i b * uVec b)
    maxR 0 (st.r i a + uVec a - val)
  let nextX : (i : Fin n) → Fin (m i) → ℝ := fun i =>
    let s := sumFin (nextR i)
    if 0 < s then fun a => nextR i a / s else st.x i
  let nextGain : (i : Fin n) → Fin (m i) → ℝ := fun i a =>
    let uVec := expectedUtilAt G i st.x
    let val := sumFin (fun b => st.x i b * uVec b)
    st.gain i a + (uVec a - val)
  { x := nextX, r := nextR, gain := nextGain }

/-- Execute `T` simultaneous RM+ rounds starting from `xInit`. -/
noncomputable def runRMPlus {n : Nat} {m : Fin n → Nat} (G : PotentialGame n m)
    (xInit : (i : Fin n) → Fin (m i) → ℝ) : Nat → RMPlusState n m
  | 0 => initRMPlus xInit
  | t + 1 => stepRMPlus G (runRMPlus G xInit t)

/-- External regret of player `i` after `T` rounds of simultaneous RM+. -/
noncomputable def regretAfter {n : Nat} {m : Fin n → Nat} (G : PotentialGame n m)
    (xInit : (i : Fin n) → Fin (m i) → ℝ) (T : Nat) (i : Fin n) : ℝ :=
  maxFin (G.mPos i) (fun a => (runRMPlus G xInit T).gain i a)

/--
**DB1016 (`arXiv:2510.17067v2`, Section 3 & Section 5 — Simultaneous Branch):**
Does there exist a finite exact potential game `G` with utilities in `[0, 1]`, valid initial
strategy profile `xInit`, player `i`, and constants `c > 0, T₀ ≥ 1` such that simultaneous
RM+ incurs `Ω(√T)` regret `regretAfter G xInit T i ≥ c * √T` for all `T ≥ T₀`?
-/
def SimultaneousRMPlusOmegaSqrtRegret : Prop :=
  ∃ (n : Nat) (m : Fin n → Nat) (G : PotentialGame n m)
    (xInit : (i : Fin n) → Fin (m i) → ℝ) (c : ℝ) (T₀ : Nat),
    IsValidProfile xInit ∧ 0 < c ∧ 1 ≤ T₀ ∧
    ∃ i : Fin n, ∀ T : Nat, T₀ ≤ T →
      let reg := regretAfter G xInit T i
      0 ≤ reg ∧ c ^ 2 * (T : ℝ) ≤ reg ^ 2

/-! ### Non-Vacuity Sanity Witness -/

private noncomputable def sanityGame : PotentialGame 1 (fun _ => 2) where
  nPos := by omega
  mPos := fun _ => by omega
  u := fun _ prof => if prof ⟨0, by omega⟩ = 0 then 1 else 0
  uBounded := fun _ prof _ => by
    split_ifs <;> constructor <;> norm_num
  potential := fun prof => if prof ⟨0, by omega⟩ = 0 then 1 else 0
  isPotential := fun _ _ _ _ _ => rfl

private lemma sanity_util_eq (x : (j : Fin 1) → Fin 2 → ℝ) (ai : Fin 2) :
    expectedUtilAt sanityGame ⟨0, by omega⟩ x ai = if ai.val = 0 then 1 else 0 := by
  simp [expectedUtilAt, expectedUtilAux, sanityGame]

/-- Sanity theorem: in a 1-player 2-action potential game with utilities `(1, 0)` and
    uniform initialization `(1/2, 1/2)`, simultaneous RM+ converges in one step to `(1, 0)`
    and experiences constant regret `1/2` for all `T ≥ 1`. -/
theorem db1016_sanity_constant_regret :
    let xInit : (i : Fin 1) → Fin 2 → ℝ := fun _ _ => (1 / 2 : ℝ)
    IsValidProfile xInit ∧
    ∀ t : Nat, regretAfter sanityGame xInit (t + 1) ⟨0, by omega⟩ = (1 / 2 : ℝ) := by
  intro xInit
  refine ⟨?_, ?_⟩
  · intro i
    refine ⟨fun _ => by norm_num, ?_⟩
    rw [sumFin_two]
    norm_num [xInit]
  · let p0 : Fin 1 := ⟨0, by omega⟩
    let a0 : Fin 2 := ⟨0, by omega⟩
    let a1 : Fin 2 := ⟨1, by omega⟩
    have hinv : ∀ t : Nat,
        (runRMPlus sanityGame xInit (t + 1)).x p0 a0 = 1 ∧
        (runRMPlus sanityGame xInit (t + 1)).x p0 a1 = 0 ∧
        (runRMPlus sanityGame xInit (t + 1)).r p0 a0 = (1 / 2 : ℝ) ∧
        (runRMPlus sanityGame xInit (t + 1)).r p0 a1 = 0 ∧
        (runRMPlus sanityGame xInit (t + 1)).gain p0 a0 = (1 / 2 : ℝ) ∧
        (runRMPlus sanityGame xInit (t + 1)).gain p0 a1 ≤ 0 := by
      intro t
      induction t with
      | zero =>
        change (stepRMPlus sanityGame (initRMPlus xInit)).x p0 a0 = 1 ∧
          (stepRMPlus sanityGame (initRMPlus xInit)).x p0 a1 = 0 ∧
          (stepRMPlus sanityGame (initRMPlus xInit)).r p0 a0 = (1 / 2 : ℝ) ∧
          (stepRMPlus sanityGame (initRMPlus xInit)).r p0 a1 = 0 ∧
          (stepRMPlus sanityGame (initRMPlus xInit)).gain p0 a0 = (1 / 2 : ℝ) ∧
          (stepRMPlus sanityGame (initRMPlus xInit)).gain p0 a1 ≤ 0
        have hu0 : expectedUtilAt sanityGame p0 xInit a0 = 1 := by
          dsimp only [p0]; rw [sanity_util_eq]; simp [a0]
        have hu1 : expectedUtilAt sanityGame p0 xInit a1 = 0 := by
          dsimp only [p0]; rw [sanity_util_eq]; simp [a1]
        have hval : sumFin (fun b => xInit p0 b * expectedUtilAt sanityGame p0 xInit b) = (1 / 2 : ℝ) := by
          rw [sumFin_two]; change xInit p0 a0 * expectedUtilAt sanityGame p0 xInit a0 +
            xInit p0 a1 * expectedUtilAt sanityGame p0 xInit a1 = 1 / 2
          rw [hu0, hu1]; norm_num [xInit]
        have hr0 : maxR 0 (0 + expectedUtilAt sanityGame p0 xInit a0 -
            sumFin (fun b => xInit p0 b * expectedUtilAt sanityGame p0 xInit b)) = (1 / 2 : ℝ) := by
          rw [hu0, hval, maxR]; split_ifs <;> linarith
        have hr1 : maxR 0 (0 + expectedUtilAt sanityGame p0 xInit a1 -
            sumFin (fun b => xInit p0 b * expectedUtilAt sanityGame p0 xInit b)) = 0 := by
          rw [hu1, hval, maxR]; split_ifs <;> linarith
        dsimp only [stepRMPlus, initRMPlus]
        have hsum : sumFin (fun a => maxR 0 (0 + expectedUtilAt sanityGame p0 xInit a -
            sumFin (fun b => xInit p0 b * expectedUtilAt sanityGame p0 xInit b))) = (1 / 2 : ℝ) := by
          rw [sumFin_two]
          change maxR 0 (0 + expectedUtilAt sanityGame p0 xInit a0 -
              sumFin (fun b => xInit p0 b * expectedUtilAt sanityGame p0 xInit b)) +
            maxR 0 (0 + expectedUtilAt sanityGame p0 xInit a1 -
              sumFin (fun b => xInit p0 b * expectedUtilAt sanityGame p0 xInit b)) = 1 / 2
          rw [hr0, hr1]; norm_num
        refine ⟨?_, ?_, hr0, hr1, ?_, ?_⟩
        · simp only [hsum, show (0 : ℝ) < 1 / 2 by norm_num, ↓reduceIte]
          rw [hr0]; norm_num
        · simp only [hsum, show (0 : ℝ) < 1 / 2 by norm_num, ↓reduceIte]
          rw [hr1]; norm_num
        · rw [hu0, hval]; norm_num
        · rw [hu1, hval]; norm_num
      | succ t ih =>
        rcases ih with ⟨hx0, hx1, hr0_prev, hr1_prev, hg0, hg1⟩
        let st := runRMPlus sanityGame xInit (t + 1)
        have hu0 : expectedUtilAt sanityGame p0 st.x a0 = 1 := by
          dsimp only [p0]; rw [sanity_util_eq]; simp [a0]
        have hu1 : expectedUtilAt sanityGame p0 st.x a1 = 0 := by
          dsimp only [p0]; rw [sanity_util_eq]; simp [a1]
        have hval : sumFin (fun b => st.x p0 b * expectedUtilAt sanityGame p0 st.x b) = 1 := by
          rw [sumFin_two]
          change st.x p0 a0 * expectedUtilAt sanityGame p0 st.x a0 +
            st.x p0 a1 * expectedUtilAt sanityGame p0 st.x a1 = 1
          rw [hu0, hu1, hx0, hx1]; norm_num
        have hr0 : maxR 0 (st.r p0 a0 + expectedUtilAt sanityGame p0 st.x a0 -
            sumFin (fun b => st.x p0 b * expectedUtilAt sanityGame p0 st.x b)) = (1 / 2 : ℝ) := by
          rw [hu0, hval, hr0_prev, maxR]; split_ifs <;> linarith
        have hr1 : maxR 0 (st.r p0 a1 + expectedUtilAt sanityGame p0 st.x a1 -
            sumFin (fun b => st.x p0 b * expectedUtilAt sanityGame p0 st.x b)) = 0 := by
          rw [hu1, hval, hr1_prev, maxR]; split_ifs <;> linarith
        have hsum : sumFin (fun a => maxR 0 (st.r p0 a + expectedUtilAt sanityGame p0 st.x a -
            sumFin (fun b => st.x p0 b * expectedUtilAt sanityGame p0 st.x b))) = (1 / 2 : ℝ) := by
          rw [sumFin_two]
          change maxR 0 (st.r p0 a0 + expectedUtilAt sanityGame p0 st.x a0 -
              sumFin (fun b => st.x p0 b * expectedUtilAt sanityGame p0 st.x b)) +
            maxR 0 (st.r p0 a1 + expectedUtilAt sanityGame p0 st.x a1 -
              sumFin (fun b => st.x p0 b * expectedUtilAt sanityGame p0 st.x b)) = 1 / 2
          rw [hr0, hr1]; norm_num
        change (stepRMPlus sanityGame st).x p0 a0 = 1 ∧
          (stepRMPlus sanityGame st).x p0 a1 = 0 ∧
          (stepRMPlus sanityGame st).r p0 a0 = (1 / 2 : ℝ) ∧
          (stepRMPlus sanityGame st).r p0 a1 = 0 ∧
          (stepRMPlus sanityGame st).gain p0 a0 = (1 / 2 : ℝ) ∧
          (stepRMPlus sanityGame st).gain p0 a1 ≤ 0
        dsimp only [stepRMPlus]
        refine ⟨?_, ?_, hr0, hr1, ?_, ?_⟩
        · simp only [hsum, show (0 : ℝ) < 1 / 2 by norm_num, ↓reduceIte]
          rw [hr0]; norm_num
        · simp only [hsum, show (0 : ℝ) < 1 / 2 by norm_num, ↓reduceIte]
          rw [hr1]; norm_num
        · rw [hu0, hval, hg0]; norm_num
        · rw [hu1, hval]; linarith
    intro t
    rcases hinv t with ⟨_, _, _, _, hg0, hg1⟩
    dsimp only [regretAfter]
    rw [maxFin_two]
    change maxR ((runRMPlus sanityGame xInit (t + 1)).gain p0 a0)
      ((runRMPlus sanityGame xInit (t + 1)).gain p0 a1) = 1 / 2
    rw [hg0, maxR]
    split_ifs <;> linarith

end

end DriveCurated.Batch242.DB1016
