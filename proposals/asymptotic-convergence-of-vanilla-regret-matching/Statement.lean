import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fin.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# DB1019 — Asymptotic Convergence of Vanilla Regret Matching Under Alternating Updates in Potential Games

Primary source:
  Ioannis Anagnostides, Emanuel Tewolde, Brian Hu Zhang, Ioannis Panageas,
  Vincent Conitzer, and Tuomas Sandholm (2025),
  "Convergence of Regret Matching in Potential Games and Constrained Optimization",
  arXiv:2510.17067v2 [cs.GT] (November 2025), Section 5 ("Future research"), `conclusions.tex` L5.
  URL: https://arxiv.org/abs/2510.17067

Verbatim open question (`text/conclusions.tex` L5):
  "Finally, does RM asymptotically converge even under alternating updates?"
Surrounding context (`text/conclusions.tex` L5, preceding sentences):
  "It would be interesting to understand whether RM+ with or without alternation, can
   experience \Omega(\sqrt{T}) regret in potential games; this is known to be the case in
   zero-sum games, but remains unclear for the class of potential games. In light of our
   results, any improvement over the \sqrt{T} barrier would automatically translate into a
   faster convergence rate to Nash equilibria. Moreover, we have worked exclusively in the
   full feedback setting; extending our results under stochastic or bandit feedback would be
   a natural next step."

Formalization notes:
  - Standalone Lean 4 `v4.36.0` + Mathlib formalization over `ℝ` (no local batch imports).
  - Models finite `n`-player exact potential games (`2 ≤ n`, `∀ i, 2 ≤ m i`) with `[0, 1]`-bounded
    multilinear utilities (`prels.tex` §2.1, Def. `def:potential`) and `ε`-Nash equilibria
    (`def:NE`).
  - Fixes the Batch 243 `Domain5_DatabasesDMIR.lean` defect where zero positive-regret sum reset
    the strategy to uniform; per `prels.tex` Algorithms 1–2, when `[R_i^{(t-1)}]^+ = 0`, player
    `i` retains `x_i^{(t-1)}`, and updates cumulative regret without truncation (`R_i^{(t)} =
    R_i^{(t-1)} + u_i^{(t)} - ⟨x_i^{(t)}, u_i^{(t)}⟩ 1`) in round-robin alternating order
    `i = 0, ..., n - 1` (`prels.tex` L110).
  - Sanity theorem `db1019_sanity_witness` constructs a 2-player 2-action exact potential
    coordination game and proves that alternating RM from uniform initialization reaches and
    stays at an exact Nash equilibrium for all `t ≥ 2`.
-/

namespace DriveCurated.Batch243.DB1019

noncomputable section

/-- Sum `∑_{a=0}^{m-1} f(a)` in `ℝ`. -/
def sumFin : (m : Nat) → (Fin m → ℝ) → ℝ
  | 0, _ => 0
  | _ + 1, f => f 0 + sumFin _ (fun i => f i.succ)

private theorem sumFin_two (f : Fin 2 → ℝ) : sumFin 2 f = f 0 + f 1 := by
  change f 0 + (f 1 + 0) = f 0 + f 1
  ring

def maxR (a b : ℝ) : ℝ :=
  if a ≤ b then b else a

private theorem le_maxR_left (a b : ℝ) : a ≤ maxR a b := by
  dsimp [maxR]
  split_ifs <;> linarith

private theorem le_maxR_right (a b : ℝ) : b ≤ maxR a b := by
  dsimp [maxR]
  split_ifs <;> linarith

/-- Finite `n`-player normal-form game with action counts `m : Fin n → Nat` and utilities in `[0, 1]`. -/
structure Game (n : Nat) (m : Fin n → Nat) where
  u : Fin n → (Fin n → Nat) → ℝ
  uBounded : ∀ (i : Fin n) (prof : Fin n → Nat), 0 ≤ u i prof ∧ u i prof ≤ 1

/-- Exact potential game (`arXiv:2510.17067v2`, Definition `def:potential`): there exists
`Φ : (Fin n → Nat) → ℝ` matching every unilateral pure-action utility difference. -/
def IsExactPotentialGame {n : Nat} {m : Fin n → Nat} (G : Game n m) : Prop :=
  ∃ Φ : (Fin n → Nat) → ℝ,
    ∀ (i : Fin n) (a a' : Nat) (prof : Fin n → Nat),
      a < m i → a' < m i →
      (∀ j : Fin n, prof j < m j) →
      Φ (fun j => if j = i then a' else prof j) -
        Φ (fun j => if j = i then a else prof j) =
      G.u i (fun j => if j = i then a' else prof j) -
        G.u i (fun j => if j = i then a else prof j)

/-- A mixed strategy for player `i` supported on `{0, ..., m i - 1}`. -/
def IsValidStrategy {n : Nat} (m : Fin n → Nat) (i : Fin n) (xi : Nat → ℝ) : Prop :=
  (∀ a : Fin (m i), 0 ≤ xi a.val) ∧
  sumFin (m i) (fun a => xi a.val) = 1 ∧
  (∀ a : Nat, m i ≤ a → xi a = 0)

def IsValidProfile {n : Nat} (m : Fin n → Nat) (x : Fin n → Nat → ℝ) : Prop :=
  ∀ i : Fin n, IsValidStrategy m i (x i)

/-- Multilinear expectation of `pay` over opponents `j ≠ i`, fixing player `i`'s action to `a`. -/
def sumJointAux {n : Nat} {m : Fin n → Nat} (i : Fin n) (a : Nat)
    (x : Fin n → Nat → ℝ) (pay : (Fin n → Nat) → ℝ) :
    (k : Nat) → k ≤ n → (Fin n → Nat) → ℝ
  | 0, _, prof => pay prof
  | k + 1, hk, prof =>
      let idx : Fin n := ⟨k, hk⟩
      if idx = i then
        sumJointAux (m := m) i a x pay k (Nat.le_of_lt hk) (fun j => if j = i then a else prof j)
      else
        sumFin (m idx) (fun b =>
          x idx b.val *
            sumJointAux (m := m) i a x pay k (Nat.le_of_lt hk) (fun j => if j = idx then b.val else prof j))

/-- Expected utility vector entry `u_i(a, x_{-i})` of player `i` for pure action `a`. -/
def expectedUtilAt {n : Nat} {m : Fin n → Nat} (G : Game n m)
    (i : Fin n) (x : Fin n → Nat → ℝ) (a : Nat) : ℝ :=
  sumJointAux (m := m) i a x (G.u i) n (Nat.le_refl n) (fun _ => 0)

/-- Expected utility `u_i(x_i, x_{-i})` of player `i` under profile `x`. -/
def playerUtil {n : Nat} {m : Fin n → Nat} (G : Game n m)
    (i : Fin n) (x : Fin n → Nat → ℝ) : ℝ :=
  sumFin (m i) (fun a => x i a.val * expectedUtilAt G i x a.val)

/-- `ε`-Nash equilibrium (`arXiv:2510.17067v2`, Definition `def:NE`): no unilateral mixed
deviation increases any player's expected utility by more than `ε`. -/
def IsEpsNash {n : Nat} {m : Fin n → Nat} (G : Game n m)
    (x : Fin n → Nat → ℝ) (eps : ℝ) : Prop :=
  ∀ (i : Fin n) (xi' : Nat → ℝ), IsValidStrategy m i xi' →
    sumFin (m i) (fun a => xi' a.val * expectedUtilAt G i x a.val) ≤ playerUtil G i x + eps

/-- State of vanilla Regret Matching: current strategy profile `x` and cumulative regrets `r`. -/
structure RMState (n : Nat) where
  x : Fin n → Nat → ℝ
  r : Fin n → Nat → ℝ

/-- Single-player vanilla Regret Matching update (`arXiv:2510.17067v2`, Algorithm 1):
1. Compute `[r_i]^+` and `denom = ‖[r_i]^+‖_1`.
2. If `denom > 0`, set `x_i' = [r_i]^+ / denom`; else retain `x_i`.
3. Observe `u_i(·, x_{-i})` using the latest opponent strategies and update
   `r_i' = r_i + u_i - ⟨x_i', u_i⟩ 1` without truncation at `0`. -/
def rmPlayerUpdate {n : Nat} {m : Fin n → Nat} (G : Game n m)
    (i : Fin n) (st : RMState n) : RMState n :=
  let posReg : Fin (m i) → ℝ := fun a => maxR 0 (st.r i a.val)
  let denom : ℝ := sumFin (m i) posReg
  let xNew : Nat → ℝ :=
    if 0 < denom then
      fun a => if a < m i then maxR 0 (st.r i a) / denom else 0
    else st.x i
  let realized : ℝ := sumFin (m i) (fun a => xNew a.val * expectedUtilAt G i st.x a.val)
  let rNew : Nat → ℝ :=
    fun a => if a < m i then st.r i a + expectedUtilAt G i st.x a - realized else 0
  { x := fun j => if j = i then xNew else st.x j
    r := fun j => if j = i then rNew else st.r j }

/-- One round of round-robin alternating updates across players `0, 1, ..., n - 1`
(`arXiv:2510.17067v2`, `prels.tex` L110). -/
def rmRoundAux {n : Nat} {m : Fin n → Nat} (G : Game n m) :
    (k : Nat) → k ≤ n → RMState n → RMState n
  | 0, _, st => st
  | k + 1, hk, st =>
      let stPrev := rmRoundAux G k (Nat.le_of_lt hk) st
      rmPlayerUpdate G ⟨k, hk⟩ stPrev

def rmRound {n : Nat} {m : Fin n → Nat} (G : Game n m) (st : RMState n) : RMState n :=
  rmRoundAux G n (Nat.le_refl n) st

def initRM {n : Nat} (xInit : Fin n → Nat → ℝ) : RMState n :=
  { x := xInit, r := fun _ _ => 0 }

/-- `t` rounds of alternating vanilla Regret Matching starting from `R^{(0)} = 0` and `xInit`. -/
def runAltRM {n : Nat} {m : Fin n → Nat} (G : Game n m)
    (xInit : Fin n → Nat → ℝ) : Nat → RMState n
  | 0 => initRM xInit
  | t + 1 => rmRound G (runAltRM G xInit t)

/--
**DB1019 (`arXiv:2510.17067v2`, Section 5, `conclusions.tex` L5):**
Does vanilla Regret Matching (`RM`) asymptotically converge to Nash equilibria even under
alternating updates in arbitrary finite exact potential games?
-/
def AlternatingRMAsymptoticConvergence : Prop :=
  ∀ (n : Nat) (m : Fin n → Nat), 2 ≤ n → (∀ i : Fin n, 2 ≤ m i) →
    ∀ G : Game n m, IsExactPotentialGame G →
    ∀ xInit : Fin n → Nat → ℝ, IsValidProfile m xInit →
    ∀ eps : ℝ, 0 < eps →
      ∃ T : Nat, ∀ t : Nat, T ≤ t → IsEpsNash G (runAltRM G xInit t).x eps

/-! ### Non-Vacuity Sanity Witness -/

private def p0 : Fin 2 := ⟨0, by omega⟩
private def p1 : Fin 2 := ⟨1, by omega⟩

private abbrev sanityM : Fin 2 → Nat := fun _ => 2

private def sanityGame : Game 2 sanityM where
  u _ prof := if prof p0 == 0 && prof p1 == 0 then 1 else 0
  uBounded _ _ := by
    split_ifs <;> constructor <;> norm_num

private def xUniform : Fin 2 → Nat → ℝ :=
  fun _ a => if a < 2 then 1 / 2 else 0

private theorem sanity_xUniform_valid : IsValidProfile sanityM xUniform := by
  intro i
  refine ⟨?_, ?_, ?_⟩
  · intro a
    have ha : a.val < 2 := a.isLt
    simp only [xUniform, ha, ↓reduceIte]
    norm_num
  · rw [sumFin_two]
    dsimp [xUniform]
    norm_num
  · intro a ha
    have hlt : ¬ a < 2 := by dsimp [sanityM] at ha; omega
    simp [xUniform, hlt]

private theorem sanity_isPotential : IsExactPotentialGame sanityGame := by
  refine ⟨fun prof => if prof p0 == 0 && prof p1 == 0 then 1 else 0, ?_⟩
  intro i a a' prof _ _ _
  rfl

private theorem sanity_util_p0 (x : Fin 2 → Nat → ℝ) :
    expectedUtilAt sanityGame p0 x 0 = x p1 0 ∧
    expectedUtilAt sanityGame p0 x 1 = 0 := by
  constructor <;> simp [expectedUtilAt, sumJointAux, sumFin_two, sanityGame, p0, p1]

private theorem sanity_util_p1 (x : Fin 2 → Nat → ℝ) :
    expectedUtilAt sanityGame p1 x 0 = x p0 0 ∧
    expectedUtilAt sanityGame p1 x 1 = 0 := by
  constructor <;> simp [expectedUtilAt, sumJointAux, sumFin_two, sanityGame, p0, p1]

private theorem sanity_round1 :
    let st1 := runAltRM sanityGame xUniform 1
    st1.x p0 0 = 1 / 2 ∧ st1.x p0 1 = 1 / 2 ∧
    st1.x p1 0 = 1 / 2 ∧ st1.x p1 1 = 1 / 2 ∧
    st1.r p0 0 = 1 / 4 ∧ st1.r p0 1 = -(1 / 4) ∧
    st1.r p1 0 = 1 / 4 ∧ st1.r p1 1 = -(1 / 4) := by
  have hmax0 : maxR 0 (0 : ℝ) = 0 := by dsimp [maxR]; split_ifs <;> linarith
  have hd0 : sumFin 2 (fun a : Fin 2 => maxR 0 ((initRM xUniform).r p0 a.val)) = 0 := by
    rw [sumFin_two]
    dsimp [initRM]
    rw [hmax0]
    ring
  have hp0u : (rmPlayerUpdate sanityGame p0 (initRM xUniform)).x = xUniform := by
    dsimp [rmPlayerUpdate, sanityM]
    simp only [hd0, lt_irrefl, ↓reduceIte]
    funext j
    dsimp [initRM]
    split_ifs with h <;> simp [h]
  have hr0u0 : (rmPlayerUpdate sanityGame p0 (initRM xUniform)).r p0 0 = 1 / 4 := by
    dsimp [rmPlayerUpdate, sanityM]
    simp only [hd0, lt_irrefl, ↓reduceIte]
    rw [sumFin_two]
    obtain ⟨hu0, hu1⟩ := sanity_util_p0 xUniform
    change 0 + expectedUtilAt sanityGame p0 xUniform 0 -
      (xUniform p0 0 * expectedUtilAt sanityGame p0 xUniform 0 +
       xUniform p0 1 * expectedUtilAt sanityGame p0 xUniform 1) = 1 / 4
    rw [hu0, hu1]
    simp only [xUniform, show (0 : Nat) < 2 by omega, show (1 : Nat) < 2 by omega, ↓reduceIte]
    norm_num
  have hr0u1 : (rmPlayerUpdate sanityGame p0 (initRM xUniform)).r p0 1 = -(1 / 4) := by
    dsimp [rmPlayerUpdate, sanityM]
    simp only [hd0, lt_irrefl, ↓reduceIte]
    rw [sumFin_two]
    obtain ⟨hu0, hu1⟩ := sanity_util_p0 xUniform
    change 0 + expectedUtilAt sanityGame p0 xUniform 1 -
      (xUniform p0 0 * expectedUtilAt sanityGame p0 xUniform 0 +
       xUniform p0 1 * expectedUtilAt sanityGame p0 xUniform 1) = -(1 / 4)
    rw [hu0, hu1]
    simp only [xUniform, show (0 : Nat) < 2 by omega, show (1 : Nat) < 2 by omega, ↓reduceIte]
    norm_num
  let st0 := rmPlayerUpdate sanityGame p0 (initRM xUniform)
  have hs1r : ∀ a, st0.r p1 a = 0 := by
    intro a
    dsimp [st0, rmPlayerUpdate, initRM]
    simp only [show p1 ≠ p0 by decide, ↓reduceIte]
  have hd1 : sumFin 2 (fun a : Fin 2 => maxR 0 (st0.r p1 a.val)) = 0 := by
    rw [sumFin_two]
    change maxR 0 (st0.r p1 0) + maxR 0 (st0.r p1 1) = 0
    rw [hs1r 0, hs1r 1, hmax0]
    ring
  have hx1p1 : st0.x p1 = xUniform p1 := by
    dsimp [st0, rmPlayerUpdate, initRM]
    simp only [show p1 ≠ p0 by decide, ↓reduceIte]
  have hx1p0 : st0.x p0 = xUniform p0 := by
    rw [hp0u]
  have hst1eq : runAltRM sanityGame xUniform 1 = rmPlayerUpdate sanityGame p1 st0 := rfl
  rw [hst1eq]
  have h1p00 : (rmPlayerUpdate sanityGame p1 st0).x p0 0 = 1 / 2 := by
    dsimp [rmPlayerUpdate]
    simp only [show p0 ≠ p1 by decide, ↓reduceIte]
    rw [hx1p0]
    simp [xUniform]
  have h1p01 : (rmPlayerUpdate sanityGame p1 st0).x p0 1 = 1 / 2 := by
    dsimp [rmPlayerUpdate]
    simp only [show p0 ≠ p1 by decide, ↓reduceIte]
    rw [hx1p0]
    simp [xUniform]
  have h1p1 : (rmPlayerUpdate sanityGame p1 st0).x p1 = xUniform p1 := by
    dsimp [rmPlayerUpdate, sanityM]
    simp only [hd1, lt_irrefl, ↓reduceIte]
    simp [hx1p1]
  have h1r00 : (rmPlayerUpdate sanityGame p1 st0).r p0 0 = 1 / 4 := by
    dsimp [rmPlayerUpdate]
    simp only [show p0 ≠ p1 by decide, ↓reduceIte]
    exact hr0u0
  have h1r01 : (rmPlayerUpdate sanityGame p1 st0).r p0 1 = -(1 / 4) := by
    dsimp [rmPlayerUpdate]
    simp only [show p0 ≠ p1 by decide, ↓reduceIte]
    exact hr0u1
  have hr10 : (rmPlayerUpdate sanityGame p1 st0).r p1 0 = 1 / 4 := by
    dsimp [rmPlayerUpdate, sanityM]
    simp only [hd1, lt_irrefl, ↓reduceIte]
    rw [sumFin_two]
    obtain ⟨hu0, hu1⟩ := sanity_util_p1 st0.x
    change st0.r p1 0 + expectedUtilAt sanityGame p1 st0.x 0 -
      (st0.x p1 0 * expectedUtilAt sanityGame p1 st0.x 0 +
       st0.x p1 1 * expectedUtilAt sanityGame p1 st0.x 1) = 1 / 4
    rw [hs1r 0, hu0, hu1, hx1p1, hx1p0]
    simp only [xUniform, show (0 : Nat) < 2 by omega, show (1 : Nat) < 2 by omega, ↓reduceIte]
    norm_num
  have hr11 : (rmPlayerUpdate sanityGame p1 st0).r p1 1 = -(1 / 4) := by
    dsimp [rmPlayerUpdate, sanityM]
    simp only [hd1, lt_irrefl, ↓reduceIte]
    rw [sumFin_two]
    obtain ⟨hu0, hu1⟩ := sanity_util_p1 st0.x
    change st0.r p1 1 + expectedUtilAt sanityGame p1 st0.x 1 -
      (st0.x p1 0 * expectedUtilAt sanityGame p1 st0.x 0 +
       st0.x p1 1 * expectedUtilAt sanityGame p1 st0.x 1) = -(1 / 4)
    rw [hs1r 1, hu0, hu1, hx1p1, hx1p0]
    simp only [xUniform, show (0 : Nat) < 2 by omega, show (1 : Nat) < 2 by omega, ↓reduceIte]
    norm_num
  refine ⟨h1p00, h1p01, ?_, ?_, h1r00, h1r01, hr10, hr11⟩
  · rw [h1p1]; simp [xUniform]
  · rw [h1p1]; simp [xUniform]

private def GoodState (st : RMState 2) : Prop :=
  st.x p0 0 = 1 ∧ st.x p0 1 = 0 ∧
  st.x p1 0 = 1 ∧ st.x p1 1 = 0 ∧
  0 < st.r p0 0 ∧ st.r p0 1 ≤ 0 ∧
  0 < st.r p1 0 ∧ st.r p1 1 ≤ 0

private theorem maxR_pos {r : ℝ} (hr : 0 < r) : maxR 0 r = r := by
  dsimp [maxR]
  split_ifs <;> linarith

private theorem maxR_nonpos {r : ℝ} (hr : r ≤ 0) : maxR 0 r = 0 := by
  dsimp [maxR]
  split_ifs <;> linarith

private theorem sanity_step_good {st : RMState 2}
    (hx1 : 0 ≤ st.x p1 0) (_hx1le : st.x p1 0 ≤ 1)
    (hr00 : 0 < st.r p0 0) (hr01 : st.r p0 1 ≤ 0)
    (hr10 : 0 < st.r p1 0) (hr11 : st.r p1 1 ≤ 0) :
    GoodState (rmRound sanityGame st) := by
  have hd0 : sumFin 2 (fun a : Fin 2 => maxR 0 (st.r p0 a.val)) = st.r p0 0 := by
    rw [sumFin_two]
    change maxR 0 (st.r p0 0) + maxR 0 (st.r p0 1) = st.r p0 0
    rw [maxR_pos hr00, maxR_nonpos hr01]
    ring
  let stA := rmPlayerUpdate sanityGame p0 st
  have hAx00 : stA.x p0 0 = 1 := by
    dsimp [stA, rmPlayerUpdate, sanityM]
    simp only [hd0, hr00, ↓reduceIte, show (0 : Nat) < 2 by omega, maxR_pos hr00]
    exact div_self (ne_of_gt hr00)
  have hAx01 : stA.x p0 1 = 0 := by
    dsimp [stA, rmPlayerUpdate, sanityM]
    simp only [hd0, hr00, ↓reduceIte, show (1 : Nat) < 2 by omega, maxR_nonpos hr01]
    ring
  have hAr00 : 0 < stA.r p0 0 := by
    dsimp [stA, rmPlayerUpdate, sanityM]
    simp only [hd0, hr00, ↓reduceIte, sumFin_two]
    obtain ⟨hu0, hu1⟩ := sanity_util_p0 st.x
    have hxNew0 : (if (0 : Nat) < 2 then maxR 0 (st.r p0 0) / st.r p0 0 else 0) = 1 := by
      simp only [show (0 : Nat) < 2 by omega, ↓reduceIte, maxR_pos hr00]
      exact div_self (ne_of_gt hr00)
    have hxNew1 : (if (1 : Nat) < 2 then maxR 0 (st.r p0 1) / st.r p0 0 else 0) = 0 := by
      simp only [show (1 : Nat) < 2 by omega, ↓reduceIte, maxR_nonpos hr01]
      ring
    change 0 < st.r p0 0 + expectedUtilAt sanityGame p0 st.x 0 -
      ((if (0 : Nat) < 2 then maxR 0 (st.r p0 0) / st.r p0 0 else 0) * expectedUtilAt sanityGame p0 st.x 0 +
       (if (1 : Nat) < 2 then maxR 0 (st.r p0 1) / st.r p0 0 else 0) * expectedUtilAt sanityGame p0 st.x 1)
    rw [hxNew0, hxNew1, hu0, hu1]
    linarith
  have hAr01 : stA.r p0 1 ≤ 0 := by
    dsimp [stA, rmPlayerUpdate, sanityM]
    simp only [hd0, hr00, ↓reduceIte, sumFin_two]
    obtain ⟨hu0, hu1⟩ := sanity_util_p0 st.x
    have hxNew0 : (if (0 : Nat) < 2 then maxR 0 (st.r p0 0) / st.r p0 0 else 0) = 1 := by
      simp only [show (0 : Nat) < 2 by omega, ↓reduceIte, maxR_pos hr00]
      exact div_self (ne_of_gt hr00)
    have hxNew1 : (if (1 : Nat) < 2 then maxR 0 (st.r p0 1) / st.r p0 0 else 0) = 0 := by
      simp only [show (1 : Nat) < 2 by omega, ↓reduceIte, maxR_nonpos hr01]
      ring
    change st.r p0 1 + expectedUtilAt sanityGame p0 st.x 1 -
      ((if (0 : Nat) < 2 then maxR 0 (st.r p0 0) / st.r p0 0 else 0) * expectedUtilAt sanityGame p0 st.x 0 +
       (if (1 : Nat) < 2 then maxR 0 (st.r p0 1) / st.r p0 0 else 0) * expectedUtilAt sanityGame p0 st.x 1) ≤ 0
    rw [hxNew0, hxNew1, hu0, hu1]
    linarith
  have hAr10 : stA.r p1 0 = st.r p1 0 := by
    dsimp [stA, rmPlayerUpdate]
    simp only [show p1 ≠ p0 by decide, ↓reduceIte]
  have hAr11 : stA.r p1 1 = st.r p1 1 := by
    dsimp [stA, rmPlayerUpdate]
    simp only [show p1 ≠ p0 by decide, ↓reduceIte]
  have hd1 : sumFin 2 (fun a : Fin 2 => maxR 0 (stA.r p1 a.val)) = st.r p1 0 := by
    rw [sumFin_two]
    change maxR 0 (stA.r p1 0) + maxR 0 (stA.r p1 1) = st.r p1 0
    rw [hAr10, hAr11, maxR_pos hr10, maxR_nonpos hr11]
    ring
  have hRoundEq : rmRound sanityGame st = rmPlayerUpdate sanityGame p1 stA := rfl
  rw [hRoundEq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp [rmPlayerUpdate]; simp only [show p0 ≠ p1 by decide, ↓reduceIte]; exact hAx00
  · dsimp [rmPlayerUpdate]; simp only [show p0 ≠ p1 by decide, ↓reduceIte]; exact hAx01
  · dsimp [rmPlayerUpdate, sanityM]
    simp only [hd1, hr10, ↓reduceIte, show (0 : Nat) < 2 by omega, hAr10, maxR_pos hr10]
    exact div_self (ne_of_gt hr10)
  · dsimp [rmPlayerUpdate, sanityM]
    simp only [hd1, hr10, ↓reduceIte, show (1 : Nat) < 2 by omega, hAr11, maxR_nonpos hr11]
    ring
  · dsimp [rmPlayerUpdate]; simp only [show p0 ≠ p1 by decide, ↓reduceIte]; exact hAr00
  · dsimp [rmPlayerUpdate]; simp only [show p0 ≠ p1 by decide, ↓reduceIte]; exact hAr01
  · dsimp [rmPlayerUpdate, sanityM]
    simp only [hd1, hr10, ↓reduceIte, sumFin_two]
    obtain ⟨hu0, hu1⟩ := sanity_util_p1 stA.x
    have hxNew0 : (if (0 : Nat) < 2 then maxR 0 (stA.r p1 0) / st.r p1 0 else 0) = 1 := by
      simp only [show (0 : Nat) < 2 by omega, ↓reduceIte, hAr10, maxR_pos hr10]
      exact div_self (ne_of_gt hr10)
    have hxNew1 : (if (1 : Nat) < 2 then maxR 0 (stA.r p1 1) / st.r p1 0 else 0) = 0 := by
      simp only [show (1 : Nat) < 2 by omega, ↓reduceIte, hAr11, maxR_nonpos hr11]
      ring
    change 0 < stA.r p1 0 + expectedUtilAt sanityGame p1 stA.x 0 -
      ((if (0 : Nat) < 2 then maxR 0 (stA.r p1 0) / st.r p1 0 else 0) * expectedUtilAt sanityGame p1 stA.x 0 +
       (if (1 : Nat) < 2 then maxR 0 (stA.r p1 1) / st.r p1 0 else 0) * expectedUtilAt sanityGame p1 stA.x 1)
    rw [hxNew0, hxNew1, hu0, hu1, hAr10, hAx00]
    linarith
  · dsimp [rmPlayerUpdate, sanityM]
    simp only [hd1, hr10, ↓reduceIte, sumFin_two]
    obtain ⟨hu0, hu1⟩ := sanity_util_p1 stA.x
    have hxNew0 : (if (0 : Nat) < 2 then maxR 0 (stA.r p1 0) / st.r p1 0 else 0) = 1 := by
      simp only [show (0 : Nat) < 2 by omega, ↓reduceIte, hAr10, maxR_pos hr10]
      exact div_self (ne_of_gt hr10)
    have hxNew1 : (if (1 : Nat) < 2 then maxR 0 (stA.r p1 1) / st.r p1 0 else 0) = 0 := by
      simp only [show (1 : Nat) < 2 by omega, ↓reduceIte, hAr11, maxR_nonpos hr11]
      ring
    change stA.r p1 1 + expectedUtilAt sanityGame p1 stA.x 1 -
      ((if (0 : Nat) < 2 then maxR 0 (stA.r p1 0) / st.r p1 0 else 0) * expectedUtilAt sanityGame p1 stA.x 0 +
       (if (1 : Nat) < 2 then maxR 0 (stA.r p1 1) / st.r p1 0 else 0) * expectedUtilAt sanityGame p1 stA.x 1) ≤ 0
    rw [hxNew0, hxNew1, hu0, hu1, hAr11, hAx00]
    linarith

/-- Sanity witness for DB1019: `sanityGame` is a bounded 2-player 2-action exact potential
game where alternating vanilla RM from uniform initialization `xUniform` converges by round 2
and remains at the exact Nash equilibrium `((1, 0), (1, 0))` for every `t ≥ 2`. -/
theorem db1019_sanity_witness :
    IsExactPotentialGame sanityGame ∧
    IsValidProfile sanityM xUniform ∧
    ∀ eps : ℝ, 0 < eps →
      ∀ t : Nat, 2 ≤ t → IsEpsNash sanityGame (runAltRM sanityGame xUniform t).x eps := by
  refine ⟨sanity_isPotential, sanity_xUniform_valid, ?_⟩
  have hgood : ∀ k : Nat, GoodState (runAltRM sanityGame xUniform (k + 2)) := by
    intro k
    induction k with
    | zero =>
        obtain ⟨_, _, hx10, _, hr00, hr01, hr10, hr11⟩ := sanity_round1
        change GoodState (rmRound sanityGame (runAltRM sanityGame xUniform 1))
        exact sanity_step_good (by linarith) (by linarith)
          (by linarith) (by linarith) (by linarith) (by linarith)
    | succ k ih =>
        rcases ih with ⟨_, _, hx10, _, hr00, hr01, hr10, hr11⟩
        change GoodState (rmRound sanityGame (runAltRM sanityGame xUniform (k + 2)))
        exact sanity_step_good (by linarith) (by linarith) hr00 hr01 hr10 hr11
  intro eps heps t ht
  obtain ⟨k, rfl⟩ : ∃ k : Nat, t = k + 2 := ⟨t - 2, by omega⟩
  rcases hgood k with ⟨hx00, hx01, hx10, hx11, _⟩
  intro i xi' hxi'
  have hxi_sum : xi' 0 + xi' 1 = 1 := by
    have hs := hxi'.2.1
    rw [sumFin_two] at hs
    exact hs
  have hxi_nn1 : 0 ≤ xi' 1 := hxi'.1 ⟨1, by dsimp [sanityM]; decide⟩
  have hi : i = p0 ∨ i = p1 := by
    rcases i with ⟨v, hv⟩
    have hv01 : v = 0 ∨ v = 1 := by omega
    rcases hv01 with rfl | rfl <;> simp [p0, p1]
  rcases hi with rfl | rfl
  · dsimp [playerUtil, sanityM]
    rw [sumFin_two, sumFin_two]
    obtain ⟨hu0, hu1⟩ := sanity_util_p0 (runAltRM sanityGame xUniform (k + 2)).x
    change xi' 0 * expectedUtilAt sanityGame p0 (runAltRM sanityGame xUniform (k + 2)).x 0 +
      xi' 1 * expectedUtilAt sanityGame p0 (runAltRM sanityGame xUniform (k + 2)).x 1 ≤
      (runAltRM sanityGame xUniform (k + 2)).x p0 0 *
        expectedUtilAt sanityGame p0 (runAltRM sanityGame xUniform (k + 2)).x 0 +
      (runAltRM sanityGame xUniform (k + 2)).x p0 1 *
        expectedUtilAt sanityGame p0 (runAltRM sanityGame xUniform (k + 2)).x 1 + eps
    rw [hu0, hu1, hx00, hx01, hx10]
    linarith
  · dsimp [playerUtil, sanityM]
    rw [sumFin_two, sumFin_two]
    obtain ⟨hu0, hu1⟩ := sanity_util_p1 (runAltRM sanityGame xUniform (k + 2)).x
    change xi' 0 * expectedUtilAt sanityGame p1 (runAltRM sanityGame xUniform (k + 2)).x 0 +
      xi' 1 * expectedUtilAt sanityGame p1 (runAltRM sanityGame xUniform (k + 2)).x 1 ≤
      (runAltRM sanityGame xUniform (k + 2)).x p1 0 *
        expectedUtilAt sanityGame p1 (runAltRM sanityGame xUniform (k + 2)).x 0 +
      (runAltRM sanityGame xUniform (k + 2)).x p1 1 *
        expectedUtilAt sanityGame p1 (runAltRM sanityGame xUniform (k + 2)).x 1 + eps
    rw [hu0, hu1, hx00, hx10, hx11]
    linarith

end

end DriveCurated.Batch243.DB1019
