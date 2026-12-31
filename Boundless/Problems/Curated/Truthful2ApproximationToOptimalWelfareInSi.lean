import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fin.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# TC1235 — Optimal 2-Approximate Interdependent-Value Auctions Beyond Binary Signals

Primary source:
  Ameer Amer and Inbal Talgam-Cohen (2021),
  "Auctions with Interdependence and SOS: Improved Approximation",
  arXiv:2107.08806v1 [cs.GT] (July 2021), Appendix / Conclusion (`main.tex` L1126).
  URL: https://arxiv.org/abs/2107.08806

Verbatim open quote (`main.tex` L1126):
  "An interesting open question is whether our result extends beyond binary signals."
Immediately following sentence (`main.tex` L1127):
  "This appendix gives two indications that the answer may be positive."

Follow-up resolution context (checked through December 2026):
  - Lu, Sun, and Zhou (`arXiv:2210.06507`, Oct 2022) proved a `3.315`-approximation for single-item
    auctions beyond binary signals under truthfulness in expectation.
  - Loiseau, Mauras, and Xu (`arXiv:2603.18668`, EC 2026) showed the binary-signal `2`-approximation
    has a universally truthful implementation.
  - Michal Feldman (`arXiv:2612.01633`, Dec 1, 2026) improved the general SOS approximation factor to
    `3` and proved a tight impossibility bound of `3` for *universally truthful* mechanisms with
    `n ≥ 3` bidders beyond binary signals, while explicitly noting (`interdependent_values_clean.tex`
    L404-407, L2317-2319, and Appendix `app:rival-tie`) that under *truthfulness in expectation* (the
    exact model of `2107.08806` Section 2.1, where the known triangle lower bound is `2`), the
    optimal approximation factor remains open in `[2, 3]`.

Formalization notes:
  - Standalone Lean 4 `v4.36.0` + Mathlib formalization over `ℝ` faithfully encoding Section 2.1
    (`main.tex` L154, L188-212) of `arXiv:2107.08806v1`:
    1. Models discrete signal spaces `Fin m` (`m ≥ 2` goes beyond binary `m = 2`), monotone
       non-negative valuation functions `val : Fin n → (Fin n → Fin m) → ℝ`, and the exact
       coordinatewise diminishing-differences SOS condition (`main.tex` L154).
    2. Formalizes randomized mechanisms `M = (alloc, pay)` with allocation probabilities `alloc s i ≥ 0`,
       unit-item feasibility `∑_i alloc s i ≤ 1`, and ex-post IC-IR in expectation (`main.tex` L191-195).
    3. Formalizes pointwise `2`-approximation to optimal welfare (`∀ s, OPT(s) ≤ 2 * ∑_i alloc s i * val i s`).
  - Sanity theorem `tc1235_sanity_witness` verifies that a genuinely interdependent `2`-bidder `3`-signal
    instance (`val₀(s) = 1 + s₀`, `val₁(s) = 4 s₀`) satisfies `IsSOSAuctionInst`, and that the
    constant `(1/2, 1/2)` zero-payment mechanism satisfies `IsFeasible`, `IsExPostICIR`, and
    `AchievesTwoApproxWelfare`.
-/

namespace DriveCurated.Batch244.TC1235

def sumFinReal : {k : Nat} → (Fin k → ℝ) → ℝ
  | 0, _ => 0
  | k + 1, f => f ⟨0, Nat.zero_lt_succ k⟩ + sumFinReal (fun i => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)

/-- Replace coordinate `j` of signal profile `s` with `a`. -/
def setCoord {n m : Nat} (s : Fin n → Fin m) (j : Fin n) (a : Fin m) : Fin n → Fin m :=
  fun k => if k = j then a else s k

/-- Single-item interdependent-value auction instance over `n` bidders and `m` signals per bidder. -/
structure SOSAuctionInst (n m : Nat) where
  val : Fin n → (Fin n → Fin m) → ℝ
  valNonneg : ∀ i s, 0 ≤ val i s
  valMono : ∀ i s s', (∀ j, (s j).val ≤ (s' j).val) → val i s ≤ val i s'
  /-- Submodularity Over Signals (`2107.08806` L154): increasing coordinate `j` from `a` to `b`
      yields weakly smaller marginal gain when the remaining coordinates `s_{-j}` increase to `s'_{-j}`. -/
  valSOS : ∀ (i j : Fin n) (a b : Fin m) (s s' : Fin n → Fin m),
    a.val ≤ b.val →
    (∀ k : Fin n, k ≠ j → (s k).val ≤ (s' k).val) →
    val i (setCoord s' j b) - val i (setCoord s' j a) ≤
    val i (setCoord s j b) - val i (setCoord s j a)

/-- Randomized mechanism `M = (alloc, pay)` mapping reported signal profiles to expected
    allocations and expected payments (`main.tex` L189). -/
structure Mechanism (n m : Nat) where
  alloc : (Fin n → Fin m) → Fin n → ℝ
  pay : (Fin n → Fin m) → Fin n → ℝ

/-- Unit-item allocation feasibility: `alloc s i ≥ 0` and `∑_i alloc s i ≤ 1`. -/
def IsFeasible {n m : Nat} (M : Mechanism n m) : Prop :=
  ∀ s : Fin n → Fin m, (∀ i : Fin n, 0 ≤ M.alloc s i) ∧ sumFinReal (M.alloc s) ≤ 1

/-- Ex-post IC and IR in expectation (`2107.08806` Section 2.1, L191-195). -/
def IsExPostICIR {n m : Nat} (I : SOSAuctionInst n m) (M : Mechanism n m) : Prop :=
  (∀ (s : Fin n → Fin m) (i : Fin n), 0 ≤ M.alloc s i * I.val i s - M.pay s i) ∧
  (∀ (s : Fin n → Fin m) (i : Fin n) (s' : Fin m),
    M.alloc (setCoord s i s') i * I.val i s - M.pay (setCoord s i s') i ≤
    M.alloc s i * I.val i s - M.pay s i)

/-- Pointwise `2`-approximation to optimal social welfare (`ALG(s) ≥ (1/2) * OPT(s)` for all `s`). -/
def AchievesTwoApproxWelfare {n m : Nat} (I : SOSAuctionInst n m) (M : Mechanism n m) : Prop :=
  ∀ (s : Fin n → Fin m) (i : Fin n),
    I.val i s ≤ 2 * sumFinReal (fun j => M.alloc s j * I.val j s)

/--
**TC1235 (`arXiv:2107.08806v1`, Appendix / Open Question):**
Does the `2`-approximation result of Amer and Talgam-Cohen (2021) for single-item interdependent-value
auctions with SOS valuations and randomized ex-post IC-IR mechanisms (truthfulness in expectation)
extend beyond binary signals (all finite signal spaces `Fin m`, `m ≥ 2`)?
-/
def SOSInterdependentTwoApproxBeyondBinary : Prop :=
  ∀ (n m : Nat), 1 ≤ n → 1 ≤ m →
    ∀ I : SOSAuctionInst n m,
      ∃ M : Mechanism n m,
        IsFeasible M ∧
        IsExPostICIR I M ∧
        AchievesTwoApproxWelfare I M

/-! ### Non-Vacuity Sanity Witness (Non-Binary 3-Signal Interdependent Instance) -/

private def natToReal : Nat → ℝ
  | 0 => 0
  | n + 1 => natToReal n + 1

private theorem natToReal_nonneg (k : Nat) : 0 ≤ natToReal k := by
  induction k with
  | zero => exact le_rfl
  | succ _ ih =>
      dsimp only [natToReal]
      linarith

private theorem natToReal_mono {a b : Nat} (h : a ≤ b) : natToReal a ≤ natToReal b := by
  induction h with
  | refl => exact le_rfl
  | step _ ih =>
      dsimp only [natToReal]
      linarith

private def sanityVal (i : Fin 2) (s : Fin 2 → Fin 3) : ℝ :=
  if i.val = 0 then 1 + natToReal (s 0).val
  else 4 * natToReal (s 0).val

private def sanityInst : SOSAuctionInst 2 3 where
  val := sanityVal
  valNonneg := by
    intro i s
    have h0 := natToReal_nonneg (s 0).val
    rcases i with ⟨_ | _ | ki, hki⟩
    · dsimp [sanityVal]
      linarith
    · dsimp [sanityVal]
      linarith
    · change ki + 2 < 2 at hki
      omega
  valMono := by
    intro i s s' hle
    have h0 : natToReal (s 0).val ≤ natToReal (s' 0).val :=
      natToReal_mono (hle 0)
    rcases i with ⟨_ | _ | ki, hki⟩
    · dsimp [sanityVal]
      linarith
    · dsimp [sanityVal]
      linarith
    · change ki + 2 < 2 at hki
      omega
  valSOS := by
    intro i j a b s s' _ _
    rcases j with ⟨_ | _ | kj, hkj⟩
    · have hsc : ∀ (u : Fin 2 → Fin 3) (c : Fin 3),
          setCoord u 0 c 0 = c := fun u c => by
        simp [setCoord]
      rcases i with ⟨_ | _ | ki, hki⟩
      · dsimp [sanityVal]
        rw [hsc s' b, hsc s' a, hsc s b, hsc s a]
      · dsimp [sanityVal]
        rw [hsc s' b, hsc s' a, hsc s b, hsc s a]
      · change ki + 2 < 2 at hki
        omega
    · have hsc : ∀ (u : Fin 2 → Fin 3) (c : Fin 3),
          setCoord u 1 c 0 = u 0 := fun u c => by
        simp [setCoord]
      rcases i with ⟨_ | _ | ki, hki⟩
      · dsimp [sanityVal]
        rw [hsc s' b, hsc s' a, hsc s b, hsc s a]
        linarith
      · dsimp [sanityVal]
        rw [hsc s' b, hsc s' a, hsc s b, hsc s a]
        linarith
      · change ki + 2 < 2 at hki
        omega
    · change kj + 2 < 2 at hkj
      omega

private noncomputable def sanityMech : Mechanism 2 3 where
  alloc := fun _ _ => (1 / 2 : ℝ)
  pay := fun _ _ => (0 : ℝ)

/-- Sanity witness for TC1235: on the strictly non-binary 3-signal 2-bidder interdependent
    instance `sanityInst` (`v₀(s) = 1 + s₀`, `v₁(s) = 4 s₀`), `sanityMech` is feasible,
    ex-post IC-IR, and achieves a `2`-approximation to optimal welfare at every profile. -/
theorem tc1235_sanity_witness :
    IsFeasible sanityMech ∧
    IsExPostICIR sanityInst sanityMech ∧
    AchievesTwoApproxWelfare sanityInst sanityMech := by
  refine ⟨?_, ⟨?_, ?_⟩, ?_⟩
  · intro s
    constructor
    · intro i
      dsimp only [sanityMech]
      norm_num
    · dsimp only [sumFinReal, sanityMech]
      norm_num
  · intro s i
    have hnn := sanityInst.valNonneg i s
    dsimp only [sanityMech]
    linarith
  · intro s i s'
    dsimp only [sanityMech]
    linarith
  · intro s i
    have hv0 := sanityInst.valNonneg ⟨0, by decide⟩ s
    have hv1 := sanityInst.valNonneg ⟨1, by decide⟩ s
    dsimp only [sumFinReal, sanityMech]
    have hsum :
        2 * ((1 / 2 : ℝ) * sanityInst.val ⟨0, by decide⟩ s +
          ((1 / 2 : ℝ) * sanityInst.val ⟨1, by decide⟩ s + 0)) =
        sanityInst.val ⟨0, by decide⟩ s + sanityInst.val ⟨1, by decide⟩ s := by
      ring
    rw [hsum]
    rcases i with ⟨_ | _ | ki, hki⟩
    · have heq : sanityInst.val ⟨0, hki⟩ s = sanityInst.val ⟨0, by decide⟩ s := rfl
      rw [heq]
      linarith
    · have heq : sanityInst.val ⟨1, hki⟩ s = sanityInst.val ⟨1, by decide⟩ s := rfl
      rw [heq]
      linarith
    · change ki + 2 < 2 at hki
      omega

end DriveCurated.Batch244.TC1235
