import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Log

/-!
# SE978: Polylogarithmic Stabilization Time of the 2-State Self-Stabilizing MIS Process

Source: George Giakkoupis and Isabella Ziccardi,
"Distributed Self-Stabilizing MIS with Few States and Weak Communication",
PODC 2023, arXiv:2301.05059v1 [cs.DC] (12 Jan 2023), Abstract and Section 1.1.

In the 2-state self-stabilizing Maximal Independent Set (MIS) process on a finite simple
graph `G = (V, E)` (`|V| = n`), each vertex holds a binary state in `{false, true}`
(white / black). In every synchronous round `t`, a vertex `u` is *inconsistent* (active) if:
- `u` is black (`true`) and has at least one black neighbor, or
- `u` is white (`false`) and has no black neighbor.
Every inconsistent vertex independently flips its state with probability `1/2` (equivalently,
redraws its state uniformly from `{false, true}`), while every consistent vertex keeps its
state. Once no vertex is inconsistent, the black vertices form an MIS and the configuration
is absorbing (fixed forever).

Giakkoupis and Ziccardi conjectured that from every initial configuration on every `n`-vertex
graph `G`, this 2-state process stabilizes in `poly(log n)` rounds with high probability
(`1 - 1/n`; by the Markov property from arbitrary initial states, stabilizing w.p. `≥ 1/2`,
`≥ 1 - 1/n`, or `≥ 1 - n^{-γ}` in `poly(log n)` rounds are all equivalent up to a `log n`
factor).
-/

namespace DriveCurated.Batch229.SE978

/-- Binary vertex coloring (`true` = black / in candidate MIS, `false` = white). -/
abbrev MISState (n : ℕ) := Fin n → Bool

/-- A vertex `u` is inconsistent (active) in state `s` of `G` iff either `u` is black with a
    black neighbor, or `u` is white with no black neighbor. -/
def isActive {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (s : MISState n) (u : Fin n) : Bool :=
  if s u then
    decide (∃ v : Fin n, G.Adj u v ∧ s v = true)
  else
    decide (∀ v : Fin n, G.Adj u v → s v = false)

/-- A configuration `s` is a stabilized Maximal Independent Set iff no vertex is active. -/
def isStabilizedMIS {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (s : MISState n) : Bool :=
  decide (∀ u : Fin n, isActive G s u = false)

/-- One synchronous round of the 2-state self-stabilizing MIS process: every active vertex
    adopts its uniform coin flip `coins u`, while every consistent vertex retains `s u`. -/
def stepMIS {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (s : MISState n) (coins : Fin n → Bool) : MISState n :=
  fun u => if isActive G s u then coins u else s u

/-- State reached after `t` rounds (`t ≤ T`) using coin schedule `sched : Fin T → Fin n → Bool`. -/
def runMISAux {n T : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (s0 : MISState n) (sched : Fin T → Fin n → Bool) :
    (t : ℕ) → t ≤ T → MISState n
  | 0, _ => s0
  | t + 1, ht =>
      stepMIS G (runMISAux G s0 sched t (Nat.le_of_succ_le ht)) (sched ⟨t, ht⟩)

/-- State reached at round `T` under coin schedule `sched : Fin T → Fin n → Bool`. -/
def runMIS {n T : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (s0 : MISState n) (sched : Fin T → Fin n → Bool) : MISState n :=
  runMISAux G s0 sched T (le_refl T)

/-- Exact count of coin schedules in `Fin T → Fin n → Bool` (out of `2 ^ (T * n)` equally
    likely schedules) for which the 2-state MIS process has stabilized by round `T`. -/
def stabCount {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (s0 : MISState n) (T : ℕ) : ℕ :=
  (Finset.univ.filter (fun sched : Fin T → Fin n → Bool =>
    isStabilizedMIS G (runMIS G s0 sched) = true)).card

/-- **Open Problem SE978** (Giakkoupis & Ziccardi, PODC 2023, `arXiv:2301.05059v1`,
    Abstract & Section 1.1):
    There exist constants `c, k ≥ 1` such that for every `n ≥ 2`, every `n`-vertex simple
    graph `G`, and every initial binary state `s0`, after `T = c * (Nat.log 2 n + 1) ^ k`
    rounds the failure probability is at most `1 / n`, i.e.,
    `(2 ^ (T * n) - stabCount G s0 T) * n ≤ 2 ^ (T * n)`. -/
def TwoStateSelfStabilizingMISPolyLog : Prop :=
  ∃ c k : ℕ, 1 ≤ c ∧ 1 ≤ k ∧
    ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (s0 : MISState n),
      2 ≤ n →
      let T := c * (Nat.log 2 n + 1) ^ k
      (2 ^ (T * n) - stabCount G s0 T) * n ≤ 2 ^ (T * n)

/-- Sanity check 1: Stabilized MIS configurations are absorbing fixed points of `stepMIS`. -/
theorem sanity_isStabilizedMIS_fixed {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (s : MISState n) (coins : Fin n → Bool)
    (hs : isStabilizedMIS G s = true) :
    stepMIS G s coins = s := by
  have hall : ∀ u : Fin n, isActive G s u = false := by
    simpa [isStabilizedMIS] using hs
  funext u
  simp [stepMIS, hall u]

/-- Sanity check 2: `stabCount G s0 T` never exceeds the total schedule space `2 ^ (T * n)`. -/
theorem sanity_stabCount_le_total {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (s0 : MISState n) (T : ℕ) :
    stabCount G s0 T ≤ 2 ^ (T * n) := by
  have hle : stabCount G s0 T ≤ Fintype.card (Fin T → Fin n → Bool) :=
    Finset.card_le_univ _
  have hcard : Fintype.card (Fin T → Fin n → Bool) = 2 ^ (T * n) := by
    simp [Fintype.card_pi, Finset.prod_const, ← pow_mul, Nat.mul_comm]
  omega

/-- Sanity check 3: On `K_2` starting from `(true, true)`, exactly `2` of the `4` coin pairs
    stabilize in `T = 1` round. -/
theorem sanity_K2_one_round :
    stabCount (⊤ : SimpleGraph (Fin 2)) (fun _ => true) 1 = 2 := by
  decide

end DriveCurated.Batch229.SE978
