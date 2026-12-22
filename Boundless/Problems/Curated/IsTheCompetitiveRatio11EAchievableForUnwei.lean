/-
Boundless Curated (literature; Curated Formal Open Problems (Drive), B138db-TC814): is the
competitive ratio 1 − 1/e achievable for unweighted online matching with arbitrary stochastic
rewards?

Source: Udwani, "Online Matching with Arbitrary Stochastic Rewards" (arXiv:2611.03598v1, Nov 2026),
Sec. 6: "The best competitive ratio for OMSR with arbitrary probabilities is not known, with or
without weights. ... Is 1 − 1/e achievable, with or without weights?" Udwani's Perturbed Greedy is
0.591-competitive (unweighted) and 0.531-competitive (vertex-weighted) against the adaptive
offline benchmark; no upper bound below 1 − 1/e is known in the unweighted case.

What `Goal` states (the "achievable" side, unweighted): there is a randomised online policy whose
expected number of successful matches is, on every instance, at least `(1 − 1/e)` times the
expected reward of every adaptive offline policy.

Model:
* An instance has `m ≥ 1` offline resources (unit capacity), `T ≥ 1` arrivals and success
  probabilities `p_{t,i} ∈ [0, 1]` (probability 0 = no edge).
* Online: when arrival `t` comes, its probabilities are revealed; the policy chooses (possibly at
  random) to skip or to probe one currently available resource `i`; with probability `p_{t,i}`
  the match succeeds (reward 1, `i` becomes unavailable), otherwise `i` stays available. The
  policy sees the probabilities of arrivals `0..t`, the history of its choices and outcomes and
  the availability mask, but neither later arrivals nor `T`. Randomisation is behavioural
  (finite-support distributions at every decision), which by Kuhn's theorem covers all
  randomised online algorithms.
* Adaptive offline benchmark (as in the source: it knows all success probabilities and can probe
  each arrival at most once, in any order, adapting to realised outcomes): a policy that, given
  the availability mask and the set of unprobed arrivals, stops or probes an unprobed arrival
  with an available resource. Deterministic Markov policies suffice, since the state
  (available resources, unprobed arrivals) is a sufficient statistic and the horizon is finite.
-/
import Mathlib.Analysis.Complex.Exponential

namespace Boundless.Problems.Curated.OmsrOneMinusInvE

/-- An unweighted OMSR instance. -/
structure Instance where
  m : Nat
  T : Nat
  hm : 0 < m
  hT : 0 < T
  prob : Fin T → Fin m → ℝ
  prob_nonneg : ∀ t i, 0 ≤ prob t i
  prob_le_one : ∀ t i, prob t i ≤ 1

/-- A finite-support distribution over "skip" (`none`) and "probe `i`", only available `i`. -/
structure ChoiceDist (m : Nat) (avail : Fin m → Bool) where
  support : List (ℝ × Option (Fin m))
  weights_nonneg : ∀ x ∈ support, 0 ≤ x.1
  weights_sum_one : (support.map Prod.fst).sum = 1
  valid : ∀ x ∈ support, ∀ i, x.2 = some i → avail i = true

/-- An online policy: from `m`, the current index `t`, the probabilities of arrivals `0..t`, the
    history (choice, success) and the availability mask, a distribution over choices. -/
abbrev OnlinePolicy :=
  (m : Nat) → (t : Nat) → (Fin (t + 1) → Fin m → ℝ) → List (Option (Fin m) × Bool) →
    (avail : Fin m → Bool) → ChoiceDist m avail

/-- Remove resource `i`. -/
def markUsed {m : Nat} (avail : Fin m → Bool) (i : Fin m) : Fin m → Bool :=
  fun j => if j = i then false else avail j

/-- Expected reward of the online policy from arrival `t` on (`rem` arrivals left). -/
noncomputable def onlineFrom (pol : OnlinePolicy) (I : Instance) :
    (rem t : Nat) → t + rem = I.T → List (Option (Fin I.m) × Bool) → (Fin I.m → Bool) → ℝ
  | 0, _, _, _, _ => 0
  | rem + 1, t, ht, hist, avail =>
    let d := pol I.m t (fun s => I.prob ⟨s.val, by omega⟩) hist avail
    let ht' : (t + 1) + rem = I.T := by omega
    (d.support.map fun x =>
      match x.2 with
      | none => x.1 * onlineFrom pol I rem (t + 1) ht' ((none, false) :: hist) avail
      | some i =>
        let p := I.prob ⟨t, by omega⟩ i
        x.1 * (p * (1 + onlineFrom pol I rem (t + 1) ht' ((some i, true) :: hist) (markUsed avail i)) +
          (1 - p) * onlineFrom pol I rem (t + 1) ht' ((some i, false) :: hist) avail)).sum

/-- Expected reward of the online policy. -/
noncomputable def onlineValue (pol : OnlinePolicy) (I : Instance) : ℝ :=
  onlineFrom pol I I.T 0 (Nat.zero_add _) [] fun _ => true

/-- A deterministic Markov offline policy: stop, or probe unprobed arrival `t` with available `i`. -/
structure OfflinePolicy (m T : Nat) where
  choose : (Fin m → Bool) → (Fin T → Bool) → Option (Fin T × Fin m)
  valid : ∀ avail unprobed t i, choose avail unprobed = some (t, i) →
    avail i = true ∧ unprobed t = true

/-- Mark arrival `t` as probed. -/
def markProbed {T : Nat} (unprobed : Fin T → Bool) (t : Fin T) : Fin T → Bool :=
  fun s => if s = t then false else unprobed s

/-- Expected reward of an offline policy with at most `k` probes left. -/
noncomputable def offlineSteps {m T : Nat} (off : OfflinePolicy m T) (prob : Fin T → Fin m → ℝ) :
    Nat → (Fin m → Bool) → (Fin T → Bool) → ℝ
  | 0, _, _ => 0
  | k + 1, avail, unprobed =>
    match off.choose avail unprobed with
    | none => 0
    | some (t, i) =>
      prob t i * (1 + offlineSteps off prob k (markUsed avail i) (markProbed unprobed t)) +
        (1 - prob t i) * offlineSteps off prob k avail (markProbed unprobed t)

/-- Expected reward of an offline policy (at most `T` probes are possible). -/
noncomputable def offlineValue (I : Instance) (off : OfflinePolicy I.m I.T) : ℝ :=
  offlineSteps off I.prob I.T (fun _ => true) (fun _ => true)

/-- Some online policy is `(1 − 1/e)`-competitive against every adaptive offline policy. -/
def Goal : Prop :=
  ∃ pol : OnlinePolicy, ∀ (I : Instance) (off : OfflinePolicy I.m I.T),
    onlineValue pol I ≥ (1 - Real.exp (-1)) * offlineValue I off

end Boundless.Problems.Curated.OmsrOneMinusInvE
