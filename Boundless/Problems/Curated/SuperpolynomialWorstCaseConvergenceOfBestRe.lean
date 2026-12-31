/-!
# TC1361: Superpolynomial Worst-Case Convergence of Best-Response Local Search Proportional Approval Voting (ls-PAV)

Source: Sonja Kraiczy and Edith Elkind, "A Lower Bound for Local Search Proportional
Approval Voting", 32nd Annual European Symposium on Algorithms (ESA 2024), LIPIcs Vol. 308,
Article 82, pp. 82:1-82:15 (arXiv:2408.02300).

Open problem (Section 1, p. 82:4): Can the best-response variant of local search
Proportional Approval Voting (ls-PAV) take superpolynomially many steps in the election
size `(n + m)`?
-/

namespace Boundless.Problems.Curated.TC1361

/-- A multiwinner approval election with `n` voters, `m` candidates, target committee
    size `k`, and voter approval predicate `approves : Fin n -> Fin m -> Bool`. -/
structure ApprovalElection where
  n : Nat
  m : Nat
  k : Nat
  k_le_m : k <= m
  k_pos : k > 0
  approves : Fin n -> Fin m -> Bool

/-- Number of selected candidates in a committee `W : Fin m -> Bool`. -/
def committeeSize (m : Nat) (W : Fin m -> Bool) : Nat :=
  ((List.finRange m).filter fun c => W c).length

/-- Number of approved candidates for voter `v` in committee `W`. -/
def voterApprovedCount (E : ApprovalElection) (W : Fin E.m -> Bool) (v : Fin E.n) : Nat :=
  ((List.finRange E.m).filter fun c => W c && E.approves v c).length

/-- Factorial `k!`, used to clear denominators in harmonic numbers `H(t) = sum_{j=1}^t 1/j`. -/
def fact : Nat -> Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

/-- Exact integer-scaled `k!`-multiplied harmonic number `H(t) * k!`.
    For any `t <= k`, every denominator `j + 1` divides `k!`, so this preserves
    the exact rational PAV score ordering across all committees of size `k`. -/
def scaledHarmonic (k t : Nat) : Nat :=
  ((List.range t).map fun j => fact k / (j + 1)).foldl (· + ·) 0

/-- Exact `k!`-scaled PAV welfare score of committee `W` in election `E`. -/
def scaledPAVScore (E : ApprovalElection) (W : Fin E.m -> Bool) : Nat :=
  ((List.finRange E.n).map fun v => scaledHarmonic E.k (voterApprovedCount E W v)).foldl (· + ·) 0

/-- Committee obtained by swapping candidate `a` out and candidate `b` in. -/
def swapCand {m : Nat} (W : Fin m -> Bool) (a b : Fin m) : Fin m -> Bool :=
  fun c => if c = a then false else if c = b then true else W c

/-- A swap `(a, b)` is a strict best-response swap from `W` if `a` is in `W`, `b` is not in `W`,
    it strictly increases the PAV score, and no other valid swap achieves a strictly higher score. -/
def isBestResponseSwap (E : ApprovalElection) (W : Fin E.m -> Bool) (a b : Fin E.m) : Prop :=
  W a = true ∧ W b = false ∧
  scaledPAVScore E (swapCand W a b) > scaledPAVScore E W ∧
  ∀ a' b' : Fin E.m, W a' = true -> W b' = false ->
    scaledPAVScore E (swapCand W a' b') <= scaledPAVScore E (swapCand W a b)

/-- A valid best-response `ls-PAV` trajectory of length `L` is a sequence of committees
    `seq 0, ..., seq L` starting at a committee of size `E.k` where every consecutive
    transition is a strict best-response swap. -/
def isBestResponseTrajectory (E : ApprovalElection) (L : Nat) (seq : Nat -> Fin E.m -> Bool) : Prop :=
  committeeSize E.m (seq 0) = E.k ∧
  ∀ t, t < L -> ∃ a b : Fin E.m, isBestResponseSwap E (seq t) a b ∧ seq (t + 1) = swapCand (seq t) a b

/-- **TC1361 (Open Problem, ESA 2024, Sonja Kraiczy and Edith Elkind)**:
    Can the best-response variant of local search Proportional Approval Voting (`ls-PAV`)
    take superpolynomially many steps in the election size `(n + m)`? -/
def tc1361_best_response_ls_pav_superpoly_open : Prop :=
  ∀ (C d : Nat), C > 0 -> d > 0 ->
    ∃ (E : ApprovalElection) (L : Nat) (seq : Nat -> Fin E.m -> Bool),
      isBestResponseTrajectory E L seq ∧
      L > C * ((E.n + E.m + 1) ^ d)

/-- Non-vacuity witness for `TC1361`: on a 1-voter, 2-candidate, `k = 1` election where
    voter 0 approves only candidate 1, swapping candidate 0 for candidate 1 is a 1-step
    best-response trajectory. -/
theorem tc1361_sanity_witness :
    ∃ (E : ApprovalElection) (seq : Nat -> Fin E.m -> Bool),
      isBestResponseTrajectory E 1 seq := by
  let E : ApprovalElection := {
    n := 1
    m := 2
    k := 1
    k_le_m := by decide
    k_pos := by decide
    approves := fun _ c => decide (c.val = 1)
  }
  let w0 : Fin 2 -> Bool := fun c => decide (c.val = 0)
  let w1 : Fin 2 -> Bool := fun c => decide (c.val = 1)
  let seq : Nat -> Fin 2 -> Bool := fun t => if t = 0 then w0 else w1
  refine ⟨E, seq, by decide, ?_⟩
  intro t ht
  have ht0 : t = 0 := Nat.lt_one_iff.mp ht
  subst ht0
  refine ⟨⟨0, by decide⟩, ⟨1, by decide⟩, ⟨by decide, by decide, by decide, ?_⟩, ?_⟩
  · intro a' b' ha' hb'
    have ha0 : a' = ⟨0, by decide⟩ := by
      cases a' with | mk v hv =>
        match v with
        | 0 => rfl
        | 1 => simp [seq, w0] at ha'
    have hb1 : b' = ⟨1, by decide⟩ := by
      cases b' with | mk v hv =>
        match v with
        | 0 => simp [seq, w0] at hb'
        | 1 => rfl
    subst ha0; subst hb1
    exact Nat.le_refl _
  · funext c
    cases c with | mk v hv =>
      match v with
      | 0 => rfl
      | 1 => rfl

end Boundless.Problems.Curated.TC1361
