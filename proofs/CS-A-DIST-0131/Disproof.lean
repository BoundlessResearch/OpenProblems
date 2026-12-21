import Boundless.Problems.Curated.SelfStabilizingUniversalADN

namespace Boundless.Problems.Curated.SelfStabilizingUniversalADN

/-- The static complete graph `K5` on 5 agents, viewed as a 1-interval-connected dynamic network. -/
private def K5 : DynamicNetwork 5 where
  adj := fun _ u v => decide (u ≠ v)
  symm := fun _ u v => by simp [ne_comm]
  irrefl := fun _ v => by simp

/-- `K5` is 1-interval-connected at every round (every pair of distinct vertices has a length-1 path). -/
private theorem K5_connected :
    ∀ r : ℕ, ∀ u v : Fin 5, u ≠ v →
      ∃ k ≤ 5, ∃ path : Fin (k + 1) → Fin 5,
        path ⟨0, by omega⟩ = u ∧ path ⟨k, by omega⟩ = v ∧
        ∀ j : Fin k, K5.adj r (path ⟨j.val, by omega⟩) (path ⟨j.val + 1, by omega⟩) = true := by
  intro r u v huv
  refine ⟨1, by decide, fun i => if i.val = 0 then u else v, rfl, rfl, ?_⟩
  intro j
  simp [K5, huv]

/-- Input assignment `[0, 0, 0, 1, 1]` on `Fin 5` (three 0s, two 1s; exact majority is `0`). -/
private def inp1 : Fin 5 → Fin 2 :=
  fun v => if v.val < 3 then ⟨0, by decide⟩ else ⟨1, by decide⟩

/-- Input assignment `[0, 0, 1, 1, 1]` on `Fin 5` (two 0s, three 1s; exact majority is `1`). -/
private def inp2 : Fin 5 → Fin 2 :=
  fun v => if v.val < 2 then ⟨0, by decide⟩ else ⟨1, by decide⟩

private theorem maj_inp1 :
    (fun hist : Fin 2 → ℕ =>
      if hist ⟨1, by decide⟩ ≥ hist ⟨0, by decide⟩ then (⟨1, by decide⟩ : Fin 2) else ⟨0, by decide⟩)
    (fun x => (Finset.univ.filter (fun u : Fin 5 => inp1 u = x)).card) = ⟨0, by decide⟩ := by
  decide

private theorem maj_inp2 :
    (fun hist : Fin 2 → ℕ =>
      if hist ⟨1, by decide⟩ ≥ hist ⟨0, by decide⟩ then (⟨1, by decide⟩ : Fin 2) else ⟨0, by decide⟩)
    (fun x => (Finset.univ.filter (fun u : Fin 5 => inp2 u = x)).card) = ⟨1, by decide⟩ := by
  decide

private theorem inp1_has_two_zeros :
    ∀ v : Fin 5, ∃ u : Fin 5, u ≠ v ∧ inp1 u = ⟨0, by decide⟩ := by
  decide

private theorem inp1_has_two_ones :
    ∀ v : Fin 5, ∃ w : Fin 5, w ≠ v ∧ inp1 w = ⟨1, by decide⟩ := by
  decide

private theorem inp2_has_two_zeros :
    ∀ v : Fin 5, ∃ u : Fin 5, u ≠ v ∧ inp2 u = ⟨0, by decide⟩ := by
  decide

private theorem inp2_has_two_ones :
    ∀ v : Fin 5, ∃ w : Fin 5, w ≠ v ∧ inp2 w = ⟨1, by decide⟩ := by
  decide

/-- The shared two-state trajectory `(a_r, b_r)` followed by all 0-input and 1-input agents
on `K5` whenever both inputs appear at least twice and all agents start from `s0`. -/
private def pairRun {S : ℕ} (A : FiniteStateADNAlg S 2 2) (s0 : Fin S) : ℕ → Fin S × Fin S
  | 0 => (s0, s0)
  | r + 1 =>
      let ab := pairRun A s0 r
      let box : Finset (Fin S) := {ab.1, ab.2}
      (A.trans ⟨0, by decide⟩ ab.1 box, A.trans ⟨1, by decide⟩ ab.2 box)

/-- On `K5`, if at least two vertices hold input `0` and at least two hold input `1`, and every
`0`-agent is in state `a` while every `1`-agent is in state `b`, then every agent's received
set of neighbour states is identically `{a, b}`. -/
private theorem inbox_eq_pair {S : ℕ} (inp : Fin 5 → Fin 2)
    (h0 : ∀ v : Fin 5, ∃ u : Fin 5, u ≠ v ∧ inp u = ⟨0, by decide⟩)
    (h1 : ∀ v : Fin 5, ∃ w : Fin 5, w ≠ v ∧ inp w = ⟨1, by decide⟩)
    (a b : Fin S) (r : ℕ) (v : Fin 5) :
    (Finset.univ.filter (fun u : Fin 5 => K5.adj r u v = true)).image
      (fun u => if inp u = ⟨0, by decide⟩ then a else b) = {a, b} := by
  ext s
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨u, _, rfl⟩
    by_cases hu : inp u = ⟨0, by decide⟩
    · left; simp [hu]
    · right; simp only [hu, ↓reduceIte]
  · rintro (rfl | rfl)
    · rcases h0 v with ⟨u, huv, hu0⟩
      exact ⟨u, by simp [K5, huv], by simp [hu0]⟩
    · rcases h1 v with ⟨w, hwv, hw1⟩
      have hw0 : inp w ≠ ⟨0, by decide⟩ := by rw [hw1]; decide
      exact ⟨w, by simp [K5, hwv], by simp only [hw0, ↓reduceIte]⟩

/-- Inductive characterization: on `K5` from uniform initial state `s0`, every 0-agent is in state
`(pairRun A s0 r).1` and every 1-agent is in state `(pairRun A s0 r).2` at every round `r`. -/
private theorem runFrom_eq_pairRun {S : ℕ} (A : FiniteStateADNAlg S 2 2) (s0 : Fin S)
    (inp : Fin 5 → Fin 2)
    (h0 : ∀ v : Fin 5, ∃ u : Fin 5, u ≠ v ∧ inp u = ⟨0, by decide⟩)
    (h1 : ∀ v : Fin 5, ∃ w : Fin 5, w ≠ v ∧ inp w = ⟨1, by decide⟩) :
    ∀ (r : ℕ) (v : Fin 5),
      runFrom A K5 inp (fun _ => s0) r v =
        if inp v = ⟨0, by decide⟩ then (pairRun A s0 r).1 else (pairRun A s0 r).2 := by
  intro r
  induction r with
  | zero =>
      intro v
      simp [runFrom, pairRun]
  | succ r ih =>
      intro v
      simp only [runFrom]
      have hprev : runFrom A K5 inp (fun _ => s0) r =
          fun u => if inp u = ⟨0, by decide⟩ then (pairRun A s0 r).1 else (pairRun A s0 r).2 :=
        funext ih
      rw [hprev, inbox_eq_pair inp h0 h1 (pairRun A s0 r).1 (pairRun A s0 r).2 r v]
      by_cases hv : inp v = ⟨0, by decide⟩
      · simp [pairRun, hv]
      · have hv1 : inp v = ⟨1, by decide⟩ := by
          match h : inp v with
          | ⟨0, _⟩ => exact absurd h hv
          | ⟨1, _⟩ => rfl
        simp [pairRun, hv1]

/-- Complete disproof of `Goal` for `CS-A-DIST-0131`: no finite-state set-broadcast ADN algorithm
can compute exact binary majority on 1-interval-connected anonymous dynamic networks, as witnessed
by `K5` with inputs `[0,0,0,1,1]` vs `[0,0,1,1,1]` from the same uniform initial state. -/
theorem goal_false : ¬ Goal := by
  rintro ⟨S, A, hS, hcomp⟩
  let s0 : Fin S := ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hS⟩
  rcases hcomp 5 K5 inp1 (fun _ => s0) (by decide) K5_connected with ⟨R1, hR1⟩
  rcases hcomp 5 K5 inp2 (fun _ => s0) (by decide) K5_connected with ⟨R2, hR2⟩
  let r : ℕ := max R1 R2
  have hr1 : r ≥ R1 := le_max_left R1 R2
  have hr2 : r ≥ R2 := le_max_right R1 R2
  let v0 : Fin 5 := ⟨0, by decide⟩
  have hout1 : A.output (runFrom A K5 inp1 (fun _ => s0) r v0) = ⟨0, by decide⟩ := by
    rw [hR1 r hr1 v0]
    exact maj_inp1
  have hout2 : A.output (runFrom A K5 inp2 (fun _ => s0) r v0) = ⟨1, by decide⟩ := by
    rw [hR2 r hr2 v0]
    exact maj_inp2
  have hstate1 : runFrom A K5 inp1 (fun _ => s0) r v0 = (pairRun A s0 r).1 := by
    rw [runFrom_eq_pairRun A s0 inp1 inp1_has_two_zeros inp1_has_two_ones r v0]
    simp [v0, inp1]
  have hstate2 : runFrom A K5 inp2 (fun _ => s0) r v0 = (pairRun A s0 r).1 := by
    rw [runFrom_eq_pairRun A s0 inp2 inp2_has_two_zeros inp2_has_two_ones r v0]
    simp [v0, inp2]
  rw [hstate1] at hout1
  rw [hstate2] at hout2
  have h01 : (⟨0, by decide⟩ : Fin 2) = ⟨1, by decide⟩ := hout1.symm.trans hout2
  exact absurd h01 (by decide)

end Boundless.Problems.Curated.SelfStabilizingUniversalADN

theorem BR.solution : ¬ (Boundless.Problems.Curated.SelfStabilizingUniversalADN.Goal) :=
  Boundless.Problems.Curated.SelfStabilizingUniversalADN.goal_false
