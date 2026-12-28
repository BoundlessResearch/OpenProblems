import Mathlib.Data.Nat.Notation

/-!
# TC1103: Radius-3 1D Binary Circular Cellular Automaton for the Parity Problem

Primary source:
  Heather Betel, Pedro P. B. de Oliveira, and Paola Flocchini,
  "On the Parity Problem in One-Dimensional Cellular Automata",
  arXiv:1208.2758v1 [cs.FL] (August 14, 2012), Abstract & Section 1.
  URL: https://arxiv.org/abs/1208.2758

Follow-up context:
  Barbara Wolnik, Anna Nenca, Pedro Paulo Balbi, and Bernard De Baets,
  "Cellular automata can really solve the parity problem",
  arXiv:2501.08684 (2025), proved correctness of a corrected radius-4 rule for all odd rings,
  leaving the radius-3 case open.
  URL: https://arxiv.org/abs/2501.08684

Verbatim open quote (Abstract of arXiv:1208.2758):
  "Whether or not there exists a radius 3 rule that solves the parity problem remains an open
  problem."

Formalization notes:
  - `Radius3CARule` models a local transition table `{0, 1}^7 → {0, 1}` of radius `r = 3`.
  - `stepCA3` applies `rule` synchronously with periodic wrap-around on `Fin n` (`n > 0`),
    avoiding natural-number subtraction underflow via `i.val + 3 * n - k`.
  - `convergesToUniform` requires reaching the homogeneous target configuration (`false` for even
    parity, `true` for odd parity) in finite time `T` and remaining fixed thereafter.
  - Sanity theorem `tc1103_sample_parity` checks the parity of `[true, false, false]` by `decide`,
    and `uniform_three_forces_homogeneous_fixed` (with `homogeneous_fixed_solves_one`) proves
    that uniform convergence at `n = 3` forces `rule` to fix both homogeneous neighborhoods
    `false^7` and `true^7`, so `n = 1` holds automatically.
-/

namespace DriveCurated.Batch211.TC1103

/-- A 1D binary circular cellular automaton rule of radius `r = 3` (neighborhood size
`2r + 1 = 7`, mapping 7 Boolean cells to the next center cell state). -/
abbrev Radius3CARule := Bool → Bool → Bool → Bool → Bool → Bool → Bool → Bool

/-- One synchronous global step of a radius-3 circular binary cellular automaton on a
ring of length `n` (with periodic wrap-around modulo `n`). -/
def stepCA3 {n : Nat} (hn : n > 0) (rule : Radius3CARule) (cfg : Fin n → Bool) : Fin n → Bool :=
  fun i =>
    let idxLeft (k : Nat) : Fin n := ⟨(i.val + 3 * n - k) % n, Nat.mod_lt _ hn⟩
    let idxRight (k : Nat) : Fin n := ⟨(i.val + k) % n, Nat.mod_lt _ hn⟩
    rule (cfg (idxLeft 3)) (cfg (idxLeft 2)) (cfg (idxLeft 1))
         (cfg i)
         (cfg (idxRight 1)) (cfg (idxRight 2)) (cfg (idxRight 3))

/-- Iterate a radius-3 cellular automaton for `t` synchronous steps. -/
def iterCA3 {n : Nat} (hn : n > 0) (rule : Radius3CARule) : Nat → (Fin n → Bool) → (Fin n → Bool)
  | 0, cfg => cfg
  | t + 1, cfg => iterCA3 hn rule t (stepCA3 hn rule cfg)

/-- Parity of the number of `true` cells in a circular binary configuration. -/
def configParity {n : Nat} (cfg : Fin n → Bool) : Bool :=
  (List.finRange n).foldl (fun acc i => xor acc (cfg i)) false

/-- A configuration is uniformly converged to Boolean value `target` at step `T` and all
subsequent steps. -/
def convergesToUniform {n : Nat} (hn : n > 0) (rule : Radius3CARule)
    (cfg : Fin n → Bool) (target : Bool) : Prop :=
  ∃ T : Nat, ∀ t ≥ T, ∀ i : Fin n, iterCA3 hn rule t cfg i = target

/--
**Open Problem (Betel, de Oliveira, and Flocchini, 2012, arXiv:1208.2758)**:
Does there exist a radius-3 one-dimensional binary circular cellular automaton rule that solves
the parity problem on every odd-sized ring `n = 2 * m + 3 ≥ 3` from every initial configuration?
-/
def Radius3CAParityProblem : Prop :=
  ∃ rule : Radius3CARule,
    ∀ (m : Nat),
      let n := 2 * m + 3
      ∀ cfg : Fin n → Bool,
        convergesToUniform (by omega) rule cfg (configParity cfg)

/-! ### Sanity Theorems -/

/-- Concrete 3-cell ring configuration `[true, false, false]`. -/
def sampleRing3 : Fin 3 → Bool := fun i => i.val == 0

/-- Sanity check 1: on the 3-cell ring `[true, false, false]`, the parity is `true`. -/
theorem tc1103_sample_parity : configParity sampleRing3 = true := by
  decide

private theorem configParity_const3 (b : Bool) :
    configParity (fun _ : Fin 3 => b) = b := by
  cases b <;> rfl

/-- Sanity check 2: uniform convergence on all `n = 3` configurations forces `rule` to map
the all-`false` 7-tuple to `false` and the all-`true` 7-tuple to `true`. -/
theorem uniform_three_forces_homogeneous_fixed (rule : Radius3CARule)
    (h : ∀ cfg : Fin 3 → Bool,
      convergesToUniform (Nat.zero_lt_succ 2) rule cfg (configParity cfg)) :
    rule false false false false false false false = false ∧
    rule true true true true true true true = true := by
  have hn : (3 : Nat) > 0 := Nat.zero_lt_succ 2
  have hFalse := h (fun _ => false)
  rw [configParity_const3 false] at hFalse
  have hTrue := h (fun _ => true)
  rw [configParity_const3 true] at hTrue
  rcases hFalse with ⟨T0, hT0⟩
  rcases hTrue with ⟨T1, hT1⟩
  let T := max T0 T1
  have h0 : rule false false false false false false false = false := by
    cases hr : rule false false false false false false false
    · rfl
    · exfalso
      have hstep : stepCA3 hn rule (fun _ => false) = (fun _ => true) := by
        funext i
        exact hr
      have hiter : iterCA3 hn rule (T + 1) (fun _ => false) =
          iterCA3 hn rule T (fun _ => true) := by
        dsimp only [iterCA3]
        rw [hstep]
      have hf := hT0 (T + 1) (Nat.le_trans (Nat.le_max_left T0 T1) (Nat.le_succ T)) ⟨0, hn⟩
      have ht := hT1 T (Nat.le_max_right T0 T1) ⟨0, hn⟩
      rw [hiter, ht] at hf
      cases hf
  have h1 : rule true true true true true true true = true := by
    cases hr : rule true true true true true true true
    · exfalso
      have hstep : stepCA3 hn rule (fun _ => true) = (fun _ => false) := by
        funext i
        exact hr
      have hiter : iterCA3 hn rule (T + 1) (fun _ => true) =
          iterCA3 hn rule T (fun _ => false) := by
        dsimp only [iterCA3]
        rw [hstep]
      have ht := hT1 (T + 1) (Nat.le_trans (Nat.le_max_right T0 T1) (Nat.le_succ T)) ⟨0, hn⟩
      have hf := hT0 T (Nat.le_max_left T0 T1) ⟨0, hn⟩
      rw [hiter, hf] at ht
      cases ht
    · rfl
  exact ⟨h0, h1⟩

/-- Sanity check 3: fixing the homogeneous neighborhoods `false^7` and `true^7` automatically
solves the `n = 1` ring for every initial configuration. -/
theorem homogeneous_fixed_solves_one (rule : Radius3CARule)
    (h0 : rule false false false false false false false = false)
    (h1 : rule true true true true true true true = true)
    (cfg : Fin 1 → Bool) :
    convergesToUniform (Nat.zero_lt_succ 0) rule cfg (configParity cfg) := by
  have hn1 : (1 : Nat) > 0 := Nat.zero_lt_succ 0
  have hconst : ∀ b : Bool, cfg = (fun _ => b) →
      rule b b b b b b b = b →
      ∀ t : Nat, iterCA3 hn1 rule t cfg = cfg := by
    intro b hcfg hrule t
    subst hcfg
    induction t with
    | zero => rfl
    | succ t ih =>
        dsimp only [iterCA3]
        have hstep : stepCA3 hn1 rule (fun _ => b) = (fun _ => b) := by
          funext i
          exact hrule
        rw [hstep, ih]
  have hpar : configParity cfg = cfg ⟨0, hn1⟩ := by
    cases hc : cfg ⟨0, hn1⟩
    · have hcfg : cfg = (fun _ => false) := by
        funext i
        have hi : i = ⟨0, hn1⟩ := Fin.ext (by omega)
        rw [hi, hc]
      subst hcfg
      rfl
    · have hcfg : cfg = (fun _ => true) := by
        funext i
        have hi : i = ⟨0, hn1⟩ := Fin.ext (by omega)
        rw [hi, hc]
      subst hcfg
      rfl
  refine ⟨0, fun t _ i => ?_⟩
  have hi : i = ⟨0, hn1⟩ := Fin.ext (by omega)
  rw [hi, hpar]
  cases hc : cfg ⟨0, hn1⟩
  · have hcfg : cfg = (fun _ => false) := by
      funext j
      have hj : j = ⟨0, hn1⟩ := Fin.ext (by omega)
      rw [hj, hc]
    rw [hconst false hcfg h0 t]
    exact hc
  · have hcfg : cfg = (fun _ => true) := by
      funext j
      have hj : j = ⟨0, hn1⟩ := Fin.ext (by omega)
      rw [hj, hc]
    rw [hconst true hcfg h1 t]
    exact hc

end DriveCurated.Batch211.TC1103
