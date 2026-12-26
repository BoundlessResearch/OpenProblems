import Boundless.Problems.Curated.FiniteModalMetaproblemUndecidable

namespace CSFLOG0123Proof

open Boundless.Problems.Curated.FiniteModalMetaproblemUndecidable
open Nat.Partrec (Code)

/-!
### Section 1: Register programs and primitive recursive compilation of `Nat.Partrec.Code`

An instruction `(op, r, a, b) : ℕ × ℕ × ℕ × ℕ` represents:
- `op = 0`: increment register `r` and jump to `a`;
- `op = 1`: if register `r = 0` jump to `a`, else decrement register `r` and jump to `b`.
A program exits when `pc = P.length`.
-/

abbrev RInstr := ℕ × ℕ × ℕ × ℕ
abbrev RegProg := List RInstr

def mkInc (r next : ℕ) : RInstr := (0, r, next, 0)
def mkDec (r zNext nzNext : ℕ) : RInstr := (1, r, zNext, nzNext)

def shiftPC (k : ℕ) (P : RegProg) : RegProg :=
  P.map fun i => (i.1, i.2.1, i.2.2.1 + k, i.2.2.2 + k)

def shiftReg (k : ℕ) (P : RegProg) : RegProg :=
  P.map fun i => (i.1, i.2.1 + k, i.2.2.1, i.2.2.2)

def seqProg (P Q : RegProg) : RegProg :=
  P ++ shiftPC P.length Q

def seqList : List RegProg → RegProg
  | [] => []
  | P :: Ps => seqProg P (seqList Ps)

def WFProg (P : RegProg) : Prop :=
  ∀ i ∈ P,
    (i.1 = 0 ∧ i.2.2.1 ≤ P.length) ∨
    (i.1 = 1 ∧ i.2.2.1 ≤ P.length ∧ i.2.2.2 ≤ P.length)

def maxReg (P : RegProg) : ℕ :=
  P.foldl (fun acc i => max acc (i.2.1 + 1)) 1

def updReg (regs : ℕ → ℕ) (r v : ℕ) : ℕ → ℕ :=
  fun j => if j = r then v else regs j

def stepReg (P : RegProg) (pc : ℕ) (regs : ℕ → ℕ) : Option (ℕ × (ℕ → ℕ)) :=
  match P[pc]? with
  | none => none
  | some (0, r, next, _) => some (next, updReg regs r (regs r + 1))
  | some (1, r, zNext, nzNext) =>
      if regs r = 0 then some (zNext, regs)
      else some (nzNext, updReg regs r (regs r - 1))
  | some _ => none

/-- `RegSteps P k pc₁ r₁ pc₂ r₂`: program `P` steps from `(pc₁, r₁)` to `(pc₂, r₂)` in `k` steps. -/
inductive RegSteps (P : RegProg) : ℕ → ℕ → (ℕ → ℕ) → ℕ → (ℕ → ℕ) → Prop where
  | refl (pc r) : RegSteps P 0 pc r pc r
  | step {k pc pc' pc₂ r r' r₂} :
      stepReg P pc r = some (pc', r') →
      RegSteps P k pc' r' pc₂ r₂ →
      RegSteps P (k + 1) pc r pc₂ r₂

def RegHalts (P : RegProg) (r₁ r₂ : ℕ → ℕ) : Prop :=
  ∃ k, RegSteps P k 0 r₁ P.length r₂

/-! #### Basic lemmas on `WFProg`, `RegSteps`, `seqProg`, `shiftReg` -/

private theorem shiftPC_length (k : ℕ) (P : RegProg) : (shiftPC k P).length = P.length := by
  simp [shiftPC]

private theorem shiftReg_length (k : ℕ) (P : RegProg) : (shiftReg k P).length = P.length := by
  simp [shiftReg]

private theorem seqProg_length (P Q : RegProg) : (seqProg P Q).length = P.length + Q.length := by
  simp [seqProg, shiftPC]

private theorem wf_nil : WFProg [] := by
  intro i hi; cases hi

private theorem wf_shiftReg (k : ℕ) {P : RegProg} (hP : WFProg P) : WFProg (shiftReg k P) := by
  intro i hi
  simp only [shiftReg, List.mem_map] at hi
  rcases hi with ⟨j, hj, rfl⟩
  simpa [shiftReg_length] using hP j hj

private theorem wf_seqProg {P Q : RegProg} (hP : WFProg P) (hQ : WFProg Q) :
    WFProg (seqProg P Q) := by
  intro i hi
  simp only [seqProg, List.mem_append, shiftPC, List.mem_map] at hi
  rw [seqProg_length]
  rcases hi with h1 | ⟨j, hj, rfl⟩
  · rcases hP i h1 with ⟨h0, hle⟩ | ⟨h1', hle1, hle2⟩
    · exact Or.inl ⟨h0, by omega⟩
    · exact Or.inr ⟨h1', by omega, by omega⟩
  · rcases hQ j hj with ⟨h0, hle⟩ | ⟨h1', hle1, hle2⟩
    · exact Or.inl ⟨h0, by dsimp only; omega⟩
    · exact Or.inr ⟨h1', by dsimp only; omega, by dsimp only; omega⟩

private theorem wf_seqList : ∀ {Ps : List RegProg}, (∀ P ∈ Ps, WFProg P) → WFProg (seqList Ps)
  | [], _ => wf_nil
  | P :: _, h =>
      wf_seqProg (h P (List.mem_cons_self ..))
        (wf_seqList (fun Q hQ => h Q (List.mem_cons_of_mem _ hQ)))

private theorem regSteps_trans {P : RegProg} {k₁ k₂ pc₁ pc₂ pc₃ r₁ r₂ r₃}
    (h1 : RegSteps P k₁ pc₁ r₁ pc₂ r₂) (h2 : RegSteps P k₂ pc₂ r₂ pc₃ r₃) :
    RegSteps P (k₁ + k₂) pc₁ r₁ pc₃ r₃ := by
  induction h1 with
  | refl => simpa using h2
  | step hs _ ih =>
      rw [Nat.succ_add]
      exact RegSteps.step hs (ih h2)

private theorem stepReg_none_of_ge {P : RegProg} {pc : ℕ} {r : ℕ → ℕ} (h : P.length ≤ pc) :
    stepReg P pc r = none := by
  simp [stepReg, List.getElem?_eq_none h]

private theorem stepReg_le_of_wf {P : RegProg} (hP : WFProg P) {pc pc' : ℕ} {r r' : ℕ → ℕ}
    (hs : stepReg P pc r = some (pc', r')) : pc < P.length ∧ pc' ≤ P.length := by
  unfold stepReg at hs
  cases hget : P[pc]? with
  | none => rw [hget] at hs; cases hs
  | some instr =>
      rw [hget] at hs
      have hlt : pc < P.length := by
        by_contra hge
        rw [List.getElem?_eq_none (by omega)] at hget
        cases hget
      have hmem : instr ∈ P := List.mem_of_getElem? hget
      rcases instr with ⟨op, reg, a, b⟩
      rcases hP (op, reg, a, b) hmem with ⟨h0, ha⟩ | ⟨h1, ha, hb⟩
      · subst h0
        simp only [Option.some.injEq, Prod.mk.injEq] at hs
        exact ⟨hlt, by rw [← hs.1]; exact ha⟩
      · subst h1
        dsimp only at ha hb
        by_cases h0 : r reg = 0
        · simp only [h0, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hs
          exact ⟨hlt, by rw [← hs.1]; exact ha⟩
        · simp only [h0, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hs
          exact ⟨hlt, by rw [← hs.1]; exact hb⟩

private theorem regSteps_det {P : RegProg} {k₁ k₂ pc pc₁ pc₂ r r₁ r₂}
    (h1 : RegSteps P k₁ pc r pc₁ r₁) (h2 : RegSteps P k₂ pc r pc₂ r₂)
    (he1 : P.length ≤ pc₁) (he2 : P.length ≤ pc₂) :
    k₁ = k₂ ∧ pc₁ = pc₂ ∧ r₁ = r₂ := by
  induction h1 generalizing k₂ with
  | refl pc r =>
      cases h2 with
      | refl => exact ⟨rfl, rfl, rfl⟩
      | step hs _ => rw [stepReg_none_of_ge he1] at hs; cases hs
  | step hs _ ih =>
      cases h2 with
      | refl => rw [stepReg_none_of_ge he2] at hs; cases hs
      | step hs2 h2' =>
          rw [hs] at hs2
          injection hs2 with hpair
          injection hpair with hpc hr
          subst hpc; subst hr
          rcases ih h2' he1 with ⟨hk, hpc', hr'⟩
          exact ⟨congrArg Nat.succ hk, hpc', hr'⟩

private theorem regSteps_congr_regs {P : RegProg} {k pc₁ pc₂ r₁ r₁' r₂}
    (h : RegSteps P k pc₁ r₁ pc₂ r₂) (heq : ∀ j, r₁ j = r₁' j) :
    ∃ r₂', RegSteps P k pc₁ r₁' pc₂ r₂' ∧ ∀ j, r₂ j = r₂' j := by
  have hfun : r₁ = r₁' := funext heq
  subst hfun
  exact ⟨r₂, h, fun _ => rfl⟩

private theorem regSteps_ne_inv {P : RegProg} {s pc₁ pc₂ : ℕ} {r₁ r₂ : ℕ → ℕ}
    (h : RegSteps P s pc₁ r₁ pc₂ r₂) (hne : pc₁ ≠ pc₂) :
    ∃ s' pc' r', s = s' + 1 ∧ stepReg P pc₁ r₁ = some (pc', r') ∧ RegSteps P s' pc' r' pc₂ r₂ := by
  cases h with
  | refl => exact (hne rfl).elim
  | step hs hrest => exact ⟨_, _, _, rfl, hs, hrest⟩

private theorem stepReg_left_append {P Q : RegProg} {pc : ℕ} {r : ℕ → ℕ} (hlt : pc < P.length) :
    stepReg (P ++ Q) pc r = stepReg P pc r := by
  simp [stepReg, List.getElem?_append_left hlt]

private theorem regSteps_split_prefix {P Q : RegProg} (hP : WFProg P) {s pc₁ pcE : ℕ} {r₁ rE : ℕ → ℕ}
    (h : RegSteps (P ++ Q) s pc₁ r₁ pcE rE) (hle : pc₁ ≤ P.length) (hltE : P.length < pcE) :
    ∃ s1 s2 rMid, s1 + s2 = s ∧ RegSteps P s1 pc₁ r₁ P.length rMid ∧
      RegSteps (P ++ Q) s2 P.length rMid pcE rE := by
  induction h with
  | refl pc r => omega
  | @step s pc pc' pcE r r' rE hst hrest ih =>
      by_cases heq : pc = P.length
      · subst heq
        exact ⟨0, s + 1, r, by omega, RegSteps.refl _ _, RegSteps.step hst hrest⟩
      · have hlt : pc < P.length := by omega
        have hsP : stepReg P pc r = some (pc', r') := by
          rwa [stepReg_left_append hlt] at hst
        rcases ih (stepReg_le_of_wf hP hsP).2 hltE with ⟨s1, s2, rMid, hsum, h1, h2⟩
        exact ⟨s1 + 1, s2, rMid, by omega, RegSteps.step hsP h1, h2⟩

private theorem stepReg_right_shiftPC {P Q : RegProg} {pc : ℕ} {r : ℕ → ℕ} :
    stepReg (seqProg P Q) (P.length + pc) r =
      (stepReg Q pc r).map fun p => (p.1 + P.length, p.2) := by
  unfold stepReg seqProg shiftPC
  rw [List.getElem?_append_right (Nat.le_add_right P.length pc)]
  have hsub : P.length + pc - P.length = pc := Nat.add_sub_cancel_left P.length pc
  rw [hsub, List.getElem?_map]
  cases Q[pc]? with
  | none => rfl
  | some instr =>
      rcases instr with ⟨op, reg, a, b⟩
      match op with
      | 0 => rfl
      | 1 => by_cases h0 : r reg = 0 <;> simp [h0]
      | _ + 2 => rfl

private theorem regSteps_lift_left {P Q : RegProg} (hP : WFProg P) {k pc₁ pc₂ r₁ r₂}
    (h : RegSteps P k pc₁ r₁ pc₂ r₂) : RegSteps (seqProg P Q) k pc₁ r₁ pc₂ r₂ := by
  induction h with
  | refl => exact RegSteps.refl _ _
  | step hs _ ih =>
      have hlt := (stepReg_le_of_wf hP hs).1
      exact RegSteps.step (by rw [seqProg, stepReg_left_append hlt]; exact hs) ih

private theorem regSteps_lift_right {P Q : RegProg} {k pc₁ pc₂ r₁ r₂}
    (h : RegSteps Q k pc₁ r₁ pc₂ r₂) :
    RegSteps (seqProg P Q) k (P.length + pc₁) r₁ (P.length + pc₂) r₂ := by
  induction h with
  | refl => exact RegSteps.refl _ _
  | @step k pc pc' pc₂ r r' r₂ hs _ ih =>
      have hs' : stepReg (seqProg P Q) (P.length + pc) r = some (P.length + pc', r') := by
        rw [stepReg_right_shiftPC, hs]
        simp [Nat.add_comm]
      exact RegSteps.step hs' ih

private theorem regSteps_seq {P Q : RegProg} (hP : WFProg P) {k₁ k₂ r₀ r₁ r₂}
    (h1 : RegSteps P k₁ 0 r₀ P.length r₁) (h2 : RegSteps Q k₂ 0 r₁ Q.length r₂) :
    RegSteps (seqProg P Q) (k₁ + k₂) 0 r₀ (seqProg P Q).length r₂ := by
  rw [seqProg_length]
  exact regSteps_trans (regSteps_lift_left hP h1) (by simpa using regSteps_lift_right (P := P) h2)

private theorem regSteps_seq_split {P Q : RegProg} (hP : WFProg P) {k pc₁ pc₂ r₁ r₂}
    (h : RegSteps (seqProg P Q) k pc₁ r₁ pc₂ r₂)
    (hpc1 : pc₁ ≤ P.length) (hpc2 : P.length ≤ pc₂) :
    ∃ k₁ k₂ rMid, k₁ + k₂ = k ∧
      RegSteps P k₁ pc₁ r₁ P.length rMid ∧
      RegSteps (seqProg P Q) k₂ P.length rMid pc₂ r₂ := by
  induction h with
  | refl pc r =>
      have heq : pc = P.length := by omega
      subst heq
      exact ⟨0, 0, r, rfl, RegSteps.refl _ _, RegSteps.refl _ _⟩
  | @step k pc pc' pc₂ r r' r₂ hs hrest ih =>
      by_cases heq : pc = P.length
      · subst heq
        exact ⟨0, k + 1, r, by omega, RegSteps.refl _ _, RegSteps.step hs hrest⟩
      · have hlt : pc < P.length := by omega
        have hsP : stepReg P pc r = some (pc', r') := by
          rwa [seqProg, stepReg_left_append hlt] at hs
        have hpc' : pc' ≤ P.length := (stepReg_le_of_wf hP hsP).2
        rcases ih hpc' hpc2 with ⟨k₁, k₂, rMid, hsum, h1, h2⟩
        exact ⟨k₁ + 1, k₂, rMid, by omega, RegSteps.step hsP h1, h2⟩

private theorem regSteps_drop_left {P Q : RegProg} {k pc₁ pc₂ r₁ r₂}
    (h : RegSteps (seqProg P Q) k (P.length + pc₁) r₁ (P.length + pc₂) r₂) :
    RegSteps Q k pc₁ r₁ pc₂ r₂ := by
  generalize ha : P.length + pc₁ = a at h
  generalize hb : P.length + pc₂ = b at h
  induction h generalizing pc₁ pc₂ with
  | refl =>
      have : pc₁ = pc₂ := by omega
      subst this
      exact RegSteps.refl _ _
  | @step k a a' b r r' r₂ hs _ ih =>
      subst ha
      rw [stepReg_right_shiftPC] at hs
      cases hq : stepReg Q pc₁ r with
      | none => rw [hq] at hs; cases hs
      | some p =>
          rw [hq] at hs
          simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hs
          rcases p with ⟨pc', r''⟩
          dsimp only at hs
          rcases hs with ⟨hpc', hr'⟩
          subst hr'
          exact RegSteps.step hq (ih (pc₁ := pc') (pc₂ := pc₂) (by omega) hb)

private theorem regHalts_seq_iff {P Q : RegProg} (hP : WFProg P) {r₀ r₂ : ℕ → ℕ} :
    RegHalts (seqProg P Q) r₀ r₂ ↔ ∃ r₁, RegHalts P r₀ r₁ ∧ RegHalts Q r₁ r₂ := by
  constructor
  · rintro ⟨k, hk⟩
    rw [seqProg_length] at hk
    rcases regSteps_seq_split hP hk (Nat.zero_le _) (Nat.le_add_right _ _) with
      ⟨k₁, k₂, rMid, _, h1, h2⟩
    exact ⟨rMid, ⟨k₁, h1⟩, ⟨k₂, regSteps_drop_left (pc₁ := 0) (pc₂ := Q.length) (by simpa using h2)⟩⟩
  · rintro ⟨r₁, ⟨k₁, h1⟩, ⟨k₂, h2⟩⟩
    exact ⟨k₁ + k₂, regSteps_seq hP h1 h2⟩

private theorem stepReg_shiftReg {k : ℕ} {P : RegProg} {pc : ℕ} {r : ℕ → ℕ} :
    stepReg (shiftReg k P) pc r =
      (stepReg P pc (fun i => r (i + k))).map fun p =>
        (p.1, fun j => if j < k then r j else p.2 (j - k)) := by
  unfold stepReg shiftReg
  rw [List.getElem?_map]
  cases P[pc]? with
  | none => rfl
  | some instr =>
      rcases instr with ⟨op, reg, a, b⟩
      match op with
      | 0 =>
          simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq, true_and]
          funext j
          dsimp only [updReg]
          by_cases hj : j < k
          · have hne : j ≠ reg + k := by omega
            simp [hj, hne]
          · by_cases hjeq : j = reg + k
            · simp [hjeq]
            · have hsub : j - k ≠ reg := by omega
              have hadd : j - k + k = j := by omega
              simp [hj, hjeq, hsub, hadd]
      | 1 =>
          dsimp only
          by_cases h0 : r (reg + k) = 0
          · simp only [h0, ↓reduceIte, Option.map_some, Option.some.injEq, Prod.mk.injEq, true_and]
            funext j
            by_cases hj : j < k
            · simp [hj]
            · have hadd : j - k + k = j := by omega
              simp [hj, hadd]
          · simp only [h0, ↓reduceIte, Option.map_some, Option.some.injEq, Prod.mk.injEq, true_and]
            funext j
            dsimp only [updReg]
            by_cases hj : j < k
            · have hne : j ≠ reg + k := by omega
              simp [hj, hne]
            · by_cases hjeq : j = reg + k
              · simp [hjeq]
              · have hsub : j - k ≠ reg := by omega
                have hadd : j - k + k = j := by omega
                simp [hj, hjeq, hsub, hadd]
      | op' + 2 => rfl

private theorem regSteps_shiftReg_iff {k : ℕ} {P : RegProg} {steps pc₁ pc₂ : ℕ} {r₁ r₂ : ℕ → ℕ} :
    RegSteps (shiftReg k P) steps pc₁ r₁ pc₂ r₂ ↔
      (∀ j < k, r₂ j = r₁ j) ∧
      RegSteps P steps pc₁ (fun i => r₁ (i + k)) pc₂ (fun i => r₂ (i + k)) := by
  constructor
  · intro h
    induction h with
    | refl pc r => exact ⟨fun _ _ => rfl, RegSteps.refl _ _⟩
    | @step s pc pc' pc₂ r r' r₂ hs _ ih =>
        rw [stepReg_shiftReg] at hs
        cases hp : stepReg P pc (fun i => r (i + k)) with
        | none => rw [hp] at hs; cases hs
        | some p =>
            rw [hp] at hs
            simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hs
            rcases p with ⟨pcNext, rNext⟩
            dsimp only at hs
            rcases hs with ⟨hpc', hr'⟩
            subst hpc'; subst hr'
            rcases ih with ⟨hlow, hhigh⟩
            refine ⟨fun j hj => by simpa [hj] using hlow j hj, ?_⟩
            have hshiftEq : (fun i => if i + k < k then r (i + k) else rNext (i + k - k)) = rNext := by
              funext i
              have hnlt : ¬ (i + k < k) := by omega
              simp [hnlt]
            rw [hshiftEq] at hhigh
            exact RegSteps.step hp hhigh
  · rintro ⟨hlow, hhigh⟩
    generalize ha : (fun i => r₁ (i + k)) = a at hhigh
    generalize hb : (fun i => r₂ (i + k)) = b at hhigh
    induction hhigh generalizing r₁ r₂ with
    | refl pc a =>
        have hr : r₁ = r₂ := by
          funext j
          by_cases hj : j < k
          · exact (hlow j hj).symm
          · have h1 := congrFun (ha.trans hb.symm) (j - k)
            have hadd : j - k + k = j := by omega
            simpa [hadd] using h1
        subst hr
        exact RegSteps.refl _ _
    | @step s pc pc' pc₂ a a' b hs _ ih =>
        subst ha
        let r' : ℕ → ℕ := fun j => if j < k then r₁ j else a' (j - k)
        have hs' : stepReg (shiftReg k P) pc r₁ = some (pc', r') := by
          rw [stepReg_shiftReg, hs]; rfl
        have hlow' : ∀ j < k, r₂ j = r' j := fun j hj => by simp [r', hj, hlow j hj]
        have ha' : (fun i => r' (i + k)) = a' := by
          funext i
          have hnlt : ¬ (i + k < k) := by omega
          simp [r', hnlt]
        exact RegSteps.step hs' (ih hlow' ha' hb)

private theorem regHalts_shiftReg_iff {k : ℕ} {P : RegProg} {r₁ r₂ : ℕ → ℕ} :
    RegHalts (shiftReg k P) r₁ r₂ ↔
      (∀ j < k, r₂ j = r₁ j) ∧
      RegHalts P (fun i => r₁ (i + k)) (fun i => r₂ (i + k)) := by
  simp only [RegHalts, shiftReg_length, regSteps_shiftReg_iff]
  constructor
  · rintro ⟨s, h1, h2⟩; exact ⟨h1, s, h2⟩
  · rintro ⟨h1, s, h2⟩; exact ⟨s, h1, h2⟩

/-! #### Register macros (`clear`, `addMove`, `copy`, `ifLt`, `mulAdd`, `unpair`, `pair`) -/

def clearProg (r : ℕ) : RegProg := [mkDec r 1 0]

def addMoveProg (src dst : ℕ) : RegProg := [mkDec src 2 1, mkInc dst 0]

def copyProg (src dst tmp : ℕ) : RegProg :=
  [mkDec src 3 1, mkInc dst 2, mkInc tmp 0, mkDec tmp 5 4, mkInc src 3]

/-- Subtract `src` from `dst` (clamped at 0), preserving `src` using scratch `tmp` (starts 0). -/
def subCopyProg (src dst tmp : ℕ) : RegProg :=
  [mkDec src 3 1, mkDec dst 2 2, mkInc tmp 0, mkDec tmp 5 4, mkInc src 3]

/-- Branch on `a < b`: requires `t1 = t2 = t3 = 0`, all distinct from `a, b`; leaves `t1 = t2 = t3 = 0`. -/
def ifLtProg (a b t1 t2 t3 : ℕ) (thenP elseP : RegProg) : RegProg :=
  let prep := seqList [copyProg a t1 t3, copyProg b t2 t3]
  let loopPC := prep.length
  let thenBody := seqProg (clearProg t2) thenP
  let thenStart := loopPC + 2
  let elseStart := thenStart + thenBody.length + 1
  let elseBody := seqProg (clearProg t1) elseP
  let endPC := elseStart + elseBody.length
  prep ++ [mkDec t2 elseStart (loopPC + 1), mkDec t1 thenStart loopPC] ++
    shiftPC thenStart thenBody ++ [mkDec t1 endPC endPC] ++ shiftPC elseStart elseBody

/-- Add `a * b` to `dst`, preserving `a, b`; requires `t1 = t2 = 0`, all distinct. -/
def mulAddProg (a b dst t1 t2 : ℕ) : RegProg :=
  let copyA := copyProg a t1 t2
  let loopPC := copyA.length
  let addB := copyProg b dst t2
  let endPC := loopPC + 1 + addB.length + 1
  copyA ++ [mkDec t1 endPC (loopPC + 1)] ++ shiftPC (loopPC + 1) addB ++ [mkDec t2 loopPC loopPC]

/-- Unpair `r0` into `(r1 = r0.unpair.1, r2 = r0.unpair.2)`, clearing `r0` and all `r ≥ 3`. -/
def unpairProg : RegProg :=
  -- r0 = input, r1 = out1, r2 = out2, r3 = s (0), r4 = 2s+1 (1), r5 = rem, r6..8 = scratch
  let init := seqList [addMoveProg 0 5, [mkInc 4 1]]
  let loopPC := init.length
  -- Compare r5 < r4 using scratch r6, r7, r8:
  let cmpCopy := seqList [copyProg 5 6 8, copyProg 4 7 8]
  let cmpLoop := loopPC + cmpCopy.length
  -- If r5 < r4 (done sqrt loop!): clear r7, clear r4, then compare r5 < r3
  let finish := seqList [
    clearProg 7,
    clearProg 4,
    ifLtProg 5 3 6 7 8
      (seqList [addMoveProg 5 1, addMoveProg 3 2])
      (seqList [subCopyProg 3 5 8, addMoveProg 3 1, addMoveProg 5 2])
  ]
  -- If r5 >= r4 (continue sqrt loop): clear r6, r5 -= r4, r3 += 1, r4 += 2, jump to loopPC
  let contBody := seqList [clearProg 6, subCopyProg 4 5 8, [mkInc 3 1, mkInc 4 2, mkInc 4 3]]
  let finishStart := cmpLoop + 2
  let contStart := finishStart + finish.length + 1
  let endPC := contStart + contBody.length + 1
  init ++ shiftPC loopPC cmpCopy ++
    [mkDec 7 contStart (cmpLoop + 1), mkDec 6 finishStart cmpLoop] ++
    shiftPC finishStart finish ++ [mkDec 6 endPC endPC] ++
    shiftPC contStart contBody ++ [mkDec 6 loopPC loopPC]

/-- Pair `(r1, r2)` into `r0 = Nat.pair r1 r2`, clearing `r1, r2` and all `r ≥ 3` (requires `r0 = 0`, `r ≥ 3` = 0). -/
def pairProg : RegProg :=
  ifLtProg 1 2 3 4 5
    (seqList [mulAddProg 2 2 0 3 4, addMoveProg 1 0, clearProg 2])
    (seqList [mulAddProg 1 1 0 3 4, addMoveProg 1 0, addMoveProg 2 0])

/-- Compile any `c : Nat.Partrec.Code` to a register program computing `c.eval`:
    input in `r0`, all `r ≥ 1` = 0; output in `r0`, all `r ≥ 1` = 0. -/
def compilePairStep (pf pg : RegProg) : RegProg :=
  seqList [
    copyProg 0 1 2,
    addMoveProg 0 2,
    shiftReg 2 pf,
    addMoveProg 1 3,
    shiftReg 3 pg,
    addMoveProg 2 1,
    addMoveProg 3 2,
    pairProg
  ]

def compilePrecStep (pf pg : RegProg) : RegProg :=
  -- r0 = pair a n -> r1 = a, r2 = n, r3 = k (0), r4 = acc
  let setup := seqList [unpairProg, copyProg 1 4 0, shiftReg 4 pf]
  let loopPC := setup.length
  let body := seqList [
    copyProg 3 5 0,
    addMoveProg 4 6,
    shiftReg 4 pairProg,
    copyProg 1 5 0,
    addMoveProg 4 6,
    shiftReg 4 pairProg,
    shiftReg 4 pg,
    [mkInc 3 1]
  ]
  let exitStart := loopPC + 1 + body.length + 1
  let exitProg := seqList [clearProg 1, clearProg 3, addMoveProg 4 0]
  setup ++ [mkDec 2 exitStart (loopPC + 1)] ++ shiftPC (loopPC + 1) body ++
    [mkDec 0 loopPC loopPC] ++ shiftPC exitStart exitProg

def compileRfindStep (pf : RegProg) : RegProg :=
  -- r0 = pair a m -> r1 = a, r2 = m
  let setup := unpairProg
  let loopPC := setup.length
  let iter := seqList [
    copyProg 1 4 0,
    copyProg 2 5 0,
    shiftReg 3 pairProg,
    shiftReg 3 pf
  ]
  let checkPC := loopPC + iter.length
  let contProg := seqList [clearProg 3, [mkInc 2 1]]
  let contStart := checkPC + 1
  let foundStart := contStart + contProg.length + 1
  let foundProg := seqList [clearProg 1, addMoveProg 2 0]
  setup ++ shiftPC loopPC iter ++ [mkDec 3 foundStart contStart] ++
    shiftPC contStart contProg ++ [mkDec 0 loopPC loopPC] ++ shiftPC foundStart foundProg

def compileCode : Code → RegProg
  | .zero => clearProg 0
  | .succ => [mkInc 0 1]
  | .left => seqList [unpairProg, clearProg 2, addMoveProg 1 0]
  | .right => seqList [unpairProg, clearProg 1, addMoveProg 2 0]
  | .pair cf cg => compilePairStep (compileCode cf) (compileCode cg)
  | .comp cf cg => seqProg (compileCode cg) (compileCode cf)
  | .prec cf cg => compilePrecStep (compileCode cf) (compileCode cg)
  | .rfind' cf => compileRfindStep (compileCode cf)

/-! #### Well-formedness of all macros and `compileCode` -/

private theorem wf_clearProg (r : ℕ) : WFProg (clearProg r) := by
  intro i hi; simp [clearProg, mkDec] at hi ⊢; subst hi; exact Or.inr ⟨rfl, by dsimp; omega, by dsimp; omega⟩

private theorem wf_addMoveProg (src dst : ℕ) : WFProg (addMoveProg src dst) := by
  intro i hi; simp [addMoveProg, mkDec, mkInc] at hi ⊢
  rcases hi with rfl | rfl
  · exact Or.inr ⟨rfl, by dsimp; omega, by dsimp; omega⟩
  · exact Or.inl ⟨rfl, by dsimp; omega⟩

private theorem wf_copyProg (src dst tmp : ℕ) : WFProg (copyProg src dst tmp) := by
  intro i hi; simp [copyProg, mkDec, mkInc] at hi ⊢
  rcases hi with rfl | rfl | rfl | rfl | rfl
  · exact Or.inr ⟨rfl, by dsimp; omega, by dsimp; omega⟩
  · exact Or.inl ⟨rfl, by dsimp; omega⟩
  · exact Or.inl ⟨rfl, by dsimp; omega⟩
  · exact Or.inr ⟨rfl, by dsimp; omega, by dsimp; omega⟩
  · exact Or.inl ⟨rfl, by dsimp; omega⟩

private theorem wf_subCopyProg (src dst tmp : ℕ) : WFProg (subCopyProg src dst tmp) := by
  intro i hi; simp [subCopyProg, mkDec, mkInc] at hi ⊢
  rcases hi with rfl | rfl | rfl | rfl | rfl
  · exact Or.inr ⟨rfl, by dsimp; omega, by dsimp; omega⟩
  · exact Or.inr ⟨rfl, by dsimp; omega, by dsimp; omega⟩
  · exact Or.inl ⟨rfl, by dsimp; omega⟩
  · exact Or.inr ⟨rfl, by dsimp; omega, by dsimp; omega⟩
  · exact Or.inl ⟨rfl, by dsimp; omega⟩

private theorem wf_ifLtProg (a b t1 t2 t3 : ℕ) {P Q : RegProg} (hP : WFProg P) (hQ : WFProg Q) :
    WFProg (ifLtProg a b t1 t2 t3 P Q) := by
  unfold ifLtProg
  dsimp only
  set prep := seqList [copyProg a t1 t3, copyProg b t2 t3]
  set thenBody := seqProg (clearProg t2) P
  set elseBody := seqProg (clearProg t1) Q
  have hPrep : WFProg prep := wf_seqList (by simp [wf_copyProg])
  have hThen : WFProg thenBody := wf_seqProg (wf_clearProg t2) hP
  have hElse : WFProg elseBody := wf_seqProg (wf_clearProg t1) hQ
  intro i hi
  have hlen :
      (prep ++ [mkDec t2 (prep.length + 2 + thenBody.length + 1) (prep.length + 1),
        mkDec t1 (prep.length + 2) prep.length] ++
        shiftPC (prep.length + 2) thenBody ++
        [mkDec t1 (prep.length + 2 + thenBody.length + 1 + elseBody.length)
          (prep.length + 2 + thenBody.length + 1 + elseBody.length)] ++
        shiftPC (prep.length + 2 + thenBody.length + 1) elseBody).length =
      prep.length + 2 + thenBody.length + 1 + elseBody.length := by
    simp [shiftPC_length]; omega
  rw [hlen]
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, shiftPC, List.mem_map] at hi
  rcases hi with ((((h1 | (rfl | rfl)) | ⟨j, hj, rfl⟩) | rfl) | ⟨j, hj, rfl⟩)
  · rcases hPrep i h1 with ⟨h0, hle⟩ | ⟨h1', hle1, hle2⟩
    · exact Or.inl ⟨h0, by omega⟩
    · exact Or.inr ⟨h1', by omega, by omega⟩
  · exact Or.inr ⟨rfl, by simp [mkDec], by simp [mkDec]; omega⟩
  · exact Or.inr ⟨rfl, by simp [mkDec]; omega, by simp [mkDec]; omega⟩
  · rcases hThen j hj with ⟨h0, hle⟩ | ⟨h1', hle1, hle2⟩
    · exact Or.inl ⟨h0, by dsimp only; omega⟩
    · exact Or.inr ⟨h1', by dsimp only; omega, by dsimp only; omega⟩
  · exact Or.inr ⟨rfl, by simp [mkDec], by simp [mkDec]⟩
  · rcases hElse j hj with ⟨h0, hle⟩ | ⟨h1', hle1, hle2⟩
    · exact Or.inl ⟨h0, by dsimp only; omega⟩
    · exact Or.inr ⟨h1', by dsimp only; omega, by dsimp only; omega⟩

private theorem wf_mulAddProg (a b dst t1 t2 : ℕ) : WFProg (mulAddProg a b dst t1 t2) := by
  unfold mulAddProg
  dsimp only
  intro i hi
  have h1 := wf_copyProg a t1 t2
  have h2 := wf_copyProg b dst t2
  have hlen :
      (copyProg a t1 t2 ++ [mkDec t1 ((copyProg a t1 t2).length + 1 + (copyProg b dst t2).length + 1)
          ((copyProg a t1 t2).length + 1)] ++
        shiftPC ((copyProg a t1 t2).length + 1) (copyProg b dst t2) ++
        [mkDec t2 (copyProg a t1 t2).length (copyProg a t1 t2).length]).length =
      (copyProg a t1 t2).length + 1 + (copyProg b dst t2).length + 1 := by
    simp [shiftPC_length]; omega
  rw [hlen]
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, shiftPC, List.mem_map] at hi
  rcases hi with (((hc1 | rfl) | ⟨j, hj, rfl⟩) | rfl)
  · rcases h1 i hc1 with ⟨h0, hle⟩ | ⟨h1', hle1, hle2⟩
    · exact Or.inl ⟨h0, by omega⟩
    · exact Or.inr ⟨h1', by omega, by omega⟩
  · exact Or.inr ⟨rfl, by simp [mkDec], by simp [mkDec]; omega⟩
  · rcases h2 j hj with ⟨h0, hle⟩ | ⟨h1', hle1, hle2⟩
    · exact Or.inl ⟨h0, by dsimp only; omega⟩
    · exact Or.inr ⟨h1', by dsimp only; omega, by dsimp only; omega⟩
  · exact Or.inr ⟨rfl, by simp [mkDec]; omega, by simp [mkDec]; omega⟩

private theorem wf_unpairProg : WFProg unpairProg := by
  unfold unpairProg
  dsimp only
  intro i hi
  have hInit : WFProg (seqList [addMoveProg 0 5, [mkInc 4 1]]) :=
    wf_seqList (by
      intro P hP; simp at hP
      rcases hP with rfl | rfl
      · exact wf_addMoveProg 0 5
      · intro x hx; simp [mkInc] at hx ⊢; subst hx; exact Or.inl ⟨rfl, le_refl _⟩)
  have hCmp : WFProg (seqList [copyProg 5 6 8, copyProg 4 7 8]) :=
    wf_seqList (by simp [wf_copyProg])
  have hFin : WFProg (seqList [clearProg 7, clearProg 4,
      ifLtProg 5 3 6 7 8 (seqList [addMoveProg 5 1, addMoveProg 3 2])
        (seqList [subCopyProg 3 5 8, addMoveProg 3 1, addMoveProg 5 2])]) :=
    wf_seqList (by
      intro P hP; simp at hP
      rcases hP with rfl | rfl | rfl
      · exact wf_clearProg 7
      · exact wf_clearProg 4
      · exact wf_ifLtProg 5 3 6 7 8
          (wf_seqList (by simp [wf_addMoveProg]))
          (wf_seqList (by
            intro Q hQ; simp at hQ
            rcases hQ with rfl | rfl | rfl
            · exact wf_subCopyProg 3 5 8
            · exact wf_addMoveProg 3 1
            · exact wf_addMoveProg 5 2)))
  have hCont : WFProg (seqList [clearProg 6, subCopyProg 4 5 8, [mkInc 3 1, mkInc 4 2, mkInc 4 3]]) :=
    wf_seqList (by
      intro P hP; simp at hP
      rcases hP with rfl | rfl | rfl
      · exact wf_clearProg 6
      · exact wf_subCopyProg 4 5 8
      · intro x hx; simp [mkInc] at hx ⊢
        rcases hx with rfl | rfl | rfl <;> exact Or.inl ⟨rfl, by dsimp; omega⟩)
  set init := seqList [addMoveProg 0 5, [mkInc 4 1]]
  set cmpCopy := seqList [copyProg 5 6 8, copyProg 4 7 8]
  set finish := seqList [clearProg 7, clearProg 4,
      ifLtProg 5 3 6 7 8 (seqList [addMoveProg 5 1, addMoveProg 3 2])
        (seqList [subCopyProg 3 5 8, addMoveProg 3 1, addMoveProg 5 2])]
  set contBody := seqList [clearProg 6, subCopyProg 4 5 8, [mkInc 3 1, mkInc 4 2, mkInc 4 3]]
  have hlen :
      (init ++ shiftPC init.length cmpCopy ++
        [mkDec 7 (init.length + cmpCopy.length + 2 + finish.length + 1) (init.length + cmpCopy.length + 1),
         mkDec 6 (init.length + cmpCopy.length + 2) (init.length + cmpCopy.length)] ++
        shiftPC (init.length + cmpCopy.length + 2) finish ++
        [mkDec 6 (init.length + cmpCopy.length + 2 + finish.length + 1 + contBody.length + 1)
          (init.length + cmpCopy.length + 2 + finish.length + 1 + contBody.length + 1)] ++
        shiftPC (init.length + cmpCopy.length + 2 + finish.length + 1) contBody ++
        [mkDec 6 init.length init.length]).length =
      init.length + cmpCopy.length + 2 + finish.length + 1 + contBody.length + 1 := by
    simp [shiftPC_length]; omega
  rw [hlen]
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, shiftPC, List.mem_map] at hi
  rcases hi with ((((((h1 | ⟨j, hj, rfl⟩) | (rfl | rfl)) | ⟨j, hj, rfl⟩) | rfl) | ⟨j, hj, rfl⟩) | rfl)
  · rcases hInit i h1 with ⟨h0, hle⟩ | ⟨h1', hle1, hle2⟩
    · exact Or.inl ⟨h0, by omega⟩
    · exact Or.inr ⟨h1', by omega, by omega⟩
  · rcases hCmp j hj with ⟨h0, hle⟩ | ⟨h1', hle1, hle2⟩
    · exact Or.inl ⟨h0, by dsimp only; omega⟩
    · exact Or.inr ⟨h1', by dsimp only; omega, by dsimp only; omega⟩
  · exact Or.inr ⟨rfl, by simp [mkDec]; omega, by simp [mkDec]; omega⟩
  · exact Or.inr ⟨rfl, by simp [mkDec]; omega, by simp [mkDec]; omega⟩
  · rcases hFin j hj with ⟨h0, hle⟩ | ⟨h1', hle1, hle2⟩
    · exact Or.inl ⟨h0, by dsimp only; omega⟩
    · exact Or.inr ⟨h1', by dsimp only; omega, by dsimp only; omega⟩
  · exact Or.inr ⟨rfl, by simp [mkDec], by simp [mkDec]⟩
  · rcases hCont j hj with ⟨h0, hle⟩ | ⟨h1', hle1, hle2⟩
    · exact Or.inl ⟨h0, by dsimp only; omega⟩
    · exact Or.inr ⟨h1', by dsimp only; omega, by dsimp only; omega⟩
  · exact Or.inr ⟨rfl, by simp [mkDec]; omega, by simp [mkDec]; omega⟩

private theorem wf_pairProg : WFProg pairProg := by
  unfold pairProg
  exact wf_ifLtProg 1 2 3 4 5
    (wf_seqList (by
      intro P hP; simp at hP
      rcases hP with rfl | rfl | rfl
      · exact wf_mulAddProg 2 2 0 3 4
      · exact wf_addMoveProg 1 0
      · exact wf_clearProg 2))
    (wf_seqList (by
      intro P hP; simp at hP
      rcases hP with rfl | rfl | rfl
      · exact wf_mulAddProg 1 1 0 3 4
      · exact wf_addMoveProg 1 0
      · exact wf_addMoveProg 2 0))

private theorem wf_compileCode : ∀ c : Code, WFProg (compileCode c)
  | .zero => wf_clearProg 0
  | .succ => by intro i hi; simp [compileCode, mkInc] at hi ⊢; subst hi; exact Or.inl ⟨rfl, le_refl _⟩
  | .left => wf_seqList (by
      intro P hP; simp at hP
      rcases hP with rfl | rfl | rfl
      · exact wf_unpairProg
      · exact wf_clearProg 2
      · exact wf_addMoveProg 1 0)
  | .right => wf_seqList (by
      intro P hP; simp at hP
      rcases hP with rfl | rfl | rfl
      · exact wf_unpairProg
      · exact wf_clearProg 1
      · exact wf_addMoveProg 2 0)
  | .pair cf cg =>
      wf_seqList (by
        intro P hP; simp at hP
        rcases hP with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact wf_copyProg 0 1 2
        · exact wf_addMoveProg 0 2
        · exact wf_shiftReg 2 (wf_compileCode cf)
        · exact wf_addMoveProg 1 3
        · exact wf_shiftReg 3 (wf_compileCode cg)
        · exact wf_addMoveProg 2 1
        · exact wf_addMoveProg 3 2
        · exact wf_pairProg)
  | .comp cf cg => wf_seqProg (wf_compileCode cg) (wf_compileCode cf)
  | .prec cf cg => by
      unfold compileCode compilePrecStep
      dsimp only
      set setup := seqList [unpairProg, copyProg 1 4 0, shiftReg 4 (compileCode cf)]
      set body := seqList [copyProg 3 5 0, addMoveProg 4 6, shiftReg 4 pairProg,
        copyProg 1 5 0, addMoveProg 4 6, shiftReg 4 pairProg, shiftReg 4 (compileCode cg), [mkInc 3 1]]
      set exitProg := seqList [clearProg 1, clearProg 3, addMoveProg 4 0]
      have hSetup : WFProg setup := wf_seqList (by
        intro P hP; simp at hP
        rcases hP with rfl | rfl | rfl
        · exact wf_unpairProg
        · exact wf_copyProg 1 4 0
        · exact wf_shiftReg 4 (wf_compileCode cf))
      have hBody : WFProg body := wf_seqList (by
        intro P hP; simp at hP
        rcases hP with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact wf_copyProg 3 5 0
        · exact wf_addMoveProg 4 6
        · exact wf_shiftReg 4 wf_pairProg
        · exact wf_copyProg 1 5 0
        · exact wf_addMoveProg 4 6
        · exact wf_shiftReg 4 wf_pairProg
        · exact wf_shiftReg 4 (wf_compileCode cg)
        · intro x hx; simp [mkInc] at hx ⊢; subst hx; exact Or.inl ⟨rfl, le_refl _⟩)
      have hExit : WFProg exitProg := wf_seqList (by
        intro P hP; simp at hP
        rcases hP with rfl | rfl | rfl
        · exact wf_clearProg 1
        · exact wf_clearProg 3
        · exact wf_addMoveProg 4 0)
      intro i hi
      have hlen :
          (setup ++ [mkDec 2 (setup.length + 1 + body.length + 1) (setup.length + 1)] ++
            shiftPC (setup.length + 1) body ++ [mkDec 0 setup.length setup.length] ++
            shiftPC (setup.length + 1 + body.length + 1) exitProg).length =
          setup.length + 1 + body.length + 1 + exitProg.length := by
        simp [shiftPC_length]; omega
      rw [hlen]
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, shiftPC, List.mem_map] at hi
      rcases hi with ((((h1 | rfl) | ⟨j, hj, rfl⟩) | rfl) | ⟨j, hj, rfl⟩)
      · rcases hSetup i h1 with ⟨h0, hle⟩ | ⟨h1', hle1, hle2⟩
        · exact Or.inl ⟨h0, by omega⟩
        · exact Or.inr ⟨h1', by omega, by omega⟩
      · exact Or.inr ⟨rfl, by simp [mkDec], by simp [mkDec]; omega⟩
      · rcases hBody j hj with ⟨h0, hle⟩ | ⟨h1', hle1, hle2⟩
        · exact Or.inl ⟨h0, by dsimp only; omega⟩
        · exact Or.inr ⟨h1', by dsimp only; omega, by dsimp only; omega⟩
      · exact Or.inr ⟨rfl, by simp [mkDec]; omega, by simp [mkDec]; omega⟩
      · rcases hExit j hj with ⟨h0, hle⟩ | ⟨h1', hle1, hle2⟩
        · exact Or.inl ⟨h0, by dsimp only; omega⟩
        · exact Or.inr ⟨h1', by dsimp only; omega, by dsimp only; omega⟩
  | .rfind' cf => by
      unfold compileCode compileRfindStep
      dsimp only
      set setup := unpairProg
      set iter := seqList [copyProg 1 4 0, copyProg 2 5 0, shiftReg 3 pairProg, shiftReg 3 (compileCode cf)]
      set contProg := seqList [clearProg 3, [mkInc 2 1]]
      set foundProg := seqList [clearProg 1, addMoveProg 2 0]
      have hSetup : WFProg setup := wf_unpairProg
      have hIter : WFProg iter := wf_seqList (by
        intro P hP; simp at hP
        rcases hP with rfl | rfl | rfl | rfl
        · exact wf_copyProg 1 4 0
        · exact wf_copyProg 2 5 0
        · exact wf_shiftReg 3 wf_pairProg
        · exact wf_shiftReg 3 (wf_compileCode cf))
      have hCont : WFProg contProg := wf_seqList (by
        intro P hP; simp at hP
        rcases hP with rfl | rfl
        · exact wf_clearProg 3
        · intro x hx; simp [mkInc] at hx ⊢; subst hx; exact Or.inl ⟨rfl, le_refl _⟩)
      have hFound : WFProg foundProg := wf_seqList (by
        intro P hP; simp at hP
        rcases hP with rfl | rfl
        · exact wf_clearProg 1
        · exact wf_addMoveProg 2 0)
      intro i hi
      have hlen :
          (setup ++ shiftPC setup.length iter ++
            [mkDec 3 (setup.length + iter.length + 1 + contProg.length + 1) (setup.length + iter.length + 1)] ++
            shiftPC (setup.length + iter.length + 1) contProg ++
            [mkDec 0 setup.length setup.length] ++
            shiftPC (setup.length + iter.length + 1 + contProg.length + 1) foundProg).length =
          setup.length + iter.length + 1 + contProg.length + 1 + foundProg.length := by
        simp [shiftPC_length]; omega
      rw [hlen]
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, shiftPC, List.mem_map] at hi
      rcases hi with (((((h1 | ⟨j, hj, rfl⟩) | rfl) | ⟨j, hj, rfl⟩) | rfl) | ⟨j, hj, rfl⟩)
      · rcases hSetup i h1 with ⟨h0, hle⟩ | ⟨h1', hle1, hle2⟩
        · exact Or.inl ⟨h0, by omega⟩
        · exact Or.inr ⟨h1', by omega, by omega⟩
      · rcases hIter j hj with ⟨h0, hle⟩ | ⟨h1', hle1, hle2⟩
        · exact Or.inl ⟨h0, by dsimp only; omega⟩
        · exact Or.inr ⟨h1', by dsimp only; omega, by dsimp only; omega⟩
      · exact Or.inr ⟨rfl, by simp [mkDec], by simp [mkDec]; omega⟩
      · rcases hCont j hj with ⟨h0, hle⟩ | ⟨h1', hle1, hle2⟩
        · exact Or.inl ⟨h0, by dsimp only; omega⟩
        · exact Or.inr ⟨h1', by dsimp only; omega, by dsimp only; omega⟩
      · exact Or.inr ⟨rfl, by simp [mkDec]; omega, by simp [mkDec]; omega⟩
      · rcases hFound j hj with ⟨h0, hle⟩ | ⟨h1', hle1, hle2⟩
        · exact Or.inl ⟨h0, by dsimp only; omega⟩
        · exact Or.inr ⟨h1', by dsimp only; omega, by dsimp only; omega⟩

/-! #### Macro semantics and correctness of `compileCode` -/

private theorem regHalts_det {P : RegProg} {r₀ r₁ r₂ : ℕ → ℕ}
    (h1 : RegHalts P r₀ r₁) (h2 : RegHalts P r₀ r₂) : r₁ = r₂ := by
  rcases h1 with ⟨k₁, h1⟩; rcases h2 with ⟨k₂, h2⟩
  exact (regSteps_det h1 h2 (le_refl _) (le_refl _)).2.2

private theorem clearProg_halts (r : ℕ) (regs : ℕ → ℕ) :
    RegHalts (clearProg r) regs (updReg regs r 0) := by
  suffices ∀ n (regs : ℕ → ℕ), regs r = n → RegHalts (clearProg r) regs (updReg regs r 0) from
    this (regs r) regs rfl
  intro n
  induction n with
  | zero =>
      intro regs hr
      have heq : updReg regs r 0 = regs := by
        funext j; simp only [updReg]; split <;> [subst_vars; rfl]; exact hr.symm
      rw [heq]
      refine ⟨1, RegSteps.step ?_ (RegSteps.refl _ _)⟩
      simp [clearProg, mkDec, stepReg, hr]
  | succ n ih =>
      intro regs hr
      have hne : regs r ≠ 0 := by omega
      have hstep : stepReg (clearProg r) 0 regs = some (0, updReg regs r n) := by
        simp [clearProg, mkDec, stepReg, hr]
      rcases ih (updReg regs r n) (by simp [updReg]) with ⟨k, hk⟩
      have hupd : updReg (updReg regs r n) r 0 = updReg regs r 0 := by
        funext j; simp only [updReg]; split <;> rfl
      rw [hupd] at hk
      exact ⟨k + 1, RegSteps.step hstep hk⟩

private theorem addMoveProg_halts {src dst : ℕ} (hne : src ≠ dst) (regs : ℕ → ℕ) :
    RegHalts (addMoveProg src dst) regs (updReg (updReg regs src 0) dst (regs dst + regs src)) := by
  suffices ∀ n (regs : ℕ → ℕ), regs src = n →
      RegHalts (addMoveProg src dst) regs (updReg (updReg regs src 0) dst (regs dst + n)) from
    this (regs src) regs rfl
  intro n
  induction n with
  | zero =>
      intro regs hr
      have heq : updReg (updReg regs src 0) dst (regs dst + 0) = regs := by
        funext j; simp only [updReg]
        by_cases h1 : j = dst
        · subst h1; simp
        · by_cases h2 : j = src
          · subst h2; simp [h1, hr]
          · simp [h1, h2]
      rw [heq]
      refine ⟨1, RegSteps.step ?_ (RegSteps.refl _ _)⟩
      simp [addMoveProg, mkDec, stepReg, hr]
  | succ n ih =>
      intro regs hr
      have h1 : stepReg (addMoveProg src dst) 0 regs = some (1, updReg regs src n) := by
        simp [addMoveProg, mkDec, stepReg, hr]
      have h2 : stepReg (addMoveProg src dst) 1 (updReg regs src n) =
          some (0, updReg (updReg regs src n) dst (regs dst + 1)) := by
        simp [addMoveProg, mkInc, stepReg, updReg, hne.symm]
      let regs' := updReg (updReg regs src n) dst (regs dst + 1)
      have hsrc' : regs' src = n := by simp [regs', updReg, hne]
      have hdst' : regs' dst = regs dst + 1 := by simp [regs', updReg]
      rcases ih regs' hsrc' with ⟨k, hk⟩
      have hfin : updReg (updReg regs' src 0) dst (regs' dst + n) =
          updReg (updReg regs src 0) dst (regs dst + (n + 1)) := by
        funext j; simp only [regs', updReg, hdst']
        by_cases hj1 : j = dst
        · subst hj1; simp; omega
        · by_cases hj2 : j = src
          · subst hj2; simp [hj1]
          · simp [hj1, hj2]
      rw [hfin] at hk
      exact ⟨k + 2, RegSteps.step h1 (RegSteps.step h2 hk)⟩

private theorem copyProg_halts {src dst tmp : ℕ} (h1 : src ≠ dst) (h2 : src ≠ tmp) (h3 : dst ≠ tmp)
    (regs : ℕ → ℕ) (htmp : regs tmp = 0) :
    RegHalts (copyProg src dst tmp) regs (updReg regs dst (regs dst + regs src)) := by
  have hPhase2 : ∀ m (r : ℕ → ℕ), r tmp = m →
      ∃ k, RegSteps (copyProg src dst tmp) k 3 r 5 (updReg (updReg r tmp 0) src (r src + m)) := by
    intro m
    induction m with
    | zero =>
        intro r hr
        have heq : updReg (updReg r tmp 0) src (r src + 0) = r := by
          funext j; simp only [updReg]
          by_cases h1' : j = src
          · subst h1'; simp
          · by_cases h2' : j = tmp
            · subst h2'; simp [h1', hr]
            · simp [h1', h2']
        rw [heq]
        exact ⟨1, RegSteps.step (by simp [copyProg, mkDec, stepReg, hr]) (RegSteps.refl _ _)⟩
    | succ m ih =>
        intro r hr
        have hs1 : stepReg (copyProg src dst tmp) 3 r = some (4, updReg r tmp m) := by
          simp [copyProg, mkDec, stepReg, hr]
        have hs2 : stepReg (copyProg src dst tmp) 4 (updReg r tmp m) =
            some (3, updReg (updReg r tmp m) src (r src + 1)) := by
          simp [copyProg, mkInc, stepReg, updReg, h2]
        let r' := updReg (updReg r tmp m) src (r src + 1)
        rcases ih r' (by simp [r', updReg, h2.symm]) with ⟨k, hk⟩
        have hfin : updReg (updReg r' tmp 0) src (r' src + m) =
            updReg (updReg r tmp 0) src (r src + (m + 1)) := by
          funext j; simp only [r', updReg]
          by_cases hj1 : j = src
          · subst hj1; simp; omega
          · by_cases hj2 : j = tmp
            · subst hj2; simp [hj1]
            · simp [hj1, hj2]
        rw [hfin] at hk
        exact ⟨k + 2, RegSteps.step hs1 (RegSteps.step hs2 hk)⟩
  have hPhase1 : ∀ n (r : ℕ → ℕ), r src = n →
      ∃ k, RegSteps (copyProg src dst tmp) k 0 r 3
        (updReg (updReg (updReg r src 0) dst (r dst + n)) tmp (r tmp + n)) := by
    intro n
    induction n with
    | zero =>
        intro r hr
        have heq : updReg (updReg (updReg r src 0) dst (r dst + 0)) tmp (r tmp + 0) = r := by
          funext j; simp only [updReg]
          by_cases j1 : j = tmp
          · subst j1; simp
          · by_cases j2 : j = dst
            · subst j2; simp [j1]
            · by_cases j3 : j = src
              · subst j3; simp [j1, j2, hr]
              · simp [j1, j2, j3]
        rw [heq]
        exact ⟨1, RegSteps.step (by simp [copyProg, mkDec, stepReg, hr]) (RegSteps.refl _ _)⟩
    | succ n ih =>
        intro r hr
        have hs1 : stepReg (copyProg src dst tmp) 0 r = some (1, updReg r src n) := by
          simp [copyProg, mkDec, stepReg, hr]
        have hs2 : stepReg (copyProg src dst tmp) 1 (updReg r src n) =
            some (2, updReg (updReg r src n) dst (r dst + 1)) := by
          simp [copyProg, mkInc, stepReg, updReg, h1.symm]
        let r1 := updReg (updReg r src n) dst (r dst + 1)
        have hs3 : stepReg (copyProg src dst tmp) 2 r1 =
            some (0, updReg r1 tmp (r tmp + 1)) := by
          simp [copyProg, mkInc, stepReg, r1, updReg, h2.symm, h3.symm]
        let r2 := updReg r1 tmp (r tmp + 1)
        rcases ih r2 (by simp [r2, r1, updReg, h1, h2]) with ⟨k, hk⟩
        have hfin : updReg (updReg (updReg r2 src 0) dst (r2 dst + n)) tmp (r2 tmp + n) =
            updReg (updReg (updReg r src 0) dst (r dst + (n + 1))) tmp (r tmp + (n + 1)) := by
          funext j
          by_cases j1 : j = tmp
          · subst j1; simp [r2, r1, updReg]; omega
          · by_cases j2 : j = dst
            · subst j2; simp [r2, r1, updReg, j1]; omega
            · by_cases j3 : j = src
              · subst j3; simp [r2, updReg, j1, j2]
              · simp [r2, r1, updReg, j1, j2, j3]
        rw [hfin] at hk
        exact ⟨k + 3, RegSteps.step hs1 (RegSteps.step hs2 (RegSteps.step hs3 hk))⟩
  rcases hPhase1 (regs src) regs rfl with ⟨k₁, hk1⟩
  let rMid := updReg (updReg (updReg regs src 0) dst (regs dst + regs src)) tmp (regs tmp + regs src)
  rcases hPhase2 (regs src) rMid (by simp [rMid, updReg, htmp]) with ⟨k₂, hk2⟩
  have hfin : updReg (updReg rMid tmp 0) src (rMid src + regs src) =
      updReg regs dst (regs dst + regs src) := by
    funext j
    by_cases j1 : j = src
    · subst j1; simp [rMid, updReg, h1, h2]
    · by_cases j2 : j = tmp
      · subst j2; simp [rMid, updReg, j1, h3.symm, htmp]
      · by_cases j3 : j = dst
        · subst j3; simp [rMid, updReg, j1, j2]
        · simp [rMid, updReg, j1, j2, j3]
  rw [hfin] at hk2
  exact ⟨k₁ + k₂, regSteps_trans hk1 hk2⟩

private theorem subCopyProg_halts {src dst tmp : ℕ} (h1 : src ≠ dst) (h2 : src ≠ tmp) (h3 : dst ≠ tmp)
    (regs : ℕ → ℕ) (htmp : regs tmp = 0) :
    RegHalts (subCopyProg src dst tmp) regs (updReg regs dst (regs dst - regs src)) := by
  have hPhase2 : ∀ m (r : ℕ → ℕ), r tmp = m →
      ∃ k, RegSteps (subCopyProg src dst tmp) k 3 r 5 (updReg (updReg r tmp 0) src (r src + m)) := by
    intro m
    induction m with
    | zero =>
        intro r hr
        have heq : updReg (updReg r tmp 0) src (r src + 0) = r := by
          funext j; simp only [updReg]
          by_cases h1' : j = src
          · subst h1'; simp
          · by_cases h2' : j = tmp
            · subst h2'; simp [h1', hr]
            · simp [h1', h2']
        rw [heq]
        exact ⟨1, RegSteps.step (by simp [subCopyProg, mkDec, stepReg, hr]) (RegSteps.refl _ _)⟩
    | succ m ih =>
        intro r hr
        have hs1 : stepReg (subCopyProg src dst tmp) 3 r = some (4, updReg r tmp m) := by
          simp [subCopyProg, mkDec, stepReg, hr]
        have hs2 : stepReg (subCopyProg src dst tmp) 4 (updReg r tmp m) =
            some (3, updReg (updReg r tmp m) src (r src + 1)) := by
          simp [subCopyProg, mkInc, stepReg, updReg, h2]
        let r' := updReg (updReg r tmp m) src (r src + 1)
        rcases ih r' (by simp [r', updReg, h2.symm]) with ⟨k, hk⟩
        have hfin : updReg (updReg r' tmp 0) src (r' src + m) =
            updReg (updReg r tmp 0) src (r src + (m + 1)) := by
          funext j; simp only [r', updReg]
          by_cases hj1 : j = src
          · subst hj1; simp; omega
          · by_cases hj2 : j = tmp
            · subst hj2; simp [hj1]
            · simp [hj1, hj2]
        rw [hfin] at hk
        exact ⟨k + 2, RegSteps.step hs1 (RegSteps.step hs2 hk)⟩
  have hPhase1 : ∀ n (r : ℕ → ℕ), r src = n →
      ∃ k, RegSteps (subCopyProg src dst tmp) k 0 r 3
        (updReg (updReg (updReg r src 0) dst (r dst - n)) tmp (r tmp + n)) := by
    intro n
    induction n with
    | zero =>
        intro r hr
        have heq : updReg (updReg (updReg r src 0) dst (r dst - 0)) tmp (r tmp + 0) = r := by
          funext j; simp only [updReg]
          by_cases j1 : j = tmp
          · subst j1; simp
          · by_cases j2 : j = dst
            · subst j2; simp [j1]
            · by_cases j3 : j = src
              · subst j3; simp [j1, j2, hr]
              · simp [j1, j2, j3]
        rw [heq]
        exact ⟨1, RegSteps.step (by simp [subCopyProg, mkDec, stepReg, hr]) (RegSteps.refl _ _)⟩
    | succ n ih =>
        intro r hr
        have hs1 : stepReg (subCopyProg src dst tmp) 0 r = some (1, updReg r src n) := by
          simp [subCopyProg, mkDec, stepReg, hr]
        let r1 := updReg (updReg r src n) dst (r dst - 1)
        have hs2 : stepReg (subCopyProg src dst tmp) 1 (updReg r src n) = some (2, r1) := by
          simp only [subCopyProg, mkDec, stepReg, List.getElem?_cons_succ, List.getElem?_cons_zero,
            updReg, h1.symm, ↓reduceIte]
          by_cases hd0 : r dst = 0
          · simp only [hd0, ↓reduceIte, Option.some.injEq, Prod.mk.injEq, true_and]
            funext j; simp only [r1, updReg]
            by_cases hj : j = dst
            · subst hj; simp [h1.symm, hd0]
            · simp [hj]
          · simp [hd0, r1]
        have hs3 : stepReg (subCopyProg src dst tmp) 2 r1 =
            some (0, updReg r1 tmp (r tmp + 1)) := by
          simp [subCopyProg, mkInc, stepReg, r1, updReg, h2.symm, h3.symm]
        let r2 := updReg r1 tmp (r tmp + 1)
        rcases ih r2 (by simp [r2, r1, updReg, h1, h2]) with ⟨k, hk⟩
        have hfin : updReg (updReg (updReg r2 src 0) dst (r2 dst - n)) tmp (r2 tmp + n) =
            updReg (updReg (updReg r src 0) dst (r dst - (n + 1))) tmp (r tmp + (n + 1)) := by
          funext j
          by_cases j1 : j = tmp
          · subst j1; simp [r2, r1, updReg]; omega
          · by_cases j2 : j = dst
            · subst j2; simp [r2, r1, updReg, j1]; omega
            · by_cases j3 : j = src
              · subst j3; simp [r2, updReg, j1, j2]
              · simp [r2, r1, updReg, j1, j2, j3]
        rw [hfin] at hk
        exact ⟨k + 3, RegSteps.step hs1 (RegSteps.step hs2 (RegSteps.step hs3 hk))⟩
  rcases hPhase1 (regs src) regs rfl with ⟨k₁, hk1⟩
  let rMid := updReg (updReg (updReg regs src 0) dst (regs dst - regs src)) tmp (regs tmp + regs src)
  rcases hPhase2 (regs src) rMid (by simp [rMid, updReg, htmp]) with ⟨k₂, hk2⟩
  have hfin : updReg (updReg rMid tmp 0) src (rMid src + regs src) =
      updReg regs dst (regs dst - regs src) := by
    funext j
    by_cases j1 : j = src
    · subst j1; simp [rMid, updReg, h1, h2]
    · by_cases j2 : j = tmp
      · subst j2; simp [rMid, updReg, j1, h3.symm, htmp]
      · by_cases j3 : j = dst
        · subst j3; simp [rMid, updReg, j1, j2]
        · simp [rMid, updReg, j1, j2, j3]
  rw [hfin] at hk2
  exact ⟨k₁ + k₂, regSteps_trans hk1 hk2⟩

/-- Lift `RegSteps` of a prefix program `P` into `P ++ Q`. -/
private theorem regSteps_append_right {P Q : RegProg} {k pc₁ pc₂ : ℕ} {r₁ r₂ : ℕ → ℕ}
    (h : RegSteps P k pc₁ r₁ pc₂ r₂) : RegSteps (P ++ Q) k pc₁ r₁ pc₂ r₂ := by
  induction h with
  | refl => exact RegSteps.refl _ _
  | @step k pc pc' pc₂ r r' r₂ hs _ ih =>
      have hlt : pc < P.length := by
        unfold stepReg at hs
        by_contra hge
        rw [List.getElem?_eq_none (by omega)] at hs
        cases hs
      exact RegSteps.step (by rw [stepReg_left_append hlt]; exact hs) ih

/-- Lift `RegSteps` of a shifted subprogram embedded at offset `off = pre.length` inside `pre ++ shiftPC off body ++ post`. -/
private theorem regSteps_embed {pre body post : RegProg} {off k pc₁ pc₂ : ℕ} {r₁ r₂ : ℕ → ℕ}
    (hoff : off = pre.length) (h : RegSteps body k pc₁ r₁ pc₂ r₂) :
    RegSteps (pre ++ shiftPC off body ++ post) k (off + pc₁) r₁ (off + pc₂) r₂ := by
  subst hoff
  exact regSteps_append_right (regSteps_lift_right h)

private theorem stepReg_at_offset (pre : RegProg) (instr : RInstr) (post : RegProg) {pc : ℕ}
    (hpc : pc = pre.length) (r : ℕ → ℕ) :
    stepReg (pre ++ instr :: post) pc r = stepReg [instr] 0 r := by
  subst hpc; simp [stepReg]

private theorem ifLtProg_halts {a b t1 t2 t3 : ℕ} {P Q : RegProg}
    (hab1 : a ≠ t1) (hab2 : a ≠ t2) (hab3 : a ≠ t3)
    (hbb1 : b ≠ t1) (hbb2 : b ≠ t2) (hbb3 : b ≠ t3)
    (h12 : t1 ≠ t2) (h13 : t1 ≠ t3) (h23 : t2 ≠ t3)
    (regs rOut : ℕ → ℕ)
    (ht1 : regs t1 = 0) (ht2 : regs t2 = 0) (ht3 : regs t3 = 0)
    (hBranch : if regs a < regs b then RegHalts P regs rOut ∧ rOut t1 = 0 else RegHalts Q regs rOut) :
    RegHalts (ifLtProg a b t1 t2 t3 P Q) regs rOut := by
  unfold ifLtProg
  dsimp only
  set prep := seqList [copyProg a t1 t3, copyProg b t2 t3]
  set loopPC := prep.length
  set thenBody := seqProg (clearProg t2) P
  set thenStart := loopPC + 2
  set elseStart := thenStart + thenBody.length + 1
  set elseBody := seqProg (clearProg t1) Q
  set endPC := elseStart + elseBody.length
  set full := prep ++ [mkDec t2 elseStart (loopPC + 1), mkDec t1 thenStart loopPC] ++
    shiftPC thenStart thenBody ++ [mkDec t1 endPC endPC] ++ shiftPC elseStart elseBody
  have hfullLen : full.length = endPC := by
    simp [full, endPC, elseStart, thenStart, loopPC, shiftPC_length]; omega
  rw [RegHalts, hfullLen]
  -- Phase 1: prep copies a -> t1 and b -> t2
  have hPrep : RegHalts prep regs (updReg (updReg regs t1 (regs a)) t2 (regs b)) := by
    have hc1 := copyProg_halts hab1 hab3 h13 regs ht3
    have hc2 := copyProg_halts hbb2 hbb3 h23 (updReg regs t1 (regs a)) (by simp [updReg, h13.symm, ht3])
    have hr1 : updReg regs t1 (regs t1 + regs a) = updReg regs t1 (regs a) := by simp [ht1]
    have hr2 : updReg (updReg regs t1 (regs a)) t2 ((updReg regs t1 (regs a)) t2 + (updReg regs t1 (regs a)) b) =
        updReg (updReg regs t1 (regs a)) t2 (regs b) := by
      simp [updReg, h12.symm, hbb1, ht2]
    rw [hr1] at hc1; rw [hr2] at hc2
    have hwf1 := wf_copyProg a t1 t3
    have hwf2 := wf_copyProg b t2 t3
    change RegHalts (seqProg (copyProg a t1 t3) (seqProg (copyProg b t2 t3) [])) regs _
    rw [regHalts_seq_iff hwf1]
    refine ⟨_, hc1, ?_⟩
    rw [regHalts_seq_iff hwf2]
    exact ⟨_, hc2, ⟨0, RegSteps.refl _ _⟩⟩
  rcases hPrep with ⟨kPrep, hkPrep⟩
  have hkPrepFull : RegSteps full kPrep 0 regs loopPC (updReg (updReg regs t1 (regs a)) t2 (regs b)) := by
    have hfullEq : full = prep ++ ([mkDec t2 elseStart (loopPC + 1), mkDec t1 thenStart loopPC] ++
        shiftPC thenStart thenBody ++ [mkDec t1 endPC endPC] ++ shiftPC elseStart elseBody) := by
      simp [full, List.append_assoc]
    rw [hfullEq]
    exact regSteps_append_right hkPrep
  -- Phase 2: comparison loop
  have hStepLoop0 : ∀ r, stepReg full loopPC r =
      if r t2 = 0 then some (elseStart, r) else some (loopPC + 1, updReg r t2 (r t2 - 1)) := by
    intro r
    have hfullEq : full = prep ++ (mkDec t2 elseStart (loopPC + 1)) ::
        (mkDec t1 thenStart loopPC :: (shiftPC thenStart thenBody ++ [mkDec t1 endPC endPC] ++ shiftPC elseStart elseBody)) := by
      simp [full, List.append_assoc]
    rw [hfullEq, stepReg_at_offset _ _ _ rfl]; simp [stepReg, mkDec]
  have hStepLoop1 : ∀ r, stepReg full (loopPC + 1) r =
      if r t1 = 0 then some (thenStart, r) else some (loopPC, updReg r t1 (r t1 - 1)) := by
    intro r
    have hfullEq : full = (prep ++ [mkDec t2 elseStart (loopPC + 1)]) ++
        (mkDec t1 thenStart loopPC) :: (shiftPC thenStart thenBody ++ [mkDec t1 endPC endPC] ++ shiftPC elseStart elseBody) := by
      simp [full, List.append_assoc]
    rw [hfullEq, stepReg_at_offset _ _ _ (by simp [loopPC])]; simp [stepReg, mkDec]
  have hCmp : ∀ x y (r : ℕ → ℕ), r t1 = x → r t2 = y →
      if x < y then ∃ k, RegSteps full k loopPC r thenStart (updReg (updReg r t1 0) t2 (y - x - 1))
      else ∃ k, RegSteps full k loopPC r elseStart (updReg (updReg r t1 (x - y)) t2 0) := by
    intro x
    induction x with
    | zero =>
        intro y r h1 h2
        cases y with
        | zero =>
            simp only [Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero]
            have heq : updReg (updReg r t1 0) t2 0 = r := by
              funext j; simp only [updReg]
              by_cases j1 : j = t2
              · subst j1; simp [h2]
              · by_cases j2 : j = t1
                · subst j2; simp [j1, h1]
                · simp [j1, j2]
            rw [heq]
            exact ⟨1, RegSteps.step (by rw [hStepLoop0]; simp [h2]) (RegSteps.refl _ _)⟩
        | succ y' =>
            simp only [Nat.zero_lt_succ, ↓reduceIte, Nat.sub_zero, Nat.add_sub_cancel]
            have hs0 : stepReg full loopPC r = some (loopPC + 1, updReg r t2 y') := by
              rw [hStepLoop0]; simp [h2]
            have hs1 : stepReg full (loopPC + 1) (updReg r t2 y') = some (thenStart, updReg r t2 y') := by
              rw [hStepLoop1]; simp [updReg, h12, h1]
            have heq : updReg (updReg r t1 0) t2 y' = updReg r t2 y' := by
              funext j; simp only [updReg]
              by_cases j1 : j = t2
              · subst j1; simp
              · by_cases j2 : j = t1
                · subst j2; simp [j1, h1]
                · simp [j1, j2]
            rw [heq]
            exact ⟨2, RegSteps.step hs0 (RegSteps.step hs1 (RegSteps.refl _ _))⟩
    | succ x' ih =>
        intro y r h1 h2
        cases y with
        | zero =>
            simp only [Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero]
            have heq : updReg (updReg r t1 (x' + 1)) t2 0 = r := by
              funext j; simp only [updReg]
              by_cases j1 : j = t2
              · subst j1; simp [h2]
              · by_cases j2 : j = t1
                · subst j2; simp [j1, h1]
                · simp [j1, j2]
            rw [heq]
            exact ⟨1, RegSteps.step (by rw [hStepLoop0]; simp [h2]) (RegSteps.refl _ _)⟩
        | succ y' =>
            have hs0 : stepReg full loopPC r = some (loopPC + 1, updReg r t2 y') := by
              rw [hStepLoop0]; simp [h2]
            have hs1 : stepReg full (loopPC + 1) (updReg r t2 y') =
                some (loopPC, updReg (updReg r t2 y') t1 x') := by
              rw [hStepLoop1]; simp [updReg, h12, h1]
            let r' := updReg (updReg r t2 y') t1 x'
            have hrec := ih y' r' (by simp [r', updReg]) (by simp [r', updReg, h12.symm])
            have hltIff : (x' + 1 < y' + 1) ↔ (x' < y') := Nat.succ_lt_succ_iff
            by_cases hlt : x' < y'
            · simp only [hltIff, hlt, ↓reduceIte] at hrec ⊢
              rcases hrec with ⟨k, hk⟩
              have hfin : updReg (updReg r' t1 0) t2 (y' - x' - 1) =
                  updReg (updReg r t1 0) t2 (y' + 1 - (x' + 1) - 1) := by
                funext j; simp only [r', updReg]
                by_cases j1 : j = t2
                · subst j1; simp
                · by_cases j2 : j = t1
                  · subst j2; simp [j1]
                  · simp [j1, j2]
              rw [hfin] at hk
              exact ⟨k + 2, RegSteps.step hs0 (RegSteps.step hs1 hk)⟩
            · simp only [hltIff, hlt, ↓reduceIte] at hrec ⊢
              rcases hrec with ⟨k, hk⟩
              have hfin : updReg (updReg r' t1 (x' - y')) t2 0 =
                  updReg (updReg r t1 (x' + 1 - (y' + 1))) t2 0 := by
                funext j; simp only [r', updReg]
                by_cases j1 : j = t2
                · subst j1; simp
                · by_cases j2 : j = t1
                  · subst j2; simp [j1]
                  · simp [j1, j2]
              rw [hfin] at hk
              exact ⟨k + 2, RegSteps.step hs0 (RegSteps.step hs1 hk)⟩
  let rStart := updReg (updReg regs t1 (regs a)) t2 (regs b)
  have hCmpRun := hCmp (regs a) (regs b) rStart
    (by simp [rStart, updReg, h12]) (by simp [rStart, updReg])
  by_cases hlt : regs a < regs b
  · simp only [hlt, ↓reduceIte] at hCmpRun hBranch
    rcases hCmpRun with ⟨kCmp, hkCmp⟩
    rcases hBranch with ⟨⟨kP, hkP⟩, hrOutT1⟩
    let rAtThen := updReg (updReg rStart t1 0) t2 (regs b - regs a - 1)
    have hClr : RegHalts (clearProg t2) rAtThen regs := by
      have hc := clearProg_halts t2 rAtThen
      have heq : updReg rAtThen t2 0 = regs := by
        funext j; simp only [rAtThen, rStart, updReg]
        by_cases j1 : j = t2
        · subst j1; simp [ht2]
        · by_cases j2 : j = t1
          · subst j2; simp [j1, ht1]
          · simp [j1, j2]
      rwa [heq] at hc
    rcases hClr with ⟨kClr, hkClr⟩
    have hThenRun : RegSteps thenBody (kClr + kP) 0 rAtThen thenBody.length rOut :=
      regSteps_seq (wf_clearProg t2) hkClr hkP
    have hfullSplit : full = (prep ++ [mkDec t2 elseStart (loopPC + 1), mkDec t1 thenStart loopPC]) ++
        shiftPC thenStart thenBody ++ ([mkDec t1 endPC endPC] ++ shiftPC elseStart elseBody) := by
      simp [full, List.append_assoc]
    have hThenFull : RegSteps full (kClr + kP) thenStart rAtThen (thenStart + thenBody.length) rOut := by
      rw [hfullSplit]
      simpa using regSteps_embed (pre := prep ++ [mkDec t2 elseStart (loopPC + 1), mkDec t1 thenStart loopPC])
        (post := [mkDec t1 endPC endPC] ++ shiftPC elseStart elseBody) (hoff := by simp [thenStart, loopPC]) hThenRun
    have hJump : stepReg full (thenStart + thenBody.length) rOut = some (endPC, rOut) := by
      have hfullEq : full = (prep ++ [mkDec t2 elseStart (loopPC + 1), mkDec t1 thenStart loopPC] ++
          shiftPC thenStart thenBody) ++ (mkDec t1 endPC endPC) :: shiftPC elseStart elseBody := by
        simp [full, List.append_assoc]
      rw [hfullEq, stepReg_at_offset _ _ _ (by simp [thenStart, loopPC, shiftPC_length]; omega)]
      simp [stepReg, mkDec, hrOutT1]
    exact ⟨_, regSteps_trans (regSteps_trans (regSteps_trans hkPrepFull hkCmp) hThenFull)
        (RegSteps.step hJump (RegSteps.refl _ _))⟩
  · simp only [hlt, ↓reduceIte] at hCmpRun hBranch
    rcases hCmpRun with ⟨kCmp, hkCmp⟩
    rcases hBranch with ⟨kQ, hkQ⟩
    let rAtElse := updReg (updReg rStart t1 (regs a - regs b)) t2 0
    have hClr : RegHalts (clearProg t1) rAtElse regs := by
      have hc := clearProg_halts t1 rAtElse
      have heq : updReg rAtElse t1 0 = regs := by
        funext j; simp only [rAtElse, rStart, updReg]
        by_cases j1 : j = t1
        · subst j1; simp [ht1]
        · by_cases j2 : j = t2
          · subst j2; simp [j1, ht2]
          · simp [j1, j2]
      rwa [heq] at hc
    rcases hClr with ⟨kClr, hkClr⟩
    have hElseRun : RegSteps elseBody (kClr + kQ) 0 rAtElse elseBody.length rOut :=
      regSteps_seq (wf_clearProg t1) hkClr hkQ
    have hfullSplit : full = (prep ++ [mkDec t2 elseStart (loopPC + 1), mkDec t1 thenStart loopPC] ++
        shiftPC thenStart thenBody ++ [mkDec t1 endPC endPC]) ++
        shiftPC elseStart elseBody ++ [] := by
      simp [full]
    have hElseFull : RegSteps full (kClr + kQ) elseStart rAtElse endPC rOut := by
      rw [hfullSplit]
      simpa [endPC] using regSteps_embed (pre := prep ++ [mkDec t2 elseStart (loopPC + 1), mkDec t1 thenStart loopPC] ++
          shiftPC thenStart thenBody ++ [mkDec t1 endPC endPC]) (post := [])
        (hoff := by simp [elseStart, thenStart, loopPC, shiftPC_length]; omega) hElseRun
    exact ⟨_, regSteps_trans (regSteps_trans hkPrepFull hkCmp) hElseFull⟩

private theorem mulAddProg_halts {a b dst t1 t2 : ℕ}
    (ha1 : a ≠ t1) (ha2 : a ≠ t2) (hb1 : b ≠ dst) (hb2 : b ≠ t2) (hd2 : dst ≠ t2)
    (h12 : t1 ≠ t2) (hb1' : b ≠ t1) (hd1 : dst ≠ t1)
    (regs : ℕ → ℕ) (ht1 : regs t1 = 0) (ht2 : regs t2 = 0) :
    RegHalts (mulAddProg a b dst t1 t2) regs (updReg regs dst (regs dst + regs a * regs b)) := by
  unfold mulAddProg
  dsimp only
  set copyA := copyProg a t1 t2
  set loopPC := copyA.length
  set addB := copyProg b dst t2
  set endPC := loopPC + 1 + addB.length + 1
  set full := copyA ++ [mkDec t1 endPC (loopPC + 1)] ++ shiftPC (loopPC + 1) addB ++ [mkDec t2 loopPC loopPC]
  have hlen : full.length = endPC := by simp [full, endPC, loopPC, shiftPC_length]; omega
  rw [RegHalts, hlen]
  have hcA := copyProg_halts ha1 ha2 h12 regs ht2
  have hrA : updReg regs t1 (regs t1 + regs a) = updReg regs t1 (regs a) := by simp [ht1]
  rw [hrA] at hcA
  rcases hcA with ⟨kA, hkA⟩
  have hkAFull : RegSteps full kA 0 regs loopPC (updReg regs t1 (regs a)) := by
    have hfullEq : full = copyA ++ ([mkDec t1 endPC (loopPC + 1)] ++ shiftPC (loopPC + 1) addB ++ [mkDec t2 loopPC loopPC]) := by
      simp [full, List.append_assoc]
    rw [hfullEq]
    exact regSteps_append_right hkA
  have hLoop : ∀ n (r : ℕ → ℕ), r t1 = n → r t2 = 0 →
      ∃ k, RegSteps full k loopPC r endPC (updReg (updReg r t1 0) dst (r dst + n * r b)) := by
    intro n
    induction n with
    | zero =>
        intro r hr1 _
        have hstep : stepReg full loopPC r = some (endPC, r) := by
          have hfullEq : full = copyA ++ (mkDec t1 endPC (loopPC + 1)) ::
              (shiftPC (loopPC + 1) addB ++ [mkDec t2 loopPC loopPC]) := by
            simp [full, List.append_assoc]
          rw [hfullEq, stepReg_at_offset _ _ _ rfl]; simp [stepReg, mkDec, hr1]
        have heq : updReg (updReg r t1 0) dst (r dst + 0 * r b) = r := by
          funext j; simp only [updReg]
          by_cases j1 : j = dst
          · subst j1; simp
          · by_cases j2 : j = t1
            · subst j2; simp [j1, hr1]
            · simp [j1, j2]
        rw [heq]
        exact ⟨1, RegSteps.step hstep (RegSteps.refl _ _)⟩
    | succ n ih =>
        intro r hr1 hr2
        have hstep : stepReg full loopPC r = some (loopPC + 1, updReg r t1 n) := by
          have hfullEq : full = copyA ++ (mkDec t1 endPC (loopPC + 1)) ::
              (shiftPC (loopPC + 1) addB ++ [mkDec t2 loopPC loopPC]) := by
            simp [full, List.append_assoc]
          rw [hfullEq, stepReg_at_offset _ _ _ rfl]; simp [stepReg, mkDec, hr1]
        let r1 := updReg r t1 n
        rcases copyProg_halts hb1 hb2 hd2 r1 (by simp [r1, updReg, h12.symm, hr2]) with ⟨kB, hkB⟩
        let r2 := updReg r1 dst (r1 dst + r1 b)
        have hkBFull : RegSteps full kB (loopPC + 1) r1 (loopPC + 1 + addB.length) r2 := by
          have hfullEq : full = (copyA ++ [mkDec t1 endPC (loopPC + 1)]) ++
              shiftPC (loopPC + 1) addB ++ [mkDec t2 loopPC loopPC] := by
            simp [full]
          rw [hfullEq]
          simpa using regSteps_embed (pre := copyA ++ [mkDec t1 endPC (loopPC + 1)])
            (post := [mkDec t2 loopPC loopPC]) (hoff := by simp [loopPC]) hkB
        have hBack : stepReg full (loopPC + 1 + addB.length) r2 = some (loopPC, r2) := by
          have hfullEq : full = (copyA ++ [mkDec t1 endPC (loopPC + 1)] ++ shiftPC (loopPC + 1) addB) ++
              (mkDec t2 loopPC loopPC) :: [] := by simp [full]
          have hr2t2 : r2 t2 = 0 := by simp [r2, r1, updReg, hd2.symm, h12.symm, hr2]
          rw [hfullEq, stepReg_at_offset _ _ _ (by simp [loopPC, shiftPC_length]; omega)]; simp [stepReg, mkDec, hr2t2]
        rcases ih r2 (by simp [r2, r1, updReg, hd1.symm]) (by simp [r2, r1, updReg, hd2.symm, h12.symm, hr2]) with
          ⟨kRest, hkRest⟩
        have hfin : updReg (updReg r2 t1 0) dst (r2 dst + n * r2 b) =
            updReg (updReg r t1 0) dst (r dst + (n + 1) * r b) := by
          funext j
          by_cases j1 : j = dst
          · subst j1; simp [r2, r1, updReg, hb1, hb1', hd1]; rw [Nat.add_mul, Nat.one_mul]; omega
          · by_cases j2 : j = t1
            · subst j2; simp [r2, updReg, j1]
            · simp [r2, r1, updReg, j1, j2]
        rw [hfin] at hkRest
        exact ⟨_, regSteps_trans (RegSteps.step hstep hkBFull) (RegSteps.step hBack hkRest)⟩
  let rA := updReg regs t1 (regs a)
  rcases hLoop (regs a) rA (by simp [rA, updReg]) (by simp [rA, updReg, h12.symm, ht2]) with ⟨kL, hkL⟩
  have hfin : updReg (updReg rA t1 0) dst (rA dst + regs a * rA b) =
      updReg regs dst (regs dst + regs a * regs b) := by
    funext j; simp only [rA, updReg, hd1, hb1', ↓reduceIte]
    by_cases j1 : j = dst
    · subst j1; simp
    · by_cases j2 : j = t1
      · subst j2; simp [j1, ht1]
      · simp [j1, j2]
  rw [hfin] at hkL
  exact ⟨kA + kL, regSteps_trans hkAFull hkL⟩

/-- Helper: clean initial register bank for `r0 = x`, all `r ≥ 1` = 0. -/
def initRegs (x : ℕ) : ℕ → ℕ := fun j => if j = 0 then x else 0

private theorem pairProg_halts (a b : ℕ) :
    RegHalts pairProg (fun j => if j = 1 then a else if j = 2 then b else 0) (initRegs (Nat.pair a b)) := by
  let r0 : ℕ → ℕ := fun j => if j = 1 then a else if j = 2 then b else 0
  have ha : r0 1 = a := by simp [r0]
  have hb : r0 2 = b := by simp [r0]
  unfold pairProg
  apply ifLtProg_halts (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) r0 (initRegs (Nat.pair a b)) (by simp [r0]) (by simp [r0]) (by simp [r0])
  rw [ha, hb]
  by_cases hlt : a < b
  · simp only [hlt, ↓reduceIte]
    refine ⟨?_, by simp [initRegs]⟩
    have hmul := mulAddProg_halts (a := 2) (b := 2) (dst := 0) (t1 := 3) (t2 := 4)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      r0 (by simp [r0]) (by simp [r0])
    let r1 := updReg r0 0 (r0 0 + r0 2 * r0 2)
    have hmov := addMoveProg_halts (src := 1) (dst := 0) (by decide) r1
    let r2 := updReg (updReg r1 1 0) 0 (r1 0 + r1 1)
    have hclr := clearProg_halts 2 r2
    have hfin : updReg r2 2 0 = initRegs (Nat.pair a b) := by
      funext j
      simp only [r2, r1, r0, updReg, initRegs, Nat.pair, hlt, ↓reduceIte]
      by_cases j2 : j = 2
      · subst j2; simp
      · by_cases j0 : j = 0
        · subst j0; simp
        · by_cases j1 : j = 1
          · subst j1; simp [j0]
          · simp [j0, j1, j2]
    rw [hfin] at hclr
    change RegHalts (seqProg (mulAddProg 2 2 0 3 4) (seqProg (addMoveProg 1 0) (seqProg (clearProg 2) []))) r0 _
    rw [regHalts_seq_iff (wf_mulAddProg 2 2 0 3 4)]
    refine ⟨r1, hmul, ?_⟩
    rw [regHalts_seq_iff (wf_addMoveProg 1 0)]
    refine ⟨r2, hmov, ?_⟩
    rw [regHalts_seq_iff (wf_clearProg 2)]
    exact ⟨_, hclr, ⟨0, RegSteps.refl _ _⟩⟩
  · simp only [hlt, ↓reduceIte]
    have hmul := mulAddProg_halts (a := 1) (b := 1) (dst := 0) (t1 := 3) (t2 := 4)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      r0 (by simp [r0]) (by simp [r0])
    let r1 := updReg r0 0 (r0 0 + r0 1 * r0 1)
    have hmov1 := addMoveProg_halts (src := 1) (dst := 0) (by decide) r1
    let r2 := updReg (updReg r1 1 0) 0 (r1 0 + r1 1)
    have hmov2 := addMoveProg_halts (src := 2) (dst := 0) (by decide) r2
    have hfin : updReg (updReg r2 2 0) 0 (r2 0 + r2 2) = initRegs (Nat.pair a b) := by
      funext j
      simp only [r2, r1, r0, updReg, initRegs, Nat.pair, hlt, ↓reduceIte]
      by_cases j0 : j = 0
      · subst j0; simp
      · by_cases j2 : j = 2
        · subst j2; simp [j0]
        · by_cases j1 : j = 1
          · subst j1; simp [j0, j2]
          · simp [j0, j1, j2]
    rw [hfin] at hmov2
    change RegHalts (seqProg (mulAddProg 1 1 0 3 4) (seqProg (addMoveProg 1 0) (seqProg (addMoveProg 2 0) []))) r0 _
    rw [regHalts_seq_iff (wf_mulAddProg 1 1 0 3 4)]
    refine ⟨r1, hmul, ?_⟩
    rw [regHalts_seq_iff (wf_addMoveProg 1 0)]
    refine ⟨r2, hmov1, ?_⟩
    rw [regHalts_seq_iff (wf_addMoveProg 2 0)]
    exact ⟨_, hmov2, ⟨0, RegSteps.refl _ _⟩⟩

private theorem unpairProg_halts (n : ℕ) :
    RegHalts unpairProg (initRegs n) (fun j => if j = 1 then n.unpair.1 else if j = 2 then n.unpair.2 else 0) := by
  unfold unpairProg
  dsimp only
  set init := seqList [addMoveProg 0 5, [mkInc 4 1]]
  set loopPC := init.length
  set cmpCopy := seqList [copyProg 5 6 8, copyProg 4 7 8]
  set cmpLoop := loopPC + cmpCopy.length
  set finish := seqList [
    clearProg 7,
    clearProg 4,
    ifLtProg 5 3 6 7 8
      (seqList [addMoveProg 5 1, addMoveProg 3 2])
      (seqList [subCopyProg 3 5 8, addMoveProg 3 1, addMoveProg 5 2])
  ]
  set contBody := seqList [clearProg 6, subCopyProg 4 5 8, [mkInc 3 1, mkInc 4 2, mkInc 4 3]]
  set finishStart := cmpLoop + 2
  set contStart := finishStart + finish.length + 1
  set endPC := contStart + contBody.length + 1
  set full := init ++ shiftPC loopPC cmpCopy ++
    [mkDec 7 contStart (cmpLoop + 1), mkDec 6 finishStart cmpLoop] ++
    shiftPC finishStart finish ++ [mkDec 6 endPC endPC] ++
    shiftPC contStart contBody ++ [mkDec 6 loopPC loopPC]
  have hfullLen : full.length = endPC := by
    simp [full, endPC, contStart, finishStart, cmpLoop, loopPC, shiftPC_length]; omega
  rw [RegHalts, hfullLen]
  -- Initial state after init: r3 = 0, r4 = 1, r5 = n, others = 0
  let mkState (s rem : ℕ) : ℕ → ℕ :=
    fun j => if j = 3 then s else if j = 4 then 2 * s + 1 else if j = 5 then rem else 0
  have hInitRun : ∃ k, RegSteps full k 0 (initRegs n) loopPC (mkState 0 n) := by
    have hm := addMoveProg_halts (src := 0) (dst := 5) (by decide) (initRegs n)
    have hInitH : RegHalts init (initRegs n) (mkState 0 n) := by
      change RegHalts (seqProg (addMoveProg 0 5) (seqProg [mkInc 4 1] [])) (initRegs n) _
      rw [regHalts_seq_iff (wf_addMoveProg 0 5)]
      refine ⟨_, hm, ?_⟩
      rw [regHalts_seq_iff (by intro x hx; simp [mkInc] at hx ⊢; subst hx; exact Or.inl ⟨rfl, by dsimp; omega⟩)]
      refine ⟨mkState 0 n, ⟨1, RegSteps.step ?_ (RegSteps.refl _ _)⟩, ⟨0, RegSteps.refl _ _⟩⟩
      simp only [stepReg, mkInc, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq,
        List.length_singleton, true_and]
      funext j; simp only [updReg, initRegs, mkState]
      by_cases j4 : j = 4
      · subst j4; simp
      · by_cases j5 : j = 5
        · subst j5; simp [j4]
        · by_cases j3 : j = 3
          · subst j3; simp [j4, j5]
          · by_cases j0 : j = 0
            · subst j0; simp [j4, j5, j3]
            · simp [j4, j5, j3, j0]
    rcases hInitH with ⟨k, hk⟩
    have hfullEq : full = init ++ (shiftPC loopPC cmpCopy ++
        [mkDec 7 contStart (cmpLoop + 1), mkDec 6 finishStart cmpLoop] ++
        shiftPC finishStart finish ++ [mkDec 6 endPC endPC] ++
        shiftPC contStart contBody ++ [mkDec 6 loopPC loopPC]) := by
      simp [full, List.append_assoc]
    rw [hfullEq]
    exact ⟨k, regSteps_append_right hk⟩
  -- Step lemmas for cmpLoop and cmpLoop + 1
  have hStep0 : ∀ r, stepReg full cmpLoop r =
      if r 7 = 0 then some (contStart, r) else some (cmpLoop + 1, updReg r 7 (r 7 - 1)) := by
    intro r
    have hfullEq : full = (init ++ shiftPC loopPC cmpCopy) ++ (mkDec 7 contStart (cmpLoop + 1)) ::
        (mkDec 6 finishStart cmpLoop :: (shiftPC finishStart finish ++ [mkDec 6 endPC endPC] ++
          shiftPC contStart contBody ++ [mkDec 6 loopPC loopPC])) := by simp [full, List.append_assoc]
    rw [hfullEq, stepReg_at_offset _ _ _ (by simp [cmpLoop, loopPC, shiftPC_length])]; simp [stepReg, mkDec]
  have hStep1 : ∀ r, stepReg full (cmpLoop + 1) r =
      if r 6 = 0 then some (finishStart, r) else some (cmpLoop, updReg r 6 (r 6 - 1)) := by
    intro r
    have hfullEq : full = (init ++ shiftPC loopPC cmpCopy ++ [mkDec 7 contStart (cmpLoop + 1)]) ++
        (mkDec 6 finishStart cmpLoop) :: (shiftPC finishStart finish ++ [mkDec 6 endPC endPC] ++
          shiftPC contStart contBody ++ [mkDec 6 loopPC loopPC]) := by simp [full, List.append_assoc]
    rw [hfullEq, stepReg_at_offset _ _ _ (by simp [cmpLoop, loopPC, shiftPC_length]; omega)]; simp [stepReg, mkDec]
  have hCmpLoop : ∀ x y (r : ℕ → ℕ), r 6 = x → r 7 = y →
      if x < y then ∃ k, RegSteps full k cmpLoop r finishStart (updReg (updReg r 6 0) 7 (y - x - 1))
      else ∃ k, RegSteps full k cmpLoop r contStart (updReg (updReg r 6 (x - y)) 7 0) := by
    intro x
    induction x with
    | zero =>
        intro y r h6 h7
        cases y with
        | zero =>
            simp only [Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero]
            have heq : updReg (updReg r 6 0) 7 0 = r := by
              funext j; simp only [updReg]
              by_cases j7 : j = 7
              · subst j7; simp [h7]
              · by_cases j6 : j = 6
                · subst j6; simp [j7, h6]
                · simp [j7, j6]
            rw [heq]
            exact ⟨1, RegSteps.step (by rw [hStep0]; simp [h7]) (RegSteps.refl _ _)⟩
        | succ y' =>
            simp only [Nat.zero_lt_succ, ↓reduceIte, Nat.sub_zero, Nat.add_sub_cancel]
            have hs0 : stepReg full cmpLoop r = some (cmpLoop + 1, updReg r 7 y') := by
              rw [hStep0]; simp [h7]
            have hs1 : stepReg full (cmpLoop + 1) (updReg r 7 y') = some (finishStart, updReg r 7 y') := by
              rw [hStep1]; simp [updReg, h6]
            have heq : updReg (updReg r 6 0) 7 y' = updReg r 7 y' := by
              funext j; simp only [updReg]
              by_cases j7 : j = 7
              · subst j7; simp
              · by_cases j6 : j = 6
                · subst j6; simp [j7, h6]
                · simp [j7, j6]
            rw [heq]
            exact ⟨2, RegSteps.step hs0 (RegSteps.step hs1 (RegSteps.refl _ _))⟩
    | succ x' ih =>
        intro y r h6 h7
        cases y with
        | zero =>
            simp only [Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero]
            have heq : updReg (updReg r 6 (x' + 1)) 7 0 = r := by
              funext j; simp only [updReg]
              by_cases j7 : j = 7
              · subst j7; simp [h7]
              · by_cases j6 : j = 6
                · subst j6; simp [j7, h6]
                · simp [j7, j6]
            rw [heq]
            exact ⟨1, RegSteps.step (by rw [hStep0]; simp [h7]) (RegSteps.refl _ _)⟩
        | succ y' =>
            have hs0 : stepReg full cmpLoop r = some (cmpLoop + 1, updReg r 7 y') := by
              rw [hStep0]; simp [h7]
            have hs1 : stepReg full (cmpLoop + 1) (updReg r 7 y') =
                some (cmpLoop, updReg (updReg r 7 y') 6 x') := by
              rw [hStep1]; simp [updReg, h6]
            let r' := updReg (updReg r 7 y') 6 x'
            have hrec := ih y' r' (by simp [r', updReg]) (by simp [r', updReg])
            have hltIff : (x' + 1 < y' + 1) ↔ (x' < y') := Nat.succ_lt_succ_iff
            by_cases hlt : x' < y'
            · simp only [hltIff, hlt, ↓reduceIte] at hrec ⊢
              rcases hrec with ⟨k, hk⟩
              have hfin : updReg (updReg r' 6 0) 7 (y' - x' - 1) =
                  updReg (updReg r 6 0) 7 (y' + 1 - (x' + 1) - 1) := by
                funext j; simp only [r', updReg]
                by_cases j7 : j = 7
                · subst j7; simp
                · by_cases j6 : j = 6
                  · subst j6; simp [j7]
                  · simp [j7, j6]
              rw [hfin] at hk
              exact ⟨k + 2, RegSteps.step hs0 (RegSteps.step hs1 hk)⟩
            · simp only [hltIff, hlt, ↓reduceIte] at hrec ⊢
              rcases hrec with ⟨k, hk⟩
              have hfin : updReg (updReg r' 6 (x' - y')) 7 0 =
                  updReg (updReg r 6 (x' + 1 - (y' + 1))) 7 0 := by
                funext j; simp only [r', updReg]
                by_cases j7 : j = 7
                · subst j7; simp
                · by_cases j6 : j = 6
                  · subst j6; simp [j7]
                  · simp [j7, j6]
              rw [hfin] at hk
              exact ⟨k + 2, RegSteps.step hs0 (RegSteps.step hs1 hk)⟩
  -- Main sqrt loop: by induction on rem!
  have hLoop : ∀ rem s, s * s + rem = n →
      ∃ k, RegSteps full k loopPC (mkState s rem) endPC
        (fun j => if j = 1 then n.unpair.1 else if j = 2 then n.unpair.2 else 0) := by
    intro rem
    induction rem using Nat.strong_induction_on with
    | ind rem ih =>
        intro s hsq
        -- Copy r5 -> r6 and r4 -> r7
        let rStart := updReg (updReg (mkState s rem) 6 rem) 7 (2 * s + 1)
        have hCmpCopyH : RegHalts cmpCopy (mkState s rem) rStart := by
          have hc1 := copyProg_halts (src := 5) (dst := 6) (tmp := 8) (by decide) (by decide) (by decide)
            (mkState s rem) (by simp [mkState])
          have hc2 := copyProg_halts (src := 4) (dst := 7) (tmp := 8) (by decide) (by decide) (by decide)
            (updReg (mkState s rem) 6 rem) (by simp [updReg, mkState])
          have hr1 : updReg (mkState s rem) 6 (mkState s rem 6 + mkState s rem 5) =
              updReg (mkState s rem) 6 rem := by simp [mkState]
          have hr2 : updReg (updReg (mkState s rem) 6 rem) 7
              (updReg (mkState s rem) 6 rem 7 + updReg (mkState s rem) 6 rem 4) = rStart := by
            simp [rStart, updReg, mkState]
          rw [hr1] at hc1; rw [hr2] at hc2
          change RegHalts (seqProg (copyProg 5 6 8) (seqProg (copyProg 4 7 8) [])) _ _
          rw [regHalts_seq_iff (wf_copyProg 5 6 8)]
          refine ⟨_, hc1, ?_⟩
          rw [regHalts_seq_iff (wf_copyProg 4 7 8)]
          exact ⟨_, hc2, ⟨0, RegSteps.refl _ _⟩⟩
        rcases hCmpCopyH with ⟨kCC, hkCC⟩
        have hkCCFull : RegSteps full kCC loopPC (mkState s rem) cmpLoop rStart := by
          have hfullEq : full = init ++ shiftPC loopPC cmpCopy ++
              ([mkDec 7 contStart (cmpLoop + 1), mkDec 6 finishStart cmpLoop] ++
               shiftPC finishStart finish ++ [mkDec 6 endPC endPC] ++
               shiftPC contStart contBody ++ [mkDec 6 loopPC loopPC]) := by simp [full, List.append_assoc]
          rw [hfullEq]
          simpa [cmpLoop] using regSteps_embed (pre := init)
            (post := [mkDec 7 contStart (cmpLoop + 1), mkDec 6 finishStart cmpLoop] ++
              shiftPC finishStart finish ++ [mkDec 6 endPC endPC] ++
              shiftPC contStart contBody ++ [mkDec 6 loopPC loopPC]) (hoff := rfl) hkCC
        have hCmp := hCmpLoop rem (2 * s + 1) rStart (by simp [rStart, updReg]) (by simp [rStart, updReg])
        by_cases hlt : rem < 2 * s + 1
        · simp only [hlt, ↓reduceIte] at hCmp
          rcases hCmp with ⟨kC, hkC⟩
          -- Now s = Nat.sqrt n and rem = n - s*s!
          have hsSqrt : Nat.sqrt n = s := by
            have h1 : s ≤ Nat.sqrt n := Nat.le_sqrt.2 (by omega)
            have h2 : Nat.sqrt n < s + 1 := Nat.sqrt_lt.2 (by
              have : (s + 1) * (s + 1) = s * s + (2 * s + 1) := by
                rw [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]; omega
              omega)
            omega
          have hremEq : n - s * s = rem := by omega
          let rAtFin := updReg (updReg rStart 6 0) 7 (2 * s + 1 - rem - 1)
          let rOut : ℕ → ℕ := fun j => if j = 1 then n.unpair.1 else if j = 2 then n.unpair.2 else 0
          have hFinH : RegHalts finish rAtFin rOut := by
            have hcl7 := clearProg_halts 7 rAtFin
            let rF1 := updReg rAtFin 7 0
            have hcl4 := clearProg_halts 4 rF1
            let rF2 := updReg rF1 4 0
            have hrF2 : rF2 = fun j => if j = 3 then s else if j = 5 then rem else 0 := by
              funext j; simp only [rF2, rF1, rAtFin, rStart, updReg, mkState]
              by_cases j4 : j = 4
              · subst j4; simp
              · by_cases j7 : j = 7
                · subst j7; simp [j4]
                · by_cases j6 : j = 6
                  · subst j6; simp [j4, j7]
                  · by_cases j3 : j = 3
                    · subst j3; simp [j4, j7, j6]
                    · by_cases j5 : j = 5
                      · subst j5; simp [j4, j7, j6, j3]
                      · simp [j4, j7, j6, j3, j5]
            have hIf : RegHalts (ifLtProg 5 3 6 7 8
                (seqList [addMoveProg 5 1, addMoveProg 3 2])
                (seqList [subCopyProg 3 5 8, addMoveProg 3 1, addMoveProg 5 2])) rF2 rOut := by
              apply ifLtProg_halts (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                (by decide) (by decide) (by decide) rF2 rOut (by simp [hrF2]) (by simp [hrF2]) (by simp [hrF2])
              have h5 : rF2 5 = rem := by simp [hrF2]
              have h3 : rF2 3 = s := by simp [hrF2]
              rw [h5, h3]
              by_cases hlt2 : rem < s
              · simp only [hlt2, ↓reduceIte]
                refine ⟨?_, by simp [rOut]⟩
                have hm1 := addMoveProg_halts (src := 5) (dst := 1) (by decide) rF2
                let rA1 := updReg (updReg rF2 5 0) 1 (rF2 1 + rF2 5)
                have hm2 := addMoveProg_halts (src := 3) (dst := 2) (by decide) rA1
                have hEnd : updReg (updReg rA1 3 0) 2 (rA1 2 + rA1 3) = rOut := by
                  funext j
                  have hunp : n.unpair = (rem, s) := by
                    simp [Nat.unpair, hsSqrt, hremEq, hlt2]
                  simp only [rA1, hrF2, updReg, rOut, hunp]
                  by_cases j2 : j = 2
                  · subst j2; simp
                  · by_cases j3 : j = 3
                    · subst j3; simp [j2]
                    · by_cases j1 : j = 1
                      · subst j1; simp [j2, j3]
                      · by_cases j5 : j = 5
                        · subst j5; simp [j2, j3, j1]
                        · simp [j2, j3, j1, j5]
                rw [hEnd] at hm2
                change RegHalts (seqProg (addMoveProg 5 1) (seqProg (addMoveProg 3 2) [])) rF2 rOut
                rw [regHalts_seq_iff (wf_addMoveProg 5 1)]
                refine ⟨rA1, hm1, ?_⟩
                rw [regHalts_seq_iff (wf_addMoveProg 3 2)]
                exact ⟨rOut, hm2, ⟨0, RegSteps.refl _ _⟩⟩
              · simp only [hlt2, ↓reduceIte]
                have hsub := subCopyProg_halts (src := 3) (dst := 5) (tmp := 8)
                  (by decide) (by decide) (by decide) rF2 (by simp [hrF2])
                let rB1 := updReg rF2 5 (rF2 5 - rF2 3)
                have hm1 := addMoveProg_halts (src := 3) (dst := 1) (by decide) rB1
                let rB2 := updReg (updReg rB1 3 0) 1 (rB1 1 + rB1 3)
                have hm2 := addMoveProg_halts (src := 5) (dst := 2) (by decide) rB2
                have hEnd : updReg (updReg rB2 5 0) 2 (rB2 2 + rB2 5) = rOut := by
                  funext j
                  have hunp : n.unpair = (s, rem - s) := by
                    simp [Nat.unpair, hsSqrt, hremEq, hlt2]
                  simp only [rB2, rB1, hrF2, updReg, rOut, hunp]
                  by_cases j2 : j = 2
                  · subst j2; simp
                  · by_cases j5 : j = 5
                    · subst j5; simp [j2]
                    · by_cases j1 : j = 1
                      · subst j1; simp [j2, j5]
                      · by_cases j3 : j = 3
                        · subst j3; simp [j2, j5, j1]
                        · simp [j2, j5, j1, j3]
                rw [hEnd] at hm2
                change RegHalts (seqProg (subCopyProg 3 5 8)
                  (seqProg (addMoveProg 3 1) (seqProg (addMoveProg 5 2) []))) rF2 rOut
                rw [regHalts_seq_iff (wf_subCopyProg 3 5 8)]
                refine ⟨rB1, hsub, ?_⟩
                rw [regHalts_seq_iff (wf_addMoveProg 3 1)]
                refine ⟨rB2, hm1, ?_⟩
                rw [regHalts_seq_iff (wf_addMoveProg 5 2)]
                exact ⟨rOut, hm2, ⟨0, RegSteps.refl _ _⟩⟩
            change RegHalts (seqProg (clearProg 7) (seqProg (clearProg 4)
              (seqProg (ifLtProg 5 3 6 7 8 _ _) []))) rAtFin rOut
            rw [regHalts_seq_iff (wf_clearProg 7)]
            refine ⟨rF1, hcl7, ?_⟩
            rw [regHalts_seq_iff (wf_clearProg 4)]
            refine ⟨rF2, hcl4, ?_⟩
            rw [regHalts_seq_iff (wf_ifLtProg 5 3 6 7 8
              (wf_seqList (by simp [wf_addMoveProg]))
              (wf_seqList (by intro Q hQ; simp at hQ; rcases hQ with rfl | rfl | rfl
                              · exact wf_subCopyProg 3 5 8
                              · exact wf_addMoveProg 3 1
                              · exact wf_addMoveProg 5 2)))]
            exact ⟨rOut, hIf, ⟨0, RegSteps.refl _ _⟩⟩
          rcases hFinH with ⟨kFin, hkFin⟩
          have hFinFull : RegSteps full kFin finishStart rAtFin (finishStart + finish.length) rOut := by
            have hfullEq : full = (init ++ shiftPC loopPC cmpCopy ++
                [mkDec 7 contStart (cmpLoop + 1), mkDec 6 finishStart cmpLoop]) ++
                shiftPC finishStart finish ++
                ([mkDec 6 endPC endPC] ++ shiftPC contStart contBody ++ [mkDec 6 loopPC loopPC]) := by
              simp [full, List.append_assoc]
            rw [hfullEq]
            simpa using regSteps_embed (pre := init ++ shiftPC loopPC cmpCopy ++
                [mkDec 7 contStart (cmpLoop + 1), mkDec 6 finishStart cmpLoop])
              (post := [mkDec 6 endPC endPC] ++ shiftPC contStart contBody ++ [mkDec 6 loopPC loopPC])
              (hoff := by simp [finishStart, cmpLoop, loopPC, shiftPC_length]; omega) hkFin
          have hJump : stepReg full (finishStart + finish.length) rOut = some (endPC, rOut) := by
            have hfullEq : full = (init ++ shiftPC loopPC cmpCopy ++
                [mkDec 7 contStart (cmpLoop + 1), mkDec 6 finishStart cmpLoop] ++
                shiftPC finishStart finish) ++
                (mkDec 6 endPC endPC) :: (shiftPC contStart contBody ++ [mkDec 6 loopPC loopPC]) := by
              simp [full, List.append_assoc]
            rw [hfullEq, stepReg_at_offset _ _ _ (by simp [finishStart, cmpLoop, loopPC, shiftPC_length]; omega)]
            simp [stepReg, mkDec, rOut]
          exact ⟨_, regSteps_trans (regSteps_trans (regSteps_trans hkCCFull hkC) hFinFull)
              (RegSteps.step hJump (RegSteps.refl _ _))⟩
        · simp only [hlt, ↓reduceIte] at hCmp
          rcases hCmp with ⟨kC, hkC⟩
          let rAtCont := updReg (updReg rStart 6 (rem - (2 * s + 1))) 7 0
          have hContH : RegHalts contBody rAtCont (mkState (s + 1) (rem - (2 * s + 1))) := by
            have hcl6 := clearProg_halts 6 rAtCont
            have hrC1 : updReg rAtCont 6 0 = mkState s rem := by
              funext j; simp only [rAtCont, rStart, updReg, mkState]
              by_cases j6 : j = 6
              · subst j6; simp
              · by_cases j7 : j = 7
                · subst j7; simp [j6]
                · simp [j6, j7]
            rw [hrC1] at hcl6
            have hsub := subCopyProg_halts (src := 4) (dst := 5) (tmp := 8)
              (by decide) (by decide) (by decide) (mkState s rem) (by simp [mkState])
            let rC2 := updReg (mkState s rem) 5 (rem - (2 * s + 1))
            have hrC2 : updReg (mkState s rem) 5 (mkState s rem 5 - mkState s rem 4) = rC2 := by
              simp [rC2, mkState]
            rw [hrC2] at hsub
            have hIncs : RegHalts [mkInc 3 1, mkInc 4 2, mkInc 4 3] rC2 (mkState (s + 1) (rem - (2 * s + 1))) := by
              let rI1 := updReg rC2 3 (rC2 3 + 1)
              let rI2 := updReg rI1 4 (rI1 4 + 1)
              let rI3 := updReg rI2 4 (rI2 4 + 1)
              have hs1 : stepReg [mkInc 3 1, mkInc 4 2, mkInc 4 3] 0 rC2 = some (1, rI1) := by
                simp [stepReg, mkInc, rI1]
              have hs2 : stepReg [mkInc 3 1, mkInc 4 2, mkInc 4 3] 1 rI1 = some (2, rI2) := by
                simp [stepReg, mkInc, rI2]
              have hs3 : stepReg [mkInc 3 1, mkInc 4 2, mkInc 4 3] 2 rI2 = some (3, rI3) := by
                simp [stepReg, mkInc, rI3]
              have heq : rI3 = mkState (s + 1) (rem - (2 * s + 1)) := by
                funext j; simp only [rI3, rI2, rI1, rC2, updReg, mkState]
                by_cases j4 : j = 4
                · subst j4; simp; omega
                · by_cases j3 : j = 3
                  · subst j3; simp [j4]
                  · by_cases j5 : j = 5
                    · subst j5; simp [j4, j3]
                    · simp [j4, j3, j5]
              rw [← heq]
              exact ⟨3, RegSteps.step hs1 (RegSteps.step hs2 (RegSteps.step hs3 (RegSteps.refl _ _)))⟩
            change RegHalts (seqProg (clearProg 6) (seqProg (subCopyProg 4 5 8)
              (seqProg [mkInc 3 1, mkInc 4 2, mkInc 4 3] []))) rAtCont _
            rw [regHalts_seq_iff (wf_clearProg 6)]
            refine ⟨mkState s rem, hcl6, ?_⟩
            rw [regHalts_seq_iff (wf_subCopyProg 4 5 8)]
            refine ⟨rC2, hsub, ?_⟩
            rw [regHalts_seq_iff (by intro x hx; simp [mkInc] at hx ⊢; rcases hx with rfl | rfl | rfl <;> exact Or.inl ⟨rfl, by dsimp; omega⟩)]
            exact ⟨_, hIncs, ⟨0, RegSteps.refl _ _⟩⟩
          rcases hContH with ⟨kCont, hkCont⟩
          have hContFull : RegSteps full kCont contStart rAtCont (contStart + contBody.length)
              (mkState (s + 1) (rem - (2 * s + 1))) := by
            have hfullEq : full = (init ++ shiftPC loopPC cmpCopy ++
                [mkDec 7 contStart (cmpLoop + 1), mkDec 6 finishStart cmpLoop] ++
                shiftPC finishStart finish ++ [mkDec 6 endPC endPC]) ++
                shiftPC contStart contBody ++ [mkDec 6 loopPC loopPC] := by
              simp [full, List.append_assoc]
            rw [hfullEq]
            simpa using regSteps_embed (pre := init ++ shiftPC loopPC cmpCopy ++
                [mkDec 7 contStart (cmpLoop + 1), mkDec 6 finishStart cmpLoop] ++
                shiftPC finishStart finish ++ [mkDec 6 endPC endPC])
              (post := [mkDec 6 loopPC loopPC])
              (hoff := by simp [contStart, finishStart, cmpLoop, loopPC, shiftPC_length]; omega) hkCont
          have hBack : stepReg full (contStart + contBody.length) (mkState (s + 1) (rem - (2 * s + 1))) =
              some (loopPC, mkState (s + 1) (rem - (2 * s + 1))) := by
            have hfullEq : full = (init ++ shiftPC loopPC cmpCopy ++
                [mkDec 7 contStart (cmpLoop + 1), mkDec 6 finishStart cmpLoop] ++
                shiftPC finishStart finish ++ [mkDec 6 endPC endPC] ++
                shiftPC contStart contBody) ++ (mkDec 6 loopPC loopPC) :: [] := by simp [full]
            rw [hfullEq, stepReg_at_offset _ _ _ (by simp [contStart, finishStart, cmpLoop, loopPC, shiftPC_length]; omega)]
            simp [stepReg, mkDec, mkState]
          have hsq' : (s + 1) * (s + 1) + (rem - (2 * s + 1)) = n := by
            have : (s + 1) * (s + 1) = s * s + (2 * s + 1) := by
              rw [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]; omega
            omega
          rcases ih (rem - (2 * s + 1)) (by omega) (s + 1) hsq' with ⟨kNext, hkNext⟩
          exact ⟨_, regSteps_trans (regSteps_trans (regSteps_trans hkCCFull hkC) hContFull)
              (RegSteps.step hBack hkNext)⟩
  rcases hInitRun with ⟨k0, hk0⟩
  rcases hLoop n 0 (by omega) with ⟨k1, hk1⟩
  exact ⟨k0 + k1, regSteps_trans hk0 hk1⟩

/-- Main correctness specification of `compileCode`: exact bidirectional equivalence with `Code.eval`. -/
def ComputesCode (P : RegProg) (f : ℕ →. ℕ) : Prop :=
  ∀ x rOut, RegHalts P (initRegs x) rOut ↔ ∃ y ∈ f x, rOut = initRegs y

private theorem computesCode_of_total {P : RegProg} {f : ℕ → ℕ}
    (h : ∀ x, RegHalts P (initRegs x) (initRegs (f x))) :
    ComputesCode P (fun x => Part.some (f x)) := by
  intro x rOut
  constructor
  · intro hr
    exact ⟨f x, Part.mem_some (f x), regHalts_det hr (h x)⟩
  · rintro ⟨y, hy, rfl⟩
    simp only [Part.mem_some_iff] at hy
    subst hy
    exact h x

private theorem regHalts_shiftReg_code {k : ℕ} {P : RegProg} {f : ℕ →. ℕ}
    (hC : ComputesCode P f) (rIn : ℕ → ℕ) (hZero : ∀ j ≥ k + 1, rIn j = 0) (rOut : ℕ → ℕ) :
    RegHalts (shiftReg k P) rIn rOut ↔
      ∃ y ∈ f (rIn k), rOut = fun j => if j < k then rIn j else if j = k then y else 0 := by
  rw [regHalts_shiftReg_iff]
  have hShiftIn : (fun i => rIn (i + k)) = initRegs (rIn k) := by
    funext i
    cases i with
    | zero => simp [initRegs]
    | succ i' =>
        simp only [initRegs, Nat.succ_ne_zero, ↓reduceIte]
        exact hZero (i' + 1 + k) (by omega)
  rw [hShiftIn, hC]
  constructor
  · rintro ⟨hlow, y, hy, hhigh⟩
    refine ⟨y, hy, ?_⟩
    funext j
    by_cases hj : j < k
    · simp [hj, hlow j hj]
    · have hjEq : j - k + k = j := by omega
      have hv := congrFun hhigh (j - k)
      rw [hjEq] at hv
      rw [hv]
      by_cases hjeq : j = k
      · subst hjeq; simp [initRegs]
      · have hne : j - k ≠ 0 := by omega
        simp [hj, hjeq, initRegs, hne]
  · rintro ⟨y, hy, rfl⟩
    refine ⟨fun j hj => by simp [hj], y, hy, ?_⟩
    funext i
    cases i with
    | zero => simp [initRegs]
    | succ i' =>
        have h1 : ¬ (i' + 1 + k < k) := by omega
        simp [h1, initRegs]

private def iterPrec (cg : Code) (a k acc : ℕ) : ℕ → Part ℕ
  | 0 => Part.some acc
  | r + 1 => (iterPrec cg a k acc r).bind fun v => cg.eval (Nat.pair a (Nat.pair (k + r) v))

theorem compileCode_correct : ∀ c : Code, ComputesCode (compileCode c) c.eval
  | .zero =>
      computesCode_of_total fun x => by
        have hc := clearProg_halts 0 (initRegs x)
        have heq : updReg (initRegs x) 0 0 = initRegs 0 := by
          funext j; simp only [updReg, initRegs]; split <;> rfl
        rwa [heq] at hc
  | .succ =>
      computesCode_of_total fun x => by
        refine ⟨1, RegSteps.step ?_ (RegSteps.refl _ _)⟩
        simp only [compileCode, stepReg, mkInc, List.getElem?_cons_zero, Option.some.injEq,
          Prod.mk.injEq, List.length_singleton, true_and]
        funext j; simp only [updReg, initRegs]; split <;> simp
  | .left =>
      computesCode_of_total fun x => by
        change RegHalts (seqProg unpairProg (seqProg (clearProg 2) (seqProg (addMoveProg 1 0) []))) (initRegs x) _
        rw [regHalts_seq_iff wf_unpairProg]
        refine ⟨_, unpairProg_halts x, ?_⟩
        rw [regHalts_seq_iff (wf_clearProg 2)]
        refine ⟨_, clearProg_halts 2 _, ?_⟩
        rw [regHalts_seq_iff (wf_addMoveProg 1 0)]
        have hm := addMoveProg_halts (src := 1) (dst := 0) (by decide)
          (updReg (fun j => if j = 1 then x.unpair.1 else if j = 2 then x.unpair.2 else 0) 2 0)
        have hfin : updReg (updReg (updReg (fun j => if j = 1 then x.unpair.1 else if j = 2 then x.unpair.2 else 0) 2 0) 1 0) 0
            (updReg (fun j => if j = 1 then x.unpair.1 else if j = 2 then x.unpair.2 else 0) 2 0 0 +
             updReg (fun j => if j = 1 then x.unpair.1 else if j = 2 then x.unpair.2 else 0) 2 0 1) =
            initRegs x.unpair.1 := by
          funext j; simp only [updReg, initRegs]
          by_cases j0 : j = 0
          · subst j0; simp
          · by_cases j1 : j = 1
            · subst j1; simp [j0]
            · by_cases j2 : j = 2
              · subst j2; simp [j0, j1]
              · simp [j0, j1, j2]
        rw [hfin] at hm
        exact ⟨_, hm, ⟨0, RegSteps.refl _ _⟩⟩
  | .right =>
      computesCode_of_total fun x => by
        change RegHalts (seqProg unpairProg (seqProg (clearProg 1) (seqProg (addMoveProg 2 0) []))) (initRegs x) _
        rw [regHalts_seq_iff wf_unpairProg]
        refine ⟨_, unpairProg_halts x, ?_⟩
        rw [regHalts_seq_iff (wf_clearProg 1)]
        refine ⟨_, clearProg_halts 1 _, ?_⟩
        rw [regHalts_seq_iff (wf_addMoveProg 2 0)]
        have hm := addMoveProg_halts (src := 2) (dst := 0) (by decide)
          (updReg (fun j => if j = 1 then x.unpair.1 else if j = 2 then x.unpair.2 else 0) 1 0)
        have hfin : updReg (updReg (updReg (fun j => if j = 1 then x.unpair.1 else if j = 2 then x.unpair.2 else 0) 1 0) 2 0) 0
            (updReg (fun j => if j = 1 then x.unpair.1 else if j = 2 then x.unpair.2 else 0) 1 0 0 +
             updReg (fun j => if j = 1 then x.unpair.1 else if j = 2 then x.unpair.2 else 0) 1 0 2) =
            initRegs x.unpair.2 := by
          funext j; simp only [updReg, initRegs]
          by_cases j0 : j = 0
          · subst j0; simp
          · by_cases j2 : j = 2
            · subst j2; simp [j0]
            · by_cases j1 : j = 1
              · subst j1; simp [j0, j2]
              · simp [j0, j1, j2]
        rw [hfin] at hm
        exact ⟨_, hm, ⟨0, RegSteps.refl _ _⟩⟩
  | .comp cf cg => by
      have ihf := compileCode_correct cf
      have ihg := compileCode_correct cg
      intro x rOut
      rw [compileCode, Code.eval, regHalts_seq_iff (wf_compileCode cg)]
      change (∃ r₁, RegHalts (compileCode cg) (initRegs x) r₁ ∧ RegHalts (compileCode cf) r₁ rOut) ↔
        ∃ y ∈ Part.bind (cg.eval x) cf.eval, rOut = initRegs y
      constructor
      · rintro ⟨rMid, h1, h2⟩
        rw [ihg] at h1
        rcases h1 with ⟨y, hy, rfl⟩
        rw [ihf] at h2
        rcases h2 with ⟨z, hz, rfl⟩
        exact ⟨z, Part.mem_bind hy hz, rfl⟩
      · rintro ⟨z, hz, rfl⟩
        rcases Part.mem_bind_iff.1 hz with ⟨y, hy, hz⟩
        exact ⟨initRegs y, (ihg x (initRegs y)).2 ⟨y, hy, rfl⟩, (ihf y (initRegs z)).2 ⟨z, hz, rfl⟩⟩
  | .pair cf cg => by
      have ihf := compileCode_correct cf
      have ihg := compileCode_correct cg
      intro x rOut
      change RegHalts (seqProg (copyProg 0 1 2) (seqProg (addMoveProg 0 2)
        (seqProg (shiftReg 2 (compileCode cf)) (seqProg (addMoveProg 1 3)
          (seqProg (shiftReg 3 (compileCode cg)) (seqProg (addMoveProg 2 1)
            (seqProg (addMoveProg 3 2) (seqProg pairProg [])))))))) (initRegs x) rOut ↔ _
      rw [regHalts_seq_iff (wf_copyProg 0 1 2)]
      have hc0 := copyProg_halts (src := 0) (dst := 1) (tmp := 2) (by decide) (by decide) (by decide)
        (initRegs x) (by simp [initRegs])
      let r1 : ℕ → ℕ := fun j => if j = 0 then x else if j = 1 then x else 0
      have hr1 : updReg (initRegs x) 1 (initRegs x 1 + initRegs x 0) = r1 := by
        funext j; simp only [updReg, initRegs, r1]
        by_cases j1 : j = 1
        · subst j1; simp
        · by_cases j0 : j = 0 <;> simp [j1, j0]
      rw [hr1] at hc0
      -- Collapse deterministic prefixes via regHalts_det
      have hDet : ∀ {P Q : RegProg} {rA rB rC : ℕ → ℕ}, WFProg P → RegHalts P rA rB →
          (RegHalts (seqProg P Q) rA rC ↔ RegHalts Q rB rC) := fun hwf hP => by
        rw [regHalts_seq_iff hwf]
        exact ⟨fun ⟨r', h1, h2⟩ => by rw [regHalts_det h1 hP] at h2; exact h2, fun h2 => ⟨_, hP, h2⟩⟩
      rw [← regHalts_seq_iff (wf_copyProg 0 1 2), hDet (wf_copyProg 0 1 2) hc0]
      let r2 : ℕ → ℕ := fun j => if j = 1 then x else if j = 2 then x else 0
      have hm1 : RegHalts (addMoveProg 0 2) r1 r2 := by
        have hm := addMoveProg_halts (src := 0) (dst := 2) (by decide) r1
        have heq : updReg (updReg r1 0 0) 2 (r1 2 + r1 0) = r2 := by
          funext j; simp only [updReg, r1, r2]
          by_cases j2 : j = 2
          · subst j2; simp
          · by_cases j0 : j = 0
            · subst j0; simp [j2]
            · by_cases j1 : j = 1 <;> simp [j2, j0, j1]
        rwa [heq] at hm
      rw [hDet (wf_addMoveProg 0 2) hm1]
      rw [regHalts_seq_iff (wf_shiftReg 2 (wf_compileCode cf))]
      simp only [regHalts_shiftReg_code (k := 2) ihf r2 (fun j hj => by dsimp only [r2]; split_ifs <;> omega)]
      constructor
      · rintro ⟨r3, ⟨y1, hy1, rfl⟩, hrest⟩
        have h3eq : (fun j => if j < 2 then r2 j else if j = 2 then y1 else 0) =
            fun j => if j = 1 then x else if j = 2 then y1 else 0 := by
          funext j; simp only [r2]
          by_cases j1 : j = 1
          · subst j1; simp
          · by_cases j2 : j = 2
            · subst j2; simp
            · by_cases j0 : j = 0 <;> simp [j1, j2, j0]
        rw [h3eq] at hrest
        let r3' : ℕ → ℕ := fun j => if j = 1 then x else if j = 2 then y1 else 0
        let r4 : ℕ → ℕ := fun j => if j = 2 then y1 else if j = 3 then x else 0
        have hm2 : RegHalts (addMoveProg 1 3) r3' r4 := by
          have hm := addMoveProg_halts (src := 1) (dst := 3) (by decide) r3'
          have heq : updReg (updReg r3' 1 0) 3 (r3' 3 + r3' 1) = r4 := by
            funext j; simp only [updReg, r3', r4]
            by_cases j3 : j = 3
            · subst j3; simp
            · by_cases j1 : j = 1
              · subst j1; simp [j3]
              · by_cases j2 : j = 2 <;> simp [j3, j1, j2]
          rwa [heq] at hm
        rw [hDet (wf_addMoveProg 1 3) hm2] at hrest
        rw [regHalts_seq_iff (wf_shiftReg 3 (wf_compileCode cg))] at hrest
        rcases hrest with ⟨r5, h5, hrest2⟩
        rw [regHalts_shiftReg_code ihg r4 (fun j hj => by dsimp only [r4]; split_ifs <;> omega)] at h5
        rcases h5 with ⟨y2, hy2, rfl⟩
        have h5eq : (fun j => if j < 3 then r4 j else if j = 3 then y2 else 0) =
            fun j => if j = 2 then y1 else if j = 3 then y2 else 0 := by
          funext j; simp only [r4]
          by_cases j2 : j = 2
          · subst j2; simp
          · by_cases j3 : j = 3
            · subst j3; simp
            · by_cases jlt : j < 3 <;> simp [j2, j3, jlt]
        rw [h5eq] at hrest2
        let r5' : ℕ → ℕ := fun j => if j = 2 then y1 else if j = 3 then y2 else 0
        let r6 : ℕ → ℕ := fun j => if j = 1 then y1 else if j = 3 then y2 else 0
        let r7 : ℕ → ℕ := fun j => if j = 1 then y1 else if j = 2 then y2 else 0
        have hm3 : RegHalts (addMoveProg 2 1) r5' r6 := by
          have hm := addMoveProg_halts (src := 2) (dst := 1) (by decide) r5'
          have heq : updReg (updReg r5' 2 0) 1 (r5' 1 + r5' 2) = r6 := by
            funext j; simp only [updReg, r5', r6]
            by_cases j1 : j = 1
            · subst j1; simp
            · by_cases j2 : j = 2
              · subst j2; simp [j1]
              · by_cases j3 : j = 3 <;> simp [j1, j2, j3]
          rwa [heq] at hm
        have hm4 : RegHalts (addMoveProg 3 2) r6 r7 := by
          have hm := addMoveProg_halts (src := 3) (dst := 2) (by decide) r6
          have heq : updReg (updReg r6 3 0) 2 (r6 2 + r6 3) = r7 := by
            funext j; simp only [updReg, r6, r7]
            by_cases j2 : j = 2
            · subst j2; simp
            · by_cases j3 : j = 3
              · subst j3; simp [j2]
              · by_cases j1 : j = 1 <;> simp [j2, j3, j1]
          rwa [heq] at hm
        rw [hDet (wf_addMoveProg 2 1) hm3, hDet (wf_addMoveProg 3 2) hm4,
            hDet wf_pairProg (pairProg_halts y1 y2)] at hrest2
        rcases hrest2 with ⟨k0, hk0⟩
        cases hk0 with
        | refl =>
            have hmem : Nat.pair y1 y2 ∈ (Code.pair cf cg).eval x := by
              change Nat.pair y1 y2 ∈ Part.bind (Part.map Nat.pair (cf.eval x)) (fun f => Part.map f (cg.eval x))
              rw [Part.mem_bind_iff]
              exact ⟨Nat.pair y1, (Part.mem_map_iff _).2 ⟨y1, by simpa [r2] using hy1, rfl⟩,
                (Part.mem_map_iff _).2 ⟨y2, by simpa [r4] using hy2, rfl⟩⟩
            exact ⟨Nat.pair y1 y2, hmem, rfl⟩
        | step hs _ => simp [stepReg] at hs
      · rintro ⟨y, hy, rfl⟩
        change y ∈ Part.bind (Part.map Nat.pair (cf.eval x)) (fun f => Part.map f (cg.eval x)) at hy
        rw [Part.mem_bind_iff] at hy
        rcases hy with ⟨_, hf, hg⟩
        rw [Part.mem_map_iff] at hf hg
        rcases hf with ⟨y1, hy1, rfl⟩
        rcases hg with ⟨y2, hy2, rfl⟩
        let r3' : ℕ → ℕ := fun j => if j = 1 then x else if j = 2 then y1 else 0
        have h3eq : (fun j => if j < 2 then r2 j else if j = 2 then y1 else 0) = r3' := by
          funext j; simp only [r2, r3']
          by_cases j1 : j = 1
          · subst j1; simp
          · by_cases j2 : j = 2
            · subst j2; simp
            · by_cases j0 : j = 0 <;> simp [j1, j2, j0]
        refine ⟨r3', ⟨y1, by simpa [r2] using hy1, h3eq.symm⟩, ?_⟩
        let r4 : ℕ → ℕ := fun j => if j = 2 then y1 else if j = 3 then x else 0
        have hm2 : RegHalts (addMoveProg 1 3) r3' r4 := by
          have hm := addMoveProg_halts (src := 1) (dst := 3) (by decide) r3'
          have heq : updReg (updReg r3' 1 0) 3 (r3' 3 + r3' 1) = r4 := by
            funext j; simp only [updReg, r3', r4]
            by_cases j3 : j = 3
            · subst j3; simp
            · by_cases j1 : j = 1
              · subst j1; simp [j3]
              · by_cases j2 : j = 2 <;> simp [j3, j1, j2]
          rwa [heq] at hm
        rw [hDet (wf_addMoveProg 1 3) hm2, regHalts_seq_iff (wf_shiftReg 3 (wf_compileCode cg))]
        let r5' : ℕ → ℕ := fun j => if j = 2 then y1 else if j = 3 then y2 else 0
        have h5eq : (fun j => if j < 3 then r4 j else if j = 3 then y2 else 0) = r5' := by
          funext j; simp only [r4, r5']
          by_cases j2 : j = 2
          · subst j2; simp
          · by_cases j3 : j = 3
            · subst j3; simp
            · by_cases jlt : j < 3 <;> simp [j2, j3, jlt]
        refine ⟨r5', (regHalts_shiftReg_code ihg r4 (fun j hj => by dsimp only [r4]; split_ifs <;> omega) r5').2
          ⟨y2, by simpa [r4] using hy2, h5eq.symm⟩, ?_⟩
        let r6 : ℕ → ℕ := fun j => if j = 1 then y1 else if j = 3 then y2 else 0
        let r7 : ℕ → ℕ := fun j => if j = 1 then y1 else if j = 2 then y2 else 0
        have hm3 : RegHalts (addMoveProg 2 1) r5' r6 := by
          have hm := addMoveProg_halts (src := 2) (dst := 1) (by decide) r5'
          have heq : updReg (updReg r5' 2 0) 1 (r5' 1 + r5' 2) = r6 := by
            funext j; simp only [updReg, r5', r6]
            by_cases j1 : j = 1
            · subst j1; simp
            · by_cases j2 : j = 2
              · subst j2; simp [j1]
              · by_cases j3 : j = 3 <;> simp [j1, j2, j3]
          rwa [heq] at hm
        have hm4 : RegHalts (addMoveProg 3 2) r6 r7 := by
          have hm := addMoveProg_halts (src := 3) (dst := 2) (by decide) r6
          have heq : updReg (updReg r6 3 0) 2 (r6 2 + r6 3) = r7 := by
            funext j; simp only [updReg, r6, r7]
            by_cases j2 : j = 2
            · subst j2; simp
            · by_cases j3 : j = 3
              · subst j3; simp [j2]
              · by_cases j1 : j = 1 <;> simp [j2, j3, j1]
          rwa [heq] at hm
        rw [hDet (wf_addMoveProg 2 1) hm3, hDet (wf_addMoveProg 3 2) hm4,
            hDet wf_pairProg (pairProg_halts y1 y2)]
        exact ⟨0, RegSteps.refl _ _⟩
  | .prec cf cg => by
      have ihf := compileCode_correct cf
      have ihg := compileCode_correct cg
      intro x rOut
      obtain ⟨a, n, rfl⟩ : ∃ a n, x = Nat.pair a n := ⟨x.unpair.1, x.unpair.2, (Nat.pair_unpair x).symm⟩
      unfold compileCode compilePrecStep
      dsimp only
      set setup := seqList [unpairProg, copyProg 1 4 0, shiftReg 4 (compileCode cf)]
      set loopPC := setup.length
      set body := seqList [copyProg 3 5 0, addMoveProg 4 6, shiftReg 4 pairProg,
        copyProg 1 5 0, addMoveProg 4 6, shiftReg 4 pairProg, shiftReg 4 (compileCode cg), [mkInc 3 1]]
      set exitStart := loopPC + 1 + body.length + 1
      set exitProg := seqList [clearProg 1, clearProg 3, addMoveProg 4 0]
      set full := setup ++ [mkDec 2 exitStart (loopPC + 1)] ++ shiftPC (loopPC + 1) body ++
        [mkDec 0 loopPC loopPC] ++ shiftPC exitStart exitProg
      have hfullLen : full.length = exitStart + exitProg.length := by
        simp [full, exitStart, loopPC, shiftPC_length]; omega
      have hwfSetup : WFProg setup := wf_seqList (by
        intro P hP; simp at hP; rcases hP with rfl | rfl | rfl
        · exact wf_unpairProg
        · exact wf_copyProg 1 4 0
        · exact wf_shiftReg 4 (wf_compileCode cf))
      have hwfBody : WFProg body := wf_seqList (by
        intro P hP; simp at hP; rcases hP with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact wf_copyProg 3 5 0
        · exact wf_addMoveProg 4 6
        · exact wf_shiftReg 4 wf_pairProg
        · exact wf_copyProg 1 5 0
        · exact wf_addMoveProg 4 6
        · exact wf_shiftReg 4 wf_pairProg
        · exact wf_shiftReg 4 (wf_compileCode cg)
        · intro z hz; simp [mkInc] at hz ⊢; subst hz; exact Or.inl ⟨rfl, by dsimp; omega⟩)
      have hwfExit : WFProg exitProg := wf_seqList (by
        intro P hP; simp at hP; rcases hP with rfl | rfl | rfl
        · exact wf_clearProg 1
        · exact wf_clearProg 3
        · exact wf_addMoveProg 4 0)
      have hwfFull : WFProg full := wf_compileCode (.prec cf cg)
      let mkSt (rem k acc : ℕ) : ℕ → ℕ :=
        fun j => if j = 1 then a else if j = 2 then rem else if j = 3 then k else if j = 4 then acc else 0
      -- Setup equivalence
      have hSetupIff : ∀ rMid, RegHalts setup (initRegs (Nat.pair a n)) rMid ↔
          ∃ acc0 ∈ cf.eval a, rMid = mkSt n 0 acc0 := by
        intro rMid
        have hDet : ∀ {P Q : RegProg} {rA rB rC : ℕ → ℕ}, WFProg P → RegHalts P rA rB →
            (RegHalts (seqProg P Q) rA rC ↔ RegHalts Q rB rC) := fun hwf hP => by
          rw [regHalts_seq_iff hwf]
          exact ⟨fun ⟨r', h1, h2⟩ => by rw [regHalts_det h1 hP] at h2; exact h2, fun h2 => ⟨_, hP, h2⟩⟩
        change RegHalts (seqProg unpairProg (seqProg (copyProg 1 4 0)
          (seqProg (shiftReg 4 (compileCode cf)) []))) _ _ ↔ _
        rw [hDet wf_unpairProg (unpairProg_halts (Nat.pair a n))]
        simp only [Nat.unpair_pair]
        let rU : ℕ → ℕ := fun j => if j = 1 then a else if j = 2 then n else 0
        let rC : ℕ → ℕ := fun j => if j = 1 then a else if j = 2 then n else if j = 4 then a else 0
        have hc : RegHalts (copyProg 1 4 0) rU rC := by
          have h := copyProg_halts (src := 1) (dst := 4) (tmp := 0) (by decide) (by decide) (by decide) rU (by simp [rU])
          have heq : updReg rU 4 (rU 4 + rU 1) = rC := by
            funext j; simp only [updReg, rU, rC]
            by_cases j4 : j = 4
            · subst j4; simp
            · by_cases j1 : j = 1
              · subst j1; simp [j4]
              · by_cases j2 : j = 2 <;> simp [j4, j1, j2]
          rwa [heq] at h
        rw [hDet (wf_copyProg 1 4 0) hc, regHalts_seq_iff (wf_shiftReg 4 (wf_compileCode cf))]
        constructor
        · rintro ⟨rS, hS, k0, hk0⟩
          cases hk0 with
          | refl =>
              rw [regHalts_shiftReg_code ihf rC (fun j hj => by dsimp only [rC]; split_ifs <;> omega)] at hS
              rcases hS with ⟨acc0, hacc0, rfl⟩
              refine ⟨acc0, by simpa [rC] using hacc0, ?_⟩
              funext j; simp only [rC, mkSt]
              by_cases j1 : j = 1
              · subst j1; simp
              · by_cases j2 : j = 2
                · subst j2; simp
                · by_cases j3 : j = 3
                  · subst j3; simp
                  · by_cases j4 : j = 4
                    · subst j4; simp
                    · by_cases jlt : j < 4 <;> simp [j1, j2, j3, j4, jlt]
          | step hs _ => simp [stepReg] at hs
        · rintro ⟨acc0, hacc0, rfl⟩
          refine ⟨mkSt n 0 acc0, ?_, ⟨0, RegSteps.refl _ _⟩⟩
          rw [regHalts_shiftReg_code ihf rC (fun j hj => by dsimp only [rC]; split_ifs <;> omega)]
          refine ⟨acc0, by simpa [rC] using hacc0, ?_⟩
          funext j; simp only [rC, mkSt]
          by_cases j1 : j = 1
          · subst j1; simp
          · by_cases j2 : j = 2
            · subst j2; simp
            · by_cases j3 : j = 3
              · subst j3; simp
              · by_cases j4 : j = 4
                · subst j4; simp
                · by_cases jlt : j < 4 <;> simp [j1, j2, j3, j4, jlt]
      -- Body equivalence
      have hBodyIff : ∀ rem k acc rEnd, RegHalts body (mkSt rem k acc) rEnd ↔
          ∃ acc' ∈ cg.eval (Nat.pair a (Nat.pair k acc)), rEnd = mkSt rem (k + 1) acc' := by
        intro rem k acc rEnd
        have hDet : ∀ {P Q : RegProg} {rA rB rC : ℕ → ℕ}, WFProg P → RegHalts P rA rB →
            (RegHalts (seqProg P Q) rA rC ↔ RegHalts Q rB rC) := fun hwf hP => by
          rw [regHalts_seq_iff hwf]
          exact ⟨fun ⟨r', h1, h2⟩ => by rw [regHalts_det h1 hP] at h2; exact h2, fun h2 => ⟨_, hP, h2⟩⟩
        change RegHalts (seqProg (copyProg 3 5 0) (seqProg (addMoveProg 4 6)
          (seqProg (shiftReg 4 pairProg) (seqProg (copyProg 1 5 0)
            (seqProg (addMoveProg 4 6) (seqProg (shiftReg 4 pairProg)
              (seqProg (shiftReg 4 (compileCode cg)) (seqProg [mkInc 3 1] [])))))))) (mkSt rem k acc) rEnd ↔ _
        let s1 : ℕ → ℕ := fun j => if j = 1 then a else if j = 2 then rem else if j = 3 then k
          else if j = 4 then acc else if j = 5 then k else 0
        have h1 : RegHalts (copyProg 3 5 0) (mkSt rem k acc) s1 := by
          have h := copyProg_halts (src := 3) (dst := 5) (tmp := 0) (by decide) (by decide) (by decide)
            (mkSt rem k acc) (by simp [mkSt])
          have heq : updReg (mkSt rem k acc) 5 (mkSt rem k acc 5 + mkSt rem k acc 3) = s1 := by
            funext j; simp only [updReg, mkSt, s1]
            by_cases j5 : j = 5
            · subst j5; simp
            · by_cases j1 : j = 1
              · subst j1; simp [j5]
              · by_cases j2 : j = 2
                · subst j2; simp [j5, j1]
                · by_cases j3 : j = 3
                  · subst j3; simp [j5, j1, j2]
                  · by_cases j4 : j = 4 <;> simp [j5, j1, j2, j3, j4]
          rwa [heq] at h
        let s2 : ℕ → ℕ := fun j => if j = 1 then a else if j = 2 then rem else if j = 3 then k
          else if j = 5 then k else if j = 6 then acc else 0
        have h2 : RegHalts (addMoveProg 4 6) s1 s2 := by
          have h := addMoveProg_halts (src := 4) (dst := 6) (by decide) s1
          have heq : updReg (updReg s1 4 0) 6 (s1 6 + s1 4) = s2 := by
            funext j; simp only [updReg, s1, s2]
            by_cases j6 : j = 6
            · subst j6; simp
            · by_cases j4 : j = 4
              · subst j4; simp [j6]
              · by_cases j1 : j = 1
                · subst j1; simp [j6, j4]
                · by_cases j2 : j = 2
                  · subst j2; simp [j6, j4, j1]
                  · by_cases j3 : j = 3
                    · subst j3; simp [j6, j4, j1, j2]
                    · by_cases j5 : j = 5 <;> simp [j6, j4, j1, j2, j3, j5]
          rwa [heq] at h
        let s3 : ℕ → ℕ := fun j => if j = 1 then a else if j = 2 then rem else if j = 3 then k
          else if j = 4 then Nat.pair k acc else 0
        have h3 : RegHalts (shiftReg 4 pairProg) s2 s3 := by
          rw [regHalts_shiftReg_iff]
          refine ⟨fun j hj => by
            simp only [s2, s3]
            by_cases j1 : j = 1
            · subst j1; simp
            · by_cases j2 : j = 2
              · subst j2; simp
              · by_cases j3 : j = 3
                · subst j3; simp
                · have hne4 : j ≠ 4 := by omega
                  have hne5 : j ≠ 5 := by omega
                  have hne6 : j ≠ 6 := by omega
                  simp [j1, j2, j3, hne4, hne5, hne6], ?_⟩
          have hIn : (fun i => s2 (i + 4)) = fun j => if j = 1 then k else if j = 2 then acc else 0 := by
            funext i; simp only [s2]
            cases i with
            | zero => simp
            | succ i' => cases i' with
              | zero => simp
              | succ i'' => cases i'' with
                | zero => simp
                | succ i''' => simp
          have hOut : (fun i => s3 (i + 4)) = initRegs (Nat.pair k acc) := by
            funext i; simp only [s3, initRegs]
            cases i with
            | zero => simp
            | succ i' => simp
          rw [hIn, hOut]; exact pairProg_halts k acc
        let s4 : ℕ → ℕ := fun j => if j = 1 then a else if j = 2 then rem else if j = 3 then k
          else if j = 4 then Nat.pair k acc else if j = 5 then a else 0
        have h4 : RegHalts (copyProg 1 5 0) s3 s4 := by
          have h := copyProg_halts (src := 1) (dst := 5) (tmp := 0) (by decide) (by decide) (by decide) s3 (by simp [s3])
          have heq : updReg s3 5 (s3 5 + s3 1) = s4 := by
            funext j; simp only [updReg, s3, s4]
            by_cases j5 : j = 5
            · subst j5; simp
            · by_cases j1 : j = 1
              · subst j1; simp [j5]
              · by_cases j2 : j = 2
                · subst j2; simp [j5, j1]
                · by_cases j3 : j = 3
                  · subst j3; simp [j5, j1, j2]
                  · by_cases j4 : j = 4 <;> simp [j5, j1, j2, j3, j4]
          rwa [heq] at h
        let s5 : ℕ → ℕ := fun j => if j = 1 then a else if j = 2 then rem else if j = 3 then k
          else if j = 5 then a else if j = 6 then Nat.pair k acc else 0
        have h5 : RegHalts (addMoveProg 4 6) s4 s5 := by
          have h := addMoveProg_halts (src := 4) (dst := 6) (by decide) s4
          have heq : updReg (updReg s4 4 0) 6 (s4 6 + s4 4) = s5 := by
            funext j; simp only [updReg, s4, s5]
            by_cases j6 : j = 6
            · subst j6; simp
            · by_cases j4 : j = 4
              · subst j4; simp [j6]
              · by_cases j1 : j = 1
                · subst j1; simp [j6, j4]
                · by_cases j2 : j = 2
                  · subst j2; simp [j6, j4, j1]
                  · by_cases j3 : j = 3
                    · subst j3; simp [j6, j4, j1, j2]
                    · by_cases j5 : j = 5 <;> simp [j6, j4, j1, j2, j3, j5]
          rwa [heq] at h
        let s6 : ℕ → ℕ := fun j => if j = 1 then a else if j = 2 then rem else if j = 3 then k
          else if j = 4 then Nat.pair a (Nat.pair k acc) else 0
        have h6 : RegHalts (shiftReg 4 pairProg) s5 s6 := by
          rw [regHalts_shiftReg_iff]
          refine ⟨fun j hj => by
            simp only [s5, s6]
            by_cases j1 : j = 1
            · subst j1; simp
            · by_cases j2 : j = 2
              · subst j2; simp
              · by_cases j3 : j = 3
                · subst j3; simp
                · have hne4 : j ≠ 4 := by omega
                  have hne5 : j ≠ 5 := by omega
                  have hne6 : j ≠ 6 := by omega
                  simp [j1, j2, j3, hne4, hne5, hne6], ?_⟩
          have hIn : (fun i => s5 (i + 4)) = fun j => if j = 1 then a else if j = 2 then Nat.pair k acc else 0 := by
            funext i; simp only [s5]
            cases i with
            | zero => simp
            | succ i' => cases i' with
              | zero => simp
              | succ i'' => cases i'' with
                | zero => simp
                | succ i''' => simp
          have hOut : (fun i => s6 (i + 4)) = initRegs (Nat.pair a (Nat.pair k acc)) := by
            funext i; simp only [s6, initRegs]
            cases i with
            | zero => simp
            | succ i' => simp
          rw [hIn, hOut]; exact pairProg_halts a (Nat.pair k acc)
        rw [hDet (wf_copyProg 3 5 0) h1, hDet (wf_addMoveProg 4 6) h2,
            hDet (wf_shiftReg 4 wf_pairProg) h3, hDet (wf_copyProg 1 5 0) h4,
            hDet (wf_addMoveProg 4 6) h5, hDet (wf_shiftReg 4 wf_pairProg) h6,
            regHalts_seq_iff (wf_shiftReg 4 (wf_compileCode cg))]
        simp only [regHalts_shiftReg_code (k := 4) ihg s6 (fun j hj => by dsimp only [s6]; split_ifs <;> omega)]
        constructor
        · rintro ⟨s7, ⟨acc', hacc', rfl⟩, hinc⟩
          have h7eq : (fun j => if j < 4 then s6 j else if j = 4 then acc' else 0) = mkSt rem k acc' := by
            funext j; simp only [s6, mkSt]
            by_cases j1 : j = 1
            · subst j1; simp
            · by_cases j2 : j = 2
              · subst j2; simp
              · by_cases j3 : j = 3
                · subst j3; simp
                · by_cases j4 : j = 4
                  · subst j4; simp
                  · by_cases jlt : j < 4 <;> simp [j1, j2, j3, j4, jlt]
          rw [h7eq] at hinc
          have hIncH : RegHalts [mkInc 3 1] (mkSt rem k acc') (mkSt rem (k + 1) acc') := by
            refine ⟨1, RegSteps.step ?_ (RegSteps.refl _ _)⟩
            simp only [stepReg, mkInc, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq,
              List.length_singleton, true_and]
            funext j; simp only [updReg, mkSt]
            by_cases j3 : j = 3
            · subst j3; simp
            · simp [j3]
          rw [hDet (by intro z hz; simp [mkInc] at hz ⊢; subst hz; exact Or.inl ⟨rfl, by dsimp; omega⟩) hIncH] at hinc
          rcases hinc with ⟨k0, hk0⟩
          cases hk0 with
          | refl => exact ⟨acc', by simpa [s6] using hacc', rfl⟩
          | step hs _ => simp [stepReg] at hs
        · rintro ⟨acc', hacc', rfl⟩
          have h7eq : (fun j => if j < 4 then s6 j else if j = 4 then acc' else 0) = mkSt rem k acc' := by
            funext j; simp only [s6, mkSt]
            by_cases j1 : j = 1
            · subst j1; simp
            · by_cases j2 : j = 2
              · subst j2; simp
              · by_cases j3 : j = 3
                · subst j3; simp
                · by_cases j4 : j = 4
                  · subst j4; simp
                  · by_cases jlt : j < 4 <;> simp [j1, j2, j3, j4, jlt]
          refine ⟨mkSt rem k acc', ⟨acc', by simpa [s6] using hacc', h7eq.symm⟩, ?_⟩
          have hIncH : RegHalts [mkInc 3 1] (mkSt rem k acc') (mkSt rem (k + 1) acc') := by
            refine ⟨1, RegSteps.step ?_ (RegSteps.refl _ _)⟩
            simp only [stepReg, mkInc, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq,
              List.length_singleton, true_and]
            funext j; simp only [updReg, mkSt]
            by_cases j3 : j = 3
            · subst j3; simp
            · simp [j3]
          rw [hDet (by intro z hz; simp [mkInc] at hz ⊢; subst hz; exact Or.inl ⟨rfl, by dsimp; omega⟩) hIncH]
          exact ⟨0, RegSteps.refl _ _⟩
      -- Exit equivalence
      have hExitH : ∀ k acc, RegHalts exitProg (mkSt 0 k acc) (initRegs acc) := by
        intro k acc
        change RegHalts (seqProg (clearProg 1) (seqProg (clearProg 3) (seqProg (addMoveProg 4 0) []))) _ _
        rw [regHalts_seq_iff (wf_clearProg 1)]
        refine ⟨_, clearProg_halts 1 _, ?_⟩
        rw [regHalts_seq_iff (wf_clearProg 3)]
        refine ⟨_, clearProg_halts 3 _, ?_⟩
        rw [regHalts_seq_iff (wf_addMoveProg 4 0)]
        have hm := addMoveProg_halts (src := 4) (dst := 0) (by decide) (updReg (updReg (mkSt 0 k acc) 1 0) 3 0)
        have hfin : updReg (updReg (updReg (updReg (mkSt 0 k acc) 1 0) 3 0) 4 0) 0
            (updReg (updReg (mkSt 0 k acc) 1 0) 3 0 0 + updReg (updReg (mkSt 0 k acc) 1 0) 3 0 4) =
            initRegs acc := by
          funext j; simp only [updReg, mkSt, initRegs]
          by_cases j0 : j = 0
          · subst j0; simp
          · by_cases j4 : j = 4
            · subst j4; simp [j0]
            · by_cases j3 : j = 3
              · subst j3; simp [j0, j4]
              · by_cases j1 : j = 1
                · subst j1; simp [j0, j4, j3]
                · by_cases j2 : j = 2 <;> simp [j0, j4, j3, j1, j2]
        rw [hfin] at hm
        exact ⟨_, hm, ⟨0, RegSteps.refl _ _⟩⟩
      -- Loop equivalence by induction on rem
      have hStepDec : ∀ r, stepReg full loopPC r =
          if r 2 = 0 then some (exitStart, r) else some (loopPC + 1, updReg r 2 (r 2 - 1)) := by
        intro r
        have hfullEq : full = setup ++ (mkDec 2 exitStart (loopPC + 1)) ::
            (shiftPC (loopPC + 1) body ++ [mkDec 0 loopPC loopPC] ++ shiftPC exitStart exitProg) := by
          simp [full, List.append_assoc]
        rw [hfullEq, stepReg_at_offset _ _ _ rfl]; simp [stepReg, mkDec]
      have hStepBack : ∀ r, r 0 = 0 → stepReg full (loopPC + 1 + body.length) r = some (loopPC, r) := by
        intro r hr0
        have hfullEq : full = (setup ++ [mkDec 2 exitStart (loopPC + 1)] ++ shiftPC (loopPC + 1) body) ++
            (mkDec 0 loopPC loopPC) :: shiftPC exitStart exitProg := by simp [full, List.append_assoc]
        rw [hfullEq, stepReg_at_offset _ _ _ (by simp [loopPC, shiftPC_length]; omega)]; simp [stepReg, mkDec, hr0]
      -- Auxiliary: extract body execution inside `full`
      have hBodyFromFull : ∀ {s pcE rA rE}, RegSteps full s (loopPC + 1) rA pcE rE →
          loopPC + 1 + body.length ≤ pcE →
          ∃ s1 s2 rB, s1 + s2 = s ∧ RegHalts body rA rB ∧
            RegSteps full s2 (loopPC + 1 + body.length) rB pcE rE := by
        intro s pcE rA rE h hge
        have hprefix : ∀ {s pc1 pcE rA rE}, RegSteps full s pc1 rA pcE rE →
            loopPC + 1 ≤ pc1 → pc1 ≤ loopPC + 1 + body.length → loopPC + 1 + body.length ≤ pcE →
            ∃ s1 s2 rB, s1 + s2 = s ∧
              RegSteps body s1 (pc1 - (loopPC + 1)) rA body.length rB ∧
              RegSteps full s2 (loopPC + 1 + body.length) rB pcE rE := by
          intro s pc1 pcE rA rE h1
          induction h1 with
          | refl pc r =>
              intro hlo hhi hge'
              have heq : pc = loopPC + 1 + body.length := by omega
              subst heq
              have hsub : loopPC + 1 + body.length - (loopPC + 1) = body.length := by omega
              rw [hsub]
              exact ⟨0, 0, r, rfl, RegSteps.refl _ _, RegSteps.refl _ _⟩
          | @step s pc pc' pcE r r' rE hs hrest ih =>
              intro hlo hhi hge'
              by_cases heq : pc = loopPC + 1 + body.length
              · subst heq
                have hsub : loopPC + 1 + body.length - (loopPC + 1) = body.length := by omega
                rw [hsub]
                exact ⟨0, s + 1, r, by omega, RegSteps.refl _ _, RegSteps.step hs hrest⟩
              · have hlt : pc - (loopPC + 1) < body.length := by omega
                have hpreLen : (setup ++ [mkDec 2 exitStart (loopPC + 1)]).length = loopPC + 1 := by simp [loopPC]
                have hfullEq : full = seqProg (setup ++ [mkDec 2 exitStart (loopPC + 1)]) body ++
                    ([mkDec 0 loopPC loopPC] ++ shiftPC exitStart exitProg) := by
                  rw [seqProg, hpreLen]; simp [full, List.append_assoc]
                have hlt1 : pc < (seqProg (setup ++ [mkDec 2 exitStart (loopPC + 1)]) body).length := by
                  rw [seqProg_length, hpreLen]; omega
                rw [hfullEq, stepReg_left_append hlt1] at hs
                have hpcEq : pc = (setup ++ [mkDec 2 exitStart (loopPC + 1)]).length + (pc - (loopPC + 1)) := by
                  rw [hpreLen]; omega
                rw [hpcEq, stepReg_right_shiftPC] at hs
                cases hb : stepReg body (pc - (loopPC + 1)) r with
                | none => rw [hb] at hs; cases hs
                | some p =>
                    rw [hb] at hs
                    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hs
                    rcases p with ⟨bNext, rNext⟩; dsimp only at hs
                    rcases hs with ⟨hpc', hr'⟩
                    subst hr'
                    have hbLe := (stepReg_le_of_wf hwfBody hb).2
                    have hlo' : loopPC + 1 ≤ pc' := by omega
                    have hhi' : pc' ≤ loopPC + 1 + body.length := by omega
                    rcases ih hlo' hhi' hge' with ⟨s1, s2, rB, hsum, h1', h2'⟩
                    have hsub' : pc' - (loopPC + 1) = bNext := by omega
                    rw [hsub'] at h1'
                    exact ⟨s1 + 1, s2, rB, by omega, RegSteps.step hb h1', h2'⟩
        rcases hprefix h (le_refl _) (by omega) hge with ⟨s1, s2, rB, hsum, h1', h2'⟩
        exact ⟨s1, s2, rB, hsum, ⟨s1, by simpa using h1'⟩, h2'⟩
      have hLoopStep : ∀ rem k acc,
          (∃ s, RegSteps full s loopPC (mkSt rem k acc) full.length rOut) ↔
          (∃ accFin, accFin ∈ iterPrec cg a k acc rem ∧ rOut = initRegs accFin) := by
        intro rem
        induction rem with
        | zero =>
            intro k acc
            have hExitFull : ∀ s, RegSteps full s exitStart (mkSt 0 k acc) full.length rOut ↔
                RegSteps exitProg s 0 (mkSt 0 k acc) exitProg.length rOut := by
              intro s
              set preExit := setup ++ [mkDec 2 exitStart (loopPC + 1)] ++ shiftPC (loopPC + 1) body ++
                  [mkDec 0 loopPC loopPC]
              have hpreLen : preExit.length = exitStart := by
                simp [preExit, exitStart, loopPC, shiftPC_length]; omega
              have hfullEq : full = seqProg preExit exitProg := by
                rw [seqProg, hpreLen]
              constructor
              · intro h
                rw [hfullEq, seqProg_length, ← hpreLen] at h
                exact regSteps_drop_left (P := preExit) (pc₁ := 0) (pc₂ := exitProg.length) (by simpa using h)
              · intro h
                rw [hfullEq, seqProg_length, ← hpreLen]
                simpa using regSteps_lift_right (P := preExit) h
            constructor
            · rintro ⟨s, hs⟩
              rcases regSteps_ne_inv hs (by rw [hfullLen]; omega) with ⟨s', pc', r', _, h1, h2⟩
              rw [hStepDec] at h1
              have h2v : mkSt 0 k acc 2 = 0 := by simp [mkSt]
              rw [h2v] at h1
              simp only [↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h1
              rcases h1 with ⟨rfl, rfl⟩
              have hE : RegHalts exitProg (mkSt 0 k acc) rOut := ⟨_, (hExitFull _).1 h2⟩
              exact ⟨acc, Part.mem_some acc, regHalts_det hE (hExitH k acc)⟩
            · rintro ⟨accFin, hmem, rfl⟩
              simp only [iterPrec, Part.mem_some_iff] at hmem; subst hmem
              rcases hExitH k accFin with ⟨sE, hsE⟩
              exact ⟨sE + 1, RegSteps.step (by rw [hStepDec]; simp [mkSt]) ((hExitFull sE).2 hsE)⟩
        | succ rem' ih =>
            intro k acc
            have hRecShift :
                iterPrec cg a k acc (rem' + 1) =
                (cg.eval (Nat.pair a (Nat.pair k acc))).bind fun acc1 =>
                  iterPrec cg a (k + 1) acc1 rem' := by
              clear ih
              induction rem' generalizing k acc with
              | zero => simp [iterPrec]
              | succ r' ih' =>
                  conv_lhs => rw [iterPrec]
                  rw [ih' k acc, Part.bind_assoc]
                  congr 1; funext acc1
                  have heq : k + (r' + 1) = k + 1 + r' := by omega
                  simp [iterPrec, heq]
            rw [hRecShift]
            have hUpd2 : updReg (mkSt (rem' + 1) k acc) 2 rem' = mkSt rem' k acc := by
              funext j; simp only [updReg, mkSt]
              by_cases j2 : j = 2
              · subst j2; simp
              · simp [j2]
            constructor
            · rintro ⟨s, hs⟩
              rcases regSteps_ne_inv hs (by rw [hfullLen]; omega) with ⟨s', pc', r', _, h1, h2⟩
              rw [hStepDec] at h1
              have h2v : mkSt (rem' + 1) k acc 2 = rem' + 1 := by simp [mkSt]
              rw [h2v] at h1
              simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel,
                Option.some.injEq, Prod.mk.injEq] at h1
              rcases h1 with ⟨rfl, rfl⟩
              rw [hUpd2] at h2
              rcases hBodyFromFull h2 (by rw [hfullLen]; omega) with ⟨_, _, rB, _, hBH, hRest⟩
              rw [hBodyIff] at hBH
              rcases hBH with ⟨acc1, hacc1, rfl⟩
              rcases regSteps_ne_inv hRest (by rw [hfullLen]; omega) with ⟨_, pc'', r'', _, hBack, hAfter⟩
              rw [hStepBack _ (by simp [mkSt])] at hBack
              injection hBack with hp; injection hp with hpc hr; subst hpc; subst hr
              rcases (ih (k + 1) acc1).1 ⟨_, hAfter⟩ with ⟨accFin, hfin, rfl⟩
              exact ⟨accFin, Part.mem_bind hacc1 hfin, rfl⟩
            · rintro ⟨accFin, hmem, rfl⟩
              rw [Part.mem_bind_iff] at hmem
              rcases hmem with ⟨acc1, hacc1, hfin⟩
              rcases (ih (k + 1) acc1).2 ⟨accFin, hfin, rfl⟩ with ⟨sRest, hsRest⟩
              rcases (hBodyIff rem' k acc (mkSt rem' (k + 1) acc1)).2 ⟨acc1, hacc1, rfl⟩ with ⟨sB, hsB⟩
              have hBFull : RegSteps full sB (loopPC + 1) (mkSt rem' k acc) (loopPC + 1 + body.length) (mkSt rem' (k + 1) acc1) := by
                have hfullEq : full = (setup ++ [mkDec 2 exitStart (loopPC + 1)]) ++
                    shiftPC (loopPC + 1) body ++
                    ([mkDec 0 loopPC loopPC] ++ shiftPC exitStart exitProg) := by
                  simp [full, List.append_assoc]
                rw [hfullEq]
                simpa using regSteps_embed (pre := setup ++ [mkDec 2 exitStart (loopPC + 1)])
                  (post := [mkDec 0 loopPC loopPC] ++ shiftPC exitStart exitProg)
                  (hoff := by simp [loopPC]) hsB
              have hs0 : stepReg full loopPC (mkSt (rem' + 1) k acc) = some (loopPC + 1, mkSt rem' k acc) := by
                rw [hStepDec]; simp [mkSt, hUpd2]
              exact ⟨_, regSteps_trans (RegSteps.step hs0 hBFull)
                  (RegSteps.step (hStepBack _ (by simp [mkSt])) hsRest)⟩
      -- Combine setup + loop!
      have hPrecEval : ∀ m, (Code.prec cf cg).eval (Nat.pair a m) =
          (cf.eval a).bind fun acc0 => iterPrec cg a 0 acc0 m := by
        intro m
        induction m with
        | zero => simp [Code.eval_prec_zero, iterPrec]
        | succ m' ihm =>
            rw [Code.eval_prec_succ, ihm, Part.bind_eq_bind, Part.bind_assoc]
            simp [iterPrec]
      rw [hPrecEval n]
      constructor
      · rintro ⟨s, hs⟩
        have hfullA : full = setup ++ ([mkDec 2 exitStart (loopPC + 1)] ++
            shiftPC (loopPC + 1) body ++ [mkDec 0 loopPC loopPC] ++ shiftPC exitStart exitProg) := by
          simp [full, List.append_assoc]
        have hSplitEnd : ∀ {pcEnd : ℕ}, RegSteps full s 0 (initRegs (Nat.pair a n)) pcEnd rOut →
            loopPC < pcEnd → ∃ s1 s2 rMid, RegSteps setup s1 0 (initRegs (Nat.pair a n)) loopPC rMid ∧
              RegSteps full s2 loopPC rMid pcEnd rOut := fun h hlt => by
          rw [hfullA] at h
          rcases regSteps_split_prefix hwfSetup h (Nat.zero_le _) hlt with ⟨s1, s2, rMid, _, hS1, hS2⟩
          rw [← hfullA] at hS2
          exact ⟨s1, s2, rMid, hS1, hS2⟩
        rcases hSplitEnd hs (by rw [hfullLen]; omega) with ⟨s1, s2, rMid, hS1, hS2⟩
        rcases (hSetupIff rMid).1 ⟨s1, hS1⟩ with ⟨acc0, hacc0, rfl⟩
        rcases (hLoopStep n 0 acc0).1 ⟨s2, hS2⟩ with ⟨accFin, hfin, rfl⟩
        exact ⟨accFin, Part.mem_bind hacc0 hfin, rfl⟩
      · rintro ⟨accFin, hmem, rfl⟩
        rw [Part.mem_bind_iff] at hmem
        rcases hmem with ⟨acc0, hacc0, hfin⟩
        rcases (hSetupIff (mkSt n 0 acc0)).2 ⟨acc0, hacc0, rfl⟩ with ⟨s1, hs1⟩
        rcases (hLoopStep n 0 acc0).2 ⟨accFin, hfin, rfl⟩ with ⟨s2, hs2⟩
        have hs1Full : RegSteps full s1 0 (initRegs (Nat.pair a n)) loopPC (mkSt n 0 acc0) := by
          have hfullA : full = setup ++ ([mkDec 2 exitStart (loopPC + 1)] ++
              shiftPC (loopPC + 1) body ++ [mkDec 0 loopPC loopPC] ++ shiftPC exitStart exitProg) := by
            simp [full, List.append_assoc]
          rw [hfullA]
          exact regSteps_append_right hs1
        exact ⟨s1 + s2, regSteps_trans hs1Full hs2⟩
  | .rfind' cf => by
      have ihf := compileCode_correct cf
      intro x rOut
      obtain ⟨a, m0, rfl⟩ : ∃ a m0, x = Nat.pair a m0 := ⟨x.unpair.1, x.unpair.2, (Nat.pair_unpair x).symm⟩
      unfold compileCode compileRfindStep
      dsimp only
      set setup := unpairProg
      set loopPC := setup.length
      set iter := seqList [copyProg 1 4 0, copyProg 2 5 0, shiftReg 3 pairProg, shiftReg 3 (compileCode cf)]
      set checkPC := loopPC + iter.length
      set contProg := seqList [clearProg 3, [mkInc 2 1]]
      set contStart := checkPC + 1
      set foundStart := contStart + contProg.length + 1
      set foundProg := seqList [clearProg 1, addMoveProg 2 0]
      set full := setup ++ shiftPC loopPC iter ++ [mkDec 3 foundStart contStart] ++
        shiftPC contStart contProg ++ [mkDec 0 loopPC loopPC] ++ shiftPC foundStart foundProg
      have hfullLen : full.length = foundStart + foundProg.length := by
        simp [full, foundStart, contStart, checkPC, loopPC, shiftPC_length]; omega
      have hwfIter : WFProg iter := wf_seqList (by
        intro P hP; simp at hP; rcases hP with rfl | rfl | rfl | rfl
        · exact wf_copyProg 1 4 0
        · exact wf_copyProg 2 5 0
        · exact wf_shiftReg 3 wf_pairProg
        · exact wf_shiftReg 3 (wf_compileCode cf))
      have hwfCont : WFProg contProg := wf_seqList (by
        intro P hP; simp at hP; rcases hP with rfl | rfl
        · exact wf_clearProg 3
        · intro z hz; simp [mkInc] at hz ⊢; subst hz; exact Or.inl ⟨rfl, by dsimp; omega⟩)
      have hwfFound : WFProg foundProg := wf_seqList (by
        intro P hP; simp at hP; rcases hP with rfl | rfl
        · exact wf_clearProg 1
        · exact wf_addMoveProg 2 0)
      let mkS (m : ℕ) : ℕ → ℕ := fun j => if j = 1 then a else if j = 2 then m else 0
      let mkS3 (m v : ℕ) : ℕ → ℕ := fun j => if j = 1 then a else if j = 2 then m else if j = 3 then v else 0
      have hDet : ∀ {P Q : RegProg} {rA rB rC : ℕ → ℕ}, WFProg P → RegHalts P rA rB →
          (RegHalts (seqProg P Q) rA rC ↔ RegHalts Q rB rC) := fun hwf hP => by
        rw [regHalts_seq_iff hwf]
        exact ⟨fun ⟨r', h1, h2⟩ => by rw [regHalts_det h1 hP] at h2; exact h2, fun h2 => ⟨_, hP, h2⟩⟩
      -- Iter equivalence
      have hIterIff : ∀ m rMid, RegHalts iter (mkS m) rMid ↔
          ∃ v ∈ cf.eval (Nat.pair a m), rMid = mkS3 m v := by
        intro m rMid
        change RegHalts (seqProg (copyProg 1 4 0) (seqProg (copyProg 2 5 0)
          (seqProg (shiftReg 3 pairProg) (seqProg (shiftReg 3 (compileCode cf)) [])))) (mkS m) rMid ↔ _
        let t1 : ℕ → ℕ := fun j => if j = 1 then a else if j = 2 then m else if j = 4 then a else 0
        have hc1 : RegHalts (copyProg 1 4 0) (mkS m) t1 := by
          have h := copyProg_halts (src := 1) (dst := 4) (tmp := 0) (by decide) (by decide) (by decide) (mkS m) (by simp [mkS])
          have heq : updReg (mkS m) 4 (mkS m 4 + mkS m 1) = t1 := by
            funext j; simp only [updReg, mkS, t1]
            by_cases j4 : j = 4
            · subst j4; simp
            · by_cases j1 : j = 1
              · subst j1; simp [j4]
              · by_cases j2 : j = 2 <;> simp [j4, j1, j2]
          rwa [heq] at h
        let t2 : ℕ → ℕ := fun j => if j = 1 then a else if j = 2 then m else if j = 4 then a else if j = 5 then m else 0
        have hc2 : RegHalts (copyProg 2 5 0) t1 t2 := by
          have h := copyProg_halts (src := 2) (dst := 5) (tmp := 0) (by decide) (by decide) (by decide) t1 (by simp [t1])
          have heq : updReg t1 5 (t1 5 + t1 2) = t2 := by
            funext j; simp only [updReg, t1, t2]
            by_cases j5 : j = 5
            · subst j5; simp
            · by_cases j1 : j = 1
              · subst j1; simp [j5]
              · by_cases j2 : j = 2
                · subst j2; simp [j5, j1]
                · by_cases j4 : j = 4 <;> simp [j5, j1, j2, j4]
          rwa [heq] at h
        let t3 : ℕ → ℕ := mkS3 m (Nat.pair a m)
        have hc3 : RegHalts (shiftReg 3 pairProg) t2 t3 := by
          rw [regHalts_shiftReg_iff]
          refine ⟨fun j hj => by
            simp only [t2, t3, mkS3]
            by_cases j1 : j = 1
            · subst j1; simp
            · by_cases j2 : j = 2
              · subst j2; simp
              · have hne3 : j ≠ 3 := by omega
                have hne4 : j ≠ 4 := by omega
                have hne5 : j ≠ 5 := by omega
                simp [j1, j2, hne3, hne4, hne5], ?_⟩
          have hIn : (fun i => t2 (i + 3)) = fun j => if j = 1 then a else if j = 2 then m else 0 := by
            funext i; simp only [t2]
            cases i with | zero => simp | succ i' => cases i' with | zero => simp | succ i'' => cases i'' with | zero => simp | succ _ => simp
          have hOut : (fun i => t3 (i + 3)) = initRegs (Nat.pair a m) := by
            funext i; simp only [t3, mkS3, initRegs]
            cases i with | zero => simp | succ _ => simp
          rw [hIn, hOut]; exact pairProg_halts a m
        rw [hDet (wf_copyProg 1 4 0) hc1, hDet (wf_copyProg 2 5 0) hc2,
            hDet (wf_shiftReg 3 wf_pairProg) hc3, regHalts_seq_iff (wf_shiftReg 3 (wf_compileCode cf))]
        simp only [regHalts_shiftReg_code (k := 3) ihf t3 (fun j hj => by dsimp only [t3, mkS3]; split_ifs <;> omega)]
        constructor
        · rintro ⟨rS, ⟨v, hv, rfl⟩, k0, hk0⟩
          cases hk0 with
          | refl =>
              refine ⟨v, by simpa [t3, mkS3] using hv, ?_⟩
              funext j; simp only [t3, mkS3]
              by_cases j1 : j = 1
              · subst j1; simp
              · by_cases j2 : j = 2
                · subst j2; simp
                · by_cases j3 : j = 3
                  · subst j3; simp
                  · by_cases jlt : j < 3 <;> simp [j1, j2, j3, jlt]
          | step hs _ => simp [stepReg] at hs
        · rintro ⟨v, hv, rfl⟩
          refine ⟨mkS3 m v, ⟨v, by simpa [t3, mkS3] using hv, ?_⟩, ⟨0, RegSteps.refl _ _⟩⟩
          funext j; simp only [t3, mkS3]
          by_cases j1 : j = 1
          · subst j1; simp
          · by_cases j2 : j = 2
            · subst j2; simp
            · by_cases j3 : j = 3
              · subst j3; simp
              · by_cases jlt : j < 3 <;> simp [j1, j2, j3, jlt]
      -- Cont and Found halts
      have hContH : ∀ m v, RegHalts contProg (mkS3 m v) (mkS (m + 1)) := by
        intro m v
        change RegHalts (seqProg (clearProg 3) (seqProg [mkInc 2 1] [])) _ _
        rw [regHalts_seq_iff (wf_clearProg 3)]
        refine ⟨mkS m, ?_, ?_⟩
        · have hc := clearProg_halts 3 (mkS3 m v)
          have heq : updReg (mkS3 m v) 3 0 = mkS m := by
            funext j; simp only [updReg, mkS3, mkS]
            by_cases j3 : j = 3
            · subst j3; simp
            · by_cases j1 : j = 1
              · subst j1; simp [j3]
              · by_cases j2 : j = 2 <;> simp [j3, j1, j2]
          rwa [heq] at hc
        · rw [regHalts_seq_iff (by intro z hz; simp [mkInc] at hz ⊢; subst hz; exact Or.inl ⟨rfl, by dsimp; omega⟩)]
          refine ⟨mkS (m + 1), ⟨1, RegSteps.step ?_ (RegSteps.refl _ _)⟩, ⟨0, RegSteps.refl _ _⟩⟩
          simp only [stepReg, mkInc, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq,
            List.length_singleton, true_and]
          funext j; simp only [updReg, mkS]
          by_cases j2 : j = 2
          · subst j2; simp
          · simp [j2]
      have hFoundH : ∀ m, RegHalts foundProg (mkS3 m 0) (initRegs m) := by
        intro m
        change RegHalts (seqProg (clearProg 1) (seqProg (addMoveProg 2 0) [])) _ _
        rw [regHalts_seq_iff (wf_clearProg 1)]
        refine ⟨_, clearProg_halts 1 _, ?_⟩
        rw [regHalts_seq_iff (wf_addMoveProg 2 0)]
        have hm := addMoveProg_halts (src := 2) (dst := 0) (by decide) (updReg (mkS3 m 0) 1 0)
        have heq : updReg (updReg (updReg (mkS3 m 0) 1 0) 2 0) 0
            (updReg (mkS3 m 0) 1 0 0 + updReg (mkS3 m 0) 1 0 2) = initRegs m := by
          funext j; simp only [updReg, mkS3, initRegs]
          by_cases j0 : j = 0
          · subst j0; simp
          · by_cases j2 : j = 2
            · subst j2; simp [j0]
            · by_cases j1 : j = 1
              · subst j1; simp [j0, j2]
              · by_cases j3 : j = 3 <;> simp [j0, j2, j1, j3]
        rw [heq] at hm
        exact ⟨_, hm, ⟨0, RegSteps.refl _ _⟩⟩
      -- Helper steps in full
      have hStepCheck : ∀ r, stepReg full checkPC r =
          if r 3 = 0 then some (foundStart, r) else some (contStart, updReg r 3 (r 3 - 1)) := by
        intro r
        have hfullEq : full = (setup ++ shiftPC loopPC iter) ++ (mkDec 3 foundStart contStart) ::
            (shiftPC contStart contProg ++ [mkDec 0 loopPC loopPC] ++ shiftPC foundStart foundProg) := by
          simp [full, List.append_assoc]
        rw [hfullEq, stepReg_at_offset _ _ _ (by simp [checkPC, loopPC, shiftPC_length])]; simp [stepReg, mkDec]
      have hStepBack : ∀ r, r 0 = 0 → stepReg full (contStart + contProg.length) r = some (loopPC, r) := by
        intro r hr0
        have hfullEq : full = (setup ++ shiftPC loopPC iter ++ [mkDec 3 foundStart contStart] ++
            shiftPC contStart contProg) ++ (mkDec 0 loopPC loopPC) :: shiftPC foundStart foundProg := by
          simp [full, List.append_assoc]
        rw [hfullEq, stepReg_at_offset _ _ _ (by simp [contStart, checkPC, loopPC, shiftPC_length]; omega)]; simp [stepReg, mkDec, hr0]
      have hIterFromFull : ∀ {s pcE rA rE}, RegSteps full s loopPC rA pcE rE → checkPC ≤ pcE →
          ∃ s1 s2 rB, s1 + s2 = s ∧ RegHalts iter rA rB ∧ RegSteps full s2 checkPC rB pcE rE := by
        intro s pcE rA rE h hge
        have haux : ∀ {s pc1 pcE rA rE}, RegSteps full s pc1 rA pcE rE →
            loopPC ≤ pc1 → pc1 ≤ checkPC → checkPC ≤ pcE →
            ∃ s1 s2 rB, s1 + s2 = s ∧ RegSteps iter s1 (pc1 - loopPC) rA iter.length rB ∧
              RegSteps full s2 checkPC rB pcE rE := by
          intro s pc1 pcE rA rE h1
          induction h1 with
          | refl pc r =>
              intro hlo hhi hge'
              have heq : pc = checkPC := by omega
              subst heq
              have hsub : checkPC - loopPC = iter.length := by omega
              rw [hsub]
              exact ⟨0, 0, r, rfl, RegSteps.refl _ _, RegSteps.refl _ _⟩
          | @step s pc pc' pcE r r' rE hs hrest ih =>
              intro hlo hhi hge'
              by_cases heq : pc = checkPC
              · subst heq
                have hsub : checkPC - loopPC = iter.length := by omega
                rw [hsub]
                exact ⟨0, s + 1, r, by omega, RegSteps.refl _ _, RegSteps.step hs hrest⟩
              · have hfullEq : full = seqProg setup iter ++
                    ([mkDec 3 foundStart contStart] ++ shiftPC contStart contProg ++
                     [mkDec 0 loopPC loopPC] ++ shiftPC foundStart foundProg) := by
                  simp [full, seqProg, loopPC, List.append_assoc]
                have hlt1 : pc < (seqProg setup iter).length := by rw [seqProg_length]; omega
                rw [hfullEq, stepReg_left_append hlt1] at hs
                have hpcEq : pc = setup.length + (pc - loopPC) := by omega
                rw [hpcEq, stepReg_right_shiftPC] at hs
                cases hb : stepReg iter (pc - loopPC) r with
                | none => rw [hb] at hs; cases hs
                | some p =>
                    rw [hb] at hs
                    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hs
                    rcases p with ⟨bNext, rNext⟩; dsimp only at hs
                    rcases hs with ⟨hpc', hr'⟩; subst hr'
                    have hbLe := (stepReg_le_of_wf hwfIter hb).2
                    rcases ih (by omega) (by omega) hge' with ⟨s1, s2, rB, hsum, h1', h2'⟩
                    have hsub' : pc' - loopPC = bNext := by omega
                    rw [hsub'] at h1'
                    exact ⟨s1 + 1, s2, rB, by omega, RegSteps.step hb h1', h2'⟩
        rcases haux h (le_refl _) (by omega) hge with ⟨s1, s2, rB, hsum, h1', h2'⟩
        exact ⟨s1, s2, rB, hsum, ⟨s1, by simpa using h1'⟩, h2'⟩
      have hContFromFull : ∀ {s pcE rA rE}, RegSteps full s contStart rA pcE rE → contStart + contProg.length ≤ pcE →
          ∃ s1 s2 rB, s1 + s2 = s ∧ RegHalts contProg rA rB ∧
            RegSteps full s2 (contStart + contProg.length) rB pcE rE := by
        intro s pcE rA rE h hge
        have hpreLen : (setup ++ shiftPC loopPC iter ++ [mkDec 3 foundStart contStart]).length = contStart := by
          simp [contStart, checkPC, loopPC, shiftPC_length]; omega
        have haux : ∀ {s pc1 pcE rA rE}, RegSteps full s pc1 rA pcE rE →
            contStart ≤ pc1 → pc1 ≤ contStart + contProg.length → contStart + contProg.length ≤ pcE →
            ∃ s1 s2 rB, s1 + s2 = s ∧ RegSteps contProg s1 (pc1 - contStart) rA contProg.length rB ∧
              RegSteps full s2 (contStart + contProg.length) rB pcE rE := by
          intro s pc1 pcE rA rE h1
          induction h1 with
          | refl pc r =>
              intro hlo hhi hge'
              have heq : pc = contStart + contProg.length := by omega
              subst heq
              have hsub : contStart + contProg.length - contStart = contProg.length := by omega
              rw [hsub]
              exact ⟨0, 0, r, rfl, RegSteps.refl _ _, RegSteps.refl _ _⟩
          | @step s pc pc' pcE r r' rE hs hrest ih =>
              intro hlo hhi hge'
              by_cases heq : pc = contStart + contProg.length
              · subst heq
                have hsub : contStart + contProg.length - contStart = contProg.length := by omega
                rw [hsub]
                exact ⟨0, s + 1, r, by omega, RegSteps.refl _ _, RegSteps.step hs hrest⟩
              · have hfullEq : full = seqProg (setup ++ shiftPC loopPC iter ++ [mkDec 3 foundStart contStart]) contProg ++
                    ([mkDec 0 loopPC loopPC] ++ shiftPC foundStart foundProg) := by
                  rw [seqProg, hpreLen]; simp [full, List.append_assoc]
                have hlt1 : pc < (seqProg (setup ++ shiftPC loopPC iter ++ [mkDec 3 foundStart contStart]) contProg).length := by
                  rw [seqProg_length, hpreLen]; omega
                rw [hfullEq, stepReg_left_append hlt1] at hs
                have hpcEq : pc = (setup ++ shiftPC loopPC iter ++ [mkDec 3 foundStart contStart]).length + (pc - contStart) := by
                  rw [hpreLen]; omega
                rw [hpcEq, stepReg_right_shiftPC] at hs
                cases hb : stepReg contProg (pc - contStart) r with
                | none => rw [hb] at hs; cases hs
                | some p =>
                    rw [hb] at hs
                    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hs
                    rcases p with ⟨bNext, rNext⟩; dsimp only at hs
                    rcases hs with ⟨hpc', hr'⟩; subst hr'
                    have hbLe := (stepReg_le_of_wf hwfCont hb).2
                    rcases ih (by omega) (by omega) hge' with ⟨s1, s2, rB, hsum, h1', h2'⟩
                    have hsub' : pc' - contStart = bNext := by omega
                    rw [hsub'] at h1'
                    exact ⟨s1 + 1, s2, rB, by omega, RegSteps.step hb h1', h2'⟩
        rcases haux h (le_refl _) (by omega) hge with ⟨s1, s2, rB, hsum, h1', h2'⟩
        exact ⟨s1, s2, rB, hsum, ⟨s1, by simpa using h1'⟩, h2'⟩
      have hFoundFromFull : ∀ {s rA rE}, RegSteps full s foundStart rA full.length rE ↔
          RegSteps foundProg s 0 rA foundProg.length rE := by
        intro s rA rE
        set preFound := setup ++ shiftPC loopPC iter ++ [mkDec 3 foundStart contStart] ++
            shiftPC contStart contProg ++ [mkDec 0 loopPC loopPC]
        have hpreLen : preFound.length = foundStart := by
          simp [preFound, foundStart, contStart, checkPC, loopPC, shiftPC_length]; omega
        have hfullEq : full = seqProg preFound foundProg := by
          rw [seqProg, hpreLen]
        constructor
        · intro h
          rw [hfullEq, seqProg_length, ← hpreLen] at h
          exact regSteps_drop_left (P := preFound) (pc₁ := 0) (pc₂ := foundProg.length) (by simpa using h)
        · intro h
          rw [hfullEq, seqProg_length, ← hpreLen]
          simpa using regSteps_lift_right (P := preFound) h
      -- Forward & backward loop equivalence
      have hLoopFwd : ∀ s m, RegSteps full s loopPC (mkS m) full.length rOut →
          ∃ n, (0 ∈ cf.eval (Nat.pair a (n + m))) ∧
            (∀ j < n, ∃ v ≠ 0, v ∈ cf.eval (Nat.pair a (j + m))) ∧
            rOut = initRegs (n + m) := by
        intro s
        induction s using Nat.strong_induction_on with
        | ind s ih =>
            intro m hs
            rcases hIterFromFull hs (by rw [hfullLen]; omega) with ⟨s1, s2, rB, hsum, hIH, hRest⟩
            rw [hIterIff] at hIH
            rcases hIH with ⟨v, hv, rfl⟩
            rcases regSteps_ne_inv hRest (by rw [hfullLen]; omega) with ⟨s2', pc', r', hs2Eq, hCk, hAfter⟩
            rw [hStepCheck] at hCk
            cases v with
            | zero =>
                have h3v : mkS3 m 0 3 = 0 := by simp [mkS3]
                rw [h3v] at hCk
                simp only [↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hCk
                rcases hCk with ⟨rfl, rfl⟩
                have hF : RegHalts foundProg (mkS3 m 0) rOut := ⟨s2', hFoundFromFull.1 hAfter⟩
                exact ⟨0, by simpa using hv, fun j hj => by omega,
                  by simpa using regHalts_det hF (hFoundH m)⟩
            | succ v' =>
                have h3v : mkS3 m (v' + 1) 3 = v' + 1 := by simp [mkS3]
                rw [h3v] at hCk
                simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel,
                  Option.some.injEq, Prod.mk.injEq] at hCk
                rcases hCk with ⟨rfl, rfl⟩
                have hUpd : updReg (mkS3 m (v' + 1)) 3 v' = mkS3 m v' := by
                  funext j; simp only [updReg, mkS3]
                  by_cases j3 : j = 3
                  · subst j3; simp
                  · simp [j3]
                rw [hUpd] at hAfter
                rcases hContFromFull hAfter (by rw [hfullLen]; omega) with ⟨sC1, sC2, rC, hsumC, hCH, hAfterC⟩
                have hrCEq : rC = mkS (m + 1) := regHalts_det hCH (hContH m v')
                subst hrCEq
                rcases regSteps_ne_inv hAfterC (by rw [hfullLen]; omega) with ⟨sC2', pc'', r'', hsC2Eq, hBk, hNext⟩
                rw [hStepBack _ (by simp [mkS])] at hBk
                injection hBk with hp; injection hp with hpc hr; subst hpc; subst hr
                rcases ih sC2' (by omega) (m + 1) hNext with ⟨n', h0', hall', hrOut⟩
                have hEqN : n' + 1 + m = n' + (m + 1) := by omega
                refine ⟨n' + 1, hEqN ▸ h0', ?_, hEqN ▸ hrOut⟩
                intro j hj
                cases j with
                | zero => exact ⟨v' + 1, Nat.succ_ne_zero v', by simpa using hv⟩
                | succ j' =>
                    have hEq : j' + 1 + m = j' + (m + 1) := by omega
                    rw [hEq]; exact hall' j' (by omega)
      have hLoopBwd : ∀ n m, (0 ∈ cf.eval (Nat.pair a (n + m))) →
          (∀ j < n, ∃ v ≠ 0, v ∈ cf.eval (Nat.pair a (j + m))) →
          ∃ s, RegSteps full s loopPC (mkS m) full.length (initRegs (n + m)) := by
        intro n
        induction n with
        | zero =>
            intro m h0 _
            rcases (hIterIff m (mkS3 m 0)).2 ⟨0, by simpa using h0, rfl⟩ with ⟨sI, hsI⟩
            have hsIFull : RegSteps full sI loopPC (mkS m) checkPC (mkS3 m 0) := by
              have hfullEq : full = setup ++ shiftPC loopPC iter ++
                  ([mkDec 3 foundStart contStart] ++ shiftPC contStart contProg ++
                   [mkDec 0 loopPC loopPC] ++ shiftPC foundStart foundProg) := by
                simp [full, List.append_assoc]
              rw [hfullEq]
              simpa [checkPC] using regSteps_embed (pre := setup)
                (post := [mkDec 3 foundStart contStart] ++ shiftPC contStart contProg ++
                  [mkDec 0 loopPC loopPC] ++ shiftPC foundStart foundProg) (hoff := rfl) hsI
            rcases hFoundH m with ⟨sF, hsF⟩
            have hCk : stepReg full checkPC (mkS3 m 0) = some (foundStart, mkS3 m 0) := by
              rw [hStepCheck]; simp [mkS3]
            exact ⟨_, regSteps_trans hsIFull (RegSteps.step hCk (by simpa using hFoundFromFull.2 hsF))⟩
        | succ n' ih =>
            intro m h0 hall
            rcases hall 0 (Nat.zero_lt_succ n') with ⟨v, hvne, hv⟩
            obtain ⟨v', rfl⟩ : ∃ v', v = v' + 1 := ⟨v - 1, by omega⟩
            rcases (hIterIff m (mkS3 m (v' + 1))).2 ⟨v' + 1, by simpa using hv, rfl⟩ with ⟨sI, hsI⟩
            have hsIFull : RegSteps full sI loopPC (mkS m) checkPC (mkS3 m (v' + 1)) := by
              have hfullEq : full = setup ++ shiftPC loopPC iter ++
                  ([mkDec 3 foundStart contStart] ++ shiftPC contStart contProg ++
                   [mkDec 0 loopPC loopPC] ++ shiftPC foundStart foundProg) := by
                simp [full, List.append_assoc]
              rw [hfullEq]
              simpa [checkPC] using regSteps_embed (pre := setup)
                (post := [mkDec 3 foundStart contStart] ++ shiftPC contStart contProg ++
                  [mkDec 0 loopPC loopPC] ++ shiftPC foundStart foundProg) (hoff := rfl) hsI
            have hCk : stepReg full checkPC (mkS3 m (v' + 1)) = some (contStart, mkS3 m v') := by
              rw [hStepCheck]
              have h3 : mkS3 m (v' + 1) 3 = v' + 1 := by simp [mkS3]
              rw [h3]; simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, Option.some.injEq,
                Prod.mk.injEq, true_and]
              funext j; simp only [updReg, mkS3]
              by_cases j3 : j = 3
              · subst j3; simp
              · simp [j3]
            rcases hContH m v' with ⟨sC, hsC⟩
            have hsCFull : RegSteps full sC contStart (mkS3 m v') (contStart + contProg.length) (mkS (m + 1)) := by
              have hfullEq : full = (setup ++ shiftPC loopPC iter ++ [mkDec 3 foundStart contStart]) ++
                  shiftPC contStart contProg ++
                  ([mkDec 0 loopPC loopPC] ++ shiftPC foundStart foundProg) := by
                simp [full, List.append_assoc]
              rw [hfullEq]
              simpa using regSteps_embed (pre := setup ++ shiftPC loopPC iter ++ [mkDec 3 foundStart contStart])
                (post := [mkDec 0 loopPC loopPC] ++ shiftPC foundStart foundProg)
                (hoff := by simp [contStart, checkPC, loopPC, shiftPC_length]; omega) hsC
            have h0' : 0 ∈ cf.eval (Nat.pair a (n' + (m + 1))) := by
              have hEq : n' + (m + 1) = n' + 1 + m := by omega
              rw [hEq]; exact h0
            have hall' : ∀ j < n', ∃ w ≠ 0, w ∈ cf.eval (Nat.pair a (j + (m + 1))) := fun j hj => by
              have hEq : j + (m + 1) = (j + 1) + m := by omega
              rw [hEq]; exact hall (j + 1) (by omega)
            rcases ih (m + 1) h0' hall' with ⟨sNext, hsNext⟩
            have hEq : n' + (m + 1) = n' + 1 + m := by omega
            rw [hEq] at hsNext
            exact ⟨_, regSteps_trans (regSteps_trans hsIFull (RegSteps.step hCk hsCFull))
                (RegSteps.step (hStepBack _ (by simp [mkS])) hsNext)⟩
      -- Connect setup + loop with `Code.eval (rfind' cf)`
      have hUnp : RegHalts setup (initRegs (Nat.pair a m0)) (mkS m0) := by
        simpa [setup, mkS, Nat.unpair_pair] using unpairProg_halts (Nat.pair a m0)
      constructor
      · rintro ⟨s, hs⟩
        have hfullA : full = setup ++ (shiftPC loopPC iter ++ [mkDec 3 foundStart contStart] ++
            shiftPC contStart contProg ++ [mkDec 0 loopPC loopPC] ++ shiftPC foundStart foundProg) := by
          simp [full, List.append_assoc]
        have hSplitEnd : ∀ {pcEnd : ℕ}, RegSteps full s 0 (initRegs (Nat.pair a m0)) pcEnd rOut →
            loopPC < pcEnd → ∃ s1 s2 rMid, RegSteps setup s1 0 (initRegs (Nat.pair a m0)) loopPC rMid ∧
              RegSteps full s2 loopPC rMid pcEnd rOut := fun h hlt => by
          rw [hfullA] at h
          rcases regSteps_split_prefix wf_unpairProg h (Nat.zero_le _) hlt with ⟨s1, s2, rMid, _, hS1, hS2⟩
          rw [← hfullA] at hS2
          exact ⟨s1, s2, rMid, hS1, hS2⟩
        rcases hSplitEnd hs (by rw [hfullLen]; omega) with ⟨s1, s2, rMid, hS1, hS2⟩
        have hrMid : rMid = mkS m0 := regHalts_det ⟨s1, hS1⟩ hUnp
        subst hrMid
        rcases hLoopFwd s2 m0 hS2 with ⟨n, h0, hall, rfl⟩
        refine ⟨n + m0, ?_, rfl⟩
        simp only [Code.eval, Nat.unpaired, Nat.unpair_pair, Part.mem_map_iff]
        refine ⟨n, ?_, rfl⟩
        refine Nat.mem_rfind.2 ⟨?_, fun {j} hj => ?_⟩
        · exact (Part.mem_map_iff _).2 ⟨0, h0, by decide⟩
        · rcases hall j hj with ⟨v, hvne, hv⟩
          exact (Part.mem_map_iff _).2 ⟨v, hv, by simp [hvne]⟩
      · rintro ⟨y, hy, rfl⟩
        simp only [Code.eval, Nat.unpaired, Nat.unpair_pair, Part.mem_map_iff] at hy
        rcases hy with ⟨n, hn, rfl⟩
        rcases Nat.mem_rfind.1 hn with ⟨h0, hall⟩
        rcases (Part.mem_map_iff _).1 h0 with ⟨v0, hv0, hv0eq⟩
        have hv0z : v0 = 0 := by simpa using hv0eq
        subst hv0z
        have hall' : ∀ j < n, ∃ v ≠ 0, v ∈ cf.eval (Nat.pair a (j + m0)) := by
          intro j hj
          rcases (Part.mem_map_iff _).1 (hall hj) with ⟨v, hv, hveq⟩
          exact ⟨v, by simpa using hveq, hv⟩
        rcases hUnp with ⟨s1, hs1⟩
        have hs1Full : RegSteps full s1 0 (initRegs (Nat.pair a m0)) loopPC (mkS m0) := by
          have hfullA : full = setup ++ (shiftPC loopPC iter ++ [mkDec 3 foundStart contStart] ++
              shiftPC contStart contProg ++ [mkDec 0 loopPC loopPC] ++ shiftPC foundStart foundProg) := by
            simp [full, List.append_assoc]
          rw [hfullA]
          exact regSteps_append_right hs1
        rcases hLoopBwd n m0 hv0 hall' with ⟨s2, hs2⟩
        exact ⟨s1 + s2, regSteps_trans hs1Full hs2⟩

/-! #### Primrec proof for `compileCode` -/

private theorem primrec₂_shiftPC : Primrec₂ shiftPC := by
  unfold shiftPC
  refine Primrec.list_map Primrec.snd ?_
  have h1 : Primrec fun p : (ℕ × RegProg) × RInstr => p.2.1 :=
    Primrec.fst.comp Primrec.snd
  have h2 : Primrec fun p : (ℕ × RegProg) × RInstr => p.2.2.1 :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have h3 : Primrec fun p : (ℕ × RegProg) × RInstr => p.2.2.2.1 + p.1.1 :=
    Primrec.nat_add.comp (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
      (Primrec.fst.comp Primrec.fst)
  have h4 : Primrec fun p : (ℕ × RegProg) × RInstr => p.2.2.2.2 + p.1.1 :=
    Primrec.nat_add.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
      (Primrec.fst.comp Primrec.fst)
  exact Primrec₂.mk (h1.pair (h2.pair (h3.pair h4)))

private theorem primrec₂_shiftReg : Primrec₂ shiftReg := by
  unfold shiftReg
  refine Primrec.list_map Primrec.snd ?_
  have h1 : Primrec fun p : (ℕ × RegProg) × RInstr => p.2.1 :=
    Primrec.fst.comp Primrec.snd
  have h2 : Primrec fun p : (ℕ × RegProg) × RInstr => p.2.2.1 + p.1.1 :=
    Primrec.nat_add.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))
      (Primrec.fst.comp Primrec.fst)
  have h3 : Primrec fun p : (ℕ × RegProg) × RInstr => p.2.2.2.1 :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  have h4 : Primrec fun p : (ℕ × RegProg) × RInstr => p.2.2.2.2 :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  exact Primrec₂.mk (h1.pair (h2.pair (h3.pair h4)))

private theorem primrec₂_seqProg : Primrec₂ seqProg :=
  Primrec.list_append.comp Primrec.fst (primrec₂_shiftPC.comp (Primrec.list_length.comp Primrec.fst) Primrec.snd)

private theorem primrec_seqProg_comp {α : Type} [Primcodable α] {f g : α → RegProg}
    (hf : Primrec f) (hg : Primrec g) : Primrec fun a => seqProg (f a) (g a) :=
  primrec₂_seqProg.comp hf hg

private theorem primrec_compilePairStep : Primrec₂ compilePairStep := by
  unfold compilePairStep seqList
  refine primrec_seqProg_comp (Primrec.const _) <|
    primrec_seqProg_comp (Primrec.const _) <|
    primrec_seqProg_comp (primrec₂_shiftReg.comp (Primrec.const 2) Primrec.fst) <|
    primrec_seqProg_comp (Primrec.const _) <|
    primrec_seqProg_comp (primrec₂_shiftReg.comp (Primrec.const 3) Primrec.snd) <|
    primrec_seqProg_comp (Primrec.const _) <|
    primrec_seqProg_comp (Primrec.const _) <|
    primrec_seqProg_comp (Primrec.const _) (Primrec.const _)

private theorem primrec_compilePrecStep : Primrec₂ compilePrecStep := by
  unfold compilePrecStep seqList
  have hSetup : Primrec fun p : RegProg × RegProg =>
      seqProg unpairProg (seqProg (copyProg 1 4 0) (seqProg (shiftReg 4 p.1) [])) :=
    primrec_seqProg_comp (Primrec.const _) <|
      primrec_seqProg_comp (Primrec.const _) <|
      primrec_seqProg_comp (primrec₂_shiftReg.comp (Primrec.const 4) Primrec.fst) (Primrec.const _)
  have hBody : Primrec fun p : RegProg × RegProg =>
      seqProg (copyProg 3 5 0) (seqProg (addMoveProg 4 6) (seqProg (shiftReg 4 pairProg)
        (seqProg (copyProg 1 5 0) (seqProg (addMoveProg 4 6) (seqProg (shiftReg 4 pairProg)
          (seqProg (shiftReg 4 p.2) (seqProg [mkInc 3 1] []))))))) :=
    primrec_seqProg_comp (Primrec.const _) <|
      primrec_seqProg_comp (Primrec.const _) <|
      primrec_seqProg_comp (Primrec.const _) <|
      primrec_seqProg_comp (Primrec.const _) <|
      primrec_seqProg_comp (Primrec.const _) <|
      primrec_seqProg_comp (Primrec.const _) <|
      primrec_seqProg_comp (primrec₂_shiftReg.comp (Primrec.const 4) Primrec.snd)
        (Primrec.const _)
  have hLoopPC := Primrec.list_length.comp hSetup
  have hLoopP1 := Primrec.nat_add.comp hLoopPC (Primrec.const 1)
  have hExitStart := Primrec.nat_add.comp (Primrec.nat_add.comp hLoopP1 (Primrec.list_length.comp hBody)) (Primrec.const 1)
  have hDec1 : Primrec fun p : RegProg × RegProg =>
      [mkDec 2 ((seqProg unpairProg (seqProg (copyProg 1 4 0) (seqProg (shiftReg 4 p.1) []))).length + 1 +
          (seqProg (copyProg 3 5 0) (seqProg (addMoveProg 4 6) (seqProg (shiftReg 4 pairProg)
            (seqProg (copyProg 1 5 0) (seqProg (addMoveProg 4 6) (seqProg (shiftReg 4 pairProg)
              (seqProg (shiftReg 4 p.2) (seqProg [mkInc 3 1] [])))))))).length + 1)
        ((seqProg unpairProg (seqProg (copyProg 1 4 0) (seqProg (shiftReg 4 p.1) []))).length + 1)] := by
    refine Primrec.list_cons.comp ?_ (Primrec.const [])
    exact (Primrec.const 1).pair ((Primrec.const 2).pair (hExitStart.pair hLoopP1))
  have hDec2 : Primrec fun p : RegProg × RegProg =>
      [mkDec 0 (seqProg unpairProg (seqProg (copyProg 1 4 0) (seqProg (shiftReg 4 p.1) []))).length
        (seqProg unpairProg (seqProg (copyProg 1 4 0) (seqProg (shiftReg 4 p.1) []))).length] := by
    refine Primrec.list_cons.comp ?_ (Primrec.const [])
    exact (Primrec.const 1).pair ((Primrec.const 0).pair (hLoopPC.pair hLoopPC))
  exact Primrec₂.mk <|
    Primrec.list_append.comp
      (Primrec.list_append.comp
        (Primrec.list_append.comp
          (Primrec.list_append.comp hSetup hDec1)
          (primrec₂_shiftPC.comp hLoopP1 hBody))
        hDec2)
      (primrec₂_shiftPC.comp hExitStart (Primrec.const _))

private theorem primrec_compileRfindStep : Primrec compileRfindStep := by
  unfold compileRfindStep seqList
  have hIter : Primrec fun pf : RegProg =>
      seqProg (copyProg 1 4 0) (seqProg (copyProg 2 5 0)
        (seqProg (shiftReg 3 pairProg) (seqProg (shiftReg 3 pf) []))) :=
    primrec_seqProg_comp (Primrec.const _) <|
      primrec_seqProg_comp (Primrec.const _) <|
      primrec_seqProg_comp (Primrec.const _) <|
      primrec_seqProg_comp (primrec₂_shiftReg.comp (Primrec.const 3) Primrec.id) (Primrec.const _)
  have hLoopPC : Primrec fun _ : RegProg => unpairProg.length := Primrec.const _
  have hCheckPC := Primrec.nat_add.comp hLoopPC (Primrec.list_length.comp hIter)
  have hContStart := Primrec.nat_add.comp hCheckPC (Primrec.const 1)
  have hFoundStart := Primrec.nat_add.comp
    (Primrec.nat_add.comp hContStart (Primrec.const (seqProg (clearProg 3) (seqProg [mkInc 2 1] [])).length))
    (Primrec.const 1)
  have hDec1 : Primrec fun pf : RegProg =>
      [mkDec 3
        (unpairProg.length +
          (seqProg (copyProg 1 4 0) (seqProg (copyProg 2 5 0)
            (seqProg (shiftReg 3 pairProg) (seqProg (shiftReg 3 pf) [])))).length + 1 +
          (seqProg (clearProg 3) (seqProg [mkInc 2 1] [])).length + 1)
        (unpairProg.length +
          (seqProg (copyProg 1 4 0) (seqProg (copyProg 2 5 0)
            (seqProg (shiftReg 3 pairProg) (seqProg (shiftReg 3 pf) [])))).length + 1)] := by
    refine Primrec.list_cons.comp ?_ (Primrec.const [])
    exact (Primrec.const 1).pair ((Primrec.const 3).pair (hFoundStart.pair hContStart))
  exact Primrec.list_append.comp
    (Primrec.list_append.comp
      (Primrec.list_append.comp
        (Primrec.list_append.comp
          (Primrec.list_append.comp (Primrec.const unpairProg) (primrec₂_shiftPC.comp hLoopPC hIter))
          hDec1)
        (primrec₂_shiftPC.comp hContStart (Primrec.const _)))
      (Primrec.const _))
    (primrec₂_shiftPC.comp hFoundStart (Primrec.const _))

theorem primrec_compileCode : Primrec compileCode := by
  have h := Code.primrec_recOn (α := Code) (σ := RegProg)
    Primrec.id
    (z := fun _ => clearProg 0) (Primrec.const _)
    (s := fun _ => [mkInc 0 1]) (Primrec.const _)
    (l := fun _ => seqList [unpairProg, clearProg 2, addMoveProg 1 0]) (Primrec.const _)
    (r := fun _ => seqList [unpairProg, clearProg 1, addMoveProg 2 0]) (Primrec.const _)
    (pr := fun _ _ _ hf hg => compilePairStep hf hg)
      (primrec_compilePairStep.comp
        (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
        (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))))
    (co := fun _ _ _ hf hg => seqProg hg hf)
      (primrec₂_seqProg.comp
        (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
        (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))))
    (pc := fun _ _ _ hf hg => compilePrecStep hf hg)
      (primrec_compilePrecStep.comp
        (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
        (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))))
    (rf := fun _ _ hf => compileRfindStep hf)
      (primrec_compileRfindStep.comp (Primrec.snd.comp Primrec.snd))
  refine h.of_eq fun c => ?_
  induction c with
  | zero | succ | left | right => rfl
  | pair cf cg ihf ihg => exact congrArg₂ compilePairStep ihf ihg
  | comp cf cg ihf ihg => exact congrArg₂ seqProg ihg ihf
  | prec cf cg ihf ihg => exact congrArg₂ compilePrecStep ihf ihg
  | rfind' cf ihf => exact congrArg compileRfindStep ihf

/-!
### Section 2: One-way-infinite deterministic Turing machines and register-program compilation

Tape alphabet `Fin 5`: `0 = blank (_)`, `1 = left sentinel ($)`, `2 = separator (#)`,
`3 = tally (1)`, `4 = dec marker (*)`.
A machine `M : OneWayTM` is a triple `(numRegs, numStates, table)` where:
- `numRegs ≥ 1` is the number of initial `#` separators (`$ #^R _ _ ...`),
- `numStates ≥ 1` is the number of active states (`0 .. Q - 1`), with `Q` the halting state,
- `table` has length `5 * Q`, indexed by `5 * q + sym`, storing `(nextState, writeSym, moveRight)`.
-/

abbrev TMTrans := ℕ × ℕ × Bool
abbrev OneWayTM := ℕ × ℕ × List TMTrans

def tmLookup (M : OneWayTM) (q sym : ℕ) : TMTrans :=
  M.2.2[5 * q + sym]?.getD (q, sym, true)

def WFOneWayTM (M : OneWayTM) : Prop :=
  1 ≤ M.1 ∧ 1 ≤ M.2.1 ∧ M.2.2.length = 5 * M.2.1 ∧
  (∀ q < M.2.1, ∀ sym < 5,
    let e := tmLookup M q sym
    e.1 ≤ M.2.1 ∧ e.2.1 < 5) ∧
  (∀ q < M.2.1,
    let e := tmLookup M q 1
    e.2.1 = 1 ∧ e.2.2 = true) ∧
  (∀ q < M.2.1, ∀ sym < 5, sym ≠ 1 →
    (tmLookup M q sym).2.1 ≠ 1)

def initTape (R : ℕ) : ℕ → ℕ :=
  fun i => if i = 0 then 1 else if i ≤ R then 2 else 0

def stepTM (M : OneWayTM) (cfg : ℕ × ℕ × (ℕ → ℕ)) : ℕ × ℕ × (ℕ → ℕ) :=
  let q := cfg.1
  let pos := cfg.2.1
  let tape := cfg.2.2
  if q ≥ M.2.1 then cfg
  else
    let e := tmLookup M q (tape pos)
    let tape' := fun i => if i = pos then e.2.1 else tape i
    let pos' := if e.2.2 then pos + 1 else pos - 1
    (e.1, pos', tape')

def runTMFrom (M : OneWayTM) (cfg : ℕ × ℕ × (ℕ → ℕ)) : ℕ → ℕ × ℕ × (ℕ → ℕ)
  | 0 => cfg
  | t + 1 => stepTM M (runTMFrom M cfg t)

def runTM (M : OneWayTM) (t : ℕ) : ℕ × ℕ × (ℕ → ℕ) :=
  runTMFrom M (0, 0, initTape M.1) t

def TMHalts (M : OneWayTM) : Prop :=
  ∃ t, (runTM M t).1 = M.2.1

private theorem runTMFrom_add (M : OneWayTM) (cfg : ℕ × ℕ × (ℕ → ℕ)) (a b : ℕ) :
    runTMFrom M cfg (a + b) = runTMFrom M (runTMFrom M cfg a) b := by
  induction b with
  | zero => rfl
  | succ b ih => simp [runTMFrom, ih]

private theorem runTMFrom_one_add (M : OneWayTM) (cfg : ℕ × ℕ × (ℕ → ℕ)) (n : ℕ) :
    runTMFrom M cfg (n + 1) = runTMFrom M (stepTM M cfg) n := by
  rw [show n + 1 = 1 + n by omega, runTMFrom_add]; rfl

private theorem stepTM_halted (M : OneWayTM) {q pos : ℕ} {tape : ℕ → ℕ} (hq : q ≥ M.2.1) :
    stepTM M (q, pos, tape) = (q, pos, tape) := by
  simp [stepTM, hq]

private theorem runTMFrom_halted (M : OneWayTM) {q pos : ℕ} {tape : ℕ → ℕ} (hq : q ≥ M.2.1) (t : ℕ) :
    runTMFrom M (q, pos, tape) t = (q, pos, tape) := by
  induction t with
  | zero => rfl
  | succ t ih => simp [runTMFrom, ih, stepTM_halted M hq]

private theorem runTM_invariants {M : OneWayTM} (hM : WFOneWayTM M) (t : ℕ) :
    (runTM M t).1 ≤ M.2.1 ∧
    (∀ i, (runTM M t).2.2 i < 5) ∧
    (∀ i, (runTM M t).2.2 i = 1 ↔ i = 0) := by
  rcases hM with ⟨hR, hQ, _, hBnd, hSent, hNonSent⟩
  induction t with
  | zero =>
      refine ⟨by simp [runTM, runTMFrom], ?_, ?_⟩
      · intro i; simp only [runTM, runTMFrom, initTape]; split_ifs <;> omega
      · intro i; simp only [runTM, runTMFrom, initTape]; split_ifs <;> simp <;> omega
  | succ t ih =>
      rcases ih with ⟨hq, hlt5, hsent⟩
      simp only [runTM, runTMFrom, stepTM]
      by_cases hge : (runTMFrom M (0, 0, initTape M.1) t).1 ≥ M.2.1
      · simp only [hge, ↓reduceIte]; exact ⟨hq, hlt5, hsent⟩
      · simp only [hge, ↓reduceIte]
        have hqLt : (runTM M t).1 < M.2.1 := by unfold runTM; omega
        have hsymLt : (runTM M t).2.2 (runTM M t).2.1 < 5 := hlt5 _
        have hb := hBnd (runTM M t).1 hqLt _ hsymLt
        refine ⟨hb.1, ?_, ?_⟩
        · intro i; by_cases hi : i = (runTM M t).2.1
          · simp only [runTM] at hi; simp [hi]; exact hb.2
          · simp only [runTM] at hi; simp [hi]; exact hlt5 i
        · intro i; by_cases hi : i = (runTM M t).2.1
          · subst hi; simp only [runTM, ↓reduceIte]
            by_cases h0 : (runTM M t).2.1 = 0
            · have hs1 : (runTM M t).2.2 (runTM M t).2.1 = 1 := (hsent _).2 h0
              have hs1' : (runTMFrom M (0, 0, initTape M.1) t).2.2 (runTMFrom M (0, 0, initTape M.1) t).2.1 = 1 := hs1
              rw [hs1']; exact ⟨fun _ => h0, fun _ => (hSent _ hqLt).1⟩
            · have hsne1 : (runTM M t).2.2 (runTM M t).2.1 ≠ 1 := fun h => h0 ((hsent _).1 h)
              have hwne1 := hNonSent _ hqLt _ hsymLt hsne1
              exact ⟨fun h => (hwne1 h).elim, fun h => (h0 h).elim⟩
          · simp only [runTM] at hi; simp [hi]; exact hsent i

/-! #### Compilation `RegProg → OneWayTM` -/

def tmBlock (R : ℕ) : ℕ := R + 7
def tmBase (R pc : ℕ) : ℕ := 1 + pc * tmBlock R

def incEntry (R B pc r next loc sym : ℕ) : TMTrans :=
  let s := 1 + pc * B
  let q := s + loc
  if loc < r then
    if sym = 3 then (q, 3, true)
    else if sym = 2 then (s + loc + 1, 2, true)
    else (q, sym, true)
  else if loc = r then
    if sym = 3 then (q, 3, true)
    else if sym = 2 then (s + R + 1, 3, true)
    else (q, sym, true)
  else if loc = R + 1 then
    if sym = 2 then (s + R + 1, 2, true)
    else if sym = 3 then (s + R + 2, 2, true)
    else if sym = 0 then (s + R + 3, 2, false)
    else (q, sym, true)
  else if loc = R + 2 then
    if sym = 2 then (s + R + 1, 3, true)
    else if sym = 3 then (s + R + 2, 3, true)
    else if sym = 0 then (s + R + 3, 3, false)
    else (q, sym, true)
  else if loc = R + 3 then
    if sym = 2 then (s + R + 3, 2, false)
    else if sym = 3 then (s + R + 3, 3, false)
    else if sym = 1 then (1 + next * B, 1, true)
    else (q, sym, true)
  else (q, sym, true)

def decEntry (R B pc r zNext nzNext loc sym : ℕ) : TMTrans :=
  let s := 1 + pc * B
  let q := s + loc
  if loc < r then
    if sym = 3 then (q, 3, true)
    else if sym = 2 then (s + loc + 1, 2, true)
    else (q, sym, true)
  else if loc = r then
    if sym = 2 then (s + R + 1, 2, false)
    else if sym = 3 then (s + R + 2, 4, true)
    else (q, sym, true)
  else if loc = R + 1 then
    if sym = 2 then (s + R + 1, 2, false)
    else if sym = 3 then (s + R + 1, 3, false)
    else if sym = 1 then (1 + zNext * B, 1, true)
    else (q, sym, true)
  else if loc = R + 2 then
    if sym = 2 then (s + R + 2, 2, true)
    else if sym = 3 then (s + R + 2, 3, true)
    else if sym = 0 then (s + R + 3, 0, false)
    else (q, sym, true)
  else if loc = R + 3 then
    if sym = 2 then (s + R + 4, 0, false)
    else if sym = 3 then (s + R + 5, 0, false)
    else if sym = 4 then (s + R + 6, 0, false)
    else (q, sym, true)
  else if loc = R + 4 then
    if sym = 2 then (s + R + 4, 2, false)
    else if sym = 3 then (s + R + 5, 2, false)
    else if sym = 4 then (s + R + 6, 2, false)
    else (q, sym, true)
  else if loc = R + 5 then
    if sym = 2 then (s + R + 4, 3, false)
    else if sym = 3 then (s + R + 5, 3, false)
    else if sym = 4 then (s + R + 6, 3, false)
    else (q, sym, true)
  else if loc = R + 6 then
    if sym = 2 then (s + R + 6, 2, false)
    else if sym = 3 then (s + R + 6, 3, false)
    else if sym = 1 then (1 + nzNext * B, 1, true)
    else (q, sym, true)
  else (q, sym, true)

def tmEntry (P : RegProg) (R B idx : ℕ) : TMTrans :=
  let q := idx / 5
  let sym := idx % 5
  if q = 0 then
    if sym = 1 then (1, 1, true) else (0, sym, true)
  else
    let pc := (q - 1) / B
    let loc := (q - 1) % B
    match P[pc]? with
    | none => (q, sym, true)
    | some (0, r, next, _) => incEntry R B pc r next loc sym
    | some (1, r, zNext, nzNext) => decEntry R B pc r zNext nzNext loc sym
    | some _ => (q, sym, true)

def compileRegToTM (P : RegProg) : OneWayTM :=
  let R := maxReg P
  let B := tmBlock R
  let Q := 1 + P.length * B
  (R, Q, (List.range (5 * Q)).map (tmEntry P R B))

private theorem maxReg_foldl_ge (P : RegProg) (acc : ℕ) :
    acc ≤ P.foldl (fun a i => max a (i.2.1 + 1)) acc := by
  induction P generalizing acc with
  | nil => exact le_refl _
  | cons i P ih =>
      simp only [List.foldl_cons]
      exact le_trans (le_max_left _ _) (ih _)

private theorem maxReg_foldl_mem (P : RegProg) (acc : ℕ) {i : RInstr} (hi : i ∈ P) :
    i.2.1 + 1 ≤ P.foldl (fun a x => max a (x.2.1 + 1)) acc := by
  induction P generalizing acc with
  | nil => cases hi
  | cons x P ih =>
      simp only [List.foldl_cons]
      rcases List.mem_cons.1 hi with rfl | hmem
      · exact le_trans (le_max_right _ _) (maxReg_foldl_ge P _)
      · exact ih _ hmem

private theorem maxReg_pos (P : RegProg) : 1 ≤ maxReg P :=
  maxReg_foldl_ge P 1

private theorem reg_lt_maxReg {P : RegProg} {i : RInstr} (hi : i ∈ P) : i.2.1 < maxReg P := by
  have h := maxReg_foldl_mem P 1 hi; unfold maxReg; omega

private theorem tmLookup_compile (P : RegProg) {q sym : ℕ}
    (hq : q < 1 + P.length * tmBlock (maxReg P)) (hsym : sym < 5) :
    tmLookup (compileRegToTM P) q sym = tmEntry P (maxReg P) (tmBlock (maxReg P)) (5 * q + sym) := by
  unfold tmLookup compileRegToTM
  dsimp only
  have hlt : 5 * q + sym < 5 * (1 + P.length * tmBlock (maxReg P)) := by omega
  rw [List.getElem?_map, List.getElem?_range hlt]
  rfl

private theorem tmEntry_of_block (P : RegProg) {pc loc sym : ℕ}
    (hloc : loc < tmBlock (maxReg P)) (hsym : sym < 5) :
    tmEntry P (maxReg P) (tmBlock (maxReg P)) (5 * (tmBase (maxReg P) pc + loc) + sym) =
      match P[pc]? with
      | none => (tmBase (maxReg P) pc + loc, sym, true)
      | some (0, r, next, _) => incEntry (maxReg P) (tmBlock (maxReg P)) pc r next loc sym
      | some (1, r, zNext, nzNext) => decEntry (maxReg P) (tmBlock (maxReg P)) pc r zNext nzNext loc sym
      | some _ => (tmBase (maxReg P) pc + loc, sym, true) := by
  unfold tmEntry tmBase
  have hdiv5 : (5 * (1 + pc * tmBlock (maxReg P) + loc) + sym) / 5 = 1 + pc * tmBlock (maxReg P) + loc := by
    omega
  have hmod5 : (5 * (1 + pc * tmBlock (maxReg P) + loc) + sym) % 5 = sym := by omega
  have hne0 : 1 + pc * tmBlock (maxReg P) + loc ≠ 0 := by omega
  have hsub : 1 + pc * tmBlock (maxReg P) + loc - 1 = loc + tmBlock (maxReg P) * pc := by
    rw [Nat.mul_comm]; omega
  have hBpos : 0 < tmBlock (maxReg P) := by unfold tmBlock; omega
  have hdivB : (loc + tmBlock (maxReg P) * pc) / tmBlock (maxReg P) = pc := by
    rw [Nat.add_mul_div_left _ _ hBpos, Nat.div_eq_of_lt hloc, Nat.zero_add]
  have hmodB : (loc + tmBlock (maxReg P) * pc) % tmBlock (maxReg P) = loc := by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hloc]
  simp only [hdiv5, hmod5, hne0, ↓reduceIte, hsub, hdivB, hmodB]

private theorem incEntry_wf {R B pc r next loc sym Q : ℕ}
    (hsym : sym < 5) (hq : 1 + pc * B + loc < Q) (hNext : 1 + next * B ≤ Q)
    (hsB : 1 + pc * B + R + 3 < Q) :
    let e := incEntry R B pc r next loc sym
    (e.1 ≤ Q ∧ e.2.1 < 5) ∧ (sym = 1 → e.2.1 = 1 ∧ e.2.2 = true) ∧ (sym ≠ 1 → e.2.1 ≠ 1) := by
  unfold incEntry
  dsimp only
  by_cases h1 : loc < r
  · simp only [h1, ↓reduceIte]
    by_cases s3 : sym = 3
    · simp [s3]; omega
    · by_cases s2 : sym = 2 <;> simp [s3, s2] <;> omega
  · simp only [h1, ↓reduceIte]
    by_cases h2 : loc = r
    · simp only [h2, ↓reduceIte]
      by_cases s3 : sym = 3
      · simp [s3]; omega
      · by_cases s2 : sym = 2 <;> simp [s3, s2] <;> omega
    · simp only [h2, ↓reduceIte]
      by_cases h3 : loc = R + 1
      · simp only [h3, ↓reduceIte]
        by_cases s2 : sym = 2
        · simp [s2]; omega
        · by_cases s3 : sym = 3
          · simp [s3]; omega
          · by_cases s0 : sym = 0 <;> simp [s2, s3, s0] <;> omega
      · simp only [h3, ↓reduceIte]
        by_cases h4 : loc = R + 2
        · simp only [h4, ↓reduceIte]
          by_cases s2 : sym = 2
          · simp [s2]; omega
          · by_cases s3 : sym = 3
            · simp [s3]; omega
            · by_cases s0 : sym = 0 <;> simp [s2, s3, s0] <;> omega
        · simp only [h4, ↓reduceIte]
          by_cases h5 : loc = R + 3
          · simp only [h5, ↓reduceIte]
            by_cases s2 : sym = 2
            · simp [s2]; omega
            · by_cases s3 : sym = 3
              · simp [s3]; omega
              · by_cases s1 : sym = 1 <;> simp [s2, s3, s1] <;> omega
          · simp only [h5, ↓reduceIte]; exact ⟨⟨by omega, hsym⟩, fun h => by simp [h], id⟩

private theorem decEntry_wf {R B pc r zNext nzNext loc sym Q : ℕ}
    (hsym : sym < 5) (hq : 1 + pc * B + loc < Q) (hZ : 1 + zNext * B ≤ Q) (hNZ : 1 + nzNext * B ≤ Q)
    (hsB : 1 + pc * B + R + 6 < Q) :
    let e := decEntry R B pc r zNext nzNext loc sym
    (e.1 ≤ Q ∧ e.2.1 < 5) ∧ (sym = 1 → e.2.1 = 1 ∧ e.2.2 = true) ∧ (sym ≠ 1 → e.2.1 ≠ 1) := by
  unfold decEntry
  dsimp only
  by_cases h1 : loc < r
  · simp only [h1, ↓reduceIte]
    by_cases s3 : sym = 3
    · simp [s3]; omega
    · by_cases s2 : sym = 2 <;> simp [s3, s2] <;> omega
  · simp only [h1, ↓reduceIte]
    by_cases h2 : loc = r
    · simp only [h2, ↓reduceIte]
      by_cases s2 : sym = 2
      · simp [s2]; omega
      · by_cases s3 : sym = 3 <;> simp [s2, s3] <;> omega
    · simp only [h2, ↓reduceIte]
      by_cases h3 : loc = R + 1
      · simp only [h3, ↓reduceIte]
        by_cases s2 : sym = 2
        · simp [s2]; omega
        · by_cases s3 : sym = 3
          · simp [s3]; omega
          · by_cases s1 : sym = 1 <;> simp [s2, s3, s1] <;> omega
      · simp only [h3, ↓reduceIte]
        by_cases h4 : loc = R + 2
        · simp only [h4, ↓reduceIte]
          by_cases s2 : sym = 2
          · simp [s2]; omega
          · by_cases s3 : sym = 3
            · simp [s3]; omega
            · by_cases s0 : sym = 0 <;> simp [s2, s3, s0] <;> omega
        · simp only [h4, ↓reduceIte]
          by_cases h5 : loc = R + 3
          · simp only [h5, ↓reduceIte]
            by_cases s2 : sym = 2
            · simp [s2]; omega
            · by_cases s3 : sym = 3
              · simp [s3]; omega
              · by_cases s4 : sym = 4 <;> simp [s2, s3, s4] <;> omega
          · simp only [h5, ↓reduceIte]
            by_cases h6 : loc = R + 4
            · simp only [h6, ↓reduceIte]
              by_cases s2 : sym = 2
              · simp [s2]; omega
              · by_cases s3 : sym = 3
                · simp [s3]; omega
                · by_cases s4 : sym = 4 <;> simp [s2, s3, s4] <;> omega
            · simp only [h6, ↓reduceIte]
              by_cases h7 : loc = R + 5
              · simp only [h7, ↓reduceIte]
                by_cases s2 : sym = 2
                · simp [s2]; omega
                · by_cases s3 : sym = 3
                  · simp [s3]; omega
                  · by_cases s4 : sym = 4 <;> simp [s2, s3, s4] <;> omega
              · simp only [h7, ↓reduceIte]
                by_cases h8 : loc = R + 6
                · simp only [h8, ↓reduceIte]
                  by_cases s2 : sym = 2
                  · simp [s2]; omega
                  · by_cases s3 : sym = 3
                    · simp [s3]; omega
                    · by_cases s1 : sym = 1 <;> simp [s2, s3, s1] <;> omega
                · simp only [h8, ↓reduceIte]; exact ⟨⟨by omega, hsym⟩, fun h => by simp [h], id⟩

private theorem wf_compileRegToTM {P : RegProg} (hP : WFProg P) :
    WFOneWayTM (compileRegToTM P) := by
  set R := maxReg P
  set B := tmBlock R
  set Q := 1 + P.length * B
  have hB : B = R + 7 := rfl
  have hQdef : Q = 1 + P.length * B := rfl
  have hBpos : 0 < B := by omega
  have hQeq : (compileRegToTM P).2.1 = Q := rfl
  have hAll : ∀ q < Q, ∀ sym < 5,
      let e := tmLookup (compileRegToTM P) q sym
      (e.1 ≤ Q ∧ e.2.1 < 5) ∧ (sym = 1 → e.2.1 = 1 ∧ e.2.2 = true) ∧ (sym ≠ 1 → e.2.1 ≠ 1) := by
    intro q hq sym hsym
    rw [tmLookup_compile P hq hsym]
    unfold tmEntry
    have hdiv5 : (5 * q + sym) / 5 = q := by omega
    have hmod5 : (5 * q + sym) % 5 = sym := by omega
    simp only [hdiv5, hmod5]
    by_cases hq0 : q = 0
    · subst hq0; simp only [↓reduceIte]
      by_cases s1 : sym = 1 <;> simp [s1] <;> omega
    · simp only [hq0, ↓reduceIte]
      set pc := (q - 1) / B
      set loc := (q - 1) % B
      have hlocLt : loc < B := Nat.mod_lt _ hBpos
      have hqEq : 1 + pc * B + loc = q := by
        have hdm := Nat.div_add_mod (q - 1) B
        rw [Nat.mul_comm] at hdm; change pc * B + loc = q - 1 at hdm; omega
      have hqLt : 1 + pc * B + loc < Q := hqEq.symm ▸ hq
      have hpcLt : pc < P.length := by
        by_contra hge
        have : P.length * B ≤ pc * B := Nat.mul_le_mul_right B (by omega)
        rw [hQdef] at hqLt; omega
      cases hget : P[pc]? with
      | none => exact ⟨⟨le_of_lt hq, hsym⟩, fun h => by simp [h], id⟩
      | some instr =>
          have hmem : instr ∈ P := List.mem_of_getElem? hget
          rcases instr with ⟨op, r, a, b⟩
          have hmul : pc * B + (R + 7) ≤ P.length * B := by
            have h1 := Nat.mul_le_mul_right B hpcLt
            rw [Nat.succ_mul] at h1
            exact h1
          rcases hP (op, r, a, b) hmem with ⟨h0, ha⟩ | ⟨h1, ha, hb⟩
          · dsimp only at h0 ha; subst h0
            have haQ : 1 + a * B ≤ Q := by
              have := Nat.mul_le_mul_right B ha; rw [hQdef]; omega
            exact incEntry_wf hsym hqLt haQ (by rw [hQdef]; change 1 + pc * B + R + 3 < 1 + P.length * B; omega)
          · dsimp only at h1 ha hb; subst h1
            have haQ : 1 + a * B ≤ Q := by
              have := Nat.mul_le_mul_right B ha; rw [hQdef]; omega
            have hbQ : 1 + b * B ≤ Q := by
              have := Nat.mul_le_mul_right B hb; rw [hQdef]; omega
            exact decEntry_wf hsym hqLt haQ hbQ (by rw [hQdef]; change 1 + pc * B + R + 6 < 1 + P.length * B; omega)
  refine ⟨maxReg_pos P, by rw [hQeq]; omega, by simp [compileRegToTM], ?_, ?_, ?_⟩
  · intro q hq sym hsym; exact (hAll q hq sym hsym).1
  · intro q hq; exact (hAll q hq 1 (by omega)).2.1 rfl
  · intro q hq sym hsym hne1; exact (hAll q hq sym hsym).2.2 hne1

/-! #### List-encoded tapes and TM macro execution lemmas -/

def regList (R : ℕ) (regs : ℕ → ℕ) : List ℕ :=
  (List.range R).flatMap fun r => List.replicate (regs r) 3 ++ [2]

def listTape (L : List ℕ) : ℕ → ℕ :=
  fun i => if i = 0 then 1 else L[i - 1]?.getD 0

def encodeTape (R : ℕ) (regs : ℕ → ℕ) : ℕ → ℕ :=
  listTape (regList R regs)

private theorem regList_initZero (R : ℕ) : regList R (initRegs 0) = List.replicate R 2 := by
  induction R with
  | zero => rfl
  | succ R ih =>
      unfold regList at ih ⊢
      rw [List.range_succ, List.flatMap_append, ih, List.flatMap_singleton]
      have h0 : initRegs 0 R = 0 := by simp [initRegs]
      rw [h0, List.replicate_zero, List.nil_append, List.replicate_succ']

private theorem encodeTape_initZero (R : ℕ) : encodeTape R (initRegs 0) = initTape R := by
  funext i
  simp only [encodeTape, listTape, regList_initZero, initTape]
  by_cases hi : i = 0
  · simp [hi]
  · simp only [hi, ↓reduceIte]
    by_cases hle : i ≤ R
    · have hlt : i - 1 < R := by omega
      simp [hle, hlt]
    · have hge : R ≤ i - 1 := by omega
      rw [List.getElem?_eq_none (by simp; omega)]
      simp; omega

private theorem regList_mem_23 (R : ℕ) (regs : ℕ → ℕ) :
    ∀ x ∈ regList R regs, x = 2 ∨ x = 3 := by
  intro x hx
  simp only [regList, List.mem_flatMap, List.mem_range, List.mem_append,
    List.mem_replicate, List.mem_singleton] at hx
  rcases hx with ⟨_, _, ⟨_, rfl⟩ | rfl⟩
  · exact Or.inr rfl
  · exact Or.inl rfl

private theorem regList_split {R r : ℕ} (hr : r < R) (regs : ℕ → ℕ) :
    regList R regs =
      regList r regs ++ List.replicate (regs r) 3 ++ [2] ++
        ((List.range (R - r - 1)).flatMap fun k => List.replicate (regs (r + 1 + k)) 3 ++ [2]) := by
  have hrange : List.range R = List.range r ++ [r] ++ (List.range (R - r - 1)).map (fun k => r + 1 + k) := by
    have h1 : List.range R = List.range (r + 1) ++ (List.range (R - (r + 1))).map (fun k => (r + 1) + k) := by
      have hEq : R = (r + 1) + (R - (r + 1)) := by omega
      conv_lhs => rw [hEq, List.range_add]
    rw [h1, List.range_succ]
    have hsub : R - (r + 1) = R - r - 1 := by omega
    rw [hsub]
  unfold regList
  rw [hrange, List.flatMap_append, List.flatMap_append, List.flatMap_singleton, List.flatMap_map]
  simp [List.append_assoc]

private theorem regList_updReg_split {R r v : ℕ} (hr : r < R) (regs : ℕ → ℕ) :
    regList R (updReg regs r v) =
      regList r regs ++ List.replicate v 3 ++ [2] ++
        ((List.range (R - r - 1)).flatMap fun k => List.replicate (regs (r + 1 + k)) 3 ++ [2]) := by
  rw [regList_split hr (updReg regs r v)]
  have hPre : regList r (updReg regs r v) = regList r regs := by
    unfold regList
    apply List.flatMap_congr
    intro k hk
    rw [List.mem_range] at hk
    have hne : k ≠ r := by omega
    simp [updReg, hne]
  have hMid : updReg regs r v r = v := by simp [updReg]
  have hSuf : ((List.range (R - r - 1)).flatMap fun k => List.replicate (updReg regs r v (r + 1 + k)) 3 ++ [2]) =
      ((List.range (R - r - 1)).flatMap fun k => List.replicate (regs (r + 1 + k)) 3 ++ [2]) := by
    apply List.flatMap_congr
    intro k _
    have hne : r + 1 + k ≠ r := by omega
    simp [updReg, hne]
  rw [hPre, hMid, hSuf]

private theorem listTape_at_prefix (pre : List ℕ) (a : ℕ) (suf : List ℕ) :
    listTape (pre ++ a :: suf) (1 + pre.length) = a := by
  simp [listTape]

private theorem listTape_at_end (L : List ℕ) :
    listTape L (1 + L.length) = 0 := by
  simp [listTape]

private theorem listTape_upd_mid (pre : List ℕ) (a b : ℕ) (suf : List ℕ) :
    (fun i => if i = 1 + pre.length then b else listTape (pre ++ a :: suf) i) =
      listTape (pre ++ b :: suf) := by
  funext i
  by_cases hi : i = 1 + pre.length
  · subst hi; simp [listTape]
  · simp only [hi, ↓reduceIte, listTape]
    by_cases hi0 : i = 0
    · simp [hi0]
    · simp only [hi0, ↓reduceIte]
      by_cases hlt : i - 1 < pre.length
      · rw [List.getElem?_append_left hlt, List.getElem?_append_left hlt]
      · have hge : pre.length ≤ i - 1 := by omega
        have hgt : i - 1 - pre.length ≠ 0 := by omega
        rw [List.getElem?_append_right hge, List.getElem?_append_right hge]
        cases hsub : i - 1 - pre.length with
        | zero => exact (hgt hsub).elim
        | succ k => simp

private theorem listTape_upd_end (L : List ℕ) (b : ℕ) :
    (fun i => if i = 1 + L.length then b else listTape L i) =
      listTape (L ++ [b]) := by
  funext i
  by_cases hi : i = 1 + L.length
  · subst hi; simp [listTape]
  · simp only [hi, ↓reduceIte, listTape]
    by_cases hi0 : i = 0
    · simp [hi0]
    · simp only [hi0, ↓reduceIte]
      by_cases hlt : i - 1 < L.length
      · rw [List.getElem?_append_left hlt]
      · have hge : L.length ≤ i - 1 := by omega
        have hgt : i - 1 - L.length ≠ 0 := by omega
        rw [List.getElem?_eq_none hge, List.getElem?_append_right hge]
        cases hsub : i - 1 - L.length with
        | zero => exact (hgt hsub).elim
        | succ k => simp

private theorem listTape_append_zero (L : List ℕ) :
    listTape (L ++ [0]) = listTape L := by
  funext i
  simp only [listTape]
  by_cases hi0 : i = 0
  · simp [hi0]
  · simp only [hi0, ↓reduceIte]
    by_cases hlt : i - 1 < L.length
    · rw [List.getElem?_append_left hlt]
    · have hge : L.length ≤ i - 1 := by omega
      rw [List.getElem?_eq_none hge, List.getElem?_append_right hge]
      cases i - 1 - L.length with
      | zero => simp
      | succ k => simp

/-- Helper: `stepTM` stays `< Q` and steps deterministically when `q < Q`. -/
private theorem tmSteps_scan_ones {M : OneWayTM} {q : ℕ} (hq : q < M.2.1)
    (h3 : tmLookup M q 3 = (q, 3, true)) (pre suf : List ℕ) (m : ℕ) :
    runTMFrom M (q, 1 + pre.length, listTape (pre ++ List.replicate m 3 ++ suf)) m =
      (q, 1 + pre.length + m, listTape (pre ++ List.replicate m 3 ++ suf)) ∧
    ∀ j < m, (runTMFrom M (q, 1 + pre.length, listTape (pre ++ List.replicate m 3 ++ suf)) j).1 < M.2.1 := by
  induction m generalizing pre with
  | zero => exact ⟨by simp [runTMFrom], fun j hj => by omega⟩
  | succ m ih =>
      have hStep : stepTM M (q, 1 + pre.length, listTape (pre ++ List.replicate (m + 1) 3 ++ suf)) =
          (q, 1 + (pre ++ [3]).length, listTape ((pre ++ [3]) ++ List.replicate m 3 ++ suf)) := by
        have hL : pre ++ List.replicate (m + 1) 3 ++ suf = pre ++ 3 :: (List.replicate m 3 ++ suf) := by
          simp [List.replicate_succ, List.append_assoc]
        have hR : (pre ++ [3]) ++ List.replicate m 3 ++ suf = pre ++ 3 :: (List.replicate m 3 ++ suf) := by
          simp [List.append_assoc]
        rw [hL, hR]
        unfold stepTM
        have hnge : ¬ (q ≥ M.2.1) := by omega
        simp only [hnge, ↓reduceIte, listTape_at_prefix, h3]
        refine Prod.ext rfl (Prod.ext (by simp; omega) ?_)
        exact listTape_upd_mid pre 3 3 (List.replicate m 3 ++ suf)
      have hEq : pre ++ List.replicate (m + 1) 3 ++ suf = (pre ++ [3]) ++ List.replicate m 3 ++ suf := by
        simp [List.replicate_succ, List.append_assoc]
      rcases ih (pre ++ [3]) with ⟨hRun, hLt⟩
      constructor
      · rw [runTMFrom_one_add, hStep, hRun, ← hEq]; simp; omega
      · intro j hj
        cases j with
        | zero => exact hq
        | succ j' =>
            rw [runTMFrom_one_add, hStep]
            exact hLt j' (by omega)

private theorem tmSteps_rewind {M : OneWayTM} {q tgt : ℕ} (hq : q < M.2.1)
    (h2 : tmLookup M q 2 = (q, 2, false))
    (h3 : tmLookup M q 3 = (q, 3, false))
    (h1 : tmLookup M q 1 = (tgt, 1, true))
    (L : List ℕ) (hL : ∀ x ∈ L, x = 2 ∨ x = 3) (pos : ℕ) (hpos : pos ≤ L.length) :
    runTMFrom M (q, pos, listTape L) (pos + 1) = (tgt, 1, listTape L) ∧
    ∀ j < pos + 1, (runTMFrom M (q, pos, listTape L) j).1 < M.2.1 := by
  induction pos with
  | zero =>
      have hStep : stepTM M (q, 0, listTape L) = (tgt, 1, listTape L) := by
        unfold stepTM
        have hnge : ¬ (q ≥ M.2.1) := by omega
        have h0 : listTape L 0 = 1 := by simp [listTape]
        simp only [hnge, ↓reduceIte, h0, h1]
        refine Prod.ext rfl (Prod.ext rfl ?_)
        funext i; by_cases hi : i = 0 <;> simp [hi, listTape]
      exact ⟨by simp [runTMFrom, hStep], fun j hj => by
        have : j = 0 := by omega
        subst this; exact hq⟩
  | succ p ih =>
      have hlt : p < L.length := by omega
      have hmem : L[p] ∈ L := List.getElem_mem hlt
      have hval : listTape L (p + 1) = L[p] := by simp [listTape, hlt]
      have hStep : stepTM M (q, p + 1, listTape L) = (q, p, listTape L) := by
        unfold stepTM
        have hnge : ¬ (q ≥ M.2.1) := by omega
        simp only [hnge, ↓reduceIte, hval]
        rcases hL L[p] hmem with h2v | h3v
        · rw [h2v, h2]
          refine Prod.ext rfl (Prod.ext (by simp) ?_)
          funext i; by_cases hi : i = p + 1
          · subst hi; simp [hval, h2v]
          · simp [hi]
        · rw [h3v, h3]
          refine Prod.ext rfl (Prod.ext (by simp) ?_)
          funext i; by_cases hi : i = p + 1
          · subst hi; simp [hval, h3v]
          · simp [hi]
      rcases ih (by omega) with ⟨hRun, hLt⟩
      constructor
      · rw [runTMFrom_one_add, hStep]
        exact hRun
      · intro j hj
        cases j with
        | zero => exact hq
        | succ j' =>
            rw [runTMFrom_one_add, hStep]
            exact hLt j' (by omega)

private theorem tmSteps_shift_right {M : OneWayTM} {qH q1 qRew : ℕ}
    (hqH : qH < M.2.1) (hq1 : q1 < M.2.1)
    (hH2 : tmLookup M qH 2 = (qH, 2, true))
    (hH3 : tmLookup M qH 3 = (q1, 2, true))
    (hH0 : tmLookup M qH 0 = (qRew, 2, false))
    (h12 : tmLookup M q1 2 = (qH, 3, true))
    (h13 : tmLookup M q1 3 = (q1, 3, true))
    (h10 : tmLookup M q1 0 = (qRew, 3, false))
    (suf pre : List ℕ) (hSuf : ∀ x ∈ suf, x = 2 ∨ x = 3)
    (c : ℕ) (hc : c = 2 ∨ c = 3) :
    let qc := if c = 2 then qH else q1
    runTMFrom M (qc, 1 + pre.length, listTape (pre ++ suf)) (suf.length + 1) =
      (qRew, pre.length + suf.length, listTape (pre ++ c :: suf)) ∧
    ∀ j < suf.length + 1, (runTMFrom M (qc, 1 + pre.length, listTape (pre ++ suf)) j).1 < M.2.1 := by
  induction suf generalizing pre c with
  | nil =>
      dsimp only
      have hStep : stepTM M (if c = 2 then qH else q1, 1 + pre.length, listTape (pre ++ [])) =
          (qRew, pre.length, listTape (pre ++ [c])) := by
        simp only [List.append_nil]
        rcases hc with rfl | rfl
        · simp only [↓reduceIte]
          unfold stepTM
          have hnge : ¬ (qH ≥ M.2.1) := by omega
          simp only [hnge, ↓reduceIte, listTape_at_end, hH0]
          exact Prod.ext rfl (Prod.ext (by simp) (listTape_upd_end pre 2))
        · simp only [show ¬ (3 = 2) by decide, ↓reduceIte]
          unfold stepTM
          have hnge : ¬ (q1 ≥ M.2.1) := by omega
          simp only [hnge, ↓reduceIte, listTape_at_end, h10]
          exact Prod.ext rfl (Prod.ext (by simp) (listTape_upd_end pre 3))
      exact ⟨by simpa [runTMFrom] using hStep, fun j hj => by
        have : j = 0 := by simp at hj; omega
        subst this; rcases hc with rfl | rfl
        · simpa [runTMFrom] using hqH
        · simpa [runTMFrom] using hq1⟩
  | cons a suf ih =>
      dsimp only
      have ha : a = 2 ∨ a = 3 := hSuf a (List.mem_cons_self ..)
      have hSuf' : ∀ x ∈ suf, x = 2 ∨ x = 3 := fun x hx => hSuf x (List.mem_cons_of_mem _ hx)
      have hStep : stepTM M (if c = 2 then qH else q1, 1 + pre.length, listTape (pre ++ a :: suf)) =
          (if a = 2 then qH else q1, 1 + (pre ++ [c]).length, listTape ((pre ++ [c]) ++ suf)) := by
        have hTapeEq : listTape (pre ++ c :: suf) = listTape ((pre ++ [c]) ++ suf) := by
          simp [List.append_assoc]
        rcases hc with rfl | rfl <;> rcases ha with rfl | rfl
        · simp only [↓reduceIte]; unfold stepTM
          have hnge : ¬ (qH ≥ M.2.1) := by omega
          simp only [hnge, ↓reduceIte, listTape_at_prefix, hH2]
          exact Prod.ext rfl (Prod.ext (by simp; omega) (by rw [← hTapeEq]; exact listTape_upd_mid pre 2 2 suf))
        · simp only [show ¬ (3 = 2) by decide, ↓reduceIte]; unfold stepTM
          have hnge : ¬ (qH ≥ M.2.1) := by omega
          simp only [hnge, ↓reduceIte, listTape_at_prefix, hH3]
          exact Prod.ext rfl (Prod.ext (by simp; omega) (by rw [← hTapeEq]; exact listTape_upd_mid pre 3 2 suf))
        · simp only [show ¬ (3 = 2) by decide, ↓reduceIte]; unfold stepTM
          have hnge : ¬ (q1 ≥ M.2.1) := by omega
          simp only [hnge, ↓reduceIte, listTape_at_prefix, h12]
          exact Prod.ext rfl (Prod.ext (by simp; omega) (by rw [← hTapeEq]; exact listTape_upd_mid pre 2 3 suf))
        · simp only [show ¬ (3 = 2) by decide, ↓reduceIte]; unfold stepTM
          have hnge : ¬ (q1 ≥ M.2.1) := by omega
          simp only [hnge, ↓reduceIte, listTape_at_prefix, h13]
          exact Prod.ext rfl (Prod.ext (by simp; omega) (by rw [← hTapeEq]; exact listTape_upd_mid pre 3 3 suf))
      rcases ih (pre ++ [c]) hSuf' a ha with ⟨hRun, hLt⟩
      have hListEq : (pre ++ [c]) ++ a :: suf = pre ++ c :: a :: suf := by simp [List.append_assoc]
      constructor
      · rw [List.length_cons, runTMFrom_one_add, hStep, hRun, hListEq]; simp; omega
      · intro j hj
        cases j with
        | zero =>
            rcases hc with rfl | rfl
            · simpa [runTMFrom] using hqH
            · simpa [runTMFrom] using hq1
        | succ j' =>
            rw [runTMFrom_one_add, hStep]
            exact hLt j' (by simp at hj; omega)

private theorem tmSteps_scan_end {M : OneWayTM} {qScan qShift0 : ℕ}
    (hqScan : qScan < M.2.1)
    (h2 : tmLookup M qScan 2 = (qScan, 2, true))
    (h3 : tmLookup M qScan 3 = (qScan, 3, true))
    (h0 : tmLookup M qScan 0 = (qShift0, 0, false))
    (pre suf : List ℕ) (hSuf : ∀ x ∈ suf, x = 2 ∨ x = 3) :
    runTMFrom M (qScan, 1 + pre.length, listTape (pre ++ suf)) (suf.length + 1) =
      (qShift0, pre.length + suf.length, listTape (pre ++ suf)) ∧
    ∀ j < suf.length + 1, (runTMFrom M (qScan, 1 + pre.length, listTape (pre ++ suf)) j).1 < M.2.1 := by
  induction suf generalizing pre with
  | nil =>
      have hStep : stepTM M (qScan, 1 + pre.length, listTape (pre ++ [])) =
          (qShift0, pre.length, listTape (pre ++ [])) := by
        simp only [List.append_nil]
        unfold stepTM
        have hnge : ¬ (qScan ≥ M.2.1) := by omega
        simp only [hnge, ↓reduceIte, listTape_at_end, h0]
        refine Prod.ext rfl (Prod.ext (by simp) ?_)
        rw [listTape_upd_end pre 0, listTape_append_zero]
      exact ⟨by simpa [runTMFrom] using hStep, fun j hj => by
        have : j = 0 := by simp at hj; omega
        subst this; exact hqScan⟩
  | cons a suf ih =>
      have ha : a = 2 ∨ a = 3 := hSuf a (List.mem_cons_self ..)
      have hSuf' : ∀ x ∈ suf, x = 2 ∨ x = 3 := fun x hx => hSuf x (List.mem_cons_of_mem _ hx)
      have hStep : stepTM M (qScan, 1 + pre.length, listTape (pre ++ a :: suf)) =
          (qScan, 1 + (pre ++ [a]).length, listTape ((pre ++ [a]) ++ suf)) := by
        unfold stepTM
        have hnge : ¬ (qScan ≥ M.2.1) := by omega
        have hTapeEq : listTape (pre ++ a :: suf) = listTape ((pre ++ [a]) ++ suf) := by
          simp [List.append_assoc]
        rcases ha with rfl | rfl
        · simp only [hnge, ↓reduceIte, listTape_at_prefix, h2]
          exact Prod.ext rfl (Prod.ext (by simp; omega) (by rw [← hTapeEq]; exact listTape_upd_mid pre 2 2 suf))
        · simp only [hnge, ↓reduceIte, listTape_at_prefix, h3]
          exact Prod.ext rfl (Prod.ext (by simp; omega) (by rw [← hTapeEq]; exact listTape_upd_mid pre 3 3 suf))
      rcases ih (pre ++ [a]) hSuf' with ⟨hRun, hLt⟩
      have hListEq : (pre ++ [a]) ++ suf = pre ++ a :: suf := by simp [List.append_assoc]
      constructor
      · rw [List.length_cons, runTMFrom_one_add, hStep, hRun, hListEq]; simp; omega
      · intro j hj
        cases j with
        | zero => exact hqScan
        | succ j' =>
            rw [runTMFrom_one_add, hStep]
            exact hLt j' (by simp at hj; omega)

private theorem tmSteps_shift_left_carry {M : OneWayTM} {qH q1 qRew : ℕ}
    (hqH : qH < M.2.1) (hq1 : q1 < M.2.1)
    (hH2 : tmLookup M qH 2 = (qH, 2, false))
    (hH3 : tmLookup M qH 3 = (q1, 2, false))
    (hH4 : tmLookup M qH 4 = (qRew, 2, false))
    (h12 : tmLookup M q1 2 = (qH, 3, false))
    (h13 : tmLookup M q1 3 = (q1, 3, false))
    (h14 : tmLookup M q1 4 = (qRew, 3, false))
    (pre mid shifted : List ℕ) (hMid : ∀ x ∈ mid, x = 2 ∨ x = 3)
    (c : ℕ) (hc : c = 2 ∨ c = 3) :
    let qc := if c = 2 then qH else q1
    runTMFrom M (qc, pre.length + 1 + mid.length, listTape (pre ++ [4] ++ mid ++ shifted)) (mid.length + 1) =
      (qRew, pre.length, listTape (pre ++ mid ++ c :: shifted)) ∧
    ∀ j < mid.length + 1,
      (runTMFrom M (qc, pre.length + 1 + mid.length, listTape (pre ++ [4] ++ mid ++ shifted)) j).1 < M.2.1 := by
  induction mid using List.reverseRecOn generalizing shifted c with
  | nil =>
      dsimp only
      have hStep : stepTM M (if c = 2 then qH else q1, pre.length + 1 + 0, listTape (pre ++ [4] ++ [] ++ shifted)) =
          (qRew, pre.length, listTape (pre ++ [] ++ c :: shifted)) := by
        have hL : pre ++ [4] ++ [] ++ shifted = pre ++ 4 :: shifted := by simp [List.append_assoc]
        have hR : pre ++ [] ++ c :: shifted = pre ++ c :: shifted := by simp
        rw [hL, hR]
        have hPos : pre.length + 1 + 0 = 1 + pre.length := by omega
        rw [hPos]
        rcases hc with rfl | rfl
        · simp only [↓reduceIte]; unfold stepTM
          have hnge : ¬ (qH ≥ M.2.1) := by omega
          simp only [hnge, ↓reduceIte, listTape_at_prefix, hH4]
          exact Prod.ext rfl (Prod.ext (by simp) (listTape_upd_mid pre 4 2 shifted))
        · simp only [show ¬ (3 = 2) by decide, ↓reduceIte]; unfold stepTM
          have hnge : ¬ (q1 ≥ M.2.1) := by omega
          simp only [hnge, ↓reduceIte, listTape_at_prefix, h14]
          exact Prod.ext rfl (Prod.ext (by simp) (listTape_upd_mid pre 4 3 shifted))
      exact ⟨by simpa [runTMFrom] using hStep, fun j hj => by
        have : j = 0 := by simp at hj; omega
        subst this; rcases hc with rfl | rfl
        · simpa [runTMFrom] using hqH
        · simpa [runTMFrom] using hq1⟩
  | append_singleton mid a ih =>
      dsimp only
      have ha : a = 2 ∨ a = 3 := hMid a (by simp)
      have hMid' : ∀ x ∈ mid, x = 2 ∨ x = 3 := fun x hx => hMid x (by simp [hx])
      have hStep : stepTM M (if c = 2 then qH else q1, pre.length + 1 + (mid ++ [a]).length,
          listTape (pre ++ [4] ++ (mid ++ [a]) ++ shifted)) =
          (if a = 2 then qH else q1, pre.length + 1 + mid.length,
           listTape (pre ++ [4] ++ mid ++ (c :: shifted))) := by
        have hL : pre ++ [4] ++ (mid ++ [a]) ++ shifted = (pre ++ [4] ++ mid) ++ a :: shifted := by
          simp [List.append_assoc]
        have hR : pre ++ [4] ++ mid ++ (c :: shifted) = (pre ++ [4] ++ mid) ++ c :: shifted := by
          simp [List.append_assoc]
        have hPos : pre.length + 1 + (mid ++ [a]).length = 1 + (pre ++ [4] ++ mid).length := by
          simp; omega
        rw [hL, hR, hPos]
        rcases hc with rfl | rfl <;> rcases ha with rfl | rfl
        · simp only [↓reduceIte]; unfold stepTM
          have hnge : ¬ (qH ≥ M.2.1) := by omega
          simp only [hnge, ↓reduceIte, listTape_at_prefix, hH2]
          exact Prod.ext rfl (Prod.ext (by simp; omega) (listTape_upd_mid (pre ++ [4] ++ mid) 2 2 shifted))
        · simp only [show ¬ (3 = 2) by decide, ↓reduceIte]; unfold stepTM
          have hnge : ¬ (qH ≥ M.2.1) := by omega
          simp only [hnge, ↓reduceIte, listTape_at_prefix, hH3]
          exact Prod.ext rfl (Prod.ext (by simp; omega) (listTape_upd_mid (pre ++ [4] ++ mid) 3 2 shifted))
        · simp only [show ¬ (3 = 2) by decide, ↓reduceIte]; unfold stepTM
          have hnge : ¬ (q1 ≥ M.2.1) := by omega
          simp only [hnge, ↓reduceIte, listTape_at_prefix, h12]
          exact Prod.ext rfl (Prod.ext (by simp; omega) (listTape_upd_mid (pre ++ [4] ++ mid) 2 3 shifted))
        · simp only [show ¬ (3 = 2) by decide, ↓reduceIte]; unfold stepTM
          have hnge : ¬ (q1 ≥ M.2.1) := by omega
          simp only [hnge, ↓reduceIte, listTape_at_prefix, h13]
          exact Prod.ext rfl (Prod.ext (by simp; omega) (listTape_upd_mid (pre ++ [4] ++ mid) 3 3 shifted))
      rcases ih (c :: shifted) hMid' a ha with ⟨hRun, hLt⟩
      have hListEq : pre ++ mid ++ a :: c :: shifted = pre ++ (mid ++ [a]) ++ c :: shifted := by
        simp [List.append_assoc]
      constructor
      · rw [show (mid ++ [a]).length + 1 = (mid.length + 1) + 1 by simp, runTMFrom_one_add, hStep, hRun, hListEq]
      · intro j hj
        cases j with
        | zero =>
            rcases hc with rfl | rfl
            · simpa [runTMFrom] using hqH
            · simpa [runTMFrom] using hq1
        | succ j' =>
            rw [runTMFrom_one_add, hStep]
            exact hLt j' (by simp at hj; omega)

/-! #### Scanning past `r` registers inside block `pc` -/

private theorem tmSteps_scan_regs {P : RegProg} {pc r : ℕ} {regs : ℕ → ℕ}
    (hpc : pc < P.length) (hr : r < maxReg P)
    (hEntry : ∀ k < r,
      tmLookup (compileRegToTM P) (tmBase (maxReg P) pc + k) 3 = (tmBase (maxReg P) pc + k, 3, true) ∧
      tmLookup (compileRegToTM P) (tmBase (maxReg P) pc + k) 2 = (tmBase (maxReg P) pc + k + 1, 2, true))
    (suf : List ℕ) :
    let M := compileRegToTM P
    let R := maxReg P
    let s := tmBase R pc
    runTMFrom M (s, 1, listTape (regList r regs ++ suf)) (regList r regs).length =
      (s + r, 1 + (regList r regs).length, listTape (regList r regs ++ suf)) ∧
    ∀ j < (regList r regs).length,
      (runTMFrom M (s, 1, listTape (regList r regs ++ suf)) j).1 < M.2.1 := by
  dsimp only
  set M := compileRegToTM P
  set R := maxReg P
  set s := tmBase R pc
  have hMlt : ∀ k < r, s + k < M.2.1 := fun k hk => by
    have hB : tmBlock R = R + 7 := rfl
    have hmul : (pc + 1) * tmBlock R ≤ P.length * tmBlock R := Nat.mul_le_mul_right _ hpc
    rw [Nat.add_mul, Nat.one_mul] at hmul
    show 1 + pc * tmBlock R + k < 1 + P.length * tmBlock R; omega
  induction r generalizing suf with
  | zero => exact ⟨by simp [regList, runTMFrom], fun j hj => by simp [regList] at hj⟩
  | succ r ih =>
      have hSplit : regList (r + 1) regs = regList r regs ++ List.replicate (regs r) 3 ++ [2] := by
        unfold regList; rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.append_assoc]
      have hEntry' : ∀ k < r,
          tmLookup M (s + k) 3 = (s + k, 3, true) ∧ tmLookup M (s + k) 2 = (s + k + 1, 2, true) :=
        fun k hk => hEntry k (by omega)
      have hMlt' : ∀ k < r, s + k < M.2.1 := fun k hk => hMlt k (by omega)
      rcases ih (List.replicate (regs r) 3 ++ [2] ++ suf) (by omega) hEntry' hMlt' with ⟨hRun1, hLt1⟩
      have hT1 : regList (r + 1) regs ++ suf = regList r regs ++ (List.replicate (regs r) 3 ++ [2] ++ suf) := by
        rw [hSplit]; simp [List.append_assoc]
      have hT2 : regList (r + 1) regs ++ suf = regList r regs ++ List.replicate (regs r) 3 ++ (2 :: suf) := by
        rw [hSplit]; simp [List.append_assoc]
      rcases tmSteps_scan_ones (M := M) (hMlt r (Nat.lt_succ_self r)) (hEntry r (Nat.lt_succ_self r)).1
          (regList r regs) (2 :: suf) (regs r) with ⟨hRun2, hLt2⟩
      have hStepHash : stepTM M (s + r, 1 + (regList r regs).length + regs r,
          listTape (regList r regs ++ List.replicate (regs r) 3 ++ 2 :: suf)) =
          (s + r + 1, 1 + (regList (r + 1) regs).length,
           listTape (regList (r + 1) regs ++ suf)) := by
        have hPreEq : (regList r regs ++ List.replicate (regs r) 3).length = (regList r regs).length + regs r := by
          simp
        have hLenEq : (regList (r + 1) regs).length = (regList r regs).length + regs r + 1 := by
          rw [hSplit]; simp; omega
        rw [show 1 + (regList r regs).length + regs r = 1 + (regList r regs ++ List.replicate (regs r) 3).length by omega]
        unfold stepTM
        have hnge : ¬ (s + r ≥ M.2.1) := by have := hMlt r (Nat.lt_succ_self r); omega
        simp only [hnge, ↓reduceIte, listTape_at_prefix, (hEntry r (Nat.lt_succ_self r)).2]
        refine Prod.ext rfl (Prod.ext (by simp; omega) ?_)
        rw [hT2]
        exact listTape_upd_mid (regList r regs ++ List.replicate (regs r) 3) 2 2 suf
      have hLenTot : (regList (r + 1) regs).length = (regList r regs).length + regs r + 1 := by
        rw [hSplit]; simp; omega
      constructor
      · rw [hLenTot, runTMFrom_add M _ ((regList r regs).length + regs r) 1,
            runTMFrom_add M _ (regList r regs).length (regs r), hT1, hRun1, ← hT1, hT2, hRun2]
        rw [← hLenTot]
        conv_rhs => rw [← hT2]
        simpa [runTMFrom, Nat.add_assoc] using hStepHash
      · intro j hj
        rw [hLenTot] at hj
        by_cases hj1 : j < (regList r regs).length
        · rw [hT1]; exact hLt1 j hj1
        · by_cases hj2 : j < (regList r regs).length + regs r
          · rw [show j = (regList r regs).length + (j - (regList r regs).length) by omega,
                runTMFrom_add, hT1, hRun1, ← hT1, hT2]
            exact hLt2 (j - (regList r regs).length) (by omega)
          · have hjeq : j = (regList r regs).length + regs r := by omega
            subst hjeq
            rw [runTMFrom_add, hT1, hRun1, ← hT1, hT2, hRun2]
            exact hMlt r (Nat.lt_succ_self r)

/-! #### One register step simulated by `compileRegToTM P` -/

private theorem tmSteps_stepReg {P : RegProg} (hP : WFProg P) {pc pc' : ℕ} {regs regs' : ℕ → ℕ}
    (hs : stepReg P pc regs = some (pc', regs')) (hZero : ∀ j ≥ maxReg P, regs j = 0) :
    let M := compileRegToTM P
    let R := maxReg P
    (∀ j ≥ R, regs' j = 0) ∧
    ∃ k ≥ 1,
      runTMFrom M (tmBase R pc, 1, encodeTape R regs) k =
        (tmBase R pc', 1, encodeTape R regs') ∧
      ∀ j < k, (runTMFrom M (tmBase R pc, 1, encodeTape R regs) j).1 < M.2.1 := by
  dsimp only
  set M := compileRegToTM P
  set R := maxReg P
  set B := tmBlock R
  set s := tmBase R pc
  have hB : B = R + 7 := rfl
  have hpcLt : pc < P.length := (stepReg_le_of_wf hP hs).1
  have hBlockLt : ∀ loc < B, s + loc < M.2.1 := fun loc hloc => by
    have hmul : (pc + 1) * B ≤ P.length * B := Nat.mul_le_mul_right B hpcLt
    rw [Nat.add_mul, Nat.one_mul] at hmul
    show 1 + pc * B + loc < 1 + P.length * B; omega
  unfold stepReg at hs
  cases hget : P[pc]? with
  | none => rw [hget] at hs; cases hs
  | some instr =>
      rw [hget] at hs
      have hmem : instr ∈ P := List.mem_of_getElem? hget
      have hrLt : instr.2.1 < R := reg_lt_maxReg hmem
      rcases instr with ⟨op, r, a, b⟩
      dsimp only at hrLt
      have hLookupBlock : ∀ loc < B, ∀ sym < 5,
          tmLookup M (s + loc) sym =
            match (op, r, a, b) with
            | (0, r, next, _) => incEntry R B pc r next loc sym
            | (1, r, zNext, nzNext) => decEntry R B pc r zNext nzNext loc sym
            | _ => (s + loc, sym, true) := fun loc hloc sym hsym => by
        dsimp only [M, R, B, s]
        rw [tmLookup_compile P (hBlockLt loc hloc) hsym, tmEntry_of_block P hloc hsym, hget]
        match op with
        | 0 => rfl
        | 1 => rfl
        | _ + 2 => rfl
      rcases hP (op, r, a, b) hmem with ⟨h0, ha⟩ | ⟨h1, ha, hb⟩
      · -- Case `inc r a`
        subst h0
        simp only [Option.some.injEq, Prod.mk.injEq] at hs
        rcases hs with ⟨rfl, rfl⟩
        refine ⟨fun j hj => by simp [updReg, show j ≠ r by omega, hZero j hj], ?_⟩
        set suf := (List.range (R - r - 1)).flatMap fun k => List.replicate (regs (r + 1 + k)) 3 ++ [2]
        have hSuf23 : ∀ x ∈ suf, x = 2 ∨ x = 3 := by
          intro x hx
          simp only [suf, List.mem_flatMap, List.mem_range, List.mem_append, List.mem_replicate,
            List.mem_singleton] at hx
          rcases hx with ⟨_, _, ⟨_, rfl⟩ | rfl⟩
          · exact Or.inr rfl
          · exact Or.inl rfl
        have hEncIn : encodeTape R regs =
            listTape (regList r regs ++ (List.replicate (regs r) 3 ++ [2] ++ suf)) := by
          unfold encodeTape; rw [regList_split hrLt regs]; simp [suf, List.append_assoc]
        have hEncOut : encodeTape R (updReg regs r (regs r + 1)) =
            listTape (regList r regs ++ List.replicate (regs r) 3 ++ [3] ++ 2 :: suf) := by
          unfold encodeTape; rw [regList_updReg_split hrLt regs]
          simp [suf, List.replicate_succ', List.append_assoc]
        have hScanEntry : ∀ k < r,
            tmLookup M (s + k) 3 = (s + k, 3, true) ∧ tmLookup M (s + k) 2 = (s + k + 1, 2, true) := by
          intro k hk
          rw [hLookupBlock k (by omega) 3 (by omega), hLookupBlock k (by omega) 2 (by omega)]
          simp [incEntry, hk, s, tmBase, B]
        rcases tmSteps_scan_regs hpcLt hrLt hScanEntry (List.replicate (regs r) 3 ++ [2] ++ suf) with
          ⟨hRun1, hLt1⟩
        have hLookR3 : tmLookup M (s + r) 3 = (s + r, 3, true) := by
          rw [hLookupBlock r (by omega) 3 (by omega)]; simp [incEntry, s, tmBase, B]
        have hLookR2 : tmLookup M (s + r) 2 = (s + R + 1, 3, true) := by
          rw [hLookupBlock r (by omega) 2 (by omega)]; simp [incEntry, s, tmBase, B, Nat.add_assoc]
        rcases tmSteps_scan_ones (M := M) (hBlockLt r (by omega)) hLookR3
            (regList r regs) (2 :: suf) (regs r) with ⟨hRun2, hLt2⟩
        set preMid := regList r regs ++ List.replicate (regs r) 3
        have hStepOverwrite : stepTM M (s + r, 1 + preMid.length, listTape (preMid ++ 2 :: suf)) =
            (s + R + 1, 1 + (preMid ++ [3]).length, listTape ((preMid ++ [3]) ++ suf)) := by
          unfold stepTM
          have hnge : ¬ (s + r ≥ M.2.1) := by have := hBlockLt r (by omega); omega
          simp only [hnge, ↓reduceIte, listTape_at_prefix, hLookR2]
          refine Prod.ext rfl (Prod.ext (by simp; omega) ?_)
          rw [show (preMid ++ [3]) ++ suf = preMid ++ 3 :: suf by simp [List.append_assoc]]
          exact listTape_upd_mid preMid 2 3 suf
        have hLookH2 : tmLookup M (s + R + 1) 2 = (s + R + 1, 2, true) := by
          rw [show s + R + 1 = s + (R + 1) by omega, hLookupBlock (R + 1) (by omega) 2 (by omega)]
          simp [incEntry, show ¬ (R + 1 < r) by omega, show ¬ (R + 1 = r) by omega, s, tmBase, B, Nat.add_assoc]
        have hLookH3 : tmLookup M (s + R + 1) 3 = (s + R + 2, 2, true) := by
          rw [show s + R + 1 = s + (R + 1) by omega, hLookupBlock (R + 1) (by omega) 3 (by omega)]
          simp [incEntry, show ¬ (R + 1 < r) by omega, show ¬ (R + 1 = r) by omega, s, tmBase, B, Nat.add_assoc]
        have hLookH0 : tmLookup M (s + R + 1) 0 = (s + R + 3, 2, false) := by
          rw [show s + R + 1 = s + (R + 1) by omega, hLookupBlock (R + 1) (by omega) 0 (by omega)]
          simp [incEntry, show ¬ (R + 1 < r) by omega, show ¬ (R + 1 = r) by omega, s, tmBase, B, Nat.add_assoc]
        have hLook12 : tmLookup M (s + R + 2) 2 = (s + R + 1, 3, true) := by
          rw [show s + R + 2 = s + (R + 2) by omega, hLookupBlock (R + 2) (by omega) 2 (by omega)]
          simp [incEntry, show ¬ (R + 2 < r) by omega, show ¬ (R + 2 = r) by omega, s, tmBase, B, Nat.add_assoc]
        have hLook13 : tmLookup M (s + R + 2) 3 = (s + R + 2, 3, true) := by
          rw [show s + R + 2 = s + (R + 2) by omega, hLookupBlock (R + 2) (by omega) 3 (by omega)]
          simp [incEntry, show ¬ (R + 2 < r) by omega, show ¬ (R + 2 = r) by omega, s, tmBase, B, Nat.add_assoc]
        have hLook10 : tmLookup M (s + R + 2) 0 = (s + R + 3, 3, false) := by
          rw [show s + R + 2 = s + (R + 2) by omega, hLookupBlock (R + 2) (by omega) 0 (by omega)]
          simp [incEntry, show ¬ (R + 2 < r) by omega, show ¬ (R + 2 = r) by omega, s, tmBase, B, Nat.add_assoc]
        rcases tmSteps_shift_right (M := M) (by rw [show s + R + 1 = s + (R + 1) by omega]; exact hBlockLt (R + 1) (by omega))
            (by rw [show s + R + 2 = s + (R + 2) by omega]; exact hBlockLt (R + 2) (by omega))
            hLookH2 hLookH3 hLookH0 hLook12 hLook13 hLook10 suf (preMid ++ [3]) hSuf23 2 (Or.inl rfl) with
          ⟨hRun3, hLt3⟩
        simp only [↓reduceIte] at hRun3 hLt3
        have hLookRew2 : tmLookup M (s + R + 3) 2 = (s + R + 3, 2, false) := by
          rw [show s + R + 3 = s + (R + 3) by omega, hLookupBlock (R + 3) (by omega) 2 (by omega)]
          simp [incEntry, show ¬ (R + 3 < r) by omega, show ¬ (R + 3 = r) by omega, s, tmBase, B, Nat.add_assoc]
        have hLookRew3 : tmLookup M (s + R + 3) 3 = (s + R + 3, 3, false) := by
          rw [show s + R + 3 = s + (R + 3) by omega, hLookupBlock (R + 3) (by omega) 3 (by omega)]
          simp [incEntry, show ¬ (R + 3 < r) by omega, show ¬ (R + 3 = r) by omega, s, tmBase, B, Nat.add_assoc]
        have hLookRew1 : tmLookup M (s + R + 3) 1 = (tmBase R a, 1, true) := by
          rw [show s + R + 3 = s + (R + 3) by omega, hLookupBlock (R + 3) (by omega) 1 (by omega)]
          simp [incEntry, show ¬ (R + 3 < r) by omega, show ¬ (R + 3 = r) by omega, tmBase, B]
        set Lout := (preMid ++ [3]) ++ 2 :: suf
        have hLout23 : ∀ x ∈ Lout, x = 2 ∨ x = 3 := by
          intro x hx
          simp only [Lout, preMid, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
            List.mem_replicate] at hx
          rcases hx with ((h1' | ⟨_, rfl⟩) | rfl) | (rfl | h2')
          · exact regList_mem_23 r regs x h1'
          · exact Or.inr rfl
          · exact Or.inr rfl
          · exact Or.inl rfl
          · exact hSuf23 x h2'
        have hPosLe : (preMid ++ [3]).length + suf.length ≤ Lout.length := by simp [Lout]; omega
        rcases tmSteps_rewind (M := M) (by rw [show s + R + 3 = s + (R + 3) by omega]; exact hBlockLt (R + 3) (by omega))
            hLookRew2 hLookRew3 hLookRew1 Lout hLout23 ((preMid ++ [3]).length + suf.length) hPosLe with
          ⟨hRun4, hLt4⟩
        -- Chain all 5 phases!
        set k1 := (regList r regs).length
        set k2 := regs r
        set k3 := suf.length + 1
        set k4 := (preMid ++ [3]).length + suf.length + 1
        have hRun1' : runTMFrom M (s, 1, listTape (regList r regs ++ (List.replicate (regs r) 3 ++ [2] ++ suf))) k1 =
            (s + r, 1 + (regList r regs).length, listTape (regList r regs ++ (List.replicate (regs r) 3 ++ [2] ++ suf))) := hRun1
        have hLt1' : ∀ j < k1,
            (runTMFrom M (s, 1, listTape (regList r regs ++ (List.replicate (regs r) 3 ++ [2] ++ suf))) j).1 < M.2.1 := hLt1
        refine ⟨k1 + k2 + 1 + k3 + k4, by omega, ?_, ?_⟩
        · have hMidEq : regList r regs ++ (List.replicate (regs r) 3 ++ [2] ++ suf) =
              regList r regs ++ List.replicate (regs r) 3 ++ 2 :: suf := by simp [List.append_assoc]
          have hOutEq : listTape Lout = encodeTape R (updReg regs r (regs r + 1)) := by
            rw [hEncOut]
          rw [runTMFrom_add M _ (k1 + k2 + 1 + k3) k4, runTMFrom_add M _ (k1 + k2 + 1) k3,
              runTMFrom_add M _ (k1 + k2) 1, runTMFrom_add M _ k1 k2, hEncIn, hRun1', hMidEq, hRun2]
          have hPosEq : 1 + (regList r regs).length + regs r = 1 + preMid.length := by simp [preMid]; omega
          rw [hPosEq]
          change runTMFrom M (runTMFrom M (stepTM M (s + r, 1 + preMid.length, listTape (preMid ++ 2 :: suf))) k3) k4 = _
          rw [hStepOverwrite, hRun3, hRun4, hOutEq]
        · intro j hj
          have hMidEq : regList r regs ++ (List.replicate (regs r) 3 ++ [2] ++ suf) =
              regList r regs ++ List.replicate (regs r) 3 ++ 2 :: suf := by simp [List.append_assoc]
          have hPosEq : 1 + (regList r regs).length + regs r = 1 + preMid.length := by simp [preMid]; omega
          by_cases hj1 : j < k1
          · rw [hEncIn]; exact hLt1' j hj1
          · by_cases hj2 : j < k1 + k2
            · rw [show j = k1 + (j - k1) by omega, runTMFrom_add M _ k1 (j - k1), hEncIn, hRun1', hMidEq]
              exact hLt2 (j - k1) (by omega)
            · by_cases hj3 : j = k1 + k2
              · subst hj3; rw [runTMFrom_add M _ k1 k2, hEncIn, hRun1', hMidEq, hRun2]; exact hBlockLt r (by omega)
              · by_cases hj4 : j < k1 + k2 + 1 + k3
                · rw [show j = (k1 + k2 + 1) + (j - (k1 + k2 + 1)) by omega,
                      runTMFrom_add M _ (k1 + k2 + 1) (j - (k1 + k2 + 1)),
                      runTMFrom_add M _ (k1 + k2) 1, runTMFrom_add M _ k1 k2, hEncIn, hRun1', hMidEq, hRun2, hPosEq]
                  change (runTMFrom M (stepTM M (s + r, 1 + preMid.length, listTape (preMid ++ 2 :: suf))) _).1 < M.2.1
                  rw [hStepOverwrite]
                  exact hLt3 (j - (k1 + k2 + 1)) (by omega)
                · rw [show j = (k1 + k2 + 1 + k3) + (j - (k1 + k2 + 1 + k3)) by omega,
                      runTMFrom_add M _ (k1 + k2 + 1 + k3) (j - (k1 + k2 + 1 + k3)),
                      runTMFrom_add M _ (k1 + k2 + 1) k3, runTMFrom_add M _ (k1 + k2) 1,
                      runTMFrom_add M _ k1 k2, hEncIn, hRun1', hMidEq, hRun2, hPosEq]
                  change (runTMFrom M (runTMFrom M (stepTM M (s + r, 1 + preMid.length, listTape (preMid ++ 2 :: suf))) k3) _).1 < M.2.1
                  rw [hStepOverwrite, hRun3]
                  exact hLt4 (j - (k1 + k2 + 1 + k3)) (by omega)
      · -- Case `decJz r a b`
        subst h1
        set suf := (List.range (R - r - 1)).flatMap fun k => List.replicate (regs (r + 1 + k)) 3 ++ [2]
        have hSuf23 : ∀ x ∈ suf, x = 2 ∨ x = 3 := by
          intro x hx
          simp only [suf, List.mem_flatMap, List.mem_range, List.mem_append, List.mem_replicate,
            List.mem_singleton] at hx
          rcases hx with ⟨_, _, ⟨_, rfl⟩ | rfl⟩
          · exact Or.inr rfl
          · exact Or.inl rfl
        have hScanEntry : ∀ k < r,
            tmLookup M (s + k) 3 = (s + k, 3, true) ∧ tmLookup M (s + k) 2 = (s + k + 1, 2, true) := by
          intro k hk
          rw [hLookupBlock k (by omega) 3 (by omega), hLookupBlock k (by omega) 2 (by omega)]
          simp [decEntry, hk, s, tmBase, B]
        by_cases hrz : regs r = 0
        · -- Subcase `regs r = 0` -> jump to `a`
          simp only [hrz, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hs
          rcases hs with ⟨rfl, rfl⟩
          refine ⟨hZero, ?_⟩
          have hEncIn : encodeTape R regs = listTape (regList r regs ++ (2 :: suf)) := by
            unfold encodeTape; rw [regList_split hrLt regs, hrz]; simp [suf, List.append_assoc]
          rcases tmSteps_scan_regs hpcLt hrLt hScanEntry (2 :: suf) with ⟨hRun1, hLt1⟩
          have hLookR2 : tmLookup M (s + r) 2 = (s + R + 1, 2, false) := by
            rw [hLookupBlock r (by omega) 2 (by omega)]; simp [decEntry, s, tmBase, B, Nat.add_assoc]
          have hStepZ : stepTM M (s + r, 1 + (regList r regs).length, listTape (regList r regs ++ 2 :: suf)) =
              (s + R + 1, (regList r regs).length, listTape (regList r regs ++ 2 :: suf)) := by
            unfold stepTM
            have hnge : ¬ (s + r ≥ M.2.1) := by have := hBlockLt r (by omega); omega
            simp only [hnge, ↓reduceIte, listTape_at_prefix, hLookR2]
            exact Prod.ext rfl (Prod.ext (by simp) (listTape_upd_mid (regList r regs) 2 2 suf))
          have hLookRew2 : tmLookup M (s + R + 1) 2 = (s + R + 1, 2, false) := by
            rw [show s + R + 1 = s + (R + 1) by omega, hLookupBlock (R + 1) (by omega) 2 (by omega)]
            simp [decEntry, show ¬ (R + 1 < r) by omega, show ¬ (R + 1 = r) by omega, s, tmBase, B, Nat.add_assoc]
          have hLookRew3 : tmLookup M (s + R + 1) 3 = (s + R + 1, 3, false) := by
            rw [show s + R + 1 = s + (R + 1) by omega, hLookupBlock (R + 1) (by omega) 3 (by omega)]
            simp [decEntry, show ¬ (R + 1 < r) by omega, show ¬ (R + 1 = r) by omega, s, tmBase, B, Nat.add_assoc]
          have hLookRew1 : tmLookup M (s + R + 1) 1 = (tmBase R a, 1, true) := by
            rw [show s + R + 1 = s + (R + 1) by omega, hLookupBlock (R + 1) (by omega) 1 (by omega)]
            simp [decEntry, show ¬ (R + 1 < r) by omega, show ¬ (R + 1 = r) by omega, tmBase, B]
          have hL23 : ∀ x ∈ regList r regs ++ 2 :: suf, x = 2 ∨ x = 3 := by
            intro x hx
            simp only [List.mem_append, List.mem_cons] at hx
            rcases hx with h1' | rfl | h2'
            · exact regList_mem_23 r regs x h1'
            · exact Or.inl rfl
            · exact hSuf23 x h2'
          rcases tmSteps_rewind (M := M) (by rw [show s + R + 1 = s + (R + 1) by omega]; exact hBlockLt (R + 1) (by omega))
              hLookRew2 hLookRew3 hLookRew1 (regList r regs ++ 2 :: suf) hL23 (regList r regs).length (by simp) with
            ⟨hRun2, hLt2⟩
          set k1 := (regList r regs).length
          set k2 := (regList r regs).length + 1
          have hRun1' : runTMFrom M (s, 1, listTape (regList r regs ++ 2 :: suf)) k1 =
              (s + r, 1 + (regList r regs).length, listTape (regList r regs ++ 2 :: suf)) := hRun1
          have hLt1' : ∀ j < k1,
              (runTMFrom M (s, 1, listTape (regList r regs ++ 2 :: suf)) j).1 < M.2.1 := hLt1
          refine ⟨k1 + 1 + k2, by omega, ?_, ?_⟩
          · rw [runTMFrom_add M (s, 1, _) (k1 + 1) k2, runTMFrom_add M (s, 1, _) k1 1, hEncIn, hRun1']
            change runTMFrom M (stepTM M (s + r, 1 + (regList r regs).length, listTape (regList r regs ++ 2 :: suf))) k2 = _
            rw [hStepZ, hRun2]
          · intro j hj
            by_cases hj1 : j < k1
            · rw [hEncIn]; exact hLt1' j hj1
            · by_cases hj2 : j = k1
              · subst hj2; rw [hEncIn, hRun1']; exact hBlockLt r (by omega)
              · rw [show j = (k1 + 1) + (j - (k1 + 1)) by omega,
                    runTMFrom_add M _ (k1 + 1) (j - (k1 + 1)), runTMFrom_add M _ k1 1, hEncIn, hRun1']
                change (runTMFrom M (stepTM M (s + r, 1 + (regList r regs).length, listTape (regList r regs ++ 2 :: suf))) _).1 < M.2.1
                rw [hStepZ]
                exact hLt2 (j - (k1 + 1)) (by omega)
        · -- Subcase `regs r = v + 1` -> decrement and jump to `b`
          obtain ⟨v, hv⟩ : ∃ v, regs r = v + 1 := ⟨regs r - 1, by omega⟩
          simp only [hrz, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hs
          rcases hs with ⟨rfl, rfl⟩
          refine ⟨fun j hj => by simp [updReg, show j ≠ r by omega, hZero j hj], ?_⟩
          set tail := List.replicate v 3 ++ [2] ++ suf
          have hTail23 : ∀ x ∈ tail, x = 2 ∨ x = 3 := by
            intro x hx
            simp only [tail, List.mem_append, List.mem_replicate, List.mem_singleton] at hx
            rcases hx with (⟨_, rfl⟩ | rfl) | h2'
            · exact Or.inr rfl
            · exact Or.inl rfl
            · exact hSuf23 x h2'
          have hTailNonEmpty : tail ≠ [] := by simp [tail]
          obtain ⟨mid, lastSym, hTailEq⟩ : ∃ mid lastSym, tail = mid ++ [lastSym] :=
            ⟨tail.dropLast, tail.getLast hTailNonEmpty, (List.dropLast_append_getLast hTailNonEmpty).symm⟩
          have hMid23 : ∀ x ∈ mid, x = 2 ∨ x = 3 := fun x hx => hTail23 x (by rw [hTailEq]; simp [hx])
          have hLast23 : lastSym = 2 ∨ lastSym = 3 := hTail23 lastSym (by rw [hTailEq]; simp)
          have hEncIn : encodeTape R regs = listTape (regList r regs ++ 3 :: tail) := by
            unfold encodeTape; rw [regList_split hrLt regs, hv]
            simp [tail, suf, List.replicate_succ, List.append_assoc]
          have hEncOut : encodeTape R (updReg regs r (regs r - 1)) = listTape (regList r regs ++ tail) := by
            unfold encodeTape; rw [regList_updReg_split hrLt regs, hv]
            simp [tail, suf, List.append_assoc]
          rcases tmSteps_scan_regs hpcLt hrLt hScanEntry (3 :: tail) with ⟨hRun1, hLt1⟩
          have hLookR3 : tmLookup M (s + r) 3 = (s + R + 2, 4, true) := by
            rw [hLookupBlock r (by omega) 3 (by omega)]; simp [decEntry, s, tmBase, B, Nat.add_assoc]
          have hStepMark : stepTM M (s + r, 1 + (regList r regs).length, listTape (regList r regs ++ 3 :: tail)) =
              (s + R + 2, 1 + (regList r regs ++ [4]).length, listTape ((regList r regs ++ [4]) ++ tail)) := by
            unfold stepTM
            have hnge : ¬ (s + r ≥ M.2.1) := by have := hBlockLt r (by omega); omega
            simp only [hnge, ↓reduceIte, listTape_at_prefix, hLookR3]
            refine Prod.ext rfl (Prod.ext (by simp; omega) ?_)
            rw [show (regList r regs ++ [4]) ++ tail = regList r regs ++ 4 :: tail by simp [List.append_assoc]]
            exact listTape_upd_mid (regList r regs) 3 4 tail
          have hLookS2 : tmLookup M (s + R + 2) 2 = (s + R + 2, 2, true) := by
            rw [show s + R + 2 = s + (R + 2) by omega, hLookupBlock (R + 2) (by omega) 2 (by omega)]
            simp [decEntry, show ¬ (R + 2 < r) by omega, show ¬ (R + 2 = r) by omega, s, tmBase, B, Nat.add_assoc]
          have hLookS3 : tmLookup M (s + R + 2) 3 = (s + R + 2, 3, true) := by
            rw [show s + R + 2 = s + (R + 2) by omega, hLookupBlock (R + 2) (by omega) 3 (by omega)]
            simp [decEntry, show ¬ (R + 2 < r) by omega, show ¬ (R + 2 = r) by omega, s, tmBase, B, Nat.add_assoc]
          have hLookS0 : tmLookup M (s + R + 2) 0 = (s + R + 3, 0, false) := by
            rw [show s + R + 2 = s + (R + 2) by omega, hLookupBlock (R + 2) (by omega) 0 (by omega)]
            simp [decEntry, show ¬ (R + 2 < r) by omega, show ¬ (R + 2 = r) by omega, s, tmBase, B, Nat.add_assoc]
          rcases tmSteps_scan_end (M := M)
              (by rw [show s + R + 2 = s + (R + 2) by omega]; exact hBlockLt (R + 2) (by omega))
              hLookS2 hLookS3 hLookS0 (regList r regs ++ [4]) tail hTail23 with ⟨hRun2, hLt2⟩
          -- Step at `lastSym` with `s + R + 3` (carry blank)
          have hLookB2 : tmLookup M (s + R + 3) 2 = (s + R + 4, 0, false) := by
            rw [show s + R + 3 = s + (R + 3) by omega, hLookupBlock (R + 3) (by omega) 2 (by omega)]
            simp [decEntry, show ¬ (R + 3 < r) by omega, show ¬ (R + 3 = r) by omega, s, tmBase, B, Nat.add_assoc]
          have hLookB3 : tmLookup M (s + R + 3) 3 = (s + R + 5, 0, false) := by
            rw [show s + R + 3 = s + (R + 3) by omega, hLookupBlock (R + 3) (by omega) 3 (by omega)]
            simp [decEntry, show ¬ (R + 3 < r) by omega, show ¬ (R + 3 = r) by omega, s, tmBase, B, Nat.add_assoc]
          have hStepEraseLast : stepTM M (s + R + 3, (regList r regs ++ [4]).length + tail.length,
              listTape ((regList r regs ++ [4]) ++ tail)) =
              (if lastSym = 2 then s + R + 4 else s + R + 5,
               (regList r regs).length + 1 + mid.length,
               listTape (regList r regs ++ [4] ++ mid ++ [])) := by
            have hL : (regList r regs ++ [4]) ++ tail = (regList r regs ++ [4] ++ mid) ++ lastSym :: [] := by
              rw [hTailEq]; simp [List.append_assoc]
            have hPos : (regList r regs ++ [4]).length + tail.length = 1 + (regList r regs ++ [4] ++ mid).length := by
              rw [hTailEq]; simp; omega
            rw [hL, hPos]
            unfold stepTM
            have hnge : ¬ (s + R + 3 ≥ M.2.1) := by
              have := hBlockLt (R + 3) (by omega); omega
            rcases hLast23 with hEq2 | hEq3
            · rw [hEq2]
              simp only [↓reduceIte, hnge, listTape_at_prefix, hLookB2]
              refine Prod.ext rfl (Prod.ext (by simp; omega) ?_)
              rw [listTape_upd_mid (regList r regs ++ [4] ++ mid) 2 0 []]
              have hZ : listTape ((regList r regs ++ [4] ++ mid) ++ [0]) = listTape (regList r regs ++ [4] ++ mid) :=
                listTape_append_zero _
              simpa [List.append_assoc] using hZ
            · rw [hEq3]
              simp only [show ¬ (3 = 2) by decide, ↓reduceIte, hnge, listTape_at_prefix, hLookB3]
              refine Prod.ext rfl (Prod.ext (by simp; omega) ?_)
              rw [listTape_upd_mid (regList r regs ++ [4] ++ mid) 3 0 []]
              have hZ : listTape ((regList r regs ++ [4] ++ mid) ++ [0]) = listTape (regList r regs ++ [4] ++ mid) :=
                listTape_append_zero _
              simpa [List.append_assoc] using hZ
          have hLookL42 : tmLookup M (s + R + 4) 2 = (s + R + 4, 2, false) := by
            rw [show s + R + 4 = s + (R + 4) by omega, hLookupBlock (R + 4) (by omega) 2 (by omega)]
            simp [decEntry, show ¬ (R + 4 < r) by omega, show ¬ (R + 4 = r) by omega, s, tmBase, B, Nat.add_assoc]
          have hLookL43 : tmLookup M (s + R + 4) 3 = (s + R + 5, 2, false) := by
            rw [show s + R + 4 = s + (R + 4) by omega, hLookupBlock (R + 4) (by omega) 3 (by omega)]
            simp [decEntry, show ¬ (R + 4 < r) by omega, show ¬ (R + 4 = r) by omega, s, tmBase, B, Nat.add_assoc]
          have hLookL44 : tmLookup M (s + R + 4) 4 = (s + R + 6, 2, false) := by
            rw [show s + R + 4 = s + (R + 4) by omega, hLookupBlock (R + 4) (by omega) 4 (by omega)]
            simp [decEntry, show ¬ (R + 4 < r) by omega, show ¬ (R + 4 = r) by omega, s, tmBase, B, Nat.add_assoc]
          have hLookL52 : tmLookup M (s + R + 5) 2 = (s + R + 4, 3, false) := by
            rw [show s + R + 5 = s + (R + 5) by omega, hLookupBlock (R + 5) (by omega) 2 (by omega)]
            simp [decEntry, show ¬ (R + 5 < r) by omega, show ¬ (R + 5 = r) by omega, s, tmBase, B, Nat.add_assoc]
          have hLookL53 : tmLookup M (s + R + 5) 3 = (s + R + 5, 3, false) := by
            rw [show s + R + 5 = s + (R + 5) by omega, hLookupBlock (R + 5) (by omega) 3 (by omega)]
            simp [decEntry, show ¬ (R + 5 < r) by omega, show ¬ (R + 5 = r) by omega, s, tmBase, B, Nat.add_assoc]
          have hLookL54 : tmLookup M (s + R + 5) 4 = (s + R + 6, 3, false) := by
            rw [show s + R + 5 = s + (R + 5) by omega, hLookupBlock (R + 5) (by omega) 4 (by omega)]
            simp [decEntry, show ¬ (R + 5 < r) by omega, show ¬ (R + 5 = r) by omega, s, tmBase, B, Nat.add_assoc]
          rcases tmSteps_shift_left_carry (M := M)
              (by rw [show s + R + 4 = s + (R + 4) by omega]; exact hBlockLt (R + 4) (by omega))
              (by rw [show s + R + 5 = s + (R + 5) by omega]; exact hBlockLt (R + 5) (by omega))
              hLookL42 hLookL43 hLookL44 hLookL52 hLookL53 hLookL54
              (regList r regs) mid [] hMid23 lastSym hLast23 with ⟨hRun3, hLt3⟩
          have hLookRew2 : tmLookup M (s + R + 6) 2 = (s + R + 6, 2, false) := by
            rw [show s + R + 6 = s + (R + 6) by omega, hLookupBlock (R + 6) (by omega) 2 (by omega)]
            simp [decEntry, show ¬ (R + 6 < r) by omega, show ¬ (R + 6 = r) by omega, s, tmBase, B, Nat.add_assoc]
          have hLookRew3 : tmLookup M (s + R + 6) 3 = (s + R + 6, 3, false) := by
            rw [show s + R + 6 = s + (R + 6) by omega, hLookupBlock (R + 6) (by omega) 3 (by omega)]
            simp [decEntry, show ¬ (R + 6 < r) by omega, show ¬ (R + 6 = r) by omega, s, tmBase, B, Nat.add_assoc]
          have hLookRew1 : tmLookup M (s + R + 6) 1 = (tmBase R b, 1, true) := by
            rw [show s + R + 6 = s + (R + 6) by omega, hLookupBlock (R + 6) (by omega) 1 (by omega)]
            simp [decEntry, show ¬ (R + 6 < r) by omega, show ¬ (R + 6 = r) by omega, tmBase, B]
          have hOutListEq : regList r regs ++ mid ++ [lastSym] = regList r regs ++ tail := by
            rw [hTailEq]; simp [List.append_assoc]
          have hLout23 : ∀ x ∈ regList r regs ++ tail, x = 2 ∨ x = 3 := by
            intro x hx; rcases List.mem_append.1 hx with h1' | h2'
            · exact regList_mem_23 r regs x h1'
            · exact hTail23 x h2'
          rcases tmSteps_rewind (M := M) (by rw [show s + R + 6 = s + (R + 6) by omega]; exact hBlockLt (R + 6) (by omega))
              hLookRew2 hLookRew3 hLookRew1 (regList r regs ++ tail) hLout23 (regList r regs).length (by simp) with
            ⟨hRun4, hLt4⟩
          set k1 := (regList r regs).length
          set k2 := tail.length + 1
          set k3 := mid.length + 1
          set k4 := (regList r regs).length + 1
          have hRun1' : runTMFrom M (s, 1, listTape (regList r regs ++ 3 :: tail)) k1 =
              (s + r, 1 + (regList r regs).length, listTape (regList r regs ++ 3 :: tail)) := hRun1
          have hLt1' : ∀ j < k1,
              (runTMFrom M (s, 1, listTape (regList r regs ++ 3 :: tail)) j).1 < M.2.1 := hLt1
          refine ⟨k1 + 1 + k2 + 1 + k3 + k4, by omega, ?_, ?_⟩
          · rw [runTMFrom_add M (s, 1, _) (k1 + 1 + k2 + 1 + k3) k4,
                runTMFrom_add M (s, 1, _) (k1 + 1 + k2 + 1) k3,
                runTMFrom_add M (s, 1, _) (k1 + 1 + k2) 1,
                runTMFrom_add M (s, 1, _) (k1 + 1) k2,
                runTMFrom_add M (s, 1, _) k1 1, hEncIn, hRun1']
            change runTMFrom M (runTMFrom M (stepTM M (runTMFrom M (stepTM M (s + r, 1 + (regList r regs).length,
              listTape (regList r regs ++ 3 :: tail))) k2)) k3) k4 = _
            rw [hStepMark, hRun2, hStepEraseLast, hRun3, hOutListEq, hRun4, hEncOut]
          · intro j hj
            by_cases hj1 : j < k1
            · rw [hEncIn]; exact hLt1' j hj1
            · by_cases hj2 : j = k1
              · subst hj2; rw [hEncIn, hRun1']; exact hBlockLt r (by omega)
              · by_cases hj3 : j < k1 + 1 + k2
                · rw [show j = (k1 + 1) + (j - (k1 + 1)) by omega,
                      runTMFrom_add M _ (k1 + 1) (j - (k1 + 1)), runTMFrom_add M _ k1 1, hEncIn, hRun1']
                  change (runTMFrom M (stepTM M (s + r, 1 + (regList r regs).length, listTape (regList r regs ++ 3 :: tail))) _).1 < M.2.1
                  rw [hStepMark]; exact hLt2 (j - (k1 + 1)) (by omega)
                · by_cases hj4 : j = k1 + 1 + k2
                  · subst hj4; rw [runTMFrom_add M _ (k1 + 1) k2, runTMFrom_add M _ k1 1, hEncIn, hRun1']
                    change (runTMFrom M (stepTM M (s + r, 1 + (regList r regs).length, listTape (regList r regs ++ 3 :: tail))) k2).1 < M.2.1
                    rw [hStepMark, hRun2]
                    rw [show s + R + 3 = s + (R + 3) by omega]; exact hBlockLt (R + 3) (by omega)
                  · by_cases hj5 : j < k1 + 1 + k2 + 1 + k3
                    · rw [show j = (k1 + 1 + k2 + 1) + (j - (k1 + 1 + k2 + 1)) by omega,
                          runTMFrom_add M _ (k1 + 1 + k2 + 1) (j - (k1 + 1 + k2 + 1)),
                          runTMFrom_add M _ (k1 + 1 + k2) 1, runTMFrom_add M _ (k1 + 1) k2,
                          runTMFrom_add M _ k1 1, hEncIn, hRun1']
                      change (runTMFrom M (stepTM M (runTMFrom M (stepTM M (s + r, 1 + (regList r regs).length,
                        listTape (regList r regs ++ 3 :: tail))) k2)) _).1 < M.2.1
                      rw [hStepMark, hRun2, hStepEraseLast]
                      exact hLt3 (j - (k1 + 1 + k2 + 1)) (by omega)
                    · rw [show j = (k1 + 1 + k2 + 1 + k3) + (j - (k1 + 1 + k2 + 1 + k3)) by omega,
                          runTMFrom_add M _ (k1 + 1 + k2 + 1 + k3) (j - (k1 + 1 + k2 + 1 + k3)),
                          runTMFrom_add M _ (k1 + 1 + k2 + 1) k3, runTMFrom_add M _ (k1 + 1 + k2) 1,
                          runTMFrom_add M _ (k1 + 1) k2, runTMFrom_add M _ k1 1, hEncIn, hRun1']
                      change (runTMFrom M (runTMFrom M (stepTM M (runTMFrom M (stepTM M (s + r, 1 + (regList r regs).length,
                        listTape (regList r regs ++ 3 :: tail))) k2)) k3) _).1 < M.2.1
                      rw [hStepMark, hRun2, hStepEraseLast, hRun3, hOutListEq]
                      exact hLt4 (j - (k1 + 1 + k2 + 1 + k3)) (by omega)

/-! #### Bidirectional halting equivalence `TMHalts (compileRegToTM P) ↔ ∃ rOut, RegHalts P (initRegs 0) rOut` -/

theorem compileRegToTM_halts_iff {P : RegProg} (hP : WFProg P) :
    TMHalts (compileRegToTM P) ↔ ∃ rOut, RegHalts P (initRegs 0) rOut := by
  set M := compileRegToTM P
  set R := maxReg P
  have hM1 : M.1 = R := rfl
  have hStep0 : stepTM M (0, 0, initTape R) = (tmBase R 0, 1, encodeTape R (initRegs 0)) := by
    unfold stepTM
    have h0Lt : 0 < M.2.1 := by show 0 < 1 + P.length * tmBlock R; omega
    have hnge : ¬ (0 ≥ M.2.1) := by omega
    have hT0 : initTape R 0 = 1 := by simp [initTape]
    have hLook0 : tmLookup M 0 1 = (1, 1, true) := by
      rw [tmLookup_compile P h0Lt (by omega)]; simp [tmEntry]
    simp only [hnge, ↓reduceIte, hT0, hLook0]
    refine Prod.ext (by simp [tmBase]) (Prod.ext rfl ?_)
    rw [encodeTape_initZero]
    funext i; by_cases hi : i = 0 <;> simp [hi, initTape]
  constructor
  · rintro ⟨t, ht⟩
    cases t with
    | zero =>
        simp only [runTM, runTMFrom] at ht
        have : 1 ≤ M.2.1 := (wf_compileRegToTM hP).2.1
        omega
    | succ t' =>
        have ht' : (runTMFrom M (tmBase R 0, 1, encodeTape R (initRegs 0)) t').1 = M.2.1 := by
          rw [runTM, hM1, show t' + 1 = 1 + t' by omega, runTMFrom_add] at ht
          simpa [runTMFrom, hStep0] using ht
        have hBwd : ∀ T pc regs, pc ≤ P.length → (∀ j ≥ R, regs j = 0) →
            (runTMFrom M (tmBase R pc, 1, encodeTape R regs) T).1 = M.2.1 →
            ∃ rOut m, RegSteps P m pc regs P.length rOut := by
          intro T
          induction T using Nat.strong_induction_on with
          | ind T ih =>
              intro pc regs hpc hZ hHalt
              by_cases heq : pc = P.length
              · subst heq; exact ⟨regs, 0, RegSteps.refl _ _⟩
              · have hpcLt : pc < P.length := by omega
                have hStepEx : ∃ pc' regs', stepReg P pc regs = some (pc', regs') := by
                  unfold stepReg
                  cases hget : P[pc]? with
                  | none =>
                      have := List.getElem?_eq_none_iff.1 hget; omega
                  | some instr =>
                      have hmem := List.mem_of_getElem? hget
                      rcases instr with ⟨op, r, a, b⟩
                      rcases hP (op, r, a, b) hmem with ⟨h0, _⟩ | ⟨h1, _, _⟩
                      · subst h0; exact ⟨a, updReg regs r (regs r + 1), rfl⟩
                      · subst h1; by_cases hrz : regs r = 0
                        · exact ⟨a, regs, by simp [hrz]⟩
                        · exact ⟨b, updReg regs r (regs r - 1), by simp [hrz]⟩
                rcases hStepEx with ⟨pc', regs', hs⟩
                have hpc'Le : pc' ≤ P.length := (stepReg_le_of_wf hP hs).2
                rcases tmSteps_stepReg hP hs hZ with ⟨hZ', k, hkPos, hRunK, hLtK⟩
                by_cases hTk : T < k
                · have hltM : (runTMFrom M (tmBase R pc, 1, encodeTape R regs) T).1 < M.2.1 := hLtK T hTk
                  omega
                · have hRunK' : runTMFrom M (tmBase R pc, 1, encodeTape R regs) k =
                      (tmBase R pc', 1, encodeTape R regs') := hRunK
                  have hShift : runTMFrom M (tmBase R pc', 1, encodeTape R regs') (T - k) =
                      runTMFrom M (tmBase R pc, 1, encodeTape R regs) T := by
                    conv_rhs => rw [show T = k + (T - k) by omega, runTMFrom_add, hRunK']
                  rw [← hShift] at hHalt
                  rcases ih (T - k) (by omega) pc' regs' hpc'Le hZ' hHalt with ⟨rOut, m, hm⟩
                  exact ⟨rOut, m + 1, RegSteps.step hs hm⟩
        rcases hBwd t' 0 (initRegs 0) (Nat.zero_le _) (fun j _ => by simp [initRegs]) ht' with
          ⟨rOut, m, hm⟩
        exact ⟨rOut, m, hm⟩
  · rintro ⟨rOut, m, hm⟩
    have hFwd : ∀ {m pc pcE regs rEnd}, RegSteps P m pc regs pcE rEnd → pcE = P.length →
        (∀ j ≥ R, regs j = 0) →
        ∃ T, (runTMFrom M (tmBase R pc, 1, encodeTape R regs) T).1 = M.2.1 := by
      intro m pc pcE regs rEnd h
      induction h with
      | refl pc r =>
          intro hpcE _
          subst hpcE
          exact ⟨0, by simp [runTMFrom, tmBase, M, compileRegToTM, R]⟩
      | @step k pc pc' pc₂ r r' r₂ hs _ ih =>
          intro hpcE hZ
          rcases tmSteps_stepReg hP hs hZ with ⟨hZ', kStep, _, hRunK, _⟩
          have hRunK' : runTMFrom M (tmBase R pc, 1, encodeTape R r) kStep =
              (tmBase R pc', 1, encodeTape R r') := hRunK
          rcases ih hpcE hZ' with ⟨T', hT'⟩
          exact ⟨kStep + T', by rw [runTMFrom_add, hRunK']; exact hT'⟩
    rcases hFwd hm rfl (fun j _ => by simp [initRegs]) with ⟨T, hT⟩
    refine ⟨1 + T, ?_⟩
    rw [runTM, hM1, runTMFrom_add]
    simpa [runTMFrom, hStep0] using hT

/-! #### `Primrec compileRegToTM` -/

private theorem primrec_maxReg : Primrec maxReg := by
  unfold maxReg
  have hStep : Primrec fun p : RegProg × (ℕ × RInstr) => max p.2.1 (p.2.2.2.1 + 1) :=
    Primrec.nat_max.comp (Primrec.fst.comp Primrec.snd)
      (Primrec.nat_add.comp (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))) (Primrec.const 1))
  exact Primrec.list_foldl Primrec.id (Primrec.const 1)
    (Primrec₂.mk (f := fun (_ : RegProg) (p : ℕ × RInstr) => max p.1 (p.2.2.1 + 1)) hStep)

private theorem primrec_incEntry :
    Primrec fun p : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ =>
      incEntry p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1 p.2.2.2.2.2.2 := by
  let R : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ → ℕ := fun p => p.1
  let B : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ → ℕ := fun p => p.2.1
  let pc : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ → ℕ := fun p => p.2.2.1
  let r : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ → ℕ := fun p => p.2.2.2.1
  let next : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ → ℕ := fun p => p.2.2.2.2.1
  let loc : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ → ℕ := fun p => p.2.2.2.2.2.1
  let sym : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ → ℕ := fun p => p.2.2.2.2.2.2
  have hR : Primrec R := Primrec.fst
  have hB : Primrec B := Primrec.fst.comp Primrec.snd
  have hpc : Primrec pc := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have hr : Primrec r := Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  have hnext : Primrec next := Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
  have hloc : Primrec loc := Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))))
  have hsym : Primrec sym := Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))))
  have hs : Primrec fun p => 1 + pc p * B p :=
    Primrec.nat_add.comp (Primrec.const 1) (Primrec.nat_mul.comp hpc hB)
  have hq : Primrec fun p => 1 + pc p * B p + loc p := Primrec.nat_add.comp hs hloc
  have hsR : Primrec fun p => 1 + pc p * B p + R p := Primrec.nat_add.comp hs hR
  have hsR1 : Primrec fun p => 1 + pc p * B p + R p + 1 := Primrec.nat_add.comp hsR (Primrec.const 1)
  have hsR2 : Primrec fun p => 1 + pc p * B p + R p + 2 := Primrec.nat_add.comp hsR (Primrec.const 2)
  have hsR3 : Primrec fun p => 1 + pc p * B p + R p + 3 := Primrec.nat_add.comp hsR (Primrec.const 3)
  have hBaseNext : Primrec fun p => 1 + next p * B p :=
    Primrec.nat_add.comp (Primrec.const 1) (Primrec.nat_mul.comp hnext hB)
  have hDef : Primrec fun p => (1 + pc p * B p + loc p, sym p, true) :=
    hq.pair (hsym.pair (Primrec.const true))
  have hP := fun (a b : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ → ℕ) (ha : Primrec a) (hb : Primrec b) =>
    PrimrecRel.comp Primrec.eq ha hb
  have hLt := fun (a b : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ → ℕ) (ha : Primrec a) (hb : Primrec b) =>
    PrimrecRel.comp Primrec.nat_lt ha hb
  unfold incEntry
  exact Primrec.ite (hLt loc r hloc hr)
    (Primrec.ite (hP sym (fun _ => 3) hsym (Primrec.const 3))
      (hq.pair ((Primrec.const 3).pair (Primrec.const true)))
      (Primrec.ite (hP sym (fun _ => 2) hsym (Primrec.const 2))
        ((Primrec.nat_add.comp hq (Primrec.const 1)).pair ((Primrec.const 2).pair (Primrec.const true)))
        hDef))
    (Primrec.ite (hP loc r hloc hr)
      (Primrec.ite (hP sym (fun _ => 3) hsym (Primrec.const 3))
        (hq.pair ((Primrec.const 3).pair (Primrec.const true)))
        (Primrec.ite (hP sym (fun _ => 2) hsym (Primrec.const 2))
          (hsR1.pair ((Primrec.const 3).pair (Primrec.const true)))
          hDef))
      (Primrec.ite (hP loc (fun p => R p + 1) hloc (Primrec.nat_add.comp hR (Primrec.const 1)))
        (Primrec.ite (hP sym (fun _ => 2) hsym (Primrec.const 2))
          (hsR1.pair ((Primrec.const 2).pair (Primrec.const true)))
          (Primrec.ite (hP sym (fun _ => 3) hsym (Primrec.const 3))
            (hsR2.pair ((Primrec.const 2).pair (Primrec.const true)))
            (Primrec.ite (hP sym (fun _ => 0) hsym (Primrec.const 0))
              (hsR3.pair ((Primrec.const 2).pair (Primrec.const false)))
              hDef)))
        (Primrec.ite (hP loc (fun p => R p + 2) hloc (Primrec.nat_add.comp hR (Primrec.const 2)))
          (Primrec.ite (hP sym (fun _ => 2) hsym (Primrec.const 2))
            (hsR1.pair ((Primrec.const 3).pair (Primrec.const true)))
            (Primrec.ite (hP sym (fun _ => 3) hsym (Primrec.const 3))
              (hsR2.pair ((Primrec.const 3).pair (Primrec.const true)))
              (Primrec.ite (hP sym (fun _ => 0) hsym (Primrec.const 0))
                (hsR3.pair ((Primrec.const 3).pair (Primrec.const false)))
                hDef)))
          (Primrec.ite (hP loc (fun p => R p + 3) hloc (Primrec.nat_add.comp hR (Primrec.const 3)))
            (Primrec.ite (hP sym (fun _ => 2) hsym (Primrec.const 2))
              (hsR3.pair ((Primrec.const 2).pair (Primrec.const false)))
              (Primrec.ite (hP sym (fun _ => 3) hsym (Primrec.const 3))
                (hsR3.pair ((Primrec.const 3).pair (Primrec.const false)))
                (Primrec.ite (hP sym (fun _ => 1) hsym (Primrec.const 1))
                  (hBaseNext.pair ((Primrec.const 1).pair (Primrec.const true)))
                  hDef)))
            hDef))))

private theorem primrec_decEntry :
    Primrec fun p : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ =>
      decEntry p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1 p.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2 := by
  let R : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ → ℕ := fun p => p.1
  let B : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ → ℕ := fun p => p.2.1
  let pc : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ → ℕ := fun p => p.2.2.1
  let r : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ → ℕ := fun p => p.2.2.2.1
  let zNext : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ → ℕ := fun p => p.2.2.2.2.1
  let nzNext : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ → ℕ := fun p => p.2.2.2.2.2.1
  let loc : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ → ℕ := fun p => p.2.2.2.2.2.2.1
  let sym : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ → ℕ := fun p => p.2.2.2.2.2.2.2
  have hR : Primrec R := Primrec.fst
  have hB : Primrec B := Primrec.fst.comp Primrec.snd
  have hpc : Primrec pc := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have hr : Primrec r := Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  have hz : Primrec zNext := Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
  have hnz : Primrec nzNext := Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))))
  have hloc : Primrec loc := Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))))
  have hsym : Primrec sym := Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))))
  have hs : Primrec fun p => 1 + pc p * B p :=
    Primrec.nat_add.comp (Primrec.const 1) (Primrec.nat_mul.comp hpc hB)
  have hq : Primrec fun p => 1 + pc p * B p + loc p := Primrec.nat_add.comp hs hloc
  have hsR : Primrec fun p => 1 + pc p * B p + R p := Primrec.nat_add.comp hs hR
  have hsR1 : Primrec fun p => 1 + pc p * B p + R p + 1 := Primrec.nat_add.comp hsR (Primrec.const 1)
  have hsR2 : Primrec fun p => 1 + pc p * B p + R p + 2 := Primrec.nat_add.comp hsR (Primrec.const 2)
  have hsR3 : Primrec fun p => 1 + pc p * B p + R p + 3 := Primrec.nat_add.comp hsR (Primrec.const 3)
  have hsR4 : Primrec fun p => 1 + pc p * B p + R p + 4 := Primrec.nat_add.comp hsR (Primrec.const 4)
  have hsR5 : Primrec fun p => 1 + pc p * B p + R p + 5 := Primrec.nat_add.comp hsR (Primrec.const 5)
  have hsR6 : Primrec fun p => 1 + pc p * B p + R p + 6 := Primrec.nat_add.comp hsR (Primrec.const 6)
  have hBaseZ : Primrec fun p => 1 + zNext p * B p :=
    Primrec.nat_add.comp (Primrec.const 1) (Primrec.nat_mul.comp hz hB)
  have hBaseNZ : Primrec fun p => 1 + nzNext p * B p :=
    Primrec.nat_add.comp (Primrec.const 1) (Primrec.nat_mul.comp hnz hB)
  have hDef : Primrec fun p => (1 + pc p * B p + loc p, sym p, true) :=
    hq.pair (hsym.pair (Primrec.const true))
  have hP := fun (a b : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ → ℕ) (ha : Primrec a) (hb : Primrec b) =>
    PrimrecRel.comp Primrec.eq ha hb
  have hLt := fun (a b : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ → ℕ) (ha : Primrec a) (hb : Primrec b) =>
    PrimrecRel.comp Primrec.nat_lt ha hb
  unfold decEntry
  exact Primrec.ite (hLt loc r hloc hr)
    (Primrec.ite (hP sym (fun _ => 3) hsym (Primrec.const 3))
      (hq.pair ((Primrec.const 3).pair (Primrec.const true)))
      (Primrec.ite (hP sym (fun _ => 2) hsym (Primrec.const 2))
        ((Primrec.nat_add.comp hq (Primrec.const 1)).pair ((Primrec.const 2).pair (Primrec.const true)))
        hDef))
    (Primrec.ite (hP loc r hloc hr)
      (Primrec.ite (hP sym (fun _ => 2) hsym (Primrec.const 2))
        (hsR1.pair ((Primrec.const 2).pair (Primrec.const false)))
        (Primrec.ite (hP sym (fun _ => 3) hsym (Primrec.const 3))
          (hsR2.pair ((Primrec.const 4).pair (Primrec.const true)))
          hDef))
      (Primrec.ite (hP loc (fun p => R p + 1) hloc (Primrec.nat_add.comp hR (Primrec.const 1)))
        (Primrec.ite (hP sym (fun _ => 2) hsym (Primrec.const 2))
          (hsR1.pair ((Primrec.const 2).pair (Primrec.const false)))
          (Primrec.ite (hP sym (fun _ => 3) hsym (Primrec.const 3))
            (hsR1.pair ((Primrec.const 3).pair (Primrec.const false)))
            (Primrec.ite (hP sym (fun _ => 1) hsym (Primrec.const 1))
              (hBaseZ.pair ((Primrec.const 1).pair (Primrec.const true)))
              hDef)))
        (Primrec.ite (hP loc (fun p => R p + 2) hloc (Primrec.nat_add.comp hR (Primrec.const 2)))
          (Primrec.ite (hP sym (fun _ => 2) hsym (Primrec.const 2))
            (hsR2.pair ((Primrec.const 2).pair (Primrec.const true)))
            (Primrec.ite (hP sym (fun _ => 3) hsym (Primrec.const 3))
              (hsR2.pair ((Primrec.const 3).pair (Primrec.const true)))
              (Primrec.ite (hP sym (fun _ => 0) hsym (Primrec.const 0))
                (hsR3.pair ((Primrec.const 0).pair (Primrec.const false)))
                hDef)))
          (Primrec.ite (hP loc (fun p => R p + 3) hloc (Primrec.nat_add.comp hR (Primrec.const 3)))
            (Primrec.ite (hP sym (fun _ => 2) hsym (Primrec.const 2))
              (hsR4.pair ((Primrec.const 0).pair (Primrec.const false)))
              (Primrec.ite (hP sym (fun _ => 3) hsym (Primrec.const 3))
                (hsR5.pair ((Primrec.const 0).pair (Primrec.const false)))
                (Primrec.ite (hP sym (fun _ => 4) hsym (Primrec.const 4))
                  (hsR6.pair ((Primrec.const 0).pair (Primrec.const false)))
                  hDef)))
            (Primrec.ite (hP loc (fun p => R p + 4) hloc (Primrec.nat_add.comp hR (Primrec.const 4)))
              (Primrec.ite (hP sym (fun _ => 2) hsym (Primrec.const 2))
                (hsR4.pair ((Primrec.const 2).pair (Primrec.const false)))
                (Primrec.ite (hP sym (fun _ => 3) hsym (Primrec.const 3))
                  (hsR5.pair ((Primrec.const 2).pair (Primrec.const false)))
                  (Primrec.ite (hP sym (fun _ => 4) hsym (Primrec.const 4))
                    (hsR6.pair ((Primrec.const 2).pair (Primrec.const false)))
                    hDef)))
              (Primrec.ite (hP loc (fun p => R p + 5) hloc (Primrec.nat_add.comp hR (Primrec.const 5)))
                (Primrec.ite (hP sym (fun _ => 2) hsym (Primrec.const 2))
                  (hsR4.pair ((Primrec.const 3).pair (Primrec.const false)))
                  (Primrec.ite (hP sym (fun _ => 3) hsym (Primrec.const 3))
                    (hsR5.pair ((Primrec.const 3).pair (Primrec.const false)))
                    (Primrec.ite (hP sym (fun _ => 4) hsym (Primrec.const 4))
                      (hsR6.pair ((Primrec.const 3).pair (Primrec.const false)))
                      hDef)))
                (Primrec.ite (hP loc (fun p => R p + 6) hloc (Primrec.nat_add.comp hR (Primrec.const 6)))
                  (Primrec.ite (hP sym (fun _ => 2) hsym (Primrec.const 2))
                    (hsR6.pair ((Primrec.const 2).pair (Primrec.const false)))
                    (Primrec.ite (hP sym (fun _ => 3) hsym (Primrec.const 3))
                      (hsR6.pair ((Primrec.const 3).pair (Primrec.const false)))
                      (Primrec.ite (hP sym (fun _ => 1) hsym (Primrec.const 1))
                        (hBaseNZ.pair ((Primrec.const 1).pair (Primrec.const true)))
                        hDef)))
                  hDef)))))))

theorem primrec_compileRegToTM : Primrec compileRegToTM := by
  unfold compileRegToTM tmBlock
  have hR : Primrec maxReg := primrec_maxReg
  have hB : Primrec fun P : RegProg => maxReg P + 7 := Primrec.nat_add.comp hR (Primrec.const 7)
  have hQ : Primrec fun P : RegProg => 1 + P.length * (maxReg P + 7) :=
    Primrec.nat_add.comp (Primrec.const 1) (Primrec.nat_mul.comp Primrec.list_length hB)
  have hLen : Primrec fun P : RegProg => 5 * (1 + P.length * (maxReg P + 7)) :=
    Primrec.nat_mul.comp (Primrec.const 5) hQ
  have hEntry : Primrec fun p : RegProg × ℕ => tmEntry p.1 (maxReg p.1) (maxReg p.1 + 7) p.2 := by
    let P : RegProg × ℕ → RegProg := Prod.fst
    let idx : RegProg × ℕ → ℕ := Prod.snd
    have hP' : Primrec P := Primrec.fst
    have hIdx : Primrec idx := Primrec.snd
    have hR' : Primrec fun p : RegProg × ℕ => maxReg p.1 := hR.comp hP'
    have hB' : Primrec fun p : RegProg × ℕ => maxReg p.1 + 7 := hB.comp hP'
    have hq : Primrec fun p : RegProg × ℕ => p.2 / 5 :=
      Primrec.nat_div.comp hIdx (Primrec.const 5)
    have hsym : Primrec fun p : RegProg × ℕ => p.2 % 5 :=
      Primrec.nat_mod.comp hIdx (Primrec.const 5)
    have hq1 : Primrec fun p : RegProg × ℕ => p.2 / 5 - 1 :=
      Primrec.nat_sub.comp hq (Primrec.const 1)
    have hpc : Primrec fun p : RegProg × ℕ => (p.2 / 5 - 1) / (maxReg p.1 + 7) :=
      Primrec.nat_div.comp hq1 hB'
    have hloc : Primrec fun p : RegProg × ℕ => (p.2 / 5 - 1) % (maxReg p.1 + 7) :=
      Primrec.nat_mod.comp hq1 hB'
    have hGet : Primrec fun p : RegProg × ℕ => p.1[(p.2 / 5 - 1) / (maxReg p.1 + 7)]? :=
      Primrec.list_getElem?.comp hP' hpc
    have hSome : Primrec₂ fun (p : RegProg × ℕ) (i : RInstr) =>
        if i.1 = 0 then
          incEntry (maxReg p.1) (maxReg p.1 + 7)
            ((p.2 / 5 - 1) / (maxReg p.1 + 7)) i.2.1 i.2.2.1
            ((p.2 / 5 - 1) % (maxReg p.1 + 7)) (p.2 % 5)
        else if i.1 = 1 then
          decEntry (maxReg p.1) (maxReg p.1 + 7)
            ((p.2 / 5 - 1) / (maxReg p.1 + 7)) i.2.1 i.2.2.1 i.2.2.2
            ((p.2 / 5 - 1) % (maxReg p.1 + 7)) (p.2 % 5)
        else (p.2 / 5, p.2 % 5, true) := by
      have hOp : Primrec fun p : (RegProg × ℕ) × RInstr => p.2.1 := Primrec.fst.comp Primrec.snd
      have hReg : Primrec fun p : (RegProg × ℕ) × RInstr => p.2.2.1 := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
      have hA : Primrec fun p : (RegProg × ℕ) × RInstr => p.2.2.2.1 := Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
      have hB2 : Primrec fun p : (RegProg × ℕ) × RInstr => p.2.2.2.2 := Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
      have hR1 := hR'.comp (Primrec.fst (α := RegProg × ℕ) (β := RInstr))
      have hB1 := hB'.comp (Primrec.fst (α := RegProg × ℕ) (β := RInstr))
      have hpc1 := hpc.comp (Primrec.fst (α := RegProg × ℕ) (β := RInstr))
      have hloc1 := hloc.comp (Primrec.fst (α := RegProg × ℕ) (β := RInstr))
      have hsym1 := hsym.comp (Primrec.fst (α := RegProg × ℕ) (β := RInstr))
      have hq1' := hq.comp (Primrec.fst (α := RegProg × ℕ) (β := RInstr))
      exact Primrec₂.mk <| Primrec.ite (PrimrecRel.comp Primrec.eq hOp (Primrec.const 0))
        (primrec_incEntry.comp (hR1.pair (hB1.pair (hpc1.pair (hReg.pair (hA.pair (hloc1.pair hsym1)))))))
        (Primrec.ite (PrimrecRel.comp Primrec.eq hOp (Primrec.const 1))
          (primrec_decEntry.comp (hR1.pair (hB1.pair (hpc1.pair (hReg.pair (hA.pair (hB2.pair (hloc1.pair hsym1))))))))
          (hq1'.pair (hsym1.pair (Primrec.const true))))
    have hNonZero :=
      Primrec.option_casesOn hGet (hq.pair (hsym.pair (Primrec.const true))) hSome
    have hMain :=
      Primrec.ite (PrimrecRel.comp Primrec.eq hq (Primrec.const 0))
        (Primrec.ite (PrimrecRel.comp Primrec.eq hsym (Primrec.const 1))
          (Primrec.const (1, 1, true))
          ((Primrec.const 0).pair (hsym.pair (Primrec.const true))))
        hNonZero
    refine hMain.of_eq fun p => ?_
    unfold tmEntry
    dsimp only
    by_cases h0 : p.2 / 5 = 0
    · simp [h0]
    · simp only [h0, ↓reduceIte]
      cases p.1[(p.2 / 5 - 1) / (maxReg p.1 + 7)]? with
      | none => rfl
      | some i =>
          rcases i with ⟨op, r, a, b⟩
          match op with
          | 0 => rfl
          | 1 => rfl
          | _ + 2 => rfl
  exact hR.pair (hQ.pair (Primrec.list_map (Primrec.list_range.comp hLen) (Primrec₂.mk hEntry)))

/-!
### Section 3: Robinson 80-tile aperiodic base + 1-cell Turing machine overlay (`OneWayTM` -> `Domino`)

A domino system `(N, H, V) : ℕ × List (ℕ × ℕ) × List (ℕ × ℕ)` has tile colors `0 .. N - 1`,
horizontal adjacency relation `H`, and vertical adjacency relation `V`.
-/

abbrev Domino := ℕ × List (ℕ × ℕ) × List (ℕ × ℕ)

def TilesPlane (D : Domino) : Prop :=
  ∃ τ : ℕ → ℕ → ℕ,
    (∀ x y, τ x y < D.1) ∧
    (∀ x y, (τ x y, τ (x + 1) y) ∈ D.2.1) ∧
    (∀ x y, (τ x y, τ x (y + 1)) ∈ D.2.2)

def TilesSquare (D : Domino) (K : ℕ) : Prop :=
  ∃ τ : Fin K → Fin K → ℕ,
    (∀ x y, τ x y < D.1) ∧
    (∀ (x y : Fin K) (hx : x.1 + 1 < K), (τ x y, τ ⟨x.1 + 1, hx⟩ y) ∈ D.2.1) ∧
    (∀ (x y : Fin K) (hy : y.1 + 1 < K), (τ x y, τ x ⟨y.1 + 1, hy⟩) ∈ D.2.2)

/-! #### 3A. 80-tile Robinson base and mixed-radix tile encoding -/

abbrev RobEdge := Bool × Bool × Option Bool

inductive RobTile where
  | cross (dH dV isGreen : Bool)
  | vArm (vdir isGreen : Bool) (mainSide : Option Bool) (hasPerp perpCol : Bool)
  | hArm (hdir isGreen : Bool) (mainSide : Option Bool) (hasPerp perpCol : Bool)
  deriving DecidableEq

def robValid : RobTile → Bool
  | .cross _ _ _ => true
  | .vArm _ g _ hp pc => (!hp) || (pc == !g)
  | .hArm _ g _ hp pc => (!hp) || (pc == !g)

def optOf3 (k : ℕ) : Option Bool :=
  if k = 0 then none else if k = 1 then some false else some true

def natOfOpt : Option Bool → ℕ
  | none => 0
  | some false => 1
  | some true => 2

def robOfNat (n : ℕ) : RobTile :=
  if n < 8 then
    .cross (decide (n / 4 = 1)) (decide ((n / 2) % 2 = 1)) (decide (n % 2 = 1))
  else if n < 44 then
    let k := n - 8
    let d := decide (k / 18 = 1)
    let g := decide ((k / 9) % 2 = 1)
    let ms := optOf3 ((k / 3) % 3)
    let r := k % 3
    let hp := decide (r = 2)
    let pc := if r = 2 then !g else decide (r = 1)
    .vArm d g ms hp pc
  else if n < 80 then
    let k := n - 44
    let d := decide (k / 18 = 1)
    let g := decide ((k / 9) % 2 = 1)
    let ms := optOf3 ((k / 3) % 3)
    let r := k % 3
    let hp := decide (r = 2)
    let pc := if r = 2 then !g else decide (r = 1)
    .hArm d g ms hp pc
  else
    .cross false false false

private theorem robOfNat_ge {n : ℕ} (hn : 80 ≤ n) : robOfNat n = .cross false false false := by
  unfold robOfNat
  have h1 : ¬ n < 8 := by omega
  have h2 : ¬ n < 44 := by omega
  have h3 : ¬ n < 80 := by omega
  simp [h1, h2, h3]

def natOfRob : RobTile → ℕ
  | .cross dH dV g =>
      (if dH then 4 else 0) + (if dV then 2 else 0) + (if g then 1 else 0)
  | .vArm d g ms hp pc =>
      8 + (if d then 18 else 0) + (if g then 9 else 0) + 3 * natOfOpt ms +
        (if hp then 2 else if pc then 1 else 0)
  | .hArm d g ms hp pc =>
      44 + (if d then 18 else 0) + (if g then 9 else 0) + 3 * natOfOpt ms +
        (if hp then 2 else if pc then 1 else 0)

private theorem natOfRob_lt (t : RobTile) : natOfRob t < 80 := by
  cases t with
  | cross dH dV g => cases dH <;> cases dV <;> cases g <;> decide
  | vArm d g ms hp pc =>
      cases d <;> cases g <;> cases ms with
      | none => cases hp <;> cases pc <;> decide
      | some b => cases b <;> cases hp <;> cases pc <;> decide
  | hArm d g ms hp pc =>
      cases d <;> cases g <;> cases ms with
      | none => cases hp <;> cases pc <;> decide
      | some b => cases b <;> cases hp <;> cases pc <;> decide

private theorem robOfNat_valid (n : ℕ) : robValid (robOfNat n) = true := by
  unfold robOfNat
  split_ifs with h1 h2 h3
  · rfl
  · dsimp only [robValid]
    by_cases hr : (n - 8) % 3 = 2 <;> simp [hr]
  · dsimp only [robValid]
    by_cases hr : (n - 44) % 3 = 2 <;> simp [hr]
  · rfl

private theorem robOfNat_natOfRob (t : RobTile) (hv : robValid t = true) :
    robOfNat (natOfRob t) = t := by
  cases t with
  | cross dH dV g => cases dH <;> cases dV <;> cases g <;> rfl
  | vArm d g ms hp pc =>
      cases d <;> cases g <;> cases ms with
      | none => cases hp <;> cases pc <;> simp [robValid] at hv <;> rfl
      | some b => cases b <;> cases hp <;> cases pc <;> simp [robValid] at hv <;> rfl
  | hArm d g ms hp pc =>
      cases d <;> cases g <;> cases ms with
      | none => cases hp <;> cases pc <;> simp [robValid] at hv <;> rfl
      | some b => cases b <;> cases hp <;> cases pc <;> simp [robValid] at hv <;> rfl

def robL : RobTile → RobEdge
  | .cross dH dV g => (false, g, if !dH then some dV else none)
  | .vArm vd _ _ hp pc => (true, pc, if hp then some (!vd) else none)
  | .hArm hd g ms _ _ => (hd, g, ms)

def robR : RobTile → RobEdge
  | .cross dH dV g => (true, g, if dH then some dV else none)
  | .vArm vd _ _ hp pc => (false, pc, if hp then some (!vd) else none)
  | .hArm hd g ms _ _ => (hd, g, ms)

def robB : RobTile → RobEdge
  | .cross dH dV g => (false, g, if !dV then some dH else none)
  | .vArm vd g ms _ _ => (vd, g, ms)
  | .hArm hd _ _ hp pc => (true, pc, if hp then some (!hd) else none)

def robT : RobTile → RobEdge
  | .cross dH dV g => (true, g, if dV then some dH else none)
  | .vArm vd g ms _ _ => (vd, g, ms)
  | .hArm hd _ _ hp pc => (false, pc, if hp then some (!hd) else none)

def greenBot : RobTile → Bool
  | .cross _ true true => true
  | .hArm _ true (some true) _ _ => true
  | .vArm false false _ true true => true
  | _ => false

def greenTop : RobTile → Bool
  | .cross _ false true => true
  | .hArm _ true (some false) _ _ => true
  | .vArm true false _ true true => true
  | _ => false

def greenLeft : RobTile → Bool
  | .cross true _ true => true
  | .vArm _ true (some true) _ _ => true
  | .hArm false false _ true true => true
  | _ => false

def greenRight : RobTile → Bool
  | .cross false _ true => true
  | .vArm _ true (some false) _ _ => true
  | .hArm true false _ true true => true
  | _ => false

def isGreenBorder (t : RobTile) : Bool :=
  greenBot t || greenTop t || greenLeft t || greenRight t

/-! Numeric edge and border classifiers for fast `Primrec` proofs on `robIdx : ℕ`. -/

def robEdgeNat (e : RobEdge) : ℕ :=
  (if e.1 then 6 else 0) + (if e.2.1 then 3 else 0) + natOfOpt e.2.2

private theorem robEdgeNat_injective {e₁ e₂ : RobEdge} (h : robEdgeNat e₁ = robEdgeNat e₂) :
    e₁ = e₂ := by
  rcases e₁ with ⟨a1, b1, c1⟩
  rcases e₂ with ⟨a2, b2, c2⟩
  cases a1 <;> cases b1 <;> cases a2 <;> cases b2 <;>
    (cases c1 with
      | none =>
          cases c2 with
          | none => simp [robEdgeNat, natOfOpt] at h ⊢
          | some x2 => cases x2 <;> simp [robEdgeNat, natOfOpt] at h
      | some x1 =>
          cases x1 <;> cases c2 with
          | none => simp [robEdgeNat, natOfOpt] at h
          | some x2 => cases x2 <;> simp [robEdgeNat, natOfOpt] at h ⊢)

def robMatchHB (n1 n2 : ℕ) : Bool :=
  decide (robEdgeNat (robR (robOfNat n1)) = robEdgeNat (robL (robOfNat n2)))

def robMatchVB (n1 n2 : ℕ) : Bool :=
  decide (robEdgeNat (robT (robOfNat n1)) = robEdgeNat (robB (robOfNat n2)))

private theorem robMatchHB_iff (n1 n2 : ℕ) :
    robMatchHB n1 n2 = true ↔ robR (robOfNat n1) = robL (robOfNat n2) := by
  simp only [robMatchHB, decide_eq_true_eq]
  exact ⟨robEdgeNat_injective, congrArg robEdgeNat⟩

private theorem robMatchVB_iff (n1 n2 : ℕ) :
    robMatchVB n1 n2 = true ↔ robT (robOfNat n1) = robB (robOfNat n2) := by
  simp only [robMatchVB, decide_eq_true_eq]
  exact ⟨robEdgeNat_injective, congrArg robEdgeNat⟩

/-! Mixed-radix encoding of `TileData` into `ℕ < numTiles M`. -/

structure TileData where
  robIdx : ℕ
  px : ℕ
  py : ℕ
  obsU : Bool
  obsD : Bool
  obsR : Bool
  obsL : Bool
  vSym : ℕ
  vHead : ℕ
  hL : ℕ
  hR : ℕ
  initCnt : ℕ
  deriving DecidableEq

def obsPack (u d r l : Bool) : ℕ :=
  (if u then 1 else 0) + (if d then 2 else 0) + (if r then 4 else 0) + (if l then 8 else 0)

def numTiles (M : OneWayTM) : ℕ :=
  80 * 4 * 4 * 16 * 5 * (M.2.1 + 1) * (2 * M.2.1 + 1) * (2 * M.2.1 + 1) * (M.1 + 2)

private theorem numTiles_pos (M : OneWayTM) : 0 < numTiles M := by
  unfold numTiles
  exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos
    (by decide : 0 < 80 * 4 * 4 * 16 * 5) (Nat.succ_pos _))
    (Nat.succ_pos _)) (Nat.succ_pos _)) (Nat.succ_pos _)

def encodeTile (M : OneWayTM) (d : TileData) : ℕ :=
  let qB := M.2.1 + 1
  let hB := 2 * M.2.1 + 1
  let o := obsPack d.obsU d.obsD d.obsR d.obsL
  d.robIdx + 80 * (d.px + 4 * (d.py + 4 * (o + 16 * (d.vSym + 5 *
    (d.vHead + qB * (d.hL + hB * (d.hR + hB * d.initCnt)))))))

def decodeTile (M : OneWayTM) (n : ℕ) : TileData :=
  let qB := M.2.1 + 1
  let hB := 2 * M.2.1 + 1
  let robIdx := n % 80
  let n1 := n / 80
  let px := n1 % 4
  let n2 := n1 / 4
  let py := n2 % 4
  let n3 := n2 / 4
  let o := n3 % 16
  let n4 := n3 / 16
  let vSym := n4 % 5
  let n5 := n4 / 5
  let vHead := n5 % qB
  let n6 := n5 / qB
  let hL := n6 % hB
  let n7 := n6 / hB
  let hR := n7 % hB
  let initCnt := n7 / hB
  { robIdx := robIdx
    px := px
    py := py
    obsU := decide (o % 2 = 1)
    obsD := decide ((o / 2) % 2 = 1)
    obsR := decide ((o / 4) % 2 = 1)
    obsL := decide ((o / 8) % 2 = 1)
    vSym := vSym
    vHead := vHead
    hL := hL
    hR := hR
    initCnt := initCnt }

def TileInRange (M : OneWayTM) (d : TileData) : Prop :=
  d.robIdx < 80 ∧ d.px < 4 ∧ d.py < 4 ∧ d.vSym < 5 ∧
    d.vHead < M.2.1 + 1 ∧ d.hL < 2 * M.2.1 + 1 ∧ d.hR < 2 * M.2.1 + 1 ∧ d.initCnt < M.1 + 2

private theorem obsPack_lt (u d r l : Bool) : obsPack u d r l < 16 := by
  cases u <;> cases d <;> cases r <;> cases l <;> decide

private theorem obsPack_unpack (u d r l : Bool) :
    decide (obsPack u d r l % 2 = 1) = u ∧
    decide ((obsPack u d r l / 2) % 2 = 1) = d ∧
    decide ((obsPack u d r l / 4) % 2 = 1) = r ∧
    decide ((obsPack u d r l / 8) % 2 = 1) = l := by
  cases u <;> cases d <;> cases r <;> cases l <;> decide

private theorem mix_lt {a b x y : ℕ} (hx : x < a) (hy : y < b) : x + a * y < a * b := by
  have h1 : y + 1 ≤ b := hy
  have h2 : a + a * y = a * (y + 1) := by rw [Nat.mul_succ, Nat.add_comm]
  calc x + a * y < a + a * y := Nat.add_lt_add_right hx (a * y)
    _ = a * (y + 1) := h2
    _ ≤ a * b := Nat.mul_le_mul_left a h1

private theorem encodeTile_lt (M : OneWayTM) (d : TileData) (hr : TileInRange M d) :
    encodeTile M d < numTiles M := by
  rcases hr with ⟨h0, h1, h2, h4, h5, h6, h7, h8⟩
  have h3 : obsPack d.obsU d.obsD d.obsR d.obsL < 16 := obsPack_lt _ _ _ _
  unfold encodeTile numTiles
  dsimp only
  have s8 := mix_lt h7 h8
  have s7 := mix_lt h6 s8
  have s6 := mix_lt h5 s7
  have s5 := mix_lt h4 s6
  have s4 := mix_lt h3 s5
  have s3 := mix_lt h2 s4
  have s2 := mix_lt h1 s3
  have s1 := mix_lt h0 s2
  simpa only [Nat.mul_assoc] using s1

private theorem decodeTile_inRange (M : OneWayTM) (n : ℕ) (hn : n < numTiles M) :
    TileInRange M (decodeTile M n) := by
  unfold decodeTile TileInRange numTiles at *
  dsimp only at *
  have hq : 0 < M.2.1 + 1 := Nat.succ_pos _
  have hh : 0 < 2 * M.2.1 + 1 := Nat.succ_pos _
  refine ⟨Nat.mod_lt _ (by omega), Nat.mod_lt _ (by omega), Nat.mod_lt _ (by omega),
    Nat.mod_lt _ (by omega), Nat.mod_lt _ hq, Nat.mod_lt _ hh, Nat.mod_lt _ hh, ?_⟩
  have hdiv : n / 80 / 4 / 4 / 16 / 5 / (M.2.1 + 1) / (2 * M.2.1 + 1) / (2 * M.2.1 + 1) =
      n / (80 * 4 * 4 * 16 * 5 * (M.2.1 + 1) * (2 * M.2.1 + 1) * (2 * M.2.1 + 1)) := by
    simp only [Nat.div_div_eq_div_mul, Nat.mul_assoc]
  rw [hdiv]
  exact Nat.div_lt_of_lt_mul hn

private theorem decodeTile_encodeTile (M : OneWayTM) (d : TileData) (hr : TileInRange M d) :
    decodeTile M (encodeTile M d) = d := by
  rcases hr with ⟨h0, h1, h2, h4, h5, h6, h7, _⟩
  have h3 : obsPack d.obsU d.obsD d.obsR d.obsL < 16 := obsPack_lt _ _ _ _
  have hu := obsPack_unpack d.obsU d.obsD d.obsR d.obsL
  have hq : 0 < M.2.1 + 1 := Nat.succ_pos _
  have hh : 0 < 2 * M.2.1 + 1 := Nat.succ_pos _
  have h80 : 0 < 80 := by omega
  have h4p : 0 < 4 := by omega
  have h16 : 0 < 16 := by omega
  have h5p : 0 < 5 := by omega
  rcases d with ⟨robIdx, px, py, obsU, obsD, obsR, obsL, vSym, vHead, hL, hR, initCnt⟩
  unfold decodeTile encodeTile
  dsimp only at *
  simp only [Nat.add_mul_mod_self_left,
    Nat.add_mul_div_left _ _ h80,
    Nat.add_mul_div_left _ _ h4p,
    Nat.add_mul_div_left _ _ h16,
    Nat.add_mul_div_left _ _ h5p,
    Nat.add_mul_div_left _ _ hq,
    Nat.add_mul_div_left _ _ hh,
    Nat.mod_eq_of_lt h0, Nat.div_eq_of_lt h0,
    Nat.mod_eq_of_lt h1, Nat.div_eq_of_lt h1,
    Nat.mod_eq_of_lt h2, Nat.div_eq_of_lt h2,
    Nat.mod_eq_of_lt h3, Nat.div_eq_of_lt h3,
    Nat.mod_eq_of_lt h4, Nat.div_eq_of_lt h4,
    Nat.mod_eq_of_lt h5, Nat.div_eq_of_lt h5,
    Nat.mod_eq_of_lt h6, Nat.div_eq_of_lt h6,
    Nat.mod_eq_of_lt h7, Nat.div_eq_of_lt h7,
    Nat.zero_add, hu.1, hu.2.1, hu.2.2.1, hu.2.2.2]

/-! Local validity and horizontal/vertical matching predicates on `TileData`. -/

def obsColD (d : TileData) : Bool := d.obsU || d.obsD
def obsRowD (d : TileData) : Bool := d.obsR || d.obsL
def isFreeD (d : TileData) : Bool :=
  (!isGreenBorder (robOfNat d.robIdx)) && (!obsColD d) && (!obsRowD d)
def isHWireD (d : TileData) : Bool :=
  (!isGreenBorder (robOfNat d.robIdx)) && obsColD d && (!obsRowD d)
def isRowActiveD (d : TileData) : Bool :=
  (!isGreenBorder (robOfNat d.robIdx)) && (!obsRowD d)
def isColActiveD (d : TileData) : Bool :=
  (!isGreenBorder (robOfNat d.robIdx)) && (!obsColD d)

def vTopD (M : OneWayTM) (d : TileData) : ℕ × ℕ :=
  let Q := M.2.1
  if isFreeD d then
    if d.vHead < Q then
      ((tmLookup M d.vHead d.vSym).2.1, Q)
    else if Q ≤ d.hL ∧ d.hL < 2 * Q then
      (d.vSym, d.hL - Q)
    else if d.hR < Q then
      (d.vSym, d.hR)
    else
      (d.vSym, Q)
  else
    (d.vSym, d.vHead)

def tileValidD (M : OneWayTM) (d : TileData) : Bool :=
  let Q := M.2.1
  let r := robOfNat d.robIdx
  let parityOk :=
    if d.px % 2 = 0 ∧ d.py % 2 = 0 then
      decide (d.robIdx = natOfRob (.cross (decide (d.px = 0)) (decide (d.py = 0)) false))
    else true
  let tmOk :=
    if isFreeD d then
      if d.vHead < Q then
        let tr := tmLookup M d.vHead d.vSym
        decide (tr.1 < Q) &&
        (if tr.2.2 then
          decide (d.hL = 2 * Q) && decide (d.hR = Q + tr.1)
        else
          decide (d.hL = tr.1) && decide (d.hR = 2 * Q))
      else
        decide (Q ≤ d.hL) &&
        decide (¬ (Q ≤ d.hR ∧ d.hR < 2 * Q)) &&
        decide (d.hL = 2 * Q ∨ d.hR = 2 * Q)
    else if isHWireD d then
      decide (d.hR = d.hL)
    else true
  let _ := r
  parityOk && tmOk

def matchHD (M : OneWayTM) (dL dR : TileData) : Bool :=
  let R := M.1
  let Q := M.2.1
  let rL := robOfNat dL.robIdx
  let rR := robOfNat dR.robIdx
  let robOk := robMatchHB dL.robIdx dR.robIdx
  let parOk := decide (dR.px = (dL.px + 1) % 4) && decide (dR.py = dL.py)
  let wantOR := if greenLeft rL then false else if greenRight rL then true else dL.obsR
  let wantOL := if greenRight rR then false else if greenLeft rR then true else dR.obsL
  let obsOk := (dR.obsR == wantOR) && (dL.obsL == wantOL)
  let rowOk :=
    if isRowActiveD dR then
      if greenLeft rL then
        decide (dR.hL = 2 * Q) && decide (dR.initCnt = 0)
      else if isRowActiveD dL then
        let wantIC := if isFreeD dL then min (dL.initCnt + 1) (R + 1) else dL.initCnt
        decide (dL.hR = dR.hL) && decide (dR.initCnt = wantIC)
      else true
    else true
  let rightEdgeOk :=
    if isRowActiveD dL && greenRight rR then decide (Q ≤ dL.hR) else true
  robOk && parOk && obsOk && rowOk && rightEdgeOk

def matchVD (M : OneWayTM) (dB dT : TileData) : Bool :=
  let R := M.1
  let Q := M.2.1
  let rB := robOfNat dB.robIdx
  let rT := robOfNat dT.robIdx
  let robOk := robMatchVB dB.robIdx dT.robIdx
  let parOk := decide (dT.px = dB.px) && decide (dT.py = (dB.py + 1) % 4)
  let wantOU := if greenBot rB then false else if greenTop rB then true else dB.obsU
  let wantOD := if greenTop rT then false else if greenBot rT then true else dT.obsD
  let obsOk := (dT.obsU == wantOU) && (dB.obsD == wantOD)
  let colOk :=
    if isColActiveD dT then
      if greenBot rB && isFreeD dT then
        let wantSym := if dT.initCnt = 0 then 1 else if dT.initCnt ≤ R then 2 else 0
        let wantHd := if dT.initCnt = 0 then 0 else Q
        decide (dT.vSym = wantSym) && decide (dT.vHead = wantHd)
      else if isColActiveD dB then
        let vt := vTopD M dB
        decide (dT.vSym = vt.1) && decide (dT.vHead = vt.2)
      else true
    else true
  robOk && parOk && obsOk && colOk

def pairOkH (M : OneWayTM) (t1 t2 : ℕ) : Bool :=
  let d1 := decodeTile M t1
  let d2 := decodeTile M t2
  tileValidD M d1 && tileValidD M d2 && matchHD M d1 d2

def pairOkV (M : OneWayTM) (t1 t2 : ℕ) : Bool :=
  let d1 := decodeTile M t1
  let d2 := decodeTile M t2
  tileValidD M d1 && tileValidD M d2 && matchVD M d1 d2

def allPairsFilter (N : ℕ) (p : ℕ → ℕ → Bool) : List (ℕ × ℕ) :=
  ((List.range N).map (fun t1 => (List.range N).map (fun t2 => (t1, t2)))).flatten.filter
    (fun pr => p pr.1 pr.2)

private theorem mem_allPairsFilter {N : ℕ} {p : ℕ → ℕ → Bool} {t1 t2 : ℕ} :
    (t1, t2) ∈ allPairsFilter N p ↔ t1 < N ∧ t2 < N ∧ p t1 t2 = true := by
  simp only [allPairsFilter, List.mem_filter, List.mem_flatten]
  constructor
  · rintro ⟨⟨l, hl, hmem⟩, hp⟩
    rw [List.mem_map] at hl
    rcases hl with ⟨a, ha, rfl⟩
    rw [List.mem_range] at ha
    rw [List.mem_map] at hmem
    rcases hmem with ⟨b, hb, hpair⟩
    rw [List.mem_range] at hb
    rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
    exact ⟨ha, hb, hp⟩
  · rintro ⟨h1, h2, hp⟩
    refine ⟨⟨(List.range N).map (fun t2 => (t1, t2)), ?_, ?_⟩, hp⟩
    · exact List.mem_map.2 ⟨t1, List.mem_range.2 h1, rfl⟩
    · exact List.mem_map.2 ⟨t2, List.mem_range.2 h2, rfl⟩

def tmToDomino (M : OneWayTM) : Domino :=
  let N := numTiles M
  (N, allPairsFilter N (pairOkH M), allPairsFilter N (pairOkV M))

/-! #### Primitivity of `tmToDomino` -/

private theorem primrec_decide {α : Type*} [Primcodable α] {p : α → Prop} [DecidablePred p]
    (hp : PrimrecPred p) : Primrec fun a => decide (p a) := by
  have h : Primrec fun a => if p a then true else false :=
    Primrec.ite hp (Primrec.const true) (Primrec.const false)
  exact h.of_eq fun a => by by_cases ha : p a <;> simp [ha]

private theorem primrec_cond {α β : Type*} [Primcodable α] [Primcodable β]
    {c : α → Bool} {f g : α → β}
    (hc : Primrec c) (hf : Primrec f) (hg : Primrec g) :
    Primrec fun a => if c a then f a else g a :=
  Primrec.ite (PrimrecRel.comp Primrec.eq hc (Primrec.const true)) hf hg

private theorem primrec_of_const_bound {f : ℕ → ℕ} (B : ℕ)
    (hf : ∀ n, B ≤ n → f n = f B) : Primrec f := by
  induction B generalizing f with
  | zero =>
      exact (Primrec.const (f 0)).of_eq fun n => (hf n (Nat.zero_le n)).symm
  | succ k ih =>
      let g : ℕ → ℕ := fun n => if n ≤ k then f n else f k
      have hg : Primrec g := ih (fun n hn => by
        by_cases h : n ≤ k
        · have : n = k := Nat.le_antisymm h hn
          subst this; simp [g]
        · simp [g, h])
      have hite : Primrec fun n => if n = k then f k else if k + 1 ≤ n then f (k + 1) else g n :=
        Primrec.ite (PrimrecRel.comp Primrec.eq Primrec.id (Primrec.const k))
          (Primrec.const (f k))
          (Primrec.ite (PrimrecRel.comp Primrec.nat_le (Primrec.const (k + 1)) Primrec.id)
            (Primrec.const (f (k + 1))) hg)
      refine hite.of_eq fun n => ?_
      by_cases h1 : n = k
      · subst h1; simp
      · by_cases h2 : k + 1 ≤ n
        · simp [h1, h2, hf n h2]
        · have hlt : n ≤ k := by omega
          simp [h1, h2, g, hlt]

private theorem primrec_bool_of_const_bound {f : ℕ → Bool} (B : ℕ)
    (hf : ∀ n, B ≤ n → f n = f B) : Primrec f := by
  have hnat : Primrec fun n => if f n then 1 else 0 :=
    primrec_of_const_bound B (fun n hn => by rw [hf n hn])
  have hdec : Primrec fun n => decide ((if f n then 1 else 0) = 1) :=
    primrec_decide (PrimrecRel.comp Primrec.eq hnat (Primrec.const 1))
  refine hdec.of_eq fun n => ?_
  cases f n <;> rfl

private theorem primrec_rob_fn_nat (g : RobTile → ℕ) : Primrec fun n => g (robOfNat n) :=
  primrec_of_const_bound 80 (fun n hn => by rw [robOfNat_ge hn, robOfNat_ge (le_refl 80)])

private theorem primrec_rob_fn_bool (g : RobTile → Bool) : Primrec fun n => g (robOfNat n) :=
  primrec_bool_of_const_bound 80 (fun n hn => by rw [robOfNat_ge hn, robOfNat_ge (le_refl 80)])

private theorem primrec_bool_not : Primrec Bool.not := by
  have h : Primrec fun b : Bool => if b then false else true :=
    primrec_cond Primrec.id (Primrec.const false) (Primrec.const true)
  exact h.of_eq fun b => by cases b <;> rfl

private theorem primrec_bool_and : Primrec₂ (· && ·) := by
  have h : Primrec fun p : Bool × Bool => if p.1 then p.2 else false :=
    primrec_cond Primrec.fst Primrec.snd (Primrec.const false)
  exact Primrec₂.mk <| h.of_eq fun p => by cases p.1 <;> rfl

private theorem primrec_bool_or : Primrec₂ (· || ·) := by
  have h : Primrec fun p : Bool × Bool => if p.1 then true else p.2 :=
    primrec_cond Primrec.fst (Primrec.const true) Primrec.snd
  exact Primrec₂.mk <| h.of_eq fun p => by cases p.1 <;> rfl

private theorem primrec_bool_beq : Primrec₂ fun (a b : Bool) => (a == b) := by
  have h : Primrec fun p : Bool × Bool => if p.1 then p.2 else !p.2 :=
    primrec_cond Primrec.fst Primrec.snd (primrec_bool_not.comp Primrec.snd)
  exact Primrec₂.mk <| h.of_eq fun p => by cases p.1 <;> cases p.2 <;> rfl

private theorem primrec_tmLookup :
    Primrec fun p : OneWayTM × ℕ × ℕ => tmLookup p.1 p.2.1 p.2.2 := by
  have hTbl : Primrec fun p : OneWayTM × ℕ × ℕ => p.1.2.2 :=
    Primrec.snd.comp (Primrec.snd.comp Primrec.fst)
  have hIdx : Primrec fun p : OneWayTM × ℕ × ℕ => 5 * p.2.1 + p.2.2 :=
    Primrec.nat_add.comp
      (Primrec.nat_mul.comp (Primrec.const 5) (Primrec.fst.comp Primrec.snd))
      (Primrec.snd.comp Primrec.snd)
  have hGet : Primrec fun p : OneWayTM × ℕ × ℕ => p.1.2.2[5 * p.2.1 + p.2.2]? :=
    Primrec.list_getElem?.comp hTbl hIdx
  have hDef : Primrec fun p : OneWayTM × ℕ × ℕ => (p.2.1, p.2.2, true) :=
    (Primrec.fst.comp Primrec.snd).pair
      ((Primrec.snd.comp Primrec.snd).pair (Primrec.const true))
  have hRes := Primrec.option_casesOn hGet hDef Primrec₂.right
  refine hRes.of_eq fun p => ?_
  unfold tmLookup
  cases p.1.2.2[5 * p.2.1 + p.2.2]? <;> rfl

private theorem primrec_numTiles : Primrec numTiles := by
  have hR : Primrec fun M : OneWayTM => M.1 := Primrec.fst
  have hQ : Primrec fun M : OneWayTM => M.2.1 := Primrec.fst.comp Primrec.snd
  have hQ1 : Primrec fun M : OneWayTM => M.2.1 + 1 := Primrec.succ.comp hQ
  have hH : Primrec fun M : OneWayTM => 2 * M.2.1 + 1 :=
    Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 2) hQ)
  have hR2 : Primrec fun M : OneWayTM => M.1 + 2 :=
    Primrec.nat_add.comp hR (Primrec.const 2)
  have h1 := Primrec.nat_mul.comp (Primrec.const (80 * 4 * 4 * 16 * 5)) hQ1
  have h2 := Primrec.nat_mul.comp h1 hH
  have h3 := Primrec.nat_mul.comp h2 hH
  exact Primrec.nat_mul.comp h3 hR2

/-! Projection primitives for `decodeTile M n`. -/
private theorem primrec_dec_fields :
    (Primrec fun p : OneWayTM × ℕ => (decodeTile p.1 p.2).robIdx) ∧
    (Primrec fun p : OneWayTM × ℕ => (decodeTile p.1 p.2).px) ∧
    (Primrec fun p : OneWayTM × ℕ => (decodeTile p.1 p.2).py) ∧
    (Primrec fun p : OneWayTM × ℕ => (decodeTile p.1 p.2).obsU) ∧
    (Primrec fun p : OneWayTM × ℕ => (decodeTile p.1 p.2).obsD) ∧
    (Primrec fun p : OneWayTM × ℕ => (decodeTile p.1 p.2).obsR) ∧
    (Primrec fun p : OneWayTM × ℕ => (decodeTile p.1 p.2).obsL) ∧
    (Primrec fun p : OneWayTM × ℕ => (decodeTile p.1 p.2).vSym) ∧
    (Primrec fun p : OneWayTM × ℕ => (decodeTile p.1 p.2).vHead) ∧
    (Primrec fun p : OneWayTM × ℕ => (decodeTile p.1 p.2).hL) ∧
    (Primrec fun p : OneWayTM × ℕ => (decodeTile p.1 p.2).hR) ∧
    (Primrec fun p : OneWayTM × ℕ => (decodeTile p.1 p.2).initCnt) := by
  have hM : Primrec fun p : OneWayTM × ℕ => p.1 := Primrec.fst
  have hn : Primrec fun p : OneWayTM × ℕ => p.2 := Primrec.snd
  have hQ : Primrec fun p : OneWayTM × ℕ => p.1.2.1 := Primrec.fst.comp (Primrec.snd.comp hM)
  have hqB : Primrec fun p : OneWayTM × ℕ => p.1.2.1 + 1 := Primrec.succ.comp hQ
  have hhB : Primrec fun p : OneWayTM × ℕ => 2 * p.1.2.1 + 1 :=
    Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 2) hQ)
  have hn1 := Primrec.nat_div.comp hn (Primrec.const 80)
  have hn2 := Primrec.nat_div.comp hn1 (Primrec.const 4)
  have hn3 := Primrec.nat_div.comp hn2 (Primrec.const 4)
  have ho := Primrec.nat_mod.comp hn3 (Primrec.const 16)
  have hn4 := Primrec.nat_div.comp hn3 (Primrec.const 16)
  have hn5 := Primrec.nat_div.comp hn4 (Primrec.const 5)
  have hn6 := Primrec.nat_div.comp hn5 hqB
  have hn7 := Primrec.nat_div.comp hn6 hhB
  refine ⟨Primrec.nat_mod.comp hn (Primrec.const 80),
    Primrec.nat_mod.comp hn1 (Primrec.const 4),
    Primrec.nat_mod.comp hn2 (Primrec.const 4),
    primrec_decide (PrimrecRel.comp Primrec.eq (Primrec.nat_mod.comp ho (Primrec.const 2)) (Primrec.const 1)),
    primrec_decide (PrimrecRel.comp Primrec.eq
      (Primrec.nat_mod.comp (Primrec.nat_div.comp ho (Primrec.const 2)) (Primrec.const 2))
      (Primrec.const 1)),
    primrec_decide (PrimrecRel.comp Primrec.eq
      (Primrec.nat_mod.comp (Primrec.nat_div.comp ho (Primrec.const 4)) (Primrec.const 2))
      (Primrec.const 1)),
    primrec_decide (PrimrecRel.comp Primrec.eq
      (Primrec.nat_mod.comp (Primrec.nat_div.comp ho (Primrec.const 8)) (Primrec.const 2))
      (Primrec.const 1)),
    Primrec.nat_mod.comp hn4 (Primrec.const 5),
    Primrec.nat_mod.comp hn5 hqB,
    Primrec.nat_mod.comp hn6 hhB,
    Primrec.nat_mod.comp hn7 hhB,
    Primrec.nat_div.comp hn7 hhB⟩

private theorem primrec_tileValidD :
    Primrec fun p : OneWayTM × ℕ => tileValidD p.1 (decodeTile p.1 p.2) := by
  rcases primrec_dec_fields with ⟨hRob, hPx, hPy, hOU, hOD, hOR, hOL, hVS, hVH, hHL, hHR, _⟩
  have hQ : Primrec fun p : OneWayTM × ℕ => p.1.2.1 :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  have h2Q : Primrec fun p : OneWayTM × ℕ => 2 * p.1.2.1 :=
    Primrec.nat_mul.comp (Primrec.const 2) hQ
  have hObsC : Primrec fun p : OneWayTM × ℕ => obsColD (decodeTile p.1 p.2) :=
    primrec_bool_or.comp hOU hOD
  have hObsR : Primrec fun p : OneWayTM × ℕ => obsRowD (decodeTile p.1 p.2) :=
    primrec_bool_or.comp hOR hOL
  have hGB : Primrec fun p : OneWayTM × ℕ => isGreenBorder (robOfNat (decodeTile p.1 p.2).robIdx) :=
    (primrec_rob_fn_bool isGreenBorder).comp hRob
  have hFree : Primrec fun p : OneWayTM × ℕ => isFreeD (decodeTile p.1 p.2) :=
    primrec_bool_and.comp
      (primrec_bool_and.comp (primrec_bool_not.comp hGB) (primrec_bool_not.comp hObsC))
      (primrec_bool_not.comp hObsR)
  have hHW : Primrec fun p : OneWayTM × ℕ => isHWireD (decodeTile p.1 p.2) :=
    primrec_bool_and.comp
      (primrec_bool_and.comp (primrec_bool_not.comp hGB) hObsC)
      (primrec_bool_not.comp hObsR)
  have hParCond : PrimrecPred fun p : OneWayTM × ℕ =>
      (decodeTile p.1 p.2).px % 2 = 0 ∧ (decodeTile p.1 p.2).py % 2 = 0 :=
    (PrimrecRel.comp Primrec.eq (Primrec.nat_mod.comp hPx (Primrec.const 2)) (Primrec.const 0)).and
      (PrimrecRel.comp Primrec.eq (Primrec.nat_mod.comp hPy (Primrec.const 2)) (Primrec.const 0))
  have hTargetRob : Primrec fun p : OneWayTM × ℕ =>
      natOfRob (.cross (decide ((decodeTile p.1 p.2).px = 0))
                       (decide ((decodeTile p.1 p.2).py = 0)) false) := by
    have hdx := PrimrecRel.comp Primrec.eq hPx (Primrec.const 0)
    have hdy := PrimrecRel.comp Primrec.eq hPy (Primrec.const 0)
    have h4 := Primrec.ite hdx (Primrec.const 4) (Primrec.const 0)
    have h2 := Primrec.ite hdy (Primrec.const 2) (Primrec.const 0)
    exact (Primrec.nat_add.comp h4 h2).of_eq fun p => by
      simp [natOfRob]
  have hParOk : Primrec fun p : OneWayTM × ℕ =>
      if (decodeTile p.1 p.2).px % 2 = 0 ∧ (decodeTile p.1 p.2).py % 2 = 0 then
        decide ((decodeTile p.1 p.2).robIdx =
          natOfRob (.cross (decide ((decodeTile p.1 p.2).px = 0))
                           (decide ((decodeTile p.1 p.2).py = 0)) false))
      else true :=
    Primrec.ite hParCond
      (primrec_decide (PrimrecRel.comp Primrec.eq hRob hTargetRob))
      (Primrec.const true)
  have hTr : Primrec fun p : OneWayTM × ℕ =>
      tmLookup p.1 (decodeTile p.1 p.2).vHead (decodeTile p.1 p.2).vSym :=
    primrec_tmLookup.comp (Primrec.fst.pair (hVH.pair hVS))
  have hTrQ : Primrec fun p : OneWayTM × ℕ =>
      (tmLookup p.1 (decodeTile p.1 p.2).vHead (decodeTile p.1 p.2).vSym).1 :=
    Primrec.fst.comp hTr
  have hTrDir : Primrec fun p : OneWayTM × ℕ =>
      (tmLookup p.1 (decodeTile p.1 p.2).vHead (decodeTile p.1 p.2).vSym).2.2 :=
    Primrec.snd.comp (Primrec.snd.comp hTr)
  have hHeadCase : Primrec fun p : OneWayTM × ℕ =>
      let tr := tmLookup p.1 (decodeTile p.1 p.2).vHead (decodeTile p.1 p.2).vSym
      decide (tr.1 < p.1.2.1) &&
      (if tr.2.2 then
        decide ((decodeTile p.1 p.2).hL = 2 * p.1.2.1) &&
          decide ((decodeTile p.1 p.2).hR = p.1.2.1 + tr.1)
      else
        decide ((decodeTile p.1 p.2).hL = tr.1) &&
          decide ((decodeTile p.1 p.2).hR = 2 * p.1.2.1)) :=
    primrec_bool_and.comp
      (primrec_decide (PrimrecRel.comp Primrec.nat_lt hTrQ hQ))
      (primrec_cond hTrDir
        (primrec_bool_and.comp
          (primrec_decide (PrimrecRel.comp Primrec.eq hHL h2Q))
          (primrec_decide (PrimrecRel.comp Primrec.eq hHR (Primrec.nat_add.comp hQ hTrQ))))
        (primrec_bool_and.comp
          (primrec_decide (PrimrecRel.comp Primrec.eq hHL hTrQ))
          (primrec_decide (PrimrecRel.comp Primrec.eq hHR h2Q))))
  have hNoHeadCase : Primrec fun p : OneWayTM × ℕ =>
      decide (p.1.2.1 ≤ (decodeTile p.1 p.2).hL) &&
      decide (¬ (p.1.2.1 ≤ (decodeTile p.1 p.2).hR ∧ (decodeTile p.1 p.2).hR < 2 * p.1.2.1)) &&
      decide ((decodeTile p.1 p.2).hL = 2 * p.1.2.1 ∨ (decodeTile p.1 p.2).hR = 2 * p.1.2.1) := by
    have p1 := primrec_decide (PrimrecRel.comp Primrec.nat_le hQ hHL)
    have p2 := primrec_decide (PrimrecPred.not
      ((PrimrecRel.comp Primrec.nat_le hQ hHR).and (PrimrecRel.comp Primrec.nat_lt hHR h2Q)))
    have p3 := primrec_decide
      ((PrimrecRel.comp Primrec.eq hHL h2Q).or (PrimrecRel.comp Primrec.eq hHR h2Q))
    exact primrec_bool_and.comp (primrec_bool_and.comp p1 p2) p3
  have hTmOk :=
    primrec_cond hFree
      (Primrec.ite (PrimrecRel.comp Primrec.nat_lt hVH hQ) hHeadCase hNoHeadCase)
      (primrec_cond hHW (primrec_decide (PrimrecRel.comp Primrec.eq hHR hHL)) (Primrec.const true))
  exact (primrec_bool_and.comp hParOk hTmOk).of_eq fun p => by
    unfold tileValidD; rfl

private theorem primrec_matchHD :
    Primrec fun p : OneWayTM × ℕ × ℕ =>
      matchHD p.1 (decodeTile p.1 p.2.1) (decodeTile p.1 p.2.2) := by
  have hLMap : Primrec fun p : OneWayTM × ℕ × ℕ => (p.1, p.2.1) :=
    Primrec.fst.pair (Primrec.fst.comp Primrec.snd)
  have hRMap : Primrec fun p : OneWayTM × ℕ × ℕ => (p.1, p.2.2) :=
    Primrec.fst.pair (Primrec.snd.comp Primrec.snd)
  rcases primrec_dec_fields with ⟨fRob, fPx, fPy, fOU, fOD, fOR, fOL, _, _, fHL, fHR, fIC⟩
  have hRobL := fRob.comp hLMap; have hRobR := fRob.comp hRMap
  have hPxL := fPx.comp hLMap; have hPxR := fPx.comp hRMap
  have hPyL := fPy.comp hLMap; have hPyR := fPy.comp hRMap
  have hOUL := fOU.comp hLMap; have hODL := fOD.comp hLMap
  have hORL := fOR.comp hLMap; have hORR := fOR.comp hRMap
  have hOLL := fOL.comp hLMap; have hOLR := fOL.comp hRMap
  have hHRL := fHR.comp hLMap; have hHLR := fHL.comp hRMap
  have hICL := fIC.comp hLMap; have hICR := fIC.comp hRMap
  have hR : Primrec fun p : OneWayTM × ℕ × ℕ => p.1.1 := Primrec.fst.comp Primrec.fst
  have hQ : Primrec fun p : OneWayTM × ℕ × ℕ => p.1.2.1 :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  have h2Q := Primrec.nat_mul.comp (Primrec.const 2) hQ
  have hR1 := Primrec.succ.comp hR
  have hRobOk : Primrec fun p : OneWayTM × ℕ × ℕ =>
      robMatchHB (decodeTile p.1 p.2.1).robIdx (decodeTile p.1 p.2.2).robIdx :=
    primrec_decide (PrimrecRel.comp Primrec.eq
      ((primrec_rob_fn_nat (fun r => robEdgeNat (robR r))).comp hRobL)
      ((primrec_rob_fn_nat (fun r => robEdgeNat (robL r))).comp hRobR))
  have hParOk := primrec_bool_and.comp
    (primrec_decide (PrimrecRel.comp Primrec.eq hPxR
      (Primrec.nat_mod.comp (Primrec.succ.comp hPxL) (Primrec.const 4))))
    (primrec_decide (PrimrecRel.comp Primrec.eq hPyR hPyL))
  have hGLL := (primrec_rob_fn_bool greenLeft).comp hRobL
  have hGRL := (primrec_rob_fn_bool greenRight).comp hRobL
  have hGLR := (primrec_rob_fn_bool greenLeft).comp hRobR
  have hGRR := (primrec_rob_fn_bool greenRight).comp hRobR
  have hWantOR := primrec_cond hGLL (Primrec.const false)
    (primrec_cond hGRL (Primrec.const true) hORL)
  have hWantOL := primrec_cond hGRR (Primrec.const false)
    (primrec_cond hGLR (Primrec.const true) hOLR)
  have hObsOk := primrec_bool_and.comp
    (primrec_bool_beq.comp hORR hWantOR)
    (primrec_bool_beq.comp hOLL hWantOL)
  have hGBL := (primrec_rob_fn_bool isGreenBorder).comp hRobL
  have hGBR := (primrec_rob_fn_bool isGreenBorder).comp hRobR
  have hObsRL := primrec_bool_or.comp hORL hOLL
  have hObsRR := primrec_bool_or.comp hORR hOLR
  have hObsCL := primrec_bool_or.comp hOUL hODL
  have hRAL := primrec_bool_and.comp (primrec_bool_not.comp hGBL) (primrec_bool_not.comp hObsRL)
  have hRAR := primrec_bool_and.comp (primrec_bool_not.comp hGBR) (primrec_bool_not.comp hObsRR)
  have hFreeL := primrec_bool_and.comp
    (primrec_bool_and.comp (primrec_bool_not.comp hGBL) (primrec_bool_not.comp hObsCL))
    (primrec_bool_not.comp hObsRL)
  have hMinIC := Primrec.nat_min.comp (Primrec.succ.comp hICL) hR1
  have hWantIC := primrec_cond hFreeL hMinIC hICL
  have hRowOk := primrec_cond hRAR
    (primrec_cond hGLL
      (primrec_bool_and.comp (primrec_decide (PrimrecRel.comp Primrec.eq hHLR h2Q))
        (primrec_decide (PrimrecRel.comp Primrec.eq hICR (Primrec.const 0))))
      (primrec_cond hRAL
        (primrec_bool_and.comp (primrec_decide (PrimrecRel.comp Primrec.eq hHRL hHLR))
          (primrec_decide (PrimrecRel.comp Primrec.eq hICR hWantIC)))
        (Primrec.const true)))
    (Primrec.const true)
  have hRightOk := primrec_cond (primrec_bool_and.comp hRAL hGRR)
    (primrec_decide (PrimrecRel.comp Primrec.nat_le hQ hHRL)) (Primrec.const true)
  exact (primrec_bool_and.comp
    (primrec_bool_and.comp
      (primrec_bool_and.comp (primrec_bool_and.comp hRobOk hParOk) hObsOk) hRowOk)
    hRightOk).of_eq fun p => by
      unfold matchHD isRowActiveD isFreeD obsColD obsRowD robMatchHB; rfl

private theorem primrec_vTopD :
    Primrec fun p : OneWayTM × ℕ => vTopD p.1 (decodeTile p.1 p.2) := by
  rcases primrec_dec_fields with ⟨hRob, _, _, hOU, hOD, hOR, hOL, hVS, hVH, hHL, hHR, _⟩
  have hQ : Primrec fun p : OneWayTM × ℕ => p.1.2.1 :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  have h2Q := Primrec.nat_mul.comp (Primrec.const 2) hQ
  have hGB := (primrec_rob_fn_bool isGreenBorder).comp hRob
  have hFree := primrec_bool_and.comp
    (primrec_bool_and.comp (primrec_bool_not.comp hGB)
      (primrec_bool_not.comp (primrec_bool_or.comp hOU hOD)))
    (primrec_bool_not.comp (primrec_bool_or.comp hOR hOL))
  have hTrW : Primrec fun p : OneWayTM × ℕ =>
      (tmLookup p.1 (decodeTile p.1 p.2).vHead (decodeTile p.1 p.2).vSym).2.1 :=
    Primrec.fst.comp (Primrec.snd.comp (primrec_tmLookup.comp (Primrec.fst.pair (hVH.pair hVS))))
  have hMain :=
    primrec_cond hFree
      (Primrec.ite (PrimrecRel.comp Primrec.nat_lt hVH hQ)
        (hTrW.pair hQ)
        (Primrec.ite ((PrimrecRel.comp Primrec.nat_le hQ hHL).and
            (PrimrecRel.comp Primrec.nat_lt hHL h2Q))
          (hVS.pair (Primrec.nat_sub.comp hHL hQ))
          (Primrec.ite (PrimrecRel.comp Primrec.nat_lt hHR hQ)
            (hVS.pair hHR)
            (hVS.pair hQ))))
      (hVS.pair hVH)
  exact hMain.of_eq fun p => by
    unfold vTopD isFreeD obsColD obsRowD; rfl

private theorem primrec_matchVD :
    Primrec fun p : OneWayTM × ℕ × ℕ =>
      matchVD p.1 (decodeTile p.1 p.2.1) (decodeTile p.1 p.2.2) := by
  have hBMap : Primrec fun p : OneWayTM × ℕ × ℕ => (p.1, p.2.1) :=
    Primrec.fst.pair (Primrec.fst.comp Primrec.snd)
  have hTMap : Primrec fun p : OneWayTM × ℕ × ℕ => (p.1, p.2.2) :=
    Primrec.fst.pair (Primrec.snd.comp Primrec.snd)
  rcases primrec_dec_fields with ⟨fRob, fPx, fPy, fOU, fOD, fOR, fOL, fVS, fVH, _, _, fIC⟩
  have hRobB := fRob.comp hBMap; have hRobT := fRob.comp hTMap
  have hPxB := fPx.comp hBMap; have hPxT := fPx.comp hTMap
  have hPyB := fPy.comp hBMap; have hPyT := fPy.comp hTMap
  have hOUB := fOU.comp hBMap; have hOUT := fOU.comp hTMap
  have hODB := fOD.comp hBMap; have hODT := fOD.comp hTMap
  have hORT := fOR.comp hTMap; have hOLT := fOL.comp hTMap
  have hVST := fVS.comp hTMap; have hVHT := fVH.comp hTMap
  have hICT := fIC.comp hTMap
  have hR : Primrec fun p : OneWayTM × ℕ × ℕ => p.1.1 := Primrec.fst.comp Primrec.fst
  have hQ : Primrec fun p : OneWayTM × ℕ × ℕ => p.1.2.1 :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  have hRobOk := primrec_decide (PrimrecRel.comp Primrec.eq
    ((primrec_rob_fn_nat (fun r => robEdgeNat (robT r))).comp hRobB)
    ((primrec_rob_fn_nat (fun r => robEdgeNat (robB r))).comp hRobT))
  have hParOk := primrec_bool_and.comp
    (primrec_decide (PrimrecRel.comp Primrec.eq hPxT hPxB))
    (primrec_decide (PrimrecRel.comp Primrec.eq hPyT
      (Primrec.nat_mod.comp (Primrec.succ.comp hPyB) (Primrec.const 4))))
  have hGBB := (primrec_rob_fn_bool greenBot).comp hRobB
  have hGTB := (primrec_rob_fn_bool greenTop).comp hRobB
  have hGBT := (primrec_rob_fn_bool greenBot).comp hRobT
  have hGTT := (primrec_rob_fn_bool greenTop).comp hRobT
  have hWantOU := primrec_cond hGBB (Primrec.const false)
    (primrec_cond hGTB (Primrec.const true) hOUB)
  have hWantOD := primrec_cond hGTT (Primrec.const false)
    (primrec_cond hGBT (Primrec.const true) hODT)
  have hObsOk := primrec_bool_and.comp
    (primrec_bool_beq.comp hOUT hWantOU)
    (primrec_bool_beq.comp hODB hWantOD)
  have hIsGBB := (primrec_rob_fn_bool isGreenBorder).comp hRobB
  have hIsGBT := (primrec_rob_fn_bool isGreenBorder).comp hRobT
  have hObsCB := primrec_bool_or.comp hOUB hODB
  have hObsCT := primrec_bool_or.comp hOUT hODT
  have hObsRT := primrec_bool_or.comp hORT hOLT
  have hCAB := primrec_bool_and.comp (primrec_bool_not.comp hIsGBB) (primrec_bool_not.comp hObsCB)
  have hCAT := primrec_bool_and.comp (primrec_bool_not.comp hIsGBT) (primrec_bool_not.comp hObsCT)
  have hFreeT := primrec_bool_and.comp
    (primrec_bool_and.comp (primrec_bool_not.comp hIsGBT) (primrec_bool_not.comp hObsCT))
    (primrec_bool_not.comp hObsRT)
  have hWantSym := Primrec.ite (PrimrecRel.comp Primrec.eq hICT (Primrec.const 0))
    (Primrec.const 1)
    (Primrec.ite (PrimrecRel.comp Primrec.nat_le hICT hR) (Primrec.const 2) (Primrec.const 0))
  have hWantHd := Primrec.ite (PrimrecRel.comp Primrec.eq hICT (Primrec.const 0))
    (Primrec.const 0) hQ
  have hVT := primrec_vTopD.comp hBMap
  have hColOk := primrec_cond hCAT
    (primrec_cond (primrec_bool_and.comp hGBB hFreeT)
      (primrec_bool_and.comp (primrec_decide (PrimrecRel.comp Primrec.eq hVST hWantSym))
        (primrec_decide (PrimrecRel.comp Primrec.eq hVHT hWantHd)))
      (primrec_cond hCAB
        (primrec_bool_and.comp (primrec_decide (PrimrecRel.comp Primrec.eq hVST (Primrec.fst.comp hVT)))
          (primrec_decide (PrimrecRel.comp Primrec.eq hVHT (Primrec.snd.comp hVT))))
        (Primrec.const true)))
    (Primrec.const true)
  exact (primrec_bool_and.comp
    (primrec_bool_and.comp (primrec_bool_and.comp hRobOk hParOk) hObsOk) hColOk).of_eq fun p => by
      unfold matchVD isColActiveD isFreeD obsColD obsRowD robMatchVB; rfl

private theorem foldl_append_eq {α : Type*} (l : List (List α)) (acc : List α) :
    l.foldl (· ++ ·) acc = acc ++ l.flatten := by
  induction l generalizing acc with
  | nil => simp
  | cons a t ih =>
      simp only [List.foldl_cons, List.flatten_cons, ih, List.append_assoc]

private theorem primrec_list_flatten {α : Type*} [Primcodable α] :
    Primrec (List.flatten : List (List α) → List α) := by
  have hStep : Primrec₂ fun (_ : List (List α)) (sb : List α × List α) => sb.1 ++ sb.2 :=
    Primrec₂.mk <|
      Primrec.list_append.comp
        (Primrec.fst.comp (Primrec.snd (α := List (List α)) (β := List α × List α)))
        (Primrec.snd.comp (Primrec.snd (α := List (List α)) (β := List α × List α)))
  have h : Primrec fun l : List (List α) => l.foldl (· ++ ·) ([] : List α) :=
    Primrec.list_foldl Primrec.id (Primrec.const []) hStep
  exact h.of_eq fun l => by rw [foldl_append_eq, List.nil_append]

private theorem foldl_filter_eq {α : Type*} (p : α → Bool) (l acc : List α) :
    l.foldl (fun a x => if p x then a ++ [x] else a) acc = acc ++ l.filter p := by
  induction l generalizing acc with
  | nil => simp
  | cons x t ih =>
      simp only [List.foldl_cons, List.filter_cons]
      cases h : p x <;> simp [ih, List.append_assoc]

private theorem primrec_list_filter {α β : Type*} [Primcodable α] [Primcodable β]
    {f : α → List β} {p : α → β → Bool}
    (hf : Primrec f) (hp : Primrec₂ p) :
    Primrec fun a => (f a).filter (p a) := by
  have hStep : Primrec₂ fun (a : α) (sb : List β × β) =>
      if p a sb.2 then sb.1 ++ [sb.2] else sb.1 :=
    Primrec₂.mk <|
      primrec_cond
        (hp.comp (Primrec.fst (α := α) (β := List β × β))
          (Primrec.snd.comp (Primrec.snd (α := α) (β := List β × β))))
        (Primrec.list_append.comp
          (Primrec.fst.comp (Primrec.snd (α := α) (β := List β × β)))
          (Primrec.list_cons.comp
            (Primrec.snd.comp (Primrec.snd (α := α) (β := List β × β)))
            (Primrec.const [])))
        (Primrec.fst.comp (Primrec.snd (α := α) (β := List β × β)))
  have hFold := Primrec.list_foldl hf (Primrec.const ([] : List β)) hStep
  exact hFold.of_eq fun a => by rw [foldl_filter_eq, List.nil_append]

private theorem primrec_allPairsFilter {α : Type*} [Primcodable α]
    {N : α → ℕ} {p : α → ℕ → ℕ → Bool}
    (hN : Primrec N)
    (hp : Primrec fun x : α × ℕ × ℕ => p x.1 x.2.1 x.2.2) :
    Primrec fun a => allPairsFilter (N a) (p a) := by
  have hInner : Primrec₂ fun (a : α) (t1 : ℕ) =>
      (List.range (N a)).map (fun t2 => (t1, t2)) := by
    have hPair : Primrec₂ fun (q : α × ℕ) (t2 : ℕ) => (q.2, t2) :=
      Primrec₂.mk <|
        (Primrec.snd.comp (Primrec.fst (α := α × ℕ) (β := ℕ))).pair
          (Primrec.snd (α := α × ℕ) (β := ℕ))
    have hMap := Primrec.list_map
      (Primrec.list_range.comp (hN.comp (Primrec.fst (α := α) (β := ℕ))))
      hPair
    exact Primrec₂.mk hMap
  have hGrid : Primrec fun a : α =>
      ((List.range (N a)).map (fun t1 => (List.range (N a)).map (fun t2 => (t1, t2)))).flatten :=
    primrec_list_flatten.comp (Primrec.list_map (Primrec.list_range.comp hN) hInner)
  have hPred : Primrec₂ fun (a : α) (pr : ℕ × ℕ) => p a pr.1 pr.2 :=
    Primrec₂.mk <| hp.comp
      ((Primrec.fst (α := α) (β := ℕ × ℕ)).pair
        ((Primrec.fst.comp (Primrec.snd (α := α) (β := ℕ × ℕ))).pair
         (Primrec.snd.comp (Primrec.snd (α := α) (β := ℕ × ℕ)))))
  exact primrec_list_filter hGrid hPred

private theorem primrec_tmToDomino : Primrec tmToDomino := by
  have hM : Primrec fun p : OneWayTM × ℕ × ℕ => p.1 := Primrec.fst
  have hT1 : Primrec fun p : OneWayTM × ℕ × ℕ => p.2.1 := Primrec.fst.comp Primrec.snd
  have hT2 : Primrec fun p : OneWayTM × ℕ × ℕ => p.2.2 := Primrec.snd.comp Primrec.snd
  have hPairH : Primrec fun p : OneWayTM × ℕ × ℕ => pairOkH p.1 p.2.1 p.2.2 := by
    have h1 := primrec_tileValidD.comp (hM.pair hT1)
    have h2 := primrec_tileValidD.comp (hM.pair hT2)
    exact primrec_bool_and.comp (primrec_bool_and.comp h1 h2) primrec_matchHD
  have hPairV : Primrec fun p : OneWayTM × ℕ × ℕ => pairOkV p.1 p.2.1 p.2.2 := by
    have h1 := primrec_tileValidD.comp (hM.pair hT1)
    have h2 := primrec_tileValidD.comp (hM.pair hT2)
    exact primrec_bool_and.comp (primrec_bool_and.comp h1 h2) primrec_matchVD
  exact primrec_numTiles.pair
    ((primrec_allPairsFilter primrec_numTiles hPairH).pair
     (primrec_allPairsFilter primrec_numTiles hPairV))

/-! #### 3B. 2-adic Robinson tiling and forward theorem (`¬ TMHalts M → TilesPlane (tmToDomino M)`) -/

def swapRob : RobTile → RobTile
  | .cross dH dV g => .cross dV dH g
  | .vArm vd g ms hp pc => .hArm vd g ms hp pc
  | .hArm hd g ms hp pc => .vArm hd g ms hp pc

private theorem swapRob_valid (t : RobTile) : robValid (swapRob t) = robValid t := by
  cases t <;> rfl

private theorem robB_swapRob (t : RobTile) : robB (swapRob t) = robL t := by
  cases t <;> rfl

private theorem robT_swapRob (t : RobTile) : robT (swapRob t) = robR t := by
  cases t <;> rfl

private theorem robL_swapRob (t : RobTile) : robL (swapRob t) = robB t := by
  cases t <;> rfl

private theorem robR_swapRob (t : RobTile) : robR (swapRob t) = robT t := by
  cases t <;> rfl

private theorem greenLeft_swapRob (t : RobTile) : greenLeft (swapRob t) = greenBot t := by
  cases t with
  | cross dH dV g => cases dH <;> cases dV <;> cases g <;> rfl
  | vArm d g ms hp pc =>
      cases d <;> cases g <;> cases ms with
      | none => cases hp <;> cases pc <;> rfl
      | some b => cases b <;> cases hp <;> cases pc <;> rfl
  | hArm d g ms hp pc =>
      cases d <;> cases g <;> cases ms with
      | none => cases hp <;> cases pc <;> rfl
      | some b => cases b <;> cases hp <;> cases pc <;> rfl

private theorem greenRight_swapRob (t : RobTile) : greenRight (swapRob t) = greenTop t := by
  cases t with
  | cross dH dV g => cases dH <;> cases dV <;> cases g <;> rfl
  | vArm d g ms hp pc =>
      cases d <;> cases g <;> cases ms with
      | none => cases hp <;> cases pc <;> rfl
      | some b => cases b <;> cases hp <;> cases pc <;> rfl
  | hArm d g ms hp pc =>
      cases d <;> cases g <;> cases ms with
      | none => cases hp <;> cases pc <;> rfl
      | some b => cases b <;> cases hp <;> cases pc <;> rfl

private theorem greenBot_swapRob (t : RobTile) : greenBot (swapRob t) = greenLeft t := by
  cases t with
  | cross dH dV g => cases dH <;> cases dV <;> cases g <;> rfl
  | vArm d g ms hp pc =>
      cases d <;> cases g <;> cases ms with
      | none => cases hp <;> cases pc <;> rfl
      | some b => cases b <;> cases hp <;> cases pc <;> rfl
  | hArm d g ms hp pc =>
      cases d <;> cases g <;> cases ms with
      | none => cases hp <;> cases pc <;> rfl
      | some b => cases b <;> cases hp <;> cases pc <;> rfl

private theorem greenTop_swapRob (t : RobTile) : greenTop (swapRob t) = greenRight t := by
  cases t with
  | cross dH dV g => cases dH <;> cases dV <;> cases g <;> rfl
  | vArm d g ms hp pc =>
      cases d <;> cases g <;> cases ms with
      | none => cases hp <;> cases pc <;> rfl
      | some b => cases b <;> cases hp <;> cases pc <;> rfl
  | hArm d g ms hp pc =>
      cases d <;> cases g <;> cases ms with
      | none => cases hp <;> cases pc <;> rfl
      | some b => cases b <;> cases hp <;> cases pc <;> rfl

private theorem isGreenBorder_swapRob (t : RobTile) :
    isGreenBorder (swapRob t) = isGreenBorder t := by
  unfold isGreenBorder
  rw [greenBot_swapRob, greenTop_swapRob, greenLeft_swapRob, greenRight_swapRob]
  cases greenBot t <;> cases greenTop t <;> cases greenLeft t <;> cases greenRight t <;> rfl

def lvl (n : ℕ) : ℕ :=
  if h : n % 2 = 0 then 0 else lvl (n / 2) + 1
termination_by n
decreasing_by omega

private theorem lvl_even {n : ℕ} (h : n % 2 = 0) : lvl n = 0 := by
  rw [lvl]; simp [h]

private theorem lvl_odd {n : ℕ} (h : n % 2 = 1) : lvl n = lvl (n / 2) + 1 := by
  rw [lvl]; have h0 : n % 2 ≠ 0 := by omega
  simp [h0]

private theorem two_pow_lvl_dvd_and_odd (n : ℕ) :
    2 ^ lvl n ∣ n + 1 ∧ ((n + 1) / 2 ^ lvl n) % 2 = 1 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
      by_cases he : n % 2 = 0
      · rw [lvl_even he]; simp; omega
      · have ho : n % 2 = 1 := by omega
        rw [lvl_odd ho]
        have hlt : n / 2 < n := by omega
        rcases ih (n / 2) hlt with ⟨hd, hm⟩
        have heq : n + 1 = 2 * (n / 2 + 1) := by omega
        rw [heq, Nat.pow_succ, Nat.mul_comm (2 ^ lvl (n / 2)) 2]
        refine ⟨Nat.mul_dvd_mul_left 2 hd, ?_⟩
        rw [Nat.mul_div_mul_left _ _ (by omega : 0 < 2)]
        exact hm

private theorem two_pow_lvl_dvd (n : ℕ) : 2 ^ lvl n ∣ n + 1 :=
  (two_pow_lvl_dvd_and_odd n).1

private theorem div_two_pow_lvl_odd (n : ℕ) : ((n + 1) / 2 ^ lvl n) % 2 = 1 :=
  (two_pow_lvl_dvd_and_odd n).2

private theorem lvl_le_iff {n k : ℕ} : k ≤ lvl n ↔ 2 ^ k ∣ n + 1 := by
  constructor
  · intro hk
    exact Nat.dvd_trans (Nat.pow_dvd_pow 2 hk) (two_pow_lvl_dvd n)
  · intro hd
    by_contra hlt
    have hgt : lvl n + 1 ≤ k := by omega
    have hd1 : 2 ^ (lvl n + 1) ∣ n + 1 := Nat.dvd_trans (Nat.pow_dvd_pow 2 hgt) hd
    rcases hd1 with ⟨q, hq⟩
    have hodd := div_two_pow_lvl_odd n
    have hpos : 0 < 2 ^ lvl n := Nat.pow_pos (by omega)
    have hdiv : (n + 1) / 2 ^ lvl n = 2 * q := by
      rw [hq, Nat.pow_succ, Nat.mul_assoc, Nat.mul_div_cancel_left _ hpos]
    rw [hdiv] at hodd
    omega

private theorem lvl_eq_iff {n k : ℕ} :
    lvl n = k ↔ 2 ^ k ∣ n + 1 ∧ ((n + 1) / 2 ^ k) % 2 = 1 := by
  constructor
  · rintro rfl; exact two_pow_lvl_dvd_and_odd n
  · rintro ⟨hd, hm⟩
    have hge : k ≤ lvl n := lvl_le_iff.2 hd
    by_contra hne
    have hgt : k + 1 ≤ lvl n := by omega
    have hd1 : 2 ^ (k + 1) ∣ n + 1 := lvl_le_iff.1 hgt
    rcases hd1 with ⟨q, hq⟩
    have hpos : 0 < 2 ^ k := Nat.pow_pos (by omega)
    have hdiv : (n + 1) / 2 ^ k = 2 * q := by
      rw [hq, Nat.pow_succ, Nat.mul_assoc, Nat.mul_div_cancel_left _ hpos]
    rw [hdiv] at hm
    omega

def sdir (n : ℕ) : Bool :=
  decide ((((n + 1) / 2 ^ lvl n) / 2) % 2 = 0)

def vdirOf (x y : ℕ) : Bool :=
  decide (((y + 1) / 2 ^ lvl x) % 2 = 1)

def hasVSide (x y : ℕ) : Bool :=
  let m := (y + 1) / 2 ^ lvl x
  decide (m % 4 = 1 ∨ m % 4 = 2)

def hasHSide (x y : ℕ) : Bool := hasVSide y x

def robTileAt (x y : ℕ) : RobTile :=
  let lx := lvl x
  let ly := lvl y
  if lx = ly then
    .cross (sdir x) (sdir y) (decide (lx % 2 = 1))
  else if ly < lx then
    .vArm (vdirOf x y) (decide (lx % 2 = 1))
      (if hasVSide x y then some (sdir x) else none)
      (hasHSide x y) (decide (ly % 2 = 1))
  else
    .hArm (vdirOf y x) (decide (ly % 2 = 1))
      (if hasHSide x y then some (sdir y) else none)
      (hasVSide x y) (decide (lx % 2 = 1))

private theorem robTileAt_swap (x y : ℕ) : robTileAt y x = swapRob (robTileAt x y) := by
  unfold robTileAt; dsimp only
  by_cases h1 : lvl x = lvl y
  · simp only [h1, ↓reduceIte, swapRob]
  · have h1' : lvl y ≠ lvl x := fun h => h1 h.symm
    by_cases h2 : lvl y < lvl x
    · have h2' : ¬ lvl x < lvl y := by omega
      simp only [h1, h1', h2, h2', ↓reduceIte, swapRob, hasHSide]
      rfl
    · have h2' : lvl x < lvl y := by omega
      simp only [h1, h1', h2, h2', ↓reduceIte, swapRob, hasHSide]
      rfl

private theorem hasHSide_imp_lvl_succ {x y : ℕ} (hlt : lvl y < lvl x)
    (hh : hasHSide x y = true) : lvl x = lvl y + 1 := by
  unfold hasHSide hasVSide at hh
  simp only [decide_eq_true_eq] at hh
  have hd : 2 ^ (lvl y + 1) ∣ x + 1 := lvl_le_iff.1 (by omega)
  rcases hd with ⟨q, hq⟩
  have hpos : 0 < 2 ^ lvl y := Nat.pow_pos (by omega)
  have hdiv : (x + 1) / 2 ^ lvl y = 2 * q := by
    rw [hq, Nat.pow_succ, Nat.mul_assoc, Nat.mul_div_cancel_left _ hpos]
  rw [hdiv] at hh
  have hqodd : q % 2 = 1 := by omega
  apply lvl_eq_iff.2
  refine ⟨⟨q, hq⟩, ?_⟩
  have hpos1 : 0 < 2 ^ (lvl y + 1) := Nat.pow_pos (by omega)
  rw [hq, Nat.mul_div_cancel_left _ hpos1]
  exact hqodd

private theorem robTileAt_valid (x y : ℕ) : robValid (robTileAt x y) = true := by
  unfold robTileAt; dsimp only
  by_cases h1 : lvl x = lvl y
  · simp only [h1, ↓reduceIte, robValid]
  · by_cases h2 : lvl y < lvl x
    · simp only [h1, h2, ↓reduceIte, robValid]
      cases hh : hasHSide x y with
      | false => rfl
      | true =>
          have hsucc := hasHSide_imp_lvl_succ h2 hh
          rw [hsucc]
          by_cases hp : lvl y % 2 = 0
          · simp [hp, Nat.add_mod]
          · have hodd : lvl y % 2 = 1 := by omega
            simp [hodd, Nat.add_mod]
    · simp only [h1, h2, ↓reduceIte, robValid]
      cases hv : hasVSide x y with
      | false => rfl
      | true =>
          have hlt : lvl x < lvl y := by omega
          have hh' : hasHSide y x = true := hv
          have hsucc := hasHSide_imp_lvl_succ hlt hh'
          rw [hsucc]
          by_cases hp : lvl x % 2 = 0
          · simp [hp, Nat.add_mod]
          · have hodd : lvl x % 2 = 1 := by omega
            simp [hodd, Nat.add_mod]

private theorem vdirOf_succ_of_lvl_succ {x y : ℕ} (hs : lvl x = lvl y + 1) :
    (!vdirOf x y) = sdir y := by
  unfold vdirOf sdir
  rw [hs, Nat.pow_succ, ← Nat.div_div_eq_div_mul]
  by_cases h : ((y + 1) / 2 ^ lvl y / 2) % 2 = 0
  · simp [h]
  · have h1 : ((y + 1) / 2 ^ lvl y / 2) % 2 = 1 := by omega
    simp [h1]

private theorem div_pow_succ_eq_of_not_dvd {a k : ℕ} (hnd : ¬ 2 ^ k ∣ a + 1) :
    a / 2 ^ k = (a + 1) / 2 ^ k := by
  have hpos : 0 < 2 ^ k := Nat.pow_pos (by omega)
  have hmod : (a + 1) % 2 ^ k ≠ 0 := fun h0 => hnd (Nat.dvd_of_mod_eq_zero h0)
  have h1 := Nat.div_add_mod a (2 ^ k)
  have hlt : a % 2 ^ k + 1 < 2 ^ k := by
    have hlt1 : a % 2 ^ k < 2 ^ k := Nat.mod_lt a hpos
    by_contra hge
    have heq : a % 2 ^ k + 1 = 2 ^ k := by omega
    have ha1 : a + 1 = 2 ^ k * (a / 2 ^ k + 1) := by rw [Nat.mul_succ]; omega
    exact hmod (by rw [ha1, Nat.mul_mod_right])
  have h2 := Nat.div_add_mod (a + 1) (2 ^ k)
  have h3 : (a + 1) % 2 ^ k = a % 2 ^ k + 1 := by
    have : a + 1 = 2 ^ k * (a / 2 ^ k) + (a % 2 ^ k + 1) := by omega
    rw [this, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
  have hmul : 2 ^ k * (a / 2 ^ k) = 2 ^ k * ((a + 1) / 2 ^ k) := by omega
  exact Nat.eq_of_mul_eq_mul_left hpos hmul

private theorem robTileAt_matchH (x y : ℕ) :
    robR (robTileAt x y) = robL (robTileAt (x + 1) y) := by
  by_cases hxe : x % 2 = 0
  · -- x even: lvl x = 0, lvl (x + 1) >= 1
    have hlx : lvl x = 0 := lvl_even hxe
    have hlx1 : 1 ≤ lvl (x + 1) := by
      rw [lvl_odd (by omega)]; omega
    by_cases hly : lvl y = 0
    · -- (x, y) is Cross, (x + 1, y) is VArm
      have hne1 : lvl (x + 1) ≠ lvl y := by omega
      have hlt1 : lvl y < lvl (x + 1) := by omega
      unfold robTileAt; dsimp only
      simp only [show lvl x = lvl y by omega, hne1, hlt1, ↓reduceIte, robR, robL]
      have hhs : hasHSide (x + 1) y = sdir x := by
        unfold hasHSide hasVSide sdir
        rw [hlx, hly]; simp only [Nat.pow_zero, Nat.div_one, decide_eq_decide]
        omega
      rw [hhs]
      cases hsx : sdir x with
      | false => rfl
      | true =>
          have hh' : hasHSide (x + 1) y = true := by rw [hhs, hsx]
          have hsucc := hasHSide_imp_lvl_succ hlt1 hh'
          simp only [↓reduceIte, vdirOf_succ_of_lvl_succ hsucc]
    · -- lvl y >= 1, so (x, y) is HArm
      have hne0 : lvl x ≠ lvl y := by omega
      have hlt0 : ¬ lvl y < lvl x := by omega
      by_cases hcmp : lvl (x + 1) = lvl y
      · -- (x + 1, y) is Cross
        unfold robTileAt; dsimp only
        simp only [hne0, hlt0, hcmp, ↓reduceIte, robR, robL]
        have hd : 2 ^ lvl y ∣ x + 2 := by
          rw [← hcmp]; exact two_pow_lvl_dvd (x + 1)
        have hodd : ((x + 2) / 2 ^ lvl y) % 2 = 1 := by
          rw [← hcmp]; exact div_two_pow_lvl_odd (x + 1)
        rcases hd with ⟨q, hq⟩
        have hpos : 0 < 2 ^ lvl y := Nat.pow_pos (by omega)
        have hqpos : 0 < q := by
          by_contra h0; have : q = 0 := by omega
          subst this; simp at hq
        have hdiv2 : (x + 2) / 2 ^ lvl y = q := by
          rw [hq, Nat.mul_div_cancel_left _ hpos]
        rw [hdiv2] at hodd
        have hdiv1 : (x + 1) / 2 ^ lvl y = q - 1 := by
          have hx1 : x + 1 = 2 ^ lvl y * (q - 1) + (2 ^ lvl y - 1) := by
            have : 2 ^ lvl y * q = 2 ^ lvl y * (q - 1) + 2 ^ lvl y := by
              rw [← Nat.mul_succ]; congr 1; omega
            omega
          rw [hx1, Nat.mul_add_div hpos, Nat.div_eq_of_lt (by omega), Nat.add_zero]
        have hvd : vdirOf y x = false := by
          unfold vdirOf; rw [hdiv1]; simp only [decide_eq_false_iff_not]; omega
        have hhs : hasHSide x y = !sdir (x + 1) := by
          unfold hasHSide hasVSide sdir
          rw [hcmp, hdiv1, hdiv2]
          by_cases hq4 : q % 4 = 1
          · have h1 : ¬ ((q - 1) % 4 = 1 ∨ (q - 1) % 4 = 2) := by omega
            have h2 : (q / 2) % 2 = 0 := by omega
            simp [h1, h2]
          · have h1 : (q - 1) % 4 = 1 ∨ (q - 1) % 4 = 2 := by omega
            have h2 : ¬ (q / 2) % 2 = 0 := by omega
            simp [h1, h2]
        rw [hvd, hhs]
      · by_cases hlt1 : lvl y < lvl (x + 1)
        · -- (x + 1, y) is VArm
          unfold robTileAt; dsimp only
          simp only [hne0, hlt0, hcmp, hlt1, ↓reduceIte, robR, robL]
          have hd : 2 ^ (lvl y + 1) ∣ x + 2 := lvl_le_iff.1 (by omega)
          rcases hd with ⟨r, hr⟩
          have hpos : 0 < 2 ^ lvl y := Nat.pow_pos (by omega)
          have hrpos : 0 < r := by
            by_contra h0; have : r = 0 := by omega
            subst this; simp at hr
          have hdiv2 : (x + 2) / 2 ^ lvl y = 2 * r := by
            rw [hr, Nat.pow_succ, Nat.mul_assoc, Nat.mul_div_cancel_left _ hpos]
          have hdiv1 : (x + 1) / 2 ^ lvl y = 2 * r - 1 := by
            have hx1 : x + 1 = 2 ^ lvl y * (2 * r - 1) + (2 ^ lvl y - 1) := by
              have : 2 ^ lvl y * (2 * r) = 2 ^ lvl y * (2 * r - 1) + 2 ^ lvl y := by
                rw [← Nat.mul_succ]; congr 1; omega
              have h2 : 2 ^ (lvl y + 1) * r = 2 ^ lvl y * (2 * r) := by
                rw [Nat.pow_succ, Nat.mul_assoc]
              omega
            rw [hx1, Nat.mul_add_div hpos, Nat.div_eq_of_lt (by omega), Nat.add_zero]
          have hvd : vdirOf y x = true := by
            unfold vdirOf; rw [hdiv1]; simp only [decide_eq_true_eq]; omega
          have hhs : hasHSide x y = hasHSide (x + 1) y := by
            unfold hasHSide hasVSide
            rw [hdiv1, hdiv2]; simp only [decide_eq_decide]; omega
          rw [hvd, hhs]
          cases hh1 : hasHSide (x + 1) y with
          | false => rfl
          | true =>
              have hsucc := hasHSide_imp_lvl_succ hlt1 hh1
              simp only [↓reduceIte, vdirOf_succ_of_lvl_succ hsucc]
        · -- lvl (x + 1) < lvl y: both (x, y) and (x + 1, y) are HArm
          unfold robTileAt; dsimp only
          simp only [hne0, hlt0, hcmp, hlt1, ↓reduceIte, robR, robL]
          have hnd : ¬ 2 ^ lvl y ∣ x + 2 := fun hd =>
            have : lvl y ≤ lvl (x + 1) := lvl_le_iff.2 hd
            by omega
          have heq : (x + 1) / 2 ^ lvl y = (x + 2) / 2 ^ lvl y :=
            div_pow_succ_eq_of_not_dvd hnd
          simp only [vdirOf, hasHSide, hasVSide, Nat.add_assoc, heq]
  · -- x odd: lvl x >= 1, lvl (x + 1) = 0
    have hxo : x % 2 = 1 := by omega
    have hlx1 : lvl (x + 1) = 0 := lvl_even (by omega)
    have hlx : 1 ≤ lvl x := by rw [lvl_odd hxo]; omega
    by_cases hly : lvl y = 0
    · -- (x, y) is VArm, (x + 1, y) is Cross
      have hne0 : lvl x ≠ lvl y := by omega
      have hlt0 : lvl y < lvl x := by omega
      unfold robTileAt; dsimp only
      simp only [hne0, hlt0, show lvl (x + 1) = lvl y by omega, ↓reduceIte, robR, robL]
      have hhs : hasHSide x y = !sdir (x + 1) := by
        unfold hasHSide hasVSide sdir
        rw [hlx1, hly]; simp only [Nat.pow_zero, Nat.div_one]
        by_cases hm : ((x + 1) / 2) % 2 = 0
        · have h1 : ¬ ((x + 1) % 4 = 1 ∨ (x + 1) % 4 = 2) := by omega
          have h2 : (x + 2) / 2 % 2 = 0 := by omega
          simp [h1, h2]
        · have h1 : (x + 1) % 4 = 1 ∨ (x + 1) % 4 = 2 := by omega
          have h2 : ¬ (x + 2) / 2 % 2 = 0 := by omega
          simp [h1, h2]
      rw [hhs]
      cases hs1 : sdir (x + 1) with
      | true => rfl
      | false =>
          have hh' : hasHSide x y = true := by rw [hhs, hs1]; rfl
          have hsucc := hasHSide_imp_lvl_succ hlt0 hh'
          simp only [Bool.not_false, ↓reduceIte, vdirOf_succ_of_lvl_succ hsucc]
    · -- lvl y >= 1, so (x + 1, y) is HArm
      have hne1 : lvl (x + 1) ≠ lvl y := by omega
      have hlt1 : ¬ lvl y < lvl (x + 1) := by omega
      by_cases hcmp : lvl x = lvl y
      · -- (x, y) is Cross, (x + 1, y) is HArm
        unfold robTileAt; dsimp only
        simp only [hcmp, hne1, hlt1, ↓reduceIte, robR, robL]
        have hd : 2 ^ lvl y ∣ x + 1 := by rw [← hcmp]; exact two_pow_lvl_dvd x
        have hodd : ((x + 1) / 2 ^ lvl y) % 2 = 1 := by
          rw [← hcmp]; exact div_two_pow_lvl_odd x
        rcases hd with ⟨q, hq⟩
        have hpos : 0 < 2 ^ lvl y := Nat.pow_pos (by omega)
        have hdiv1 : (x + 1) / 2 ^ lvl y = q := by
          rw [hq, Nat.mul_div_cancel_left _ hpos]
        rw [hdiv1] at hodd
        have hdiv2 : (x + 2) / 2 ^ lvl y = q := by
          have hge2 : 2 ≤ 2 ^ lvl y := by
            have : 1 ≤ lvl y := by omega
            calc 2 = 2 ^ 1 := by decide
              _ ≤ 2 ^ lvl y := Nat.pow_le_pow_right (by omega) this
          have hx2 : x + 2 = 2 ^ lvl y * q + 1 := by omega
          rw [hx2, Nat.mul_add_div hpos, Nat.div_eq_of_lt (by omega), Nat.add_zero]
        have hvd : vdirOf y (x + 1) = true := by
          unfold vdirOf; rw [hdiv2]; simp [hodd]
        have hhs : hasHSide (x + 1) y = sdir x := by
          unfold hasHSide hasVSide sdir
          rw [hcmp, hdiv1, hdiv2]; simp only [decide_eq_decide]; omega
        rw [hvd, hhs]
      · by_cases hlt0 : lvl y < lvl x
        · -- (x, y) is VArm, (x + 1, y) is HArm
          unfold robTileAt; dsimp only
          simp only [hcmp, hlt0, hne1, hlt1, ↓reduceIte, robR, robL]
          have hd : 2 ^ (lvl y + 1) ∣ x + 1 := lvl_le_iff.1 (by omega)
          rcases hd with ⟨r, hr⟩
          have hpos : 0 < 2 ^ lvl y := Nat.pow_pos (by omega)
          have hge2 : 2 ≤ 2 ^ lvl y := by
            have : 1 ≤ lvl y := by omega
            calc 2 = 2 ^ 1 := by decide
              _ ≤ 2 ^ lvl y := Nat.pow_le_pow_right (by omega) this
          have hdiv1 : (x + 1) / 2 ^ lvl y = 2 * r := by
            rw [hr, Nat.pow_succ, Nat.mul_assoc, Nat.mul_div_cancel_left _ hpos]
          have hdiv2 : (x + 2) / 2 ^ lvl y = 2 * r := by
            have hx2 : x + 2 = 2 ^ lvl y * (2 * r) + 1 := by
              have h2 : 2 ^ (lvl y + 1) * r = 2 ^ lvl y * (2 * r) := by
                rw [Nat.pow_succ, Nat.mul_assoc]
              omega
            rw [hx2, Nat.mul_add_div hpos, Nat.div_eq_of_lt (by omega), Nat.add_zero]
          have hvd : vdirOf y (x + 1) = false := by
            unfold vdirOf; rw [hdiv2]; simp
          have hhs : hasHSide x y = hasHSide (x + 1) y := by
            unfold hasHSide hasVSide; rw [hdiv1, hdiv2]
          rw [hvd, hhs]
          cases hh1 : hasHSide (x + 1) y with
          | false => rfl
          | true =>
              have hh0 : hasHSide x y = true := by rw [hhs, hh1]
              have hsucc := hasHSide_imp_lvl_succ hlt0 hh0
              simp only [↓reduceIte, vdirOf_succ_of_lvl_succ hsucc]
        · -- lvl x < lvl y: both are HArm
          unfold robTileAt; dsimp only
          simp only [hcmp, hlt0, hne1, hlt1, ↓reduceIte, robR, robL]
          have hnd : ¬ 2 ^ lvl y ∣ x + 2 := by
            intro hd
            have h2d : 2 ∣ x + 2 := Nat.dvd_trans (Nat.pow_dvd_pow 2 (by omega : 1 ≤ lvl y)) hd
            rcases h2d with ⟨k, hk⟩
            omega
          have heq : (x + 1) / 2 ^ lvl y = (x + 2) / 2 ^ lvl y :=
            div_pow_succ_eq_of_not_dvd hnd
          simp only [vdirOf, hasHSide, hasVSide, Nat.add_assoc, heq]

private theorem robTileAt_matchV (x y : ℕ) :
    robT (robTileAt x y) = robB (robTileAt x (y + 1)) := by
  have h := robTileAt_matchH y x
  rw [robTileAt_swap x y, robTileAt_swap x (y + 1), robR_swapRob, robL_swapRob] at h
  exact h

/-! Exact 2-adic characterization of `greenBot`, `greenTop`, `greenLeft`, `greenRight`. -/

def inGreenL (u L : ℕ) : Bool :=
  decide (2 ^ L ≤ (u + 1) % 2 ^ (L + 2) ∧ (u + 1) % 2 ^ (L + 2) ≤ 3 * 2 ^ L)

def strictInGreenL (u L : ℕ) : Bool :=
  decide (2 ^ L < (u + 1) % 2 ^ (L + 2) ∧ (u + 1) % 2 ^ (L + 2) < 3 * 2 ^ L)

private theorem inGreenL_odd_iff {u m : ℕ} :
    inGreenL u (2 * m + 1) = true ↔
      2 ^ (2 * m + 1) ≤ (u + 1) % 2 ^ (2 * m + 3) ∧
      (u + 1) % 2 ^ (2 * m + 3) ≤ 3 * 2 ^ (2 * m + 1) := by
  unfold inGreenL
  rw [show 2 * m + 1 + 2 = 2 * m + 3 by omega, decide_eq_true_eq]

private theorem strictInGreenL_odd_iff {u m : ℕ} :
    strictInGreenL u (2 * m + 1) = true ↔
      2 ^ (2 * m + 1) < (u + 1) % 2 ^ (2 * m + 3) ∧
      (u + 1) % 2 ^ (2 * m + 3) < 3 * 2 ^ (2 * m + 1) := by
  unfold strictInGreenL
  rw [show 2 * m + 1 + 2 = 2 * m + 3 by omega, decide_eq_true_eq]

private theorem mod_pow_add2_eq_iff {u L : ℕ} :
    ((u + 1) % 2 ^ (L + 2) = 2 ^ L ↔ lvl u = L ∧ sdir u = true) ∧
    ((u + 1) % 2 ^ (L + 2) = 3 * 2 ^ L ↔ lvl u = L ∧ sdir u = false) := by
  have hpos : 0 < 2 ^ L := Nat.pow_pos (by omega)
  have h4 : 2 ^ (L + 2) = 2 ^ L * 4 := by
    rw [Nat.pow_succ, Nat.pow_succ, Nat.mul_assoc]
  constructor
  · constructor
    · intro hm
      have h1 := Nat.div_add_mod (u + 1) (2 ^ (L + 2))
      rw [hm, h4] at h1
      have hfact : u + 1 = 2 ^ L * (4 * ((u + 1) / (2 ^ L * 4)) + 1) := by
        rw [Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc]
        omega
      have hl : lvl u = L := lvl_eq_iff.2 ⟨⟨_, hfact⟩, by
        rw [hfact, Nat.mul_div_cancel_left _ hpos]; omega⟩
      refine ⟨hl, ?_⟩
      unfold sdir; rw [hl, hfact, Nat.mul_div_cancel_left _ hpos]; simp; omega
    · rintro ⟨hl, hs⟩
      have hd := two_pow_lvl_dvd u
      have ho := div_two_pow_lvl_odd u
      rw [hl] at hd ho
      rcases hd with ⟨q, hq⟩
      have hdiv : (u + 1) / 2 ^ L = q := by rw [hq, Nat.mul_div_cancel_left _ hpos]
      rw [hdiv] at ho
      unfold sdir at hs; rw [hl, hdiv] at hs
      simp only [decide_eq_true_eq] at hs
      have hq4 : q % 4 = 1 := by omega
      rw [hq, h4, Nat.mul_mod_mul_left, hq4, Nat.mul_one]
  · constructor
    · intro hm
      have h1 := Nat.div_add_mod (u + 1) (2 ^ (L + 2))
      rw [hm, h4] at h1
      have hfact : u + 1 = 2 ^ L * (4 * ((u + 1) / (2 ^ L * 4)) + 3) := by
        rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm (2 ^ L) 3]
        omega
      have hl : lvl u = L := lvl_eq_iff.2 ⟨⟨_, hfact⟩, by
        rw [hfact, Nat.mul_div_cancel_left _ hpos]; omega⟩
      refine ⟨hl, ?_⟩
      unfold sdir; rw [hl, hfact, Nat.mul_div_cancel_left _ hpos]; simp; omega
    · rintro ⟨hl, hs⟩
      have hd := two_pow_lvl_dvd u
      have ho := div_two_pow_lvl_odd u
      rw [hl] at hd ho
      rcases hd with ⟨q, hq⟩
      have hdiv : (u + 1) / 2 ^ L = q := by rw [hq, Nat.mul_div_cancel_left _ hpos]
      rw [hdiv] at ho
      unfold sdir at hs; rw [hl, hdiv] at hs
      simp only [decide_eq_false_iff_not] at hs
      have hq4 : q % 4 = 3 := by omega
      rw [hq, h4, Nat.mul_mod_mul_left, hq4, Nat.mul_comm (2 ^ L) 3]

private theorem hasVSide_iff_inGreenL_strict {x y : ℕ} (hlt : lvl x < lvl y) :
    hasHSide x y = true ↔ inGreenL x (lvl y) = true := by
  unfold hasHSide hasVSide inGreenL
  simp only [decide_eq_true_eq]
  have hpos : 0 < 2 ^ lvl y := Nat.pow_pos (by omega)
  have h4 : 2 ^ (lvl y + 2) = 2 ^ lvl y * 4 := by
    rw [Nat.pow_succ, Nat.pow_succ, Nat.mul_assoc]
  have hnd : ¬ 2 ^ lvl y ∣ x + 1 := fun hd =>
    have : lvl y ≤ lvl x := lvl_le_iff.2 hd
    by omega
  set q := (x + 1) / 2 ^ lvl y
  set r0 := (x + 1) % 2 ^ lvl y
  have hrempos : 0 < r0 := by
    have h0 : r0 ≠ 0 := fun h => hnd (Nat.dvd_of_mod_eq_zero h)
    omega
  have hremlt : r0 < 2 ^ lvl y := Nat.mod_lt _ hpos
  have hdecomp : x + 1 = 2 ^ lvl y * q + r0 := (Nat.div_add_mod (x + 1) (2 ^ lvl y)).symm
  have hmod : (x + 1) % 2 ^ (lvl y + 2) = 2 ^ lvl y * (q % 4) + r0 := by
    have hq4 := Nat.div_add_mod q 4
    have h1 : x + 1 = 2 ^ (lvl y + 2) * (q / 4) + (2 ^ lvl y * (q % 4) + r0) := by
      rw [h4, hdecomp]
      have : 2 ^ lvl y * (4 * (q / 4) + q % 4) = 2 ^ lvl y * 4 * (q / 4) + 2 ^ lvl y * (q % 4) := by
        rw [Nat.mul_add, Nat.mul_assoc]
      rw [hq4] at this
      omega
    have hlt4 : 2 ^ lvl y * (q % 4) + r0 < 2 ^ (lvl y + 2) := by
      have hq3 : q % 4 ≤ 3 := by omega
      rw [h4]
      have hle3 : 2 ^ lvl y * (q % 4) ≤ 2 ^ lvl y * 3 := Nat.mul_le_mul_left _ hq3
      have hmul4 : 2 ^ lvl y * 4 = 2 ^ lvl y * 3 + 2 ^ lvl y := by rw [Nat.mul_succ]
      omega
    rw [h1, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt4]
  rw [hmod]
  constructor
  · intro h
    rcases h with h1 | h2
    · rw [h1, Nat.mul_one]; omega
    · rw [h2, Nat.mul_comm (2 ^ lvl y) 2]; omega
  · intro ⟨hlo, hhi⟩
    have hqlt : q % 4 < 4 := by omega
    by_cases h0 : q % 4 = 0
    · rw [h0, Nat.mul_zero] at hlo; omega
    · by_cases h3 : q % 4 = 3
      · have hhi' : 3 * 2 ^ lvl y + r0 ≤ 3 * 2 ^ lvl y := by
          simpa [h3, Nat.mul_comm (2 ^ lvl y) 3] using hhi
        omega
      · by_cases h1 : q % 4 = 1
        · exact Or.inl h1
        · have h2 : q % 4 = 2 := by omega
          exact Or.inr h2

private theorem inGreenL_of_lvl_eq {x L : ℕ} (hl : lvl x = L) : inGreenL x L = true := by
  unfold inGreenL; simp only [decide_eq_true_eq]
  cases hs : sdir x with
  | true =>
      have hm := mod_pow_add2_eq_iff.1.2 ⟨hl, hs⟩
      rw [hm]; omega
  | false =>
      have hm := mod_pow_add2_eq_iff.2.2 ⟨hl, hs⟩
      rw [hm]; omega

private theorem inGreenL_gt_iff {x L : ℕ} (hgt : L < lvl x) :
    inGreenL x L = true ↔ (x + 1) % 2 ^ (L + 2) = 2 * 2 ^ L := by
  unfold inGreenL; simp only [decide_eq_true_eq]
  have hd : 2 ^ (L + 1) ∣ x + 1 := lvl_le_iff.1 (by omega)
  rcases hd with ⟨q, hq⟩
  have h4 : 2 ^ (L + 2) = 2 ^ (L + 1) * 2 := by rw [Nat.pow_succ]
  have hmod : (x + 1) % 2 ^ (L + 2) = 2 ^ (L + 1) * (q % 2) := by
    rw [hq, h4, Nat.mul_mod_mul_left]
  have h2 : 2 ^ (L + 1) = 2 * 2 ^ L := by rw [Nat.pow_succ, Nat.mul_comm]
  rw [hmod, h2]
  constructor
  · intro ⟨hlo, _⟩
    have : q % 2 = 1 := by
      by_contra h0; have h0' : q % 2 = 0 := by omega
      rw [h0'] at hlo; have : 0 < 2 ^ L := Nat.pow_pos (by omega); omega
    rw [this, Nat.mul_one]
  · intro heq; rw [heq]; omega

private theorem greenBot_robTileAt_iff (x y : ℕ) :
    greenBot (robTileAt x y) = true ↔
      ∃ m, inGreenL x (2 * m + 1) = true ∧ (y + 1) % 2 ^ (2 * m + 3) = 2 ^ (2 * m + 1) := by
  constructor
  · intro hgb
    unfold robTileAt at hgb; dsimp only at hgb
    by_cases h1 : lvl x = lvl y
    · simp only [h1, ↓reduceIte] at hgb
      cases hsy : sdir y <;> cases hp : decide (lvl y % 2 = 1) <;> simp [greenBot, hsy, hp] at hgb
      have hodd : lvl y % 2 = 1 := of_decide_eq_true hp
      refine ⟨lvl y / 2, ?_, ?_⟩
      · have hL : 2 * (lvl y / 2) + 1 = lvl x := by omega
        rw [hL]; exact inGreenL_of_lvl_eq rfl
      · have hL : 2 * (lvl y / 2) + 1 = lvl y := by omega
        have hL3 : 2 * (lvl y / 2) + 3 = lvl y + 2 := by omega
        rw [hL, hL3]; exact mod_pow_add2_eq_iff.1.2 ⟨rfl, hsy⟩
    · by_cases h2 : lvl y < lvl x
      · simp only [h1, h2, ↓reduceIte] at hgb
        cases hv : vdirOf x y <;> cases hpx : decide (lvl x % 2 = 1) <;>
          cases hh : hasHSide x y <;> cases hpy : decide (lvl y % 2 = 1) <;>
          simp [greenBot, hv, hpx, hh, hpy] at hgb
        have hsucc := hasHSide_imp_lvl_succ h2 hh
        have hsy : sdir y = true := by rw [← vdirOf_succ_of_lvl_succ hsucc, hv]; rfl
        have hodd : lvl y % 2 = 1 := of_decide_eq_true hpy
        have hL : 2 * (lvl y / 2) + 1 = lvl y := by omega
        have hL3 : 2 * (lvl y / 2) + 3 = lvl y + 2 := by omega
        refine ⟨lvl y / 2, ?_, ?_⟩
        · rw [hL, inGreenL_gt_iff h2]
          have hd := two_pow_lvl_dvd x
          have ho := div_two_pow_lvl_odd x
          rw [hsucc] at hd ho
          rcases hd with ⟨q, hq⟩
          have hpos1 : 0 < 2 ^ (lvl y + 1) := Nat.pow_pos (by omega)
          have hdiv : (x + 1) / 2 ^ (lvl y + 1) = q := by rw [hq, Nat.mul_div_cancel_left _ hpos1]
          rw [hdiv] at ho
          have h4 : 2 ^ (lvl y + 2) = 2 ^ (lvl y + 1) * 2 := by rw [Nat.pow_succ]
          rw [hq, h4, Nat.mul_mod_mul_left, ho, Nat.mul_one, Nat.pow_succ, Nat.mul_comm]
        · rw [hL, hL3]; exact mod_pow_add2_eq_iff.1.2 ⟨rfl, hsy⟩
      · simp only [h1, h2, ↓reduceIte] at hgb
        have hlt : lvl x < lvl y := by omega
        cases hpy : decide (lvl y % 2 = 1) <;> cases hh : hasHSide x y <;> cases hsy : sdir y <;>
          simp [greenBot, hpy, hh, hsy] at hgb
        have hodd : lvl y % 2 = 1 := of_decide_eq_true hpy
        have hL : 2 * (lvl y / 2) + 1 = lvl y := by omega
        have hL3 : 2 * (lvl y / 2) + 3 = lvl y + 2 := by omega
        refine ⟨lvl y / 2, ?_, ?_⟩
        · rw [hL]; exact (hasVSide_iff_inGreenL_strict hlt).1 hh
        · rw [hL, hL3]; exact mod_pow_add2_eq_iff.1.2 ⟨rfl, hsy⟩
  · rintro ⟨m, hinx, hmy⟩
    have hL3 : 2 * m + 3 = (2 * m + 1) + 2 := by omega
    rw [hL3] at hmy
    rcases mod_pow_add2_eq_iff.1.1 hmy with ⟨hly, hsy⟩
    have hpy : decide (lvl y % 2 = 1) = true := by rw [hly]; simp
    unfold robTileAt; dsimp only
    by_cases h1 : lvl x = lvl y
    · simp only [h1, ↓reduceIte, greenBot, hsy, hpy]
    · by_cases h2 : lvl y < lvl x
      · simp only [h1, h2, ↓reduceIte]
        have hmod := (inGreenL_gt_iff (by omega : 2 * m + 1 < lvl x)).1 hinx
        have hpos : 0 < 2 ^ (2 * m + 1) := Nat.pow_pos (by omega)
        have h4 : 2 ^ (2 * m + 3) = 2 ^ (2 * m + 1) * 4 := by
          rw [Nat.pow_succ, Nat.pow_succ, Nat.mul_assoc]
        have h1' := Nat.div_add_mod (x + 1) (2 ^ (2 * m + 3))
        rw [hL3, hmod, ← hL3, h4] at h1'
        set q := (x + 1) / (2 ^ (2 * m + 1) * 4)
        have hfact1 : x + 1 = 2 ^ (2 * m + 1) * (4 * q + 2) := by
          have ha : 2 ^ (2 * m + 1) * 4 * q = 2 ^ (2 * m + 1) * (4 * q) := Nat.mul_assoc _ _ _
          have hb : 2 * 2 ^ (2 * m + 1) = 2 ^ (2 * m + 1) * 2 := Nat.mul_comm _ _
          rw [Nat.mul_add]; omega
        have hfact : x + 1 = 2 ^ (2 * m + 2) * (2 * q + 1) := by
          have ha : 2 ^ (2 * m + 2) = 2 ^ (2 * m + 1) * 2 := Nat.pow_succ _ _
          rw [ha, Nat.mul_assoc, hfact1]; congr 1; omega
        have hlx : lvl x = 2 * m + 2 := lvl_eq_iff.2 ⟨⟨_, hfact⟩, by
          have hpos2 : 0 < 2 ^ (2 * m + 2) := Nat.pow_pos (by omega)
          rw [hfact, Nat.mul_div_cancel_left _ hpos2]; omega⟩
        have hsucc : lvl x = lvl y + 1 := by omega
        have hvd : vdirOf x y = false := by
          have hv := vdirOf_succ_of_lvl_succ hsucc
          rw [hsy] at hv; cases v : vdirOf x y <;> simp [v] at hv ⊢
        have hpx : decide (lvl x % 2 = 1) = false := by rw [hlx]; simp
        have hh : hasHSide x y = true := by
          unfold hasHSide hasVSide
          rw [hly, hfact1, Nat.mul_div_cancel_left _ hpos]
          simp only [decide_eq_true_eq]; omega
        simp [greenBot, hvd, hpx, hh, hpy]
      · simp only [h1, h2, ↓reduceIte]
        have hlt : lvl x < lvl y := by omega
        have hh : hasHSide x y = true := (hasVSide_iff_inGreenL_strict hlt).2 (by rw [hly]; exact hinx)
        simp [greenBot, hpy, hh, hsy]

private theorem greenTop_robTileAt_iff (x y : ℕ) :
    greenTop (robTileAt x y) = true ↔
      ∃ m, inGreenL x (2 * m + 1) = true ∧ (y + 1) % 2 ^ (2 * m + 3) = 3 * 2 ^ (2 * m + 1) := by
  constructor
  · intro hgt
    unfold robTileAt at hgt; dsimp only at hgt
    by_cases h1 : lvl x = lvl y
    · simp only [h1, ↓reduceIte] at hgt
      cases hsy : sdir y <;> cases hp : decide (lvl y % 2 = 1) <;> simp [greenTop, hsy, hp] at hgt
      have hodd : lvl y % 2 = 1 := of_decide_eq_true hp
      refine ⟨lvl y / 2, ?_, ?_⟩
      · have hL : 2 * (lvl y / 2) + 1 = lvl x := by omega
        rw [hL]; exact inGreenL_of_lvl_eq rfl
      · have hL : 2 * (lvl y / 2) + 1 = lvl y := by omega
        have hL3 : 2 * (lvl y / 2) + 3 = lvl y + 2 := by omega
        rw [hL, hL3]; exact mod_pow_add2_eq_iff.2.2 ⟨rfl, hsy⟩
    · by_cases h2 : lvl y < lvl x
      · simp only [h1, h2, ↓reduceIte] at hgt
        cases hv : vdirOf x y <;> cases hpx : decide (lvl x % 2 = 1) <;>
          cases hh : hasHSide x y <;> cases hpy : decide (lvl y % 2 = 1) <;>
          simp [greenTop, hv, hpx, hh, hpy] at hgt
        have hsucc := hasHSide_imp_lvl_succ h2 hh
        have hsy : sdir y = false := by rw [← vdirOf_succ_of_lvl_succ hsucc, hv]; rfl
        have hodd : lvl y % 2 = 1 := of_decide_eq_true hpy
        have hL : 2 * (lvl y / 2) + 1 = lvl y := by omega
        have hL3 : 2 * (lvl y / 2) + 3 = lvl y + 2 := by omega
        refine ⟨lvl y / 2, ?_, ?_⟩
        · rw [hL, inGreenL_gt_iff h2]
          have hd := two_pow_lvl_dvd x
          have ho := div_two_pow_lvl_odd x
          rw [hsucc] at hd ho
          rcases hd with ⟨q, hq⟩
          have hpos1 : 0 < 2 ^ (lvl y + 1) := Nat.pow_pos (by omega)
          have hdiv : (x + 1) / 2 ^ (lvl y + 1) = q := by rw [hq, Nat.mul_div_cancel_left _ hpos1]
          rw [hdiv] at ho
          have h4 : 2 ^ (lvl y + 2) = 2 ^ (lvl y + 1) * 2 := by rw [Nat.pow_succ]
          rw [hq, h4, Nat.mul_mod_mul_left, ho, Nat.mul_one, Nat.pow_succ, Nat.mul_comm]
        · rw [hL, hL3]; exact mod_pow_add2_eq_iff.2.2 ⟨rfl, hsy⟩
      · simp only [h1, h2, ↓reduceIte] at hgt
        have hlt : lvl x < lvl y := by omega
        cases hpy : decide (lvl y % 2 = 1) <;> cases hh : hasHSide x y <;> cases hsy : sdir y <;>
          simp [greenTop, hpy, hh, hsy] at hgt
        have hodd : lvl y % 2 = 1 := of_decide_eq_true hpy
        have hL : 2 * (lvl y / 2) + 1 = lvl y := by omega
        have hL3 : 2 * (lvl y / 2) + 3 = lvl y + 2 := by omega
        refine ⟨lvl y / 2, ?_, ?_⟩
        · rw [hL]; exact (hasVSide_iff_inGreenL_strict hlt).1 hh
        · rw [hL, hL3]; exact mod_pow_add2_eq_iff.2.2 ⟨rfl, hsy⟩
  · rintro ⟨m, hinx, hmy⟩
    have hL3 : 2 * m + 3 = (2 * m + 1) + 2 := by omega
    rw [hL3] at hmy
    rcases mod_pow_add2_eq_iff.2.1 hmy with ⟨hly, hsy⟩
    have hpy : decide (lvl y % 2 = 1) = true := by rw [hly]; simp
    unfold robTileAt; dsimp only
    by_cases h1 : lvl x = lvl y
    · simp only [h1, ↓reduceIte, greenTop, hsy, hpy]
    · by_cases h2 : lvl y < lvl x
      · simp only [h1, h2, ↓reduceIte]
        have hmod := (inGreenL_gt_iff (by omega : 2 * m + 1 < lvl x)).1 hinx
        have hpos : 0 < 2 ^ (2 * m + 1) := Nat.pow_pos (by omega)
        have h4 : 2 ^ (2 * m + 3) = 2 ^ (2 * m + 1) * 4 := by
          rw [Nat.pow_succ, Nat.pow_succ, Nat.mul_assoc]
        have h1' := Nat.div_add_mod (x + 1) (2 ^ (2 * m + 3))
        rw [hL3, hmod, ← hL3, h4] at h1'
        set q := (x + 1) / (2 ^ (2 * m + 1) * 4)
        have hfact1 : x + 1 = 2 ^ (2 * m + 1) * (4 * q + 2) := by
          have ha : 2 ^ (2 * m + 1) * 4 * q = 2 ^ (2 * m + 1) * (4 * q) := Nat.mul_assoc _ _ _
          have hb : 2 * 2 ^ (2 * m + 1) = 2 ^ (2 * m + 1) * 2 := Nat.mul_comm _ _
          rw [Nat.mul_add]; omega
        have hfact : x + 1 = 2 ^ (2 * m + 2) * (2 * q + 1) := by
          have ha : 2 ^ (2 * m + 2) = 2 ^ (2 * m + 1) * 2 := Nat.pow_succ _ _
          rw [ha, Nat.mul_assoc, hfact1]; congr 1; omega
        have hlx : lvl x = 2 * m + 2 := lvl_eq_iff.2 ⟨⟨_, hfact⟩, by
          have hpos2 : 0 < 2 ^ (2 * m + 2) := Nat.pow_pos (by omega)
          rw [hfact, Nat.mul_div_cancel_left _ hpos2]; omega⟩
        have hsucc : lvl x = lvl y + 1 := by omega
        have hvd : vdirOf x y = true := by
          have hv := vdirOf_succ_of_lvl_succ hsucc
          rw [hsy] at hv; cases v : vdirOf x y <;> simp [v] at hv ⊢
        have hpx : decide (lvl x % 2 = 1) = false := by rw [hlx]; simp
        have hh : hasHSide x y = true := by
          unfold hasHSide hasVSide
          rw [hly, hfact1, Nat.mul_div_cancel_left _ hpos]
          simp only [decide_eq_true_eq]; omega
        simp [greenTop, hvd, hpx, hh, hpy]
      · simp only [h1, h2, ↓reduceIte]
        have hlt : lvl x < lvl y := by omega
        have hh : hasHSide x y = true := (hasVSide_iff_inGreenL_strict hlt).2 (by rw [hly]; exact hinx)
        simp [greenTop, hpy, hh, hsy]

private theorem greenLeft_robTileAt_iff (x y : ℕ) :
    greenLeft (robTileAt x y) = true ↔
      ∃ m, inGreenL y (2 * m + 1) = true ∧ (x + 1) % 2 ^ (2 * m + 3) = 2 ^ (2 * m + 1) := by
  have h := greenBot_robTileAt_iff y x
  rw [robTileAt_swap x y, greenBot_swapRob] at h
  exact h

private theorem greenRight_robTileAt_iff (x y : ℕ) :
    greenRight (robTileAt x y) = true ↔
      ∃ m, inGreenL y (2 * m + 1) = true ∧ (x + 1) % 2 ^ (2 * m + 3) = 3 * 2 ^ (2 * m + 1) := by
  have h := greenTop_robTileAt_iff y x
  rw [robTileAt_swap x y, greenTop_swapRob] at h
  exact h

private theorem greenBot_not_greenTop (x y : ℕ) :
    ¬ (greenBot (robTileAt x y) = true ∧ greenTop (robTileAt x y) = true) := by
  cases robTileAt x y with
  | cross dH dV g => cases dH <;> cases dV <;> cases g <;> decide
  | vArm d g ms hp pc =>
      cases d <;> cases g <;> cases ms with
      | none => cases hp <;> cases pc <;> decide
      | some b => cases b <;> cases hp <;> cases pc <;> decide
  | hArm d g ms hp pc =>
      cases d <;> cases g <;> cases ms with
      | none => cases hp <;> cases pc <;> decide
      | some b => cases b <;> cases hp <;> cases pc <;> decide

/-! Laminarity of odd-level Green squares and obstruction functions `obsUp`/`obsDown`. -/

private theorem laminar_odd_not_edge {u m1 m2 : ℕ} (hlt : m1 < m2)
    (hin : inGreenL u (2 * m1 + 1) = true) :
    (u + 1) % 2 ^ (2 * m2 + 3) ≠ 2 ^ (2 * m2 + 1) ∧
    (u + 1) % 2 ^ (2 * m2 + 3) ≠ 3 * 2 ^ (2 * m2 + 1) := by
  rw [inGreenL_odd_iff] at hin
  have hle : 2 * m1 + 3 ≤ 2 * m2 + 1 := by omega
  have hdvd : 2 ^ (2 * m1 + 3) ∣ 2 ^ (2 * m2 + 1) := Nat.pow_dvd_pow 2 hle
  have hpos : 0 < 2 ^ (2 * m1 + 1) := Nat.pow_pos (by omega)
  have h4 : 2 ^ (2 * m2 + 3) = 2 ^ (2 * m2 + 1) * 4 := by
    rw [Nat.pow_succ, Nat.pow_succ, Nat.mul_assoc]
  constructor
  · intro heq
    have hd : 2 ^ (2 * m2 + 1) ∣ u + 1 := by
      have h1 := Nat.div_add_mod (u + 1) (2 ^ (2 * m2 + 3))
      rw [heq, h4] at h1
      refine ⟨4 * ((u + 1) / (2 ^ (2 * m2 + 1) * 4)) + 1, ?_⟩
      have hmul : 2 ^ (2 * m2 + 1) * 4 * ((u + 1) / (2 ^ (2 * m2 + 1) * 4)) =
          2 ^ (2 * m2 + 1) * (4 * ((u + 1) / (2 ^ (2 * m2 + 1) * 4))) := Nat.mul_assoc _ _ _
      rw [Nat.mul_add, Nat.mul_one]; omega
    have h0 : (u + 1) % 2 ^ (2 * m1 + 3) = 0 := Nat.mod_eq_zero_of_dvd (Nat.dvd_trans hdvd hd)
    omega
  · intro heq
    have hd : 2 ^ (2 * m2 + 1) ∣ u + 1 := by
      have h1 := Nat.div_add_mod (u + 1) (2 ^ (2 * m2 + 3))
      rw [heq, h4] at h1
      refine ⟨4 * ((u + 1) / (2 ^ (2 * m2 + 1) * 4)) + 3, ?_⟩
      have hmul : 2 ^ (2 * m2 + 1) * 4 * ((u + 1) / (2 ^ (2 * m2 + 1) * 4)) =
          2 ^ (2 * m2 + 1) * (4 * ((u + 1) / (2 ^ (2 * m2 + 1) * 4))) := Nat.mul_assoc _ _ _
      have h3 : 2 ^ (2 * m2 + 1) * 3 = 3 * 2 ^ (2 * m2 + 1) := Nat.mul_comm _ _
      rw [Nat.mul_add]; omega
    have h0 : (u + 1) % 2 ^ (2 * m1 + 3) = 0 := Nat.mod_eq_zero_of_dvd (Nat.dvd_trans hdvd hd)
    omega

def obsUpAt (x : ℕ) : ℕ → Bool
  | 0 => false
  | y + 1 =>
      let t := robTileAt x y
      if greenBot t then false else if greenTop t then true else obsUpAt x y

def scanUpAt (x y : ℕ) : ℕ → Bool
  | 0 => false
  | k + 1 =>
      let t := robTileAt x y
      if greenTop t then false else if greenBot t then true else scanUpAt x (y + 1) k

def obsDownAt (x y : ℕ) : Bool := scanUpAt x (y + 1) (4 * (x + 1))
def obsRightAt (x y : ℕ) : Bool := obsUpAt y x
def obsLeftAt (x y : ℕ) : Bool := obsDownAt y x

private theorem scanUpAt_add_of_hit {x y a b : ℕ}
    (hhit : ∃ k < a, greenTop (robTileAt x (y + k)) = true ∨ greenBot (robTileAt x (y + k)) = true) :
    scanUpAt x y (a + b) = scanUpAt x y a := by
  induction a generalizing y with
  | zero => rcases hhit with ⟨k, hk, _⟩; omega
  | succ a ih =>
      rw [Nat.succ_add]
      unfold scanUpAt; dsimp only
      by_cases ht : greenTop (robTileAt x y) = true
      · simp [ht]
      · by_cases hb : greenBot (robTileAt x y) = true
        · simp [ht, hb]
        · simp only [ht, hb, Bool.false_eq_true, ↓reduceIte]
          apply ih
          rcases hhit with ⟨k, hk, hcond⟩
          cases k with
          | zero => simp at hcond; rcases hcond with h1 | h2 <;> contradiction
          | succ k' =>
              refine ⟨k', by omega, ?_⟩
              simpa [Nat.add_assoc, Nat.add_comm 1 k'] using hcond

private theorem scanUpAt_eq_false_of_none {x y n : ℕ}
    (hnone : ∀ k, greenTop (robTileAt x (y + k)) = false ∧ greenBot (robTileAt x (y + k)) = false) :
    scanUpAt x y n = false := by
  induction n generalizing y with
  | zero => rfl
  | succ n ih =>
      unfold scanUpAt; dsimp only
      have h0 := hnone 0
      simp only [Nat.add_zero] at h0
      rw [h0.1, h0.2]
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact ih (fun k => by simpa [Nat.add_assoc, Nat.add_comm 1 k] using hnone (k + 1))

private theorem obsDownAt_step (x y : ℕ) :
    obsDownAt x y =
      if greenTop (robTileAt x (y + 1)) then false
      else if greenBot (robTileAt x (y + 1)) then true
      else obsDownAt x (y + 1) := by
  unfold obsDownAt
  have hstep : 4 * (x + 1) = (4 * x + 3) + 1 := by omega
  conv_lhs => rw [hstep]; unfold scanUpAt
  dsimp only
  by_cases ht : greenTop (robTileAt x (y + 1)) = true
  · simp [ht]
  · by_cases hb : greenBot (robTileAt x (y + 1)) = true
    · simp [ht, hb]
    · simp only [ht, hb, Bool.false_eq_true, ↓reduceIte]
      by_cases hex : ∃ m, inGreenL x (2 * m + 1) = true
      · rcases hex with ⟨m, hm⟩
        have hle : 2 ^ (2 * m + 1) ≤ x + 1 := by
          have hm' := inGreenL_odd_iff.1 hm
          have h1 : (x + 1) % 2 ^ (2 * m + 3) ≤ x + 1 := Nat.mod_le _ _
          omega
        have hp4 : 2 ^ (2 * m + 3) = 4 * 2 ^ (2 * m + 1) := by
          rw [Nat.pow_succ, Nat.pow_succ]; omega
        have hlen : 2 ^ (2 * m + 3) ≤ 4 * (x + 1) := by omega
        set P := 2 ^ (2 * m + 3)
        set target := 2 ^ (2 * m + 1)
        have hPpos : 0 < P := Nat.pow_pos (by omega)
        have htlP : target < P := by omega
        set r := (y + 2) % P
        have hrlt : r < P := Nat.mod_lt _ hPpos
        have hrne : r ≠ target := by
          intro heq
          exact hb ((greenBot_robTileAt_iff x (y + 1)).2 ⟨m, hm, heq⟩)
        let k := if r < target then target - r - 1 else P + target - r - 1
        have hk_lt : k < 4 * x + 3 := by
          dsimp only [k]
          split_ifs with hlt <;> omega
        have hk_mod : (y + 2 + k + 1) % P = target := by
          dsimp only [k]
          split_ifs with hlt
          · have : y + 2 + (target - r - 1) + 1 = P * ((y + 2) / P) + target := by
              have := Nat.div_add_mod (y + 2) P; omega
            rw [this, Nat.mul_add_mod, Nat.mod_eq_of_lt htlP]
          · have : y + 2 + (P + target - r - 1) + 1 = P * ((y + 2) / P + 1) + target := by
              have := Nat.div_add_mod (y + 2) P
              rw [Nat.mul_succ]; omega
            rw [this, Nat.mul_add_mod, Nat.mod_eq_of_lt htlP]
        have hk_mod' : (y + 2 + k + 1) % 2 ^ (2 * m + 3) = 2 ^ (2 * m + 1) := hk_mod
        have hhit : ∃ k < 4 * x + 3,
            greenTop (robTileAt x (y + 2 + k)) = true ∨ greenBot (robTileAt x (y + 2 + k)) = true :=
          ⟨k, hk_lt, Or.inr ((greenBot_robTileAt_iff x (y + 2 + k)).2 ⟨m, hm, hk_mod'⟩)⟩
        rw [show y + 1 + 1 = y + 2 by omega, show 4 * (x + 1) = (4 * x + 3) + 1 by omega]
        exact (scanUpAt_add_of_hit hhit).symm
      · have hnone : ∀ k, greenTop (robTileAt x (y + 2 + k)) = false ∧
            greenBot (robTileAt x (y + 2 + k)) = false := by
          intro k
          constructor
          · cases h : greenTop (robTileAt x (y + 2 + k)) with
            | false => rfl
            | true =>
                rcases (greenTop_robTileAt_iff _ _).1 h with ⟨m, hm, _⟩
                exact False.elim (hex ⟨m, hm⟩)
          · cases h : greenBot (robTileAt x (y + 2 + k)) with
            | false => rfl
            | true =>
                rcases (greenBot_robTileAt_iff _ _).1 h with ⟨m, hm, _⟩
                exact False.elim (hex ⟨m, hm⟩)
        rw [show y + 1 + 1 = y + 2 by omega,
          scanUpAt_eq_false_of_none hnone, scanUpAt_eq_false_of_none hnone]

private theorem obsRightAt_step (x y : ℕ) :
    obsRightAt (x + 1) y =
      if greenLeft (robTileAt x y) then false
      else if greenRight (robTileAt x y) then true
      else obsRightAt x y := by
  have h1 : obsRightAt (x + 1) y =
      if greenBot (robTileAt y x) then false
      else if greenTop (robTileAt y x) then true
      else obsUpAt y x := rfl
  rw [h1, robTileAt_swap x y, greenBot_swapRob, greenTop_swapRob]
  rfl

private theorem obsLeftAt_step (x y : ℕ) :
    obsLeftAt x y =
      if greenRight (robTileAt (x + 1) y) then false
      else if greenLeft (robTileAt (x + 1) y) then true
      else obsLeftAt (x + 1) y := by
  change obsDownAt y x = _
  rw [obsDownAt_step y x, robTileAt_swap (x + 1) y, greenTop_swapRob, greenBot_swapRob]
  rfl

/-! Exact characterization of `obsCol` and `obsRow` inside and outside Green squares. -/

def obsColAt (x y : ℕ) : Bool := obsUpAt x y || obsDownAt x y
def obsRowAt (x y : ℕ) : Bool := obsRightAt x y || obsLeftAt x y

def findSmallestGreenFrom (x y : ℕ) : ℕ → ℕ → Option ℕ
  | _, 0 => none
  | m, fuel + 1 =>
      if strictInGreenL x (2 * m + 1) && strictInGreenL y (2 * m + 1) then some m
      else findSmallestGreenFrom x y (m + 1) fuel

def smallestGreen (x y : ℕ) : Option ℕ :=
  findSmallestGreenFrom x y 0 (min x y + 1)

def isFreeAtLevel (u L : ℕ) : Bool :=
  (List.range (L / 2)).all (fun j => !inGreenL u (2 * j + 1))

private theorem isFreeAtLevel_iff {u m : ℕ} :
    isFreeAtLevel u (2 * m + 1) = true ↔ ∀ j < m, inGreenL u (2 * j + 1) = false := by
  unfold isFreeAtLevel
  have hdiv : (2 * m + 1) / 2 = m := by omega
  rw [hdiv, List.all_eq_true]
  simp only [List.mem_range, Bool.not_eq_true']

private theorem findSmallestGreenFrom_spec {x y m0 fuel m : ℕ}
    (h : findSmallestGreenFrom x y m0 fuel = some m) :
    m0 ≤ m ∧ m < m0 + fuel ∧
    strictInGreenL x (2 * m + 1) = true ∧ strictInGreenL y (2 * m + 1) = true ∧
    ∀ j, m0 ≤ j → j < m →
      ¬ (strictInGreenL x (2 * j + 1) = true ∧ strictInGreenL y (2 * j + 1) = true) := by
  induction fuel generalizing m0 with
  | zero => simp [findSmallestGreenFrom] at h
  | succ f ih =>
      unfold findSmallestGreenFrom at h
      by_cases hc : strictInGreenL x (2 * m0 + 1) = true ∧ strictInGreenL y (2 * m0 + 1) = true
      · simp [hc.1, hc.2] at h
        subst h
        exact ⟨le_refl _, by omega, hc.1, hc.2, fun j h1 h2 => by omega⟩
      · have hcf : (strictInGreenL x (2 * m0 + 1) && strictInGreenL y (2 * m0 + 1)) = false := by
          cases hx : strictInGreenL x (2 * m0 + 1) <;> cases hy : strictInGreenL y (2 * m0 + 1) <;>
            simp_all
        rw [hcf] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
        rcases ih h with ⟨h1, h2, h3, h4, h5⟩
        refine ⟨by omega, by omega, h3, h4, ?_⟩
        intro j hj1 hj2
        by_cases heq : j = m0
        · subst heq; exact hc
        · exact h5 j (by omega) hj2

private theorem findSmallestGreenFrom_none {x y m0 fuel : ℕ}
    (h : findSmallestGreenFrom x y m0 fuel = none) :
    ∀ j, m0 ≤ j → j < m0 + fuel →
      ¬ (strictInGreenL x (2 * j + 1) = true ∧ strictInGreenL y (2 * j + 1) = true) := by
  induction fuel generalizing m0 with
  | zero => intro j h1 h2; omega
  | succ f ih =>
      unfold findSmallestGreenFrom at h
      cases hcond : (strictInGreenL x (2 * m0 + 1) && strictInGreenL y (2 * m0 + 1)) with
      | true => rw [hcond] at h; simp at h
      | false =>
          rw [hcond] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
          intro j h1 h2
          by_cases heq : j = m0
          · subst heq
            rintro ⟨hx, hy⟩; rw [hx, hy] at hcond; simp at hcond
          · exact ih h j (by omega) (by omega)

private theorem strictInGreenL_bound {u m : ℕ} (h : strictInGreenL u (2 * m + 1) = true) :
    m ≤ u := by
  rw [strictInGreenL_odd_iff] at h
  have h1 : (u + 1) % 2 ^ (2 * m + 3) ≤ u + 1 := Nat.mod_le _ _
  have h2 : 2 * m + 1 < 2 ^ (2 * m + 1) := Nat.lt_two_pow_self
  omega

private theorem smallestGreen_none_iff {x y : ℕ} :
    smallestGreen x y = none ↔
      ∀ m, ¬ (strictInGreenL x (2 * m + 1) = true ∧ strictInGreenL y (2 * m + 1) = true) := by
  unfold smallestGreen
  constructor
  · intro h m ⟨hx, hy⟩
    have hm1 := strictInGreenL_bound hx
    have hm2 := strictInGreenL_bound hy
    exact findSmallestGreenFrom_none h m (Nat.zero_le _) (by omega) ⟨hx, hy⟩
  · intro hall
    cases h : findSmallestGreenFrom x y 0 (min x y + 1) with
    | none => rfl
    | some m =>
        rcases findSmallestGreenFrom_spec h with ⟨_, _, hx, hy, _⟩
        exact False.elim (hall m ⟨hx, hy⟩)

def greenLeftEnd (u m : ℕ) : ℕ :=
  u + 2 ^ (2 * m + 1) - ((u + 1) % 2 ^ (2 * m + 3))

private theorem greenLeftEnd_spec {u m : ℕ} (h : strictInGreenL u (2 * m + 1) = true) :
    let a := greenLeftEnd u m
    a < u ∧ u < a + 2 * 2 ^ (2 * m + 1) ∧
    (a + 1) % 2 ^ (2 * m + 3) = 2 ^ (2 * m + 1) ∧
    (a + 2 * 2 ^ (2 * m + 1) + 1) % 2 ^ (2 * m + 3) = 3 * 2 ^ (2 * m + 1) ∧
    (∀ w, a < w → w < a + 2 * 2 ^ (2 * m + 1) →
      strictInGreenL w (2 * m + 1) = true ∧ greenLeftEnd w m = a) := by
  rw [strictInGreenL_odd_iff] at h
  set P := 2 ^ (2 * m + 3)
  set L := 2 ^ (2 * m + 1)
  set r := (u + 1) % P
  have hP4 : P = 4 * L := by
    dsimp only [P, L]; rw [Nat.pow_succ, Nat.pow_succ]; omega
  have hP' : 2 ^ (2 * m + 1 + 2) = 4 * L := hP4
  have hdiv : u + 1 = P * ((u + 1) / P) + r := (Nat.div_add_mod (u + 1) P).symm
  have hr_le : r ≤ u + 1 := Nat.mod_le _ _
  have ha_eq : greenLeftEnd u m + 1 = P * ((u + 1) / P) + L := by
    unfold greenLeftEnd; dsimp only [P, L, r] at *; omega
  have ha_lt : greenLeftEnd u m < u := by
    unfold greenLeftEnd; dsimp only [P, L, r] at *; omega
  have hu_lt : u < greenLeftEnd u m + 2 * L := by
    unfold greenLeftEnd; dsimp only [P, L, r] at *; omega
  have hL_lt : L < P := by omega
  have h3L_lt : 3 * L < P := by omega
  refine ⟨ha_lt, hu_lt, ?_, ?_, ?_⟩
  · rw [ha_eq, Nat.mul_add_mod, Nat.mod_eq_of_lt hL_lt]
  · have : greenLeftEnd u m + 2 * L + 1 = P * ((u + 1) / P) + 3 * L := by omega
    rw [this, Nat.mul_add_mod, Nat.mod_eq_of_lt h3L_lt]
  · intro w hwa hwb
    have hw_eq : w + 1 = P * ((u + 1) / P) + (L + (w - greenLeftEnd u m)) := by omega
    have hw_lt : L + (w - greenLeftEnd u m) < P := by omega
    have hw_mod : (w + 1) % P = L + (w - greenLeftEnd u m) := by
      rw [hw_eq, Nat.mul_add_mod, Nat.mod_eq_of_lt hw_lt]
    constructor
    · rw [strictInGreenL_odd_iff]
      dsimp only [P, L] at hw_mod ⊢; omega
    · change w + L - (w + 1) % P = greenLeftEnd u m
      rw [hw_mod]
      omega

/-! Key obstruction theorem: inside `G_{2m+1}` (when `smallestGreen x y = some m` and `¬ isGreenBorder`),
    `obsColAt x y = !isFreeAtLevel x (2*m+1)` and `obsRowAt x y = !isFreeAtLevel y (2*m+1)`! -/

private theorem obsUpAt_eq_false_of_no_top {x a y : ℕ}
    (hbot : greenBot (robTileAt x a) = true)
    (hlt : a < y)
    (hnot : ∀ w, a < w → w < y → greenTop (robTileAt x w) = false) :
    obsUpAt x y = false := by
  obtain ⟨d, rfl⟩ : ∃ d, y = a + 1 + d := ⟨y - a - 1, by omega⟩
  induction d with
  | zero => simp [obsUpAt, hbot]
  | succ d ih =>
      rw [show a + 1 + (d + 1) = (a + 1 + d) + 1 by omega]
      simp only [obsUpAt]
      have ht : greenTop (robTileAt x (a + 1 + d)) = false := hnot _ (by omega) (by omega)
      rw [ht]
      by_cases hb : greenBot (robTileAt x (a + 1 + d)) = true
      · simp [hb]
      · simp [hb]
        exact ih (by omega) (fun w hw1 hw2 => hnot w hw1 (by omega))

private theorem obsUpAt_eq_true_of_top {x a y : ℕ}
    (htop : greenTop (robTileAt x a) = true)
    (hlt : a < y)
    (hnot : ∀ w, a < w → w < y → greenBot (robTileAt x w) = false) :
    obsUpAt x y = true := by
  obtain ⟨d, rfl⟩ : ∃ d, y = a + 1 + d := ⟨y - a - 1, by omega⟩
  induction d with
  | zero =>
      have hnb : greenBot (robTileAt x a) = false := by
        cases h : greenBot (robTileAt x a) with
        | false => rfl
        | true => exact False.elim (greenBot_not_greenTop x a ⟨h, htop⟩)
      simp [obsUpAt, hnb, htop]
  | succ d ih =>
      rw [show a + 1 + (d + 1) = (a + 1 + d) + 1 by omega]
      simp only [obsUpAt]
      have hb : greenBot (robTileAt x (a + 1 + d)) = false := hnot _ (by omega) (by omega)
      rw [hb]
      by_cases ht : greenTop (robTileAt x (a + 1 + d)) = true
      · simp [ht]
      · simp [ht]
        exact ih (by omega) (fun w hw1 hw2 => hnot w hw1 (by omega))

private theorem obsDownAt_eq_false_of_no_bot {x y b : ℕ}
    (htop : greenTop (robTileAt x b) = true)
    (hlt : y < b)
    (hnot : ∀ w, y < w → w < b → greenBot (robTileAt x w) = false) :
    obsDownAt x y = false := by
  obtain ⟨d, hd⟩ : ∃ d, b = y + 1 + d := ⟨b - y - 1, by omega⟩
  induction d generalizing y with
  | zero =>
      rw [obsDownAt_step]
      have : y + 1 = b := by omega
      rw [this, htop]; rfl
  | succ d ih =>
      rw [obsDownAt_step]
      by_cases ht : greenTop (robTileAt x (y + 1)) = true
      · simp [ht]
      · have hb : greenBot (robTileAt x (y + 1)) = false := hnot (y + 1) (by omega) (by omega)
        simp [ht, hb]
        exact ih (by omega) (fun w hw1 hw2 => hnot w (by omega) hw2) (by omega)

private theorem obsDownAt_eq_true_of_bot {x y b : ℕ}
    (hbot : greenBot (robTileAt x b) = true)
    (hlt : y < b)
    (hnot : ∀ w, y < w → w < b → greenTop (robTileAt x w) = false) :
    obsDownAt x y = true := by
  obtain ⟨d, hd⟩ : ∃ d, b = y + 1 + d := ⟨b - y - 1, by omega⟩
  induction d generalizing y with
  | zero =>
      rw [obsDownAt_step]
      have heq : y + 1 = b := by omega
      rw [heq]
      have hnt : greenTop (robTileAt x b) = false := by
        cases h : greenTop (robTileAt x b) with
        | false => rfl
        | true => exact False.elim (greenBot_not_greenTop x b ⟨hbot, h⟩)
      simp [hnt, hbot]
  | succ d ih =>
      rw [obsDownAt_step]
      have ht : greenTop (robTileAt x (y + 1)) = false := hnot (y + 1) (by omega) (by omega)
      by_cases hb : greenBot (robTileAt x (y + 1)) = true
      · simp [ht, hb]
      · simp [ht, hb]
        exact ih (by omega) (fun w hw1 hw2 => hnot w (by omega) hw2) (by omega)

private theorem mod_sub_lt_of_strict {u m1 m2 : ℕ} (hlt : m1 < m2)
    (hu : strictInGreenL u (2 * m2 + 1) = true)
    (h1 : inGreenL u (2 * m1 + 1) = true) :
    let a := greenLeftEnd u m2
    let b := a + 2 * 2 ^ (2 * m2 + 1)
    ∃ a1 b1, a < a1 ∧ a1 ≤ u ∧ u ≤ b1 ∧ b1 < b ∧
      b1 = a1 + 2 * 2 ^ (2 * m1 + 1) ∧
      (a1 + 1) % 2 ^ (2 * m1 + 3) = 2 ^ (2 * m1 + 1) ∧
      (b1 + 1) % 2 ^ (2 * m1 + 3) = 3 * 2 ^ (2 * m1 + 1) := by
  rw [inGreenL_odd_iff] at h1
  set P1 := 2 ^ (2 * m1 + 3)
  set L1 := 2 ^ (2 * m1 + 1)
  set P2 := 2 ^ (2 * m2 + 3)
  set L2 := 2 ^ (2 * m2 + 1)
  have hle : 2 * m1 + 3 ≤ 2 * m2 + 1 := by omega
  have hdvd : P1 ∣ L2 := Nat.pow_dvd_pow 2 hle
  have hP1 : P1 = 4 * L1 := by dsimp only [P1, L1]; rw [Nat.pow_succ, Nat.pow_succ]; omega
  have hP2 : P2 = 4 * L2 := by dsimp only [P2, L2]; rw [Nat.pow_succ, Nat.pow_succ]; omega
  have hsp := greenLeftEnd_spec hu
  set a := greenLeftEnd u m2
  set b := a + 2 * L2
  have ha_mod : (a + 1) % P2 = L2 := hsp.2.2.1
  have hb_mod : (b + 1) % P2 = 3 * L2 := hsp.2.2.2.1
  have hd_a : P1 ∣ a + 1 := by
    have h1' := Nat.div_add_mod (a + 1) P2
    rw [ha_mod] at h1'
    rcases hdvd with ⟨c2, hc2⟩
    refine ⟨4 * c2 * ((a + 1) / P2) + c2, ?_⟩
    rw [hP2, hc2] at h1' ⊢
    have hmul : P1 * (4 * c2 * ((a + 1) / (4 * (P1 * c2))) + c2) =
        4 * (P1 * c2) * ((a + 1) / (4 * (P1 * c2))) + P1 * c2 := by
      rw [Nat.mul_add]; congr 1
      rw [← Nat.mul_assoc, ← Nat.mul_assoc, Nat.mul_comm P1 4, Nat.mul_assoc 4 P1 c2]
    omega
  have hd_b : P1 ∣ b + 1 := by
    have h1' := Nat.div_add_mod (b + 1) P2
    rw [hb_mod] at h1'
    rcases hdvd with ⟨c2, hc2⟩
    refine ⟨4 * c2 * ((b + 1) / P2) + 3 * c2, ?_⟩
    rw [hP2, hc2] at h1' ⊢
    have hmul : P1 * (4 * c2 * ((b + 1) / (4 * (P1 * c2))) + 3 * c2) =
        4 * (P1 * c2) * ((b + 1) / (4 * (P1 * c2))) + 3 * (P1 * c2) := by
      rw [Nat.mul_add]; congr 1
      · rw [← Nat.mul_assoc, ← Nat.mul_assoc, Nat.mul_comm P1 4, Nat.mul_assoc 4 P1 c2]
      · rw [← Nat.mul_assoc, Nat.mul_comm P1 3, Nat.mul_assoc]
    omega
  set q := (u + 1) / P1
  set r := (u + 1) % P1
  have hdiv : u + 1 = P1 * q + r := (Nat.div_add_mod (u + 1) P1).symm
  have hr_lo : L1 ≤ r := h1.1
  have hr_hi : r ≤ 3 * L1 := h1.2
  have hL1_pos : 0 < L1 := Nat.pow_pos (by omega)
  have ha1_pos : 0 < P1 * q + L1 := by omega
  set a1 := P1 * q + L1 - 1
  set b1 := a1 + 2 * L1
  have ha1_eq : a1 + 1 = P1 * q + L1 := by dsimp only [a1]; omega
  have hb1_eq : b1 + 1 = P1 * q + 3 * L1 := by dsimp only [a1, b1]; omega
  have hL1_lt : L1 < P1 := by omega
  have h3L1_lt : 3 * L1 < P1 := by omega
  rcases hd_a with ⟨qa, hqa⟩
  rcases hd_b with ⟨qb, hqb⟩
  have hqa_le : qa ≤ q := by
    have ha_lt_u : a < u := hsp.1
    have : a + 1 < u + 1 := by omega
    rw [hqa, hdiv] at this
    by_contra hgt
    have : q + 1 ≤ qa := by omega
    have : P1 * (q + 1) ≤ P1 * qa := Nat.mul_le_mul_left P1 this
    rw [Nat.mul_succ] at this
    have : r < P1 := Nat.mod_lt _ (Nat.pow_pos (by omega))
    omega
  have hq_lt_qb : q < qb := by
    have hu_lt_b : u < b := hsp.2.1
    have : u + 1 < b + 1 := by omega
    rw [hqb, hdiv] at this
    by_contra hge
    have : P1 * qb ≤ P1 * q := Nat.mul_le_mul_left P1 (by omega)
    omega
  refine ⟨a1, b1, ?_, ?_, ?_, ?_, rfl, ?_, ?_⟩
  · have : P1 * qa ≤ P1 * q := Nat.mul_le_mul_left P1 hqa_le
    omega
  · omega
  · omega
  · change b1 < b
    have : P1 * (q + 1) ≤ P1 * qb := Nat.mul_le_mul_left P1 hq_lt_qb
    rw [Nat.mul_succ] at this
    omega
  · rw [ha1_eq, Nat.mul_add_mod, Nat.mod_eq_of_lt hL1_lt]
  · rw [hb1_eq, Nat.mul_add_mod, Nat.mod_eq_of_lt h3L1_lt]

private theorem obsColAt_inside_smallestGreen {x y m : ℕ}
    (hsg : smallestGreen x y = some m)
    (hngb : isGreenBorder (robTileAt x y) = false) :
    obsColAt x y = !isFreeAtLevel x (2 * m + 1) := by
  rcases findSmallestGreenFrom_spec hsg with ⟨_, _, hsx, hsy, hmin⟩
  have hsp := greenLeftEnd_spec hsy
  set yB := greenLeftEnd y m
  set yT := yB + 2 * 2 ^ (2 * m + 1)
  have hinx : inGreenL x (2 * m + 1) = true := by
    rw [strictInGreenL_odd_iff] at hsx; rw [inGreenL_odd_iff]; omega
  have hgb_yB : greenBot (robTileAt x yB) = true :=
    (greenBot_robTileAt_iff x yB).2 ⟨m, hinx, hsp.2.2.1⟩
  have hgt_yT : greenTop (robTileAt x yT) = true :=
    (greenTop_robTileAt_iff x yT).2 ⟨m, hinx, hsp.2.2.2.1⟩
  cases hfree : isFreeAtLevel x (2 * m + 1) with
  | true =>
      have hno_edge : ∀ w, yB < w → w < yT →
          greenTop (robTileAt x w) = false ∧ greenBot (robTileAt x w) = false := by
        intro w hw1 hw2
        have hsw := (hsp.2.2.2.2 w hw1 hw2).1
        have hinw : inGreenL w (2 * m + 1) = true := by
          rw [strictInGreenL_odd_iff] at hsw; rw [inGreenL_odd_iff]; omega
        constructor
        · cases h : greenTop (robTileAt x w) with
          | false => rfl
          | true =>
              rcases (greenTop_robTileAt_iff x w).1 h with ⟨j, hjx, hjw⟩
              by_cases hjlt : j < m
              · have := (isFreeAtLevel_iff.1 hfree) j hjlt; rw [this] at hjx; cases hjx
              · by_cases hjeq : j = m
                · subst hjeq
                  rw [strictInGreenL_odd_iff] at hsw; omega
                · exact False.elim ((laminar_odd_not_edge (by omega : m < j) hinw).2 hjw)
        · cases h : greenBot (robTileAt x w) with
          | false => rfl
          | true =>
              rcases (greenBot_robTileAt_iff x w).1 h with ⟨j, hjx, hjw⟩
              by_cases hjlt : j < m
              · have := (isFreeAtLevel_iff.1 hfree) j hjlt; rw [this] at hjx; cases hjx
              · by_cases hjeq : j = m
                · subst hjeq
                  rw [strictInGreenL_odd_iff] at hsw; omega
                · exact False.elim ((laminar_odd_not_edge (by omega : m < j) hinw).1 hjw)
      have hu : obsUpAt x y = false :=
        obsUpAt_eq_false_of_no_top hgb_yB hsp.1 (fun w hw1 hw2 => (hno_edge w hw1 (by omega)).1)
      have hd : obsDownAt x y = false :=
        obsDownAt_eq_false_of_no_bot hgt_yT hsp.2.1 (fun w hw1 hw2 => (hno_edge w (by omega) hw2).2)
      simp [obsColAt, hu, hd]
  | false =>
      have hex : ∃ j < m, inGreenL x (2 * j + 1) = true := by
        by_contra hall
        have hf : isFreeAtLevel x (2 * m + 1) = true := isFreeAtLevel_iff.2 (fun j hj => by
          cases h : inGreenL x (2 * j + 1) with
          | false => rfl
          | true => exact False.elim (hall ⟨j, hj, h⟩))
        rw [hf] at hfree; cases hfree
      rcases hex with ⟨j, hjm, hxj⟩
      have hno_straddle : ∀ (k : ℕ), k < m → inGreenL x (2 * k + 1) = true →
          inGreenL y (2 * k + 1) = false := by
        intro k hkm hxk
        cases h : inGreenL y (2 * k + 1) with
        | false => rfl
        | true =>
            have hiny := h
            rw [inGreenL_odd_iff] at h
            by_cases hbot : (y + 1) % 2 ^ (2 * k + 3) = 2 ^ (2 * k + 1)
            · have := (greenBot_robTileAt_iff x y).2 ⟨k, hxk, hbot⟩
              simp [isGreenBorder, this] at hngb
            · by_cases htop : (y + 1) % 2 ^ (2 * k + 3) = 3 * 2 ^ (2 * k + 1)
              · have := (greenTop_robTileAt_iff x y).2 ⟨k, hxk, htop⟩
                simp [isGreenBorder, this] at hngb
              · have hsyk : strictInGreenL y (2 * k + 1) = true := by
                  rw [strictInGreenL_odd_iff]; omega
                rw [inGreenL_odd_iff] at hxk
                by_cases hlf : (x + 1) % 2 ^ (2 * k + 3) = 2 ^ (2 * k + 1)
                · have := (greenLeft_robTileAt_iff x y).2 ⟨k, hiny, hlf⟩
                  simp [isGreenBorder, this] at hngb
                · by_cases hrt : (x + 1) % 2 ^ (2 * k + 3) = 3 * 2 ^ (2 * k + 1)
                  · have := (greenRight_robTileAt_iff x y).2 ⟨k, hiny, hrt⟩
                    simp [isGreenBorder, this] at hngb
                  · have hsxk : strictInGreenL x (2 * k + 1) = true := by
                      rw [strictInGreenL_odd_iff]; omega
                    exact False.elim (hmin k (Nat.zero_le _) hkm ⟨hsxk, hsyk⟩)
      have hnyj : inGreenL y (2 * j + 1) = false := hno_straddle j hjm hxj
      have hsub : ∃ a1 b1, yB < a1 ∧ a1 ≤ b1 ∧ b1 < yT ∧
          greenBot (robTileAt x a1) = true ∧ greenTop (robTileAt x b1) = true ∧ (b1 < y ∨ y < a1) := by
        set Pj := 2 ^ (2 * j + 3)
        set Lj := 2 ^ (2 * j + 1)
        set Pm := 2 ^ (2 * m + 3)
        set Lm := 2 ^ (2 * m + 1)
        have hPj : Pj = 4 * Lj := by dsimp only [Pj, Lj]; rw [Nat.pow_succ, Nat.pow_succ]; omega
        have hle : 2 * j + 3 ≤ 2 * m + 1 := by omega
        have hdvd : Pj ∣ Lm := Nat.pow_dvd_pow 2 hle
        have hLj_pos : 0 < Lj := Nat.pow_pos (by omega)
        have hPj_le : Pj ≤ Lm := Nat.le_of_dvd (Nat.pow_pos (by omega)) hdvd
        have hyB_dvd : Pj ∣ yB + 1 := by
          have h1' := Nat.div_add_mod (yB + 1) Pm
          rw [hsp.2.2.1] at h1'
          have hPm4 : Pm = 4 * Lm := by dsimp only [Pm, Lm]; rw [Nat.pow_succ, Nat.pow_succ]; omega
          rcases hdvd with ⟨c, hc⟩
          refine ⟨4 * c * ((yB + 1) / Pm) + c, ?_⟩
          rw [hPm4, hc] at h1' ⊢
          have hmul : Pj * (4 * c * ((yB + 1) / (4 * (Pj * c))) + c) =
              4 * (Pj * c) * ((yB + 1) / (4 * (Pj * c))) + Pj * c := by
            rw [Nat.mul_add]; congr 1
            rw [← Nat.mul_assoc, ← Nat.mul_assoc, Nat.mul_comm Pj 4, Nat.mul_assoc 4 Pj c]
          omega
        rcases hyB_dvd with ⟨qB, hqB⟩
        let a1 := Pj * qB + Lj - 1
        let b1 := a1 + 2 * Lj
        have ha1_eq : a1 + 1 = Pj * qB + Lj := by omega
        have hb1_eq : b1 + 1 = Pj * qB + 3 * Lj := by omega
        have ha1_gt : yB < a1 := by omega
        have hb1_lt : b1 < yT := by omega
        have ha1_mod : (a1 + 1) % Pj = Lj := by
          rw [ha1_eq, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
        have hb1_mod : (b1 + 1) % Pj = 3 * Lj := by
          rw [hb1_eq, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
        have hnot_between : ¬ (a1 ≤ y ∧ y ≤ b1) := by
          rintro ⟨h1, h2⟩
          have hy_eq : y + 1 = Pj * qB + (Lj + (y - a1)) := by omega
          have hy_mod : (y + 1) % Pj = Lj + (y - a1) := by
            rw [hy_eq, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
          have hiny : inGreenL y (2 * j + 1) = true := by
            rw [inGreenL_odd_iff]; dsimp only [Pj, Lj] at hy_mod ⊢; omega
          rw [hiny] at hnyj; cases hnyj
        refine ⟨a1, b1, ha1_gt, by omega, hb1_lt,
          (greenBot_robTileAt_iff x a1).2 ⟨j, hxj, ha1_mod⟩,
          (greenTop_robTileAt_iff x b1).2 ⟨j, hxj, hb1_mod⟩, by omega⟩
      have hedge_pair : ∀ w, yB < w → w < yT →
          (greenTop (robTileAt x w) = true →
            ∃ w', yB < w' ∧ w' < w ∧ greenBot (robTileAt x w') = true ∧ (w' < y → w < y)) ∧
          (greenBot (robTileAt x w) = true →
            ∃ w', w < w' ∧ w' < yT ∧ greenTop (robTileAt x w') = true ∧ (y < w' → y < w)) := by
        intro w hw1 hw2
        have hsw := (hsp.2.2.2.2 w hw1 hw2).1
        have hinw : inGreenL w (2 * m + 1) = true := by
          rw [strictInGreenL_odd_iff] at hsw; rw [inGreenL_odd_iff]; omega
        constructor
        · intro hgtw
          rcases (greenTop_robTileAt_iff x w).1 hgtw with ⟨k, hxk, hwk⟩
          have hkm : k < m := by
            by_contra hge
            by_cases heq : k = m
            · subst heq; rw [strictInGreenL_odd_iff] at hsw; omega
            · exact (laminar_odd_not_edge (by omega : m < k) hinw).2 hwk
          have hinwk : inGreenL w (2 * k + 1) = true := by
            rw [inGreenL_odd_iff]; omega
          rcases mod_sub_lt_of_strict hkm hsw hinwk with ⟨a1, b1, ha1, hwa, hwb, hb1, hb1eq, ha1m, hb1m⟩
          have hweq : w = b1 := by
            have hd : 2 ^ (2 * k + 3) ∣ (b1 + 1) - (w + 1) := by
              have h1 := Nat.div_add_mod (b1 + 1) (2 ^ (2 * k + 3))
              have h2 := Nat.div_add_mod (w + 1) (2 ^ (2 * k + 3))
              rw [hb1m] at h1; rw [hwk] at h2
              have hqle : (w + 1) / 2 ^ (2 * k + 3) ≤ (b1 + 1) / 2 ^ (2 * k + 3) :=
                Nat.div_le_div_right (by omega)
              have hmul_le : 2 ^ (2 * k + 3) * ((w + 1) / 2 ^ (2 * k + 3)) ≤
                  2 ^ (2 * k + 3) * ((b1 + 1) / 2 ^ (2 * k + 3)) :=
                Nat.mul_le_mul_left _ hqle
              refine ⟨(b1 + 1) / 2 ^ (2 * k + 3) - (w + 1) / 2 ^ (2 * k + 3), ?_⟩
              rw [Nat.mul_sub]; omega
            have hP4 : 2 ^ (2 * k + 3) = 4 * 2 ^ (2 * k + 1) := by
              rw [Nat.pow_succ, Nat.pow_succ]; omega
            have hLkpos : 0 < 2 ^ (2 * k + 1) := Nat.pow_pos (by omega)
            rcases hd with ⟨c, hc⟩
            have hc0 : c = 0 := by
              by_contra hne
              have : 2 ^ (2 * k + 3) ≤ 2 ^ (2 * k + 3) * c := Nat.le_mul_of_pos_right _ (by omega)
              omega
            subst hc0; rw [Nat.mul_zero] at hc; omega
          subst hweq
          have ha1_gt : yB < a1 := by
            have := (hsp.2.2.2.2 w hw1 hw2).2
            rw [this] at ha1; exact ha1
          have hLkpos : 0 < 2 ^ (2 * k + 1) := Nat.pow_pos (by omega)
          refine ⟨a1, ha1_gt, by omega, (greenBot_robTileAt_iff x a1).2 ⟨k, hxk, ha1m⟩, ?_⟩
          intro ha1y
          by_contra hyb
          have hiny : inGreenL y (2 * k + 1) = true := by
            have h1 := Nat.div_add_mod (a1 + 1) (2 ^ (2 * k + 3))
            rw [ha1m] at h1
            have hy_eq : y + 1 = 2 ^ (2 * k + 3) * ((a1 + 1) / 2 ^ (2 * k + 3)) +
                (2 ^ (2 * k + 1) + (y - a1)) := by omega
            have hP4 : 2 ^ (2 * k + 3) = 4 * 2 ^ (2 * k + 1) := by
              rw [Nat.pow_succ, Nat.pow_succ]; omega
            have hym : (y + 1) % 2 ^ (2 * k + 3) = 2 ^ (2 * k + 1) + (y - a1) := by
              rw [hy_eq, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
            rw [inGreenL_odd_iff]; omega
          have := hno_straddle k hkm hxk; rw [hiny] at this; cases this
        · intro hgbw
          rcases (greenBot_robTileAt_iff x w).1 hgbw with ⟨k, hxk, hwk⟩
          have hkm : k < m := by
            by_contra hge
            by_cases heq : k = m
            · subst heq; rw [strictInGreenL_odd_iff] at hsw; omega
            · exact (laminar_odd_not_edge (by omega : m < k) hinw).1 hwk
          have hinwk : inGreenL w (2 * k + 1) = true := by
            rw [inGreenL_odd_iff]; omega
          rcases mod_sub_lt_of_strict hkm hsw hinwk with ⟨a1, b1, ha1, hwa, hwb, hb1, hb1eq, ha1m, hb1m⟩
          have hweq : w = a1 := by
            have hd : 2 ^ (2 * k + 3) ∣ (w + 1) - (a1 + 1) := by
              have h1 := Nat.div_add_mod (w + 1) (2 ^ (2 * k + 3))
              have h2 := Nat.div_add_mod (a1 + 1) (2 ^ (2 * k + 3))
              rw [hwk] at h1; rw [ha1m] at h2
              have hqle : (a1 + 1) / 2 ^ (2 * k + 3) ≤ (w + 1) / 2 ^ (2 * k + 3) :=
                Nat.div_le_div_right (by omega)
              have hmul_le : 2 ^ (2 * k + 3) * ((a1 + 1) / 2 ^ (2 * k + 3)) ≤
                  2 ^ (2 * k + 3) * ((w + 1) / 2 ^ (2 * k + 3)) :=
                Nat.mul_le_mul_left _ hqle
              refine ⟨(w + 1) / 2 ^ (2 * k + 3) - (a1 + 1) / 2 ^ (2 * k + 3), ?_⟩
              rw [Nat.mul_sub]; omega
            have hP4 : 2 ^ (2 * k + 3) = 4 * 2 ^ (2 * k + 1) := by
              rw [Nat.pow_succ, Nat.pow_succ]; omega
            have hLkpos : 0 < 2 ^ (2 * k + 1) := Nat.pow_pos (by omega)
            rcases hd with ⟨c, hc⟩
            have hc0 : c = 0 := by
              by_contra hne
              have : 2 ^ (2 * k + 3) ≤ 2 ^ (2 * k + 3) * c := Nat.le_mul_of_pos_right _ (by omega)
              omega
            subst hc0; rw [Nat.mul_zero] at hc; omega
          subst hweq
          have hb1_lt : b1 < yT := by
            have := (hsp.2.2.2.2 w hw1 hw2).2
            rw [this] at hb1; exact hb1
          have hLkpos : 0 < 2 ^ (2 * k + 1) := Nat.pow_pos (by omega)
          refine ⟨b1, by omega, hb1_lt, (greenTop_robTileAt_iff x b1).2 ⟨k, hxk, hb1m⟩, ?_⟩
          intro hyb1
          by_contra hya
          have hiny : inGreenL y (2 * k + 1) = true := by
            have h1 := Nat.div_add_mod (w + 1) (2 ^ (2 * k + 3))
            rw [ha1m] at h1
            have hy_eq : y + 1 = 2 ^ (2 * k + 3) * ((w + 1) / 2 ^ (2 * k + 3)) +
                (2 ^ (2 * k + 1) + (y - w)) := by omega
            have hP4 : 2 ^ (2 * k + 3) = 4 * 2 ^ (2 * k + 1) := by
              rw [Nat.pow_succ, Nat.pow_succ]; omega
            have hym : (y + 1) % 2 ^ (2 * k + 3) = 2 ^ (2 * k + 1) + (y - w) := by
              rw [hy_eq, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
            rw [inGreenL_odd_iff]; omega
          have := hno_straddle k hkm hxk; rw [hiny] at this; cases this
      rcases hsub with ⟨a1, b1, ha1, ha1b1, hb1, hgba1, hgtb1, hside⟩
      rcases hside with hb1_lt_y | hy_lt_a1
      · have hlast : ∃ w, yB < w ∧ w < y ∧ greenTop (robTileAt x w) = true ∧
            ∀ u, w < u → u < y → greenTop (robTileAt x u) = false := by
          have hmaxW : ∀ n, (∃ w, b1 ≤ w ∧ w < b1 + n ∧ greenTop (robTileAt x w) = true) →
              ∃ w, b1 ≤ w ∧ w < b1 + n ∧ greenTop (robTileAt x w) = true ∧
                ∀ u, w < u → u < b1 + n → greenTop (robTileAt x u) = false := by
            intro n
            induction n with
            | zero => rintro ⟨w, h1, h2, _⟩; omega
            | succ n ih =>
                rintro ⟨w, h1, h2, hw⟩
                by_cases htop : greenTop (robTileAt x (b1 + n)) = true
                · exact ⟨b1 + n, by omega, by omega, htop, fun u hu1 hu2 => by omega⟩
                · have htopf : greenTop (robTileAt x (b1 + n)) = false := by
                    cases h : greenTop (robTileAt x (b1 + n)) with
                    | false => rfl | true => exact False.elim (htop h)
                  have hw' : w < b1 + n := by
                    by_contra hge; have : w = b1 + n := by omega
                    subst this; exact htop hw
                  rcases ih ⟨w, h1, hw', hw⟩ with ⟨w0, hw01, hw02, hw0t, hall⟩
                  refine ⟨w0, hw01, by omega, hw0t, fun u hu1 hu2 => ?_⟩
                  by_cases heq : u = b1 + n
                  · subst heq; exact htopf
                  · exact hall u hu1 (by omega)
          rcases hmaxW (y - b1) ⟨b1, le_refl _, by omega, hgtb1⟩ with ⟨w, hw1, hw2, hwt, hall⟩
          have hy_eq : b1 + (y - b1) = y := by omega
          rw [hy_eq] at hw2 hall
          exact ⟨w, by omega, hw2, hwt, hall⟩
        rcases hlast with ⟨w, hw1, hw2, hwt, hnoT⟩
        have hnoB : ∀ u, w < u → u < y → greenBot (robTileAt x u) = false := by
          intro u hu1 hu2
          cases h : greenBot (robTileAt x u) with
          | false => rfl
          | true =>
              rcases (hedge_pair u (by omega) (by omega)).2 h with ⟨u', huu', hu'T, hu'top, hlt⟩
              have hu'y : u' < y := by
                by_contra hge
                have hgt : y < u' := by
                  by_cases heq : u' = y
                  · subst heq; simp [isGreenBorder, hu'top] at hngb
                  · omega
                have := hlt hgt; omega
              have := hnoT u' (by omega) hu'y; rw [hu'top] at this; cases this
        have hu : obsUpAt x y = true := obsUpAt_eq_true_of_top hwt hw2 hnoB
        simp [obsColAt, hu]
      · have hfirst : ∃ w, y < w ∧ w < yT ∧ greenBot (robTileAt x w) = true ∧
            ∀ u, y < u → u < w → greenBot (robTileAt x u) = false := by
          have hminW : ∀ n, (∃ w, y < w ∧ w ≤ y + n ∧ greenBot (robTileAt x w) = true) →
              ∃ w, y < w ∧ w ≤ y + n ∧ greenBot (robTileAt x w) = true ∧
                ∀ u, y < u → u < w → greenBot (robTileAt x u) = false := by
            intro n
            induction n with
            | zero => rintro ⟨w, h1, h2, _⟩; omega
            | succ n ih =>
                rintro ⟨w, h1, h2, hw⟩
                by_cases hex' : ∃ w', y < w' ∧ w' ≤ y + n ∧ greenBot (robTileAt x w') = true
                · rcases ih hex' with ⟨w0, hw01, hw02, hw0b, hall⟩
                  exact ⟨w0, hw01, by omega, hw0b, hall⟩
                · have hweq : w = y + n + 1 := by
                    by_contra hne; exact hex' ⟨w, h1, by omega, hw⟩
                  subst hweq
                  refine ⟨y + n + 1, by omega, le_refl _, hw, fun u hu1 hu2 => ?_⟩
                  cases h : greenBot (robTileAt x u) with
                  | false => rfl
                  | true => exact False.elim (hex' ⟨u, hu1, by omega, h⟩)
          rcases hminW (a1 - y) ⟨a1, hy_lt_a1, by omega, hgba1⟩ with ⟨w, hw1, hw2, hwb, hall⟩
          exact ⟨w, hw1, by omega, hwb, hall⟩
        rcases hfirst with ⟨w, hw1, hw2, hwb, hnoB⟩
        have hnoT : ∀ u, y < u → u < w → greenTop (robTileAt x u) = false := by
          intro u hu1 hu2
          cases h : greenTop (robTileAt x u) with
          | false => rfl
          | true =>
              rcases (hedge_pair u (by omega) (by omega)).1 h with ⟨u', hu'B, hu'u, hu'bot, hlt⟩
              have hyu' : y < u' := by
                by_contra hge
                have hlt' : u' < y := by
                  by_cases heq : u' = y
                  · subst heq; simp [isGreenBorder, hu'bot] at hngb
                  · omega
                have := hlt hlt'; omega
              have := hnoB u' hyu' (by omega); rw [hu'bot] at this; cases this
        have hd : obsDownAt x y = true := obsDownAt_eq_true_of_bot hwb hw1 hnoT
        simp [obsColAt, hd]

private theorem obsRowAt_inside_smallestGreen {x y m : ℕ}
    (hsg : smallestGreen x y = some m)
    (hngb : isGreenBorder (robTileAt x y) = false) :
    obsRowAt x y = !isFreeAtLevel y (2 * m + 1) := by
  have hsg' : smallestGreen y x = some m := by
    unfold smallestGreen at hsg ⊢
    have hmin_eq : min y x = min x y := Nat.min_comm y x
    rw [hmin_eq]
    have hswap : ∀ m0 fuel, findSmallestGreenFrom y x m0 fuel = findSmallestGreenFrom x y m0 fuel := by
      intro m0 fuel
      induction fuel generalizing m0 with
      | zero => rfl
      | succ f ih =>
          unfold findSmallestGreenFrom
          rw [Bool.and_comm, ih]
    rw [hswap]; exact hsg
  have hngb' : isGreenBorder (robTileAt y x) = false := by
    rw [robTileAt_swap x y, isGreenBorder_swapRob]; exact hngb
  have h := obsColAt_inside_smallestGreen hsg' hngb'
  simpa [obsRowAt, obsColAt, obsRightAt, obsLeftAt] using h

private theorem obsColAt_outside_imp_not_greenBot_below {x y : ℕ}
    (hsg : smallestGreen x (y + 1) = none)
    (hngb : isGreenBorder (robTileAt x (y + 1)) = false)
    (hgb : greenBot (robTileAt x y) = true) : False := by
  rcases (greenBot_robTileAt_iff x y).1 hgb with ⟨m, hinx, hmy⟩
  have hP4 : 2 ^ (2 * m + 3) = 4 * 2 ^ (2 * m + 1) := by
    rw [Nat.pow_succ, Nat.pow_succ]; omega
  have hLpos : 0 < 2 ^ (2 * m + 1) := Nat.pow_pos (by omega)
  have hLge2 : 2 ≤ 2 ^ (2 * m + 1) := by
    calc 2 = 2 ^ 1 := by decide
      _ ≤ 2 ^ (2 * m + 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have hmy1 : (y + 2) % 2 ^ (2 * m + 3) = 2 ^ (2 * m + 1) + 1 := by
    have h1 := Nat.div_add_mod (y + 1) (2 ^ (2 * m + 3))
    rw [hmy] at h1
    have h2 : y + 2 = 2 ^ (2 * m + 3) * ((y + 1) / 2 ^ (2 * m + 3)) + (2 ^ (2 * m + 1) + 1) := by
      omega
    rw [h2, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  have hsy1 : strictInGreenL (y + 1) (2 * m + 1) = true := by
    rw [strictInGreenL_odd_iff, show y + 1 + 1 = y + 2 by omega]; omega
  have hiny1 : inGreenL (y + 1) (2 * m + 1) = true := by
    rw [inGreenL_odd_iff, show y + 1 + 1 = y + 2 by omega]; omega
  rw [inGreenL_odd_iff] at hinx
  by_cases hlf : (x + 1) % 2 ^ (2 * m + 3) = 2 ^ (2 * m + 1)
  · have := (greenLeft_robTileAt_iff x (y + 1)).2 ⟨m, hiny1, hlf⟩
    simp [isGreenBorder, this] at hngb
  · by_cases hrt : (x + 1) % 2 ^ (2 * m + 3) = 3 * 2 ^ (2 * m + 1)
    · have := (greenRight_robTileAt_iff x (y + 1)).2 ⟨m, hiny1, hrt⟩
      simp [isGreenBorder, this] at hngb
    · have hsx : strictInGreenL x (2 * m + 1) = true := by
        rw [strictInGreenL_odd_iff]; omega
      exact (smallestGreen_none_iff.1 hsg) m ⟨hsx, hsy1⟩

private theorem obsRowAt_outside_imp_not_greenLeft_left {x y : ℕ}
    (hsg : smallestGreen (x + 1) y = none)
    (hngb : isGreenBorder (robTileAt (x + 1) y) = false)
    (hgl : greenLeft (robTileAt x y) = true) : False := by
  have hsg' : smallestGreen y (x + 1) = none := by
    rw [smallestGreen_none_iff] at hsg ⊢
    intro m ⟨hy, hx⟩; exact hsg m ⟨hx, hy⟩
  have hngb' : isGreenBorder (robTileAt y (x + 1)) = false := by
    rw [robTileAt_swap (x + 1) y, isGreenBorder_swapRob]; exact hngb
  have hgb : greenBot (robTileAt y x) = true := by
    rw [robTileAt_swap x y, greenBot_swapRob]; exact hgl
  exact obsColAt_outside_imp_not_greenBot_below hsg' hngb' hgb

private theorem smallestGreen_step_x {x y : ℕ}
    (hngbL : isGreenBorder (robTileAt x y) = false)
    (hngbR : isGreenBorder (robTileAt (x + 1) y) = false) :
    smallestGreen (x + 1) y = smallestGreen x y := by
  have hequiv : ∀ m,
      (strictInGreenL x (2 * m + 1) = true ∧ strictInGreenL y (2 * m + 1) = true) ↔
      (strictInGreenL (x + 1) (2 * m + 1) = true ∧ strictInGreenL y (2 * m + 1) = true) := by
    intro m
    set P := 2 ^ (2 * m + 3)
    set L := 2 ^ (2 * m + 1)
    have hP4 : P = 4 * L := by dsimp only [P, L]; rw [Nat.pow_succ, Nat.pow_succ]; omega
    have hLpos : 0 < L := Nat.pow_pos (by omega)
    constructor
    · rintro ⟨hx, hy⟩
      refine ⟨?_, hy⟩
      have hiny : inGreenL y (2 * m + 1) = true := by
        rw [strictInGreenL_odd_iff] at hy; rw [inGreenL_odd_iff]; omega
      rw [strictInGreenL_odd_iff] at hx
      have hx' : L < (x + 1) % P ∧ (x + 1) % P < 3 * L := hx
      have hm1 : (x + 2) % P = (x + 1) % P + 1 := by
        have h1 := Nat.div_add_mod (x + 1) P
        have h2 : x + 2 = P * ((x + 1) / P) + ((x + 1) % P + 1) := by omega
        rw [h2, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
      by_cases hrt : (x + 2) % P = 3 * L
      · have hrt' : (x + 1 + 1) % 2 ^ (2 * m + 3) = 3 * 2 ^ (2 * m + 1) := by
          rw [show x + 1 + 1 = x + 2 by omega]; exact hrt
        have := (greenRight_robTileAt_iff (x + 1) y).2 ⟨m, hiny, hrt'⟩
        simp [isGreenBorder, this] at hngbR
      · rw [strictInGreenL_odd_iff, show x + 1 + 1 = x + 2 by omega]
        dsimp only [P, L] at hm1 hrt hx' ⊢; omega
    · rintro ⟨hx1, hy⟩
      refine ⟨?_, hy⟩
      have hiny : inGreenL y (2 * m + 1) = true := by
        rw [strictInGreenL_odd_iff] at hy; rw [inGreenL_odd_iff]; omega
      rw [strictInGreenL_odd_iff, show x + 1 + 1 = x + 2 by omega] at hx1
      have hx1' : L < (x + 2) % P ∧ (x + 2) % P < 3 * L := hx1
      have hpos1 : 0 < (x + 2) % P := by omega
      have hm0 : (x + 1) % P + 1 = (x + 2) % P := by
        have h1 := Nat.div_add_mod (x + 1) P
        by_cases hwrap : (x + 1) % P + 1 = P
        · have h2 : x + 2 = P * ((x + 1) / P + 1) := by rw [Nat.mul_succ]; omega
          rw [h2, Nat.mul_mod_right] at hpos1; omega
        · have hPpos : 0 < P := by dsimp only [P]; exact Nat.pow_pos (by omega)
          have hltP : (x + 1) % P + 1 < P := by
            have := Nat.mod_lt (x + 1) hPpos; omega
          have h2 : x + 2 = P * ((x + 1) / P) + ((x + 1) % P + 1) := by omega
          rw [h2, Nat.mul_add_mod, Nat.mod_eq_of_lt hltP]
      by_cases hlf : (x + 1) % P = L
      · have := (greenLeft_robTileAt_iff x y).2 ⟨m, hiny, hlf⟩
        simp [isGreenBorder, this] at hngbL
      · rw [strictInGreenL_odd_iff]; dsimp only [P, L] at hm0 hlf hx1' ⊢; omega
  cases h1 : smallestGreen x y with
  | none =>
      rw [smallestGreen_none_iff] at h1 ⊢
      intro m h; exact h1 m ((hequiv m).2 h)
  | some m =>
      rcases findSmallestGreenFrom_spec h1 with ⟨_, _, hx, hy, hmin⟩
      cases h2 : smallestGreen (x + 1) y with
      | none =>
          exact False.elim ((smallestGreen_none_iff.1 h2) m ((hequiv m).1 ⟨hx, hy⟩))
      | some m' =>
          rcases findSmallestGreenFrom_spec h2 with ⟨_, _, hx', hy', hmin'⟩
          have hle1 : m' ≤ m := by
            by_contra hgt
            exact hmin' m (Nat.zero_le _) (by omega) ((hequiv m).1 ⟨hx, hy⟩)
          have hle2 : m ≤ m' := by
            by_contra hgt
            exact hmin m' (Nat.zero_le _) (by omega) ((hequiv m').2 ⟨hx', hy'⟩)
          congr 1; omega

private theorem smallestGreen_step_y {x y : ℕ}
    (hngbB : isGreenBorder (robTileAt x y) = false)
    (hngbT : isGreenBorder (robTileAt x (y + 1)) = false) :
    smallestGreen x (y + 1) = smallestGreen x y := by
  have hswap : ∀ a b, smallestGreen a b = smallestGreen b a := by
    intro a b
    unfold smallestGreen
    rw [Nat.min_comm a b]
    have hloop : ∀ m0 fuel, findSmallestGreenFrom a b m0 fuel = findSmallestGreenFrom b a m0 fuel := by
      intro m0 fuel
      induction fuel generalizing m0 with
      | zero => rfl
      | succ f ih => unfold findSmallestGreenFrom; rw [Bool.and_comm, ih]
    exact hloop 0 (min b a + 1)
  rw [hswap x (y + 1), hswap x y]
  have hngbL : isGreenBorder (robTileAt y x) = false := by
    rw [robTileAt_swap x y, isGreenBorder_swapRob]; exact hngbB
  have hngbR : isGreenBorder (robTileAt (y + 1) x) = false := by
    rw [robTileAt_swap x (y + 1), isGreenBorder_swapRob]; exact hngbT
  exact smallestGreen_step_x hngbL hngbR

/-! Counting free indices strictly between `a` and `b` at level `2 * m + 1`. -/

def countFreeBetween (a b L : ℕ) : ℕ :=
  ((List.range (b - (a + 1))).filter (fun k => isFreeAtLevel (a + 1 + k) L)).length

private theorem countFreeBetween_self (a L : ℕ) : countFreeBetween a (a + 1) L = 0 := by
  simp [countFreeBetween]

private theorem countFreeBetween_step {a b L : ℕ} (h : a < b) :
    countFreeBetween a (b + 1) L =
      countFreeBetween a b L + if isFreeAtLevel b L then 1 else 0 := by
  unfold countFreeBetween
  have hsub : b + 1 - (a + 1) = (b - (a + 1)) + 1 := by omega
  rw [hsub, List.range_succ, List.filter_append, List.length_append]
  have heq : a + 1 + (b - (a + 1)) = b := by omega
  cases hf : isFreeAtLevel b L <;> simp [heq, hf]

/-! Forward tile assignment `fwdTile M x y` and proof of `not_halts_tilesPlane`. -/

def encHDir (Q : ℕ) : Option (Bool × ℕ) → ℕ
  | none => 2 * Q
  | some (false, q) => q
  | some (true, q) => Q + q

def fwdTile (M : OneWayTM) (x y : ℕ) : TileData :=
  let R := M.1
  let Q := M.2.1
  let rob := robTileAt x y
  let oU := obsUpAt x y
  let oD := obsDownAt x y
  let oR := obsRightAt x y
  let oL := obsLeftAt x y
  let obsC := oU || oD
  let obsR_ := oR || oL
  let gb := isGreenBorder rob
  let base : TileData :=
    { robIdx := natOfRob rob
      px := x % 4
      py := y % 4
      obsU := oU
      obsD := oD
      obsR := oR
      obsL := oL
      vSym := 0
      vHead := Q
      hL := 2 * Q
      hR := 2 * Q
      initCnt := R + 1 }
  if gb then base
  else
    match smallestGreen x y with
    | none => base
    | some m =>
        let L := 2 * m + 1
        let xL := greenLeftEnd x m
        let yB := greenLeftEnd y m
        let cx := countFreeBetween xL x L
        let ty := countFreeBetween yB y L
        let cfg := runTM M ty
        let q := cfg.1
        let pos := cfg.2.1
        let tape := cfg.2.2
        let tr := tmLookup M q (tape pos)
        if !obsC && !obsR_ then
          let hL_ :=
            if cx = pos ∧ !tr.2.2 then tr.1
            else if cx = pos + 1 ∧ tr.2.2 then Q + tr.1
            else 2 * Q
          let hR_ :=
            if cx = pos ∧ tr.2.2 then Q + tr.1
            else if cx + 1 = pos ∧ !tr.2.2 then tr.1
            else 2 * Q
          { base with
            vSym := tape cx
            vHead := if cx = pos then q else Q
            hL := hL_
            hR := hR_
            initCnt := min cx (R + 1) }
        else if obsC && !obsR_ then
          let h_ :=
            if pos + 1 = cx ∧ tr.2.2 then Q + tr.1
            else if pos = cx ∧ !tr.2.2 then tr.1
            else 2 * Q
          { base with
            hL := h_
            hR := h_
            initCnt := min cx (R + 1) }
        else if !obsC && obsR_ then
          { base with
            vSym := tape cx
            vHead := if cx = pos then q else Q }
        else base

private theorem runTM_never_halts {M : OneWayTM} (hWF : WFOneWayTM M) (hNH : ¬ TMHalts M)
    (t : ℕ) :
    (runTM M t).1 < M.2.1 ∧
    (tmLookup M (runTM M t).1 ((runTM M t).2.2 (runTM M t).2.1)).1 < M.2.1 ∧
    (∀ i, (runTM M t).2.2 i < 5) ∧
    (runTM M t).2.2 0 = 1 ∧
    (∀ i, (runTM M t).2.2 i = 1 ↔ i = 0) := by
  have hinv := runTM_invariants hWF t
  rcases hinv with ⟨hqle, hsyms, hdollar⟩
  have hzero : (runTM M t).2.2 0 = 1 := (hdollar 0).2 rfl
  have hqlt : (runTM M t).1 < M.2.1 := by
    by_contra hge
    have heq : (runTM M t).1 = M.2.1 := by omega
    exact hNH ⟨t, heq⟩
  have htr : (tmLookup M (runTM M t).1 ((runTM M t).2.2 (runTM M t).2.1)).1 < M.2.1 := by
    have hne : (runTM M (t + 1)).1 ≠ M.2.1 := fun h => hNH ⟨t + 1, h⟩
    have heq1 : (runTM M (t + 1)).1 =
        (tmLookup M (runTM M t).1 ((runTM M t).2.2 (runTM M t).2.1)).1 := by
      change (stepTM M (runTM M t)).1 = _
      unfold stepTM; dsimp only
      have hng : ¬ (runTM M t).1 ≥ M.2.1 := by omega
      simp [hng]
    rw [heq1] at hne
    have hle1 := (hWF.2.2.2.1 (runTM M t).1 hqlt ((runTM M t).2.2 (runTM M t).2.1)
      (hsyms (runTM M t).2.1)).1
    omega
  exact ⟨hqlt, htr, hsyms, hzero, hdollar⟩

private theorem runTM_pos_le (M : OneWayTM) (t : ℕ) : (runTM M t).2.1 ≤ t := by
  induction t with
  | zero => simp [runTM, runTMFrom]
  | succ t ih =>
      change (stepTM M (runTM M t)).2.1 ≤ t + 1
      unfold stepTM; dsimp only
      by_cases hq : (runTM M t).1 ≥ M.2.1
      · simp only [hq, ↓reduceIte]; omega
      · simp only [hq, ↓reduceIte]
        cases (tmLookup M (runTM M t).1 ((runTM M t).2.2 (runTM M t).2.1)).2.2 <;>
          simp only [↓reduceIte, Bool.false_eq_true] <;> omega

private theorem fwdTile_inRange {M : OneWayTM} (hWF : WFOneWayTM M) (hNH : ¬ TMHalts M)
    (x y : ℕ) : TileInRange M (fwdTile M x y) := by
  have hrob : natOfRob (robTileAt x y) < 80 := natOfRob_lt _
  have hpx : x % 4 < 4 := Nat.mod_lt _ (by omega)
  have hpy : y % 4 < 4 := Nat.mod_lt _ (by omega)
  unfold fwdTile; dsimp only
  cases hgb : isGreenBorder (robTileAt x y) with
  | true =>
      simp only [↓reduceIte]; unfold TileInRange; dsimp only
      exact ⟨hrob, hpx, hpy, by omega, by omega, by omega, by omega, by omega⟩
  | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      cases hsg : smallestGreen x y with
      | none =>
          unfold TileInRange; dsimp only
          exact ⟨hrob, hpx, hpy, by omega, by omega, by omega, by omega, by omega⟩
      | some m =>
          dsimp only
          have hnh := runTM_never_halts hWF hNH
            (countFreeBetween (greenLeftEnd y m) y (2 * m + 1))
          rcases hnh with ⟨hqlt, htrlt, hsyms, _, _⟩
          cases h1 : (!(obsUpAt x y || obsDownAt x y) && !(obsRightAt x y || obsLeftAt x y)) with
          | true =>
              simp only [↓reduceIte]; unfold TileInRange; dsimp only
              refine ⟨hrob, hpx, hpy, hsyms _, ?_, ?_, ?_, ?_⟩
              · split_ifs <;> omega
              · split_ifs <;> omega
              · split_ifs <;> omega
              · omega
          | false =>
              simp only [Bool.false_eq_true, ↓reduceIte]
              cases h2 : ((obsUpAt x y || obsDownAt x y) && !(obsRightAt x y || obsLeftAt x y)) with
              | true =>
                  simp only [↓reduceIte]; unfold TileInRange; dsimp only
                  refine ⟨hrob, hpx, hpy, by omega, by omega, ?_, ?_, ?_⟩
                  · split_ifs <;> omega
                  · split_ifs <;> omega
                  · omega
              | false =>
                  simp only [Bool.false_eq_true, ↓reduceIte]
                  cases h3 : (!(obsUpAt x y || obsDownAt x y) && (obsRightAt x y || obsLeftAt x y)) with
                  | true =>
                      simp only [↓reduceIte]; unfold TileInRange; dsimp only
                      refine ⟨hrob, hpx, hpy, hsyms _, ?_, by omega, by omega, by omega⟩
                      split_ifs <;> omega
                  | false =>
                      simp only [Bool.false_eq_true, ↓reduceIte]; unfold TileInRange; dsimp only
                      exact ⟨hrob, hpx, hpy, by omega, by omega, by omega, by omega, by omega⟩

private theorem fwdTile_rob (M : OneWayTM) (x y : ℕ) :
    (fwdTile M x y).robIdx = natOfRob (robTileAt x y) ∧
    robOfNat (fwdTile M x y).robIdx = robTileAt x y ∧
    (fwdTile M x y).px = x % 4 ∧ (fwdTile M x y).py = y % 4 ∧
    (fwdTile M x y).obsU = obsUpAt x y ∧ (fwdTile M x y).obsD = obsDownAt x y ∧
    (fwdTile M x y).obsR = obsRightAt x y ∧ (fwdTile M x y).obsL = obsLeftAt x y := by
  have hr : robOfNat (natOfRob (robTileAt x y)) = robTileAt x y :=
    robOfNat_natOfRob _ (robTileAt_valid x y)
  unfold fwdTile; dsimp only
  cases hgb : isGreenBorder (robTileAt x y) with
  | true => simp [hr]
  | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      cases smallestGreen x y with
      | none => exact ⟨rfl, hr, rfl, rfl, rfl, rfl, rfl, rfl⟩
      | some m =>
          dsimp only
          cases (!(obsUpAt x y || obsDownAt x y) && !(obsRightAt x y || obsLeftAt x y)) with
          | true => simp [hr]
          | false =>
              simp only [Bool.false_eq_true, ↓reduceIte]
              cases ((obsUpAt x y || obsDownAt x y) && !(obsRightAt x y || obsLeftAt x y)) with
              | true => simp [hr]
              | false =>
                  simp only [Bool.false_eq_true, ↓reduceIte]
                  cases (!(obsUpAt x y || obsDownAt x y) && (obsRightAt x y || obsLeftAt x y)) with
                  | true => simp [hr]
                  | false => simp [hr]

private theorem fwdTile_valid {M : OneWayTM} (hWF : WFOneWayTM M) (hNH : ¬ TMHalts M)
    (x y : ℕ) : tileValidD M (fwdTile M x y) = true := by
  have hbase := fwdTile_rob M x y
  unfold tileValidD
  dsimp only
  rw [Bool.and_eq_true]
  constructor
  · -- Parity check
    rw [hbase.1, hbase.2.2.1, hbase.2.2.2.1]
    split_ifs with hpar
    · rw [decide_eq_true_eq]
      have hxe : x % 2 = 0 := by omega
      have hye : y % 2 = 0 := by omega
      have hrob : robTileAt x y = .cross (decide (x % 4 = 0)) (decide (y % 4 = 0)) false := by
        unfold robTileAt; dsimp only
        rw [lvl_even hxe, lvl_even hye]
        simp only [↓reduceIte]
        congr 1
        · unfold sdir; rw [lvl_even hxe]; simp only [Nat.pow_zero, Nat.div_one, decide_eq_decide]; omega
        · unfold sdir; rw [lvl_even hye]; simp only [Nat.pow_zero, Nat.div_one, decide_eq_decide]; omega
      rw [hrob]
    · rfl
  · -- TM overlay check
    unfold isFreeD isHWireD obsColD obsRowD
    rw [hbase.2.1, hbase.2.2.2.2.1, hbase.2.2.2.2.2.1, hbase.2.2.2.2.2.2.1, hbase.2.2.2.2.2.2.2]
    by_cases hgb : isGreenBorder (robTileAt x y) = true
    · simp [hgb]
    · have hgbF : isGreenBorder (robTileAt x y) = false := by
        cases h : isGreenBorder (robTileAt x y) with | false => rfl | true => exact False.elim (hgb h)
      unfold fwdTile; simp only [hgbF, Bool.false_eq_true, ↓reduceIte]
      cases hsg : smallestGreen x y with
      | none =>
          dsimp only
          split_ifs <;> simp <;> omega
      | some m =>
          dsimp only
          have hnh := runTM_never_halts hWF hNH
            (countFreeBetween (greenLeftEnd y m) y (2 * m + 1))
          rcases hnh with ⟨hqlt, htrlt, hsyms, _, _⟩
          set obsC := obsUpAt x y || obsDownAt x y
          set obsR_ := obsRightAt x y || obsLeftAt x y
          cases hC : obsC <;> cases hR : obsR_ <;> simp only [Bool.not_false, Bool.not_true,
            Bool.and_true, Bool.and_false, ↓reduceIte]
          · -- Free cell
            set cx := countFreeBetween (greenLeftEnd x m) x (2 * m + 1)
            set ty := countFreeBetween (greenLeftEnd y m) y (2 * m + 1)
            set q := (runTM M ty).1
            set pos := (runTM M ty).2.1
            set tape := (runTM M ty).2.2
            by_cases hcp : cx = pos
            · simp only [hcp, ↓reduceIte]
              have hqlt' : q < M.2.1 := hqlt
              cases hdr : (tmLookup M q (tape pos)).2.2 <;>
                simp [hqlt', htrlt]
            · simp only [hcp, ↓reduceIte]
              cases hdr : (tmLookup M q (tape pos)).2.2 with
              | true =>
                  by_cases h1 : cx = pos + 1
                  · simp [h1]
                  · simp [h1]; omega
              | false =>
                  by_cases h2 : cx + 1 = pos
                  · simp [h2]; omega
                  · simp [h2]; omega
          · -- V-wire: not free, not H-wire -> true
            rfl
          · -- H-wire: hR = hL
            simp
          · -- Both obs: true
            rfl

private theorem fwdTile_matchH {M : OneWayTM} (hWF : WFOneWayTM M) (hNH : ¬ TMHalts M)
    (x y : ℕ) : matchHD M (fwdTile M x y) (fwdTile M (x + 1) y) = true := by
  have hbL := fwdTile_rob M x y
  have hbR := fwdTile_rob M (x + 1) y
  unfold matchHD
  dsimp only
  rw [Bool.and_eq_true]; refine ⟨?_, ?_⟩
  · -- First 4 conjuncts: ((robOk && parOk) && obsOk) && rowOk
    rw [Bool.and_eq_true]; refine ⟨?_, ?_⟩
    · rw [Bool.and_eq_true]; refine ⟨?_, ?_⟩
      · rw [Bool.and_eq_true]; refine ⟨?_, ?_⟩
        · -- RobMatchH
          rw [robMatchHB_iff, hbL.2.1, hbR.2.1]
          exact robTileAt_matchH x y
        · -- Parity
          rw [hbL.2.2.1, hbR.2.2.1, hbL.2.2.2.1, hbR.2.2.2.1]
          simp only [Bool.and_eq_true, decide_eq_true_eq]
          exact ⟨by omega, trivial⟩
      · -- Obstruction recurrences
        rw [hbL.2.1, hbR.2.1, hbL.2.2.2.2.2.2.1, hbR.2.2.2.2.2.2.1,
          hbL.2.2.2.2.2.2.2, hbR.2.2.2.2.2.2.2]
        rw [obsRightAt_step x y, obsLeftAt_step x y]
        simp
    · -- Row-active matching
      unfold isRowActiveD isFreeD obsColD obsRowD
      rw [hbL.2.1, hbR.2.1, hbL.2.2.2.2.1, hbL.2.2.2.2.2.1, hbL.2.2.2.2.2.2.1, hbL.2.2.2.2.2.2.2,
        hbR.2.2.2.2.2.2.1, hbR.2.2.2.2.2.2.2]
      by_cases hRAR : ((!isGreenBorder (robTileAt (x + 1) y)) && !(obsRightAt (x + 1) y || obsLeftAt (x + 1) y)) = true
      · simp only [hRAR, ↓reduceIte]
        have hngbR : isGreenBorder (robTileAt (x + 1) y) = false := by
          cases h : isGreenBorder (robTileAt (x + 1) y) with | false => rfl | true => simp [h] at hRAR
        have hnobsR : (obsRightAt (x + 1) y || obsLeftAt (x + 1) y) = false := by
          cases h : (obsRightAt (x + 1) y || obsLeftAt (x + 1) y) with | false => rfl | true => simp [h] at hRAR
        by_cases hglL : greenLeft (robTileAt x y) = true
        · simp only [hglL, ↓reduceIte]
          cases hsgR : smallestGreen (x + 1) y with
          | none =>
              exact False.elim (obsRowAt_outside_imp_not_greenLeft_left hsgR hngbR hglL)
          | some m =>
              rcases findSmallestGreenFrom_spec hsgR with ⟨_, _, hsxR, hsyR, hminR⟩
              have hspR := greenLeftEnd_spec hsxR
              have hx_eq : greenLeftEnd (x + 1) m = x := by
                by_contra hne
                have hlt : greenLeftEnd (x + 1) m < x := by omega
                have hsx := (hspR.2.2.2.2 x hlt (by omega)).1
                have hinx : inGreenL x (2 * m + 1) = true := by
                  rw [strictInGreenL_odd_iff] at hsx; rw [inGreenL_odd_iff]; omega
                rcases (greenLeft_robTileAt_iff x y).1 hglL with ⟨k, hinyk, hxk⟩
                have hkm : k < m := by
                  by_contra hge
                  by_cases heq : k = m
                  · subst heq; rw [strictInGreenL_odd_iff] at hsx; omega
                  · exact (laminar_odd_not_edge (by omega : m < k) hinx).1 hxk
                have hobsR := obsRowAt_inside_smallestGreen hsgR hngbR
                unfold obsRowAt at hobsR
                rw [hnobsR] at hobsR
                have hfreeY : isFreeAtLevel y (2 * m + 1) = true := by
                  cases hf : isFreeAtLevel y (2 * m + 1) with
                  | true => rfl | false => rw [hf] at hobsR; cases hobsR
                have := (isFreeAtLevel_iff.1 hfreeY) k hkm
                rw [this] at hinyk; cases hinyk
              have hobsC := obsColAt_inside_smallestGreen hsgR hngbR
              have hfreeX : isFreeAtLevel (x + 1) (2 * m + 1) = true := by
                rw [isFreeAtLevel_iff]
                intro j hjm
                have hle : 2 * j + 3 ≤ 2 * m + 1 := by omega
                have hdvd : 2 ^ (2 * j + 3) ∣ 2 ^ (2 * m + 1) := Nat.pow_dvd_pow 2 hle
                have h1 := Nat.div_add_mod (x + 1) (2 ^ (2 * m + 3))
                have hmx : (x + 1) % 2 ^ (2 * m + 3) = 2 ^ (2 * m + 1) := by
                  rw [← hx_eq]; exact hspR.2.2.1
                rw [hmx] at h1
                have hP4 : 2 ^ (2 * m + 3) = 4 * 2 ^ (2 * m + 1) := by
                  rw [Nat.pow_succ, Nat.pow_succ]; omega
                rcases hdvd with ⟨c, hc⟩
                have h2 : x + 2 = 2 ^ (2 * j + 3) * (4 * c * ((x + 1) / 2 ^ (2 * m + 3)) + c) + 1 := by
                  rw [hP4, hc] at h1 ⊢
                  have hmul : 2 ^ (2 * j + 3) * (4 * c * ((x + 1) / (4 * (2 ^ (2 * j + 3) * c))) + c) =
                      4 * (2 ^ (2 * j + 3) * c) * ((x + 1) / (4 * (2 ^ (2 * j + 3) * c))) +
                      2 ^ (2 * j + 3) * c := by
                    rw [Nat.mul_add]; congr 1
                    rw [← Nat.mul_assoc, ← Nat.mul_assoc, Nat.mul_comm (2 ^ (2 * j + 3)) 4,
                      Nat.mul_assoc 4 (2 ^ (2 * j + 3)) c]
                  omega
                have hlt1 : 1 < 2 ^ (2 * j + 3) := by
                  calc 1 < 2 ^ 1 := by decide
                    _ ≤ 2 ^ (2 * j + 3) := Nat.pow_le_pow_right (by omega) (by omega)
                have hmod1 : (x + 2) % 2 ^ (2 * j + 3) = 1 := by
                  rw [h2, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt1]
                have hLge2 : 2 ≤ 2 ^ (2 * j + 1) := by
                  calc 2 = 2 ^ 1 := by decide
                    _ ≤ 2 ^ (2 * j + 1) := Nat.pow_le_pow_right (by omega) (by omega)
                cases hin : inGreenL (x + 1) (2 * j + 1) with
                | false => rfl
                | true =>
                    rw [inGreenL_odd_iff, show x + 1 + 1 = x + 2 by omega] at hin; omega
              have hnobsC : (obsUpAt (x + 1) y || obsDownAt (x + 1) y) = false := by
                unfold obsColAt at hobsC; rw [hfreeX] at hobsC; exact hobsC
              have hcx0 : countFreeBetween (greenLeftEnd (x + 1) m) (x + 1) (2 * m + 1) = 0 := by
                rw [hx_eq]; exact countFreeBetween_self x (2 * m + 1)
              have hnh := runTM_never_halts hWF hNH
                (countFreeBetween (greenLeftEnd y m) y (2 * m + 1))
              unfold fwdTile
              simp only [hngbR, hsgR, hnobsC, hnobsR, hcx0, Bool.false_eq_true,
                Bool.not_false, Bool.and_true, ↓reduceIte, Nat.zero_min,
                Bool.and_eq_true, decide_eq_true_eq]
              refine ⟨?_, trivial⟩
              by_cases hp0 : 0 = (runTM M (countFreeBetween (greenLeftEnd y m) y (2 * m + 1))).2.1
              · have hpos0 : (runTM M (countFreeBetween (greenLeftEnd y m) y (2 * m + 1))).2.1 = 0 := hp0.symm
                rw [hpos0, hnh.2.2.2.1]
                have hdr := (hWF.2.2.2.2.1 (runTM M (countFreeBetween (greenLeftEnd y m) y (2 * m + 1))).1 hnh.1).2
                simp [hdr]
              · simp [hp0]
        · have hglLF : greenLeft (robTileAt x y) = false := by
            cases h : greenLeft (robTileAt x y) with | false => rfl | true => exact False.elim (hglL h)
          simp only [hglLF, Bool.false_eq_true, ↓reduceIte]
          by_cases hRAL : ((!isGreenBorder (robTileAt x y)) && !(obsRightAt x y || obsLeftAt x y)) = true
          · simp only [hRAL, ↓reduceIte]
            have hngbL : isGreenBorder (robTileAt x y) = false := by
              cases h : isGreenBorder (robTileAt x y) with | false => rfl | true => simp [h] at hRAL
            have hnobsL : (obsRightAt x y || obsLeftAt x y) = false := by
              cases h : (obsRightAt x y || obsLeftAt x y) with | false => rfl | true => simp [h] at hRAL
            have hsg_eq := smallestGreen_step_x hngbL hngbR
            cases hsgL : smallestGreen x y with
            | none =>
                have hsgR : smallestGreen (x + 1) y = none := by rw [hsg_eq, hsgL]
                unfold fwdTile
                simp only [hngbL, hngbR, hsgL, hsgR, Bool.false_eq_true, ↓reduceIte,
                  Bool.and_eq_true, decide_eq_true_eq]
                refine ⟨trivial, ?_⟩
                split_ifs <;> omega
            | some m =>
                have hsgR : smallestGreen (x + 1) y = some m := by rw [hsg_eq, hsgL]
                rcases findSmallestGreenFrom_spec hsgL with ⟨_, _, hsxL, _, _⟩
                rcases findSmallestGreenFrom_spec hsgR with ⟨_, _, hsxR, _, _⟩
                have hspL := greenLeftEnd_spec hsxL
                have hspR := greenLeftEnd_spec hsxR
                have hxL_eq : greenLeftEnd (x + 1) m = greenLeftEnd x m := by
                  have hx1_lt : x + 1 < greenLeftEnd x m + 2 * 2 ^ (2 * m + 1) := by
                    by_contra hge
                    have heq : x + 1 = greenLeftEnd x m + 2 * 2 ^ (2 * m + 1) := by omega
                    have hrt : (x + 1 + 1) % 2 ^ (2 * m + 3) = 3 * 2 ^ (2 * m + 1) := by
                      rw [heq]; exact hspL.2.2.2.1
                    have hiny : inGreenL y (2 * m + 1) = true := by
                      rcases findSmallestGreenFrom_spec hsgR with ⟨_, _, _, hsyR, _⟩
                      rw [strictInGreenL_odd_iff] at hsyR; rw [inGreenL_odd_iff]; omega
                    have := (greenRight_robTileAt_iff (x + 1) y).2 ⟨m, hiny, hrt⟩
                    simp [isGreenBorder, this] at hngbR
                  exact (hspL.2.2.2.2 (x + 1) (by omega) hx1_lt).2
                have hobsCL := obsColAt_inside_smallestGreen hsgL hngbL
                have hobsCR := obsColAt_inside_smallestGreen hsgR hngbR
                unfold obsColAt at hobsCL hobsCR
                have hcx_step : countFreeBetween (greenLeftEnd (x + 1) m) (x + 1) (2 * m + 1) =
                    countFreeBetween (greenLeftEnd x m) x (2 * m + 1) +
                      if isFreeAtLevel x (2 * m + 1) then 1 else 0 := by
                  rw [hxL_eq]; exact countFreeBetween_step hspL.1
                unfold fwdTile
                simp only [hngbL, hngbR, hsgL, hsgR, hnobsL, hnobsR, hobsCL, hobsCR, hcx_step,
                  Bool.false_eq_true, ↓reduceIte]
                set cx := countFreeBetween (greenLeftEnd x m) x (2 * m + 1)
                set ty := countFreeBetween (greenLeftEnd y m) y (2 * m + 1)
                set q := (runTM M ty).1
                set pos := (runTM M ty).2.1
                set tape := (runTM M ty).2.2
                cases hfL : isFreeAtLevel x (2 * m + 1) <;>
                  cases hfR : isFreeAtLevel (x + 1) (2 * m + 1) <;>
                  simp only [Bool.not_false, Bool.not_true, Bool.and_true, Bool.and_false,
                    ↓reduceIte, Bool.false_eq_true, Nat.add_zero, Bool.and_eq_true, decide_eq_true_eq]
                · exact ⟨trivial, trivial⟩
                · refine ⟨?_, trivial⟩
                  cases hdr : (tmLookup M q (tape pos)).2.2 <;>
                    (simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true,
                      and_true, and_false, ↓reduceIte];
                     split_ifs <;> first | rfl | omega)
                · refine ⟨?_, ?_⟩
                  · cases hdr : (tmLookup M q (tape pos)).2.2 <;>
                      (simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true,
                        and_true, and_false, ↓reduceIte];
                       split_ifs <;> first | rfl | omega)
                  · omega
                · refine ⟨?_, ?_⟩
                  · cases hdr : (tmLookup M q (tape pos)).2.2 with
                    | true =>
                        simp only [Bool.not_true, Bool.false_eq_true,
                          and_true, and_false, ↓reduceIte]
                        split_ifs <;> first | rfl | omega
                    | false =>
                        simp only [Bool.not_false, Bool.false_eq_true,
                          and_true, and_false, ↓reduceIte]
                  · omega
          · have hRALF : ((!isGreenBorder (robTileAt x y)) && !(obsRightAt x y || obsLeftAt x y)) = false := by
              cases h : ((!isGreenBorder (robTileAt x y)) && !(obsRightAt x y || obsLeftAt x y)) with
              | false => rfl | true => exact False.elim (hRAL h)
            simp only [hRALF, Bool.false_eq_true, ↓reduceIte]
      · have hRARF : ((!isGreenBorder (robTileAt (x + 1) y)) && !(obsRightAt (x + 1) y || obsLeftAt (x + 1) y)) = false := by
          cases h : ((!isGreenBorder (robTileAt (x + 1) y)) && !(obsRightAt (x + 1) y || obsLeftAt (x + 1) y)) with
          | false => rfl | true => exact False.elim (hRAR h)
        simp only [hRARF, Bool.false_eq_true, ↓reduceIte]
  · -- Right-border no-head-entering check: if isRowActive L ∧ greenRight R then Q ≤ hR(L)
    unfold isRowActiveD obsRowD
    rw [hbL.2.1, hbR.2.1, hbL.2.2.2.2.2.2.1, hbL.2.2.2.2.2.2.2]
    split_ifs with hcond
    · rw [decide_eq_true_eq]
      have hngbL : isGreenBorder (robTileAt x y) = false := by
        cases h : isGreenBorder (robTileAt x y) with | false => rfl | true => simp [h] at hcond
      have hnobsL : (obsRightAt x y || obsLeftAt x y) = false := by
        cases h : (obsRightAt x y || obsLeftAt x y) with | false => rfl | true => simp [h] at hcond
      have hgrR : greenRight (robTileAt (x + 1) y) = true := by
        cases h : greenRight (robTileAt (x + 1) y) with | true => rfl | false => simp [h] at hcond
      unfold fwdTile; simp only [hngbL, Bool.false_eq_true, ↓reduceIte]
      cases hsgL : smallestGreen x y with
      | none => dsimp only; omega
      | some m =>
          dsimp only
          rcases findSmallestGreenFrom_spec hsgL with ⟨_, _, hsxL, hsyL, _⟩
          have hspL := greenLeftEnd_spec hsxL
          have hspY := greenLeftEnd_spec hsyL
          have hrt_eq : x + 1 = greenLeftEnd x m + 2 * 2 ^ (2 * m + 1) := by
            by_contra hne
            have hlt : x + 1 < greenLeftEnd x m + 2 * 2 ^ (2 * m + 1) := by omega
            have hsx1 := (hspL.2.2.2.2 (x + 1) (by omega) hlt).1
            have hinx1 : inGreenL (x + 1) (2 * m + 1) = true := by
              rw [strictInGreenL_odd_iff] at hsx1; rw [inGreenL_odd_iff]; omega
            rcases (greenRight_robTileAt_iff (x + 1) y).1 hgrR with ⟨k, hinyk, hxk⟩
            have hkm : k < m := by
              by_contra hge
              by_cases heq : k = m
              · subst heq; rw [strictInGreenL_odd_iff] at hsx1; omega
              · exact (laminar_odd_not_edge (by omega : m < k) hinx1).2 hxk
            have hobsR := obsRowAt_inside_smallestGreen hsgL hngbL
            unfold obsRowAt at hobsR; rw [hnobsL] at hobsR
            have hfreeY : isFreeAtLevel y (2 * m + 1) = true := by
              cases hf : isFreeAtLevel y (2 * m + 1) with
              | true => rfl | false => rw [hf] at hobsR; cases hobsR
            have := (isFreeAtLevel_iff.1 hfreeY) k hkm
            rw [this] at hinyk; cases hinyk
          have hfree_same : ∀ d, isFreeAtLevel (greenLeftEnd x m + 1 + d) (2 * m + 1) =
              isFreeAtLevel (greenLeftEnd y m + 1 + d) (2 * m + 1) := by
            intro d
            have hmod_eq : ∀ j < m,
                (greenLeftEnd x m + 1 + d + 1) % 2 ^ (2 * j + 3) =
                (greenLeftEnd y m + 1 + d + 1) % 2 ^ (2 * j + 3) := by
              intro j hjm
              have hle : 2 * j + 3 ≤ 2 * m + 1 := by omega
              have hdvd : 2 ^ (2 * j + 3) ∣ 2 ^ (2 * m + 1) := Nat.pow_dvd_pow 2 hle
              have hP4 : 2 ^ (2 * m + 3) = 4 * 2 ^ (2 * m + 1) := by
                rw [Nat.pow_succ, Nat.pow_succ]; omega
              have h1 := Nat.div_add_mod (greenLeftEnd x m + 1) (2 ^ (2 * m + 3))
              have h2 := Nat.div_add_mod (greenLeftEnd y m + 1) (2 ^ (2 * m + 3))
              rw [hspL.2.2.1] at h1; rw [hspY.2.2.1] at h2
              have hdx : 2 ^ (2 * j + 3) ∣ greenLeftEnd x m + 1 := by
                rcases hdvd with ⟨c, hc⟩
                refine ⟨4 * c * ((greenLeftEnd x m + 1) / 2 ^ (2 * m + 3)) + c, ?_⟩
                rw [hP4, hc] at h1 ⊢
                have hmul : 2 ^ (2 * j + 3) * (4 * c * ((greenLeftEnd x m + 1) / (4 * (2 ^ (2 * j + 3) * c))) + c) =
                    4 * (2 ^ (2 * j + 3) * c) * ((greenLeftEnd x m + 1) / (4 * (2 ^ (2 * j + 3) * c))) +
                    2 ^ (2 * j + 3) * c := by
                  rw [Nat.mul_add]; congr 1
                  rw [← Nat.mul_assoc, ← Nat.mul_assoc, Nat.mul_comm (2 ^ (2 * j + 3)) 4,
                    Nat.mul_assoc 4 (2 ^ (2 * j + 3)) c]
                omega
              have hdy : 2 ^ (2 * j + 3) ∣ greenLeftEnd y m + 1 := by
                rcases hdvd with ⟨c, hc⟩
                refine ⟨4 * c * ((greenLeftEnd y m + 1) / 2 ^ (2 * m + 3)) + c, ?_⟩
                rw [hP4, hc] at h2 ⊢
                have hmul : 2 ^ (2 * j + 3) * (4 * c * ((greenLeftEnd y m + 1) / (4 * (2 ^ (2 * j + 3) * c))) + c) =
                    4 * (2 ^ (2 * j + 3) * c) * ((greenLeftEnd y m + 1) / (4 * (2 ^ (2 * j + 3) * c))) +
                    2 ^ (2 * j + 3) * c := by
                  rw [Nat.mul_add]; congr 1
                  rw [← Nat.mul_assoc, ← Nat.mul_assoc, Nat.mul_comm (2 ^ (2 * j + 3)) 4,
                    Nat.mul_assoc 4 (2 ^ (2 * j + 3)) c]
                omega
              rcases hdx with ⟨cx0, hcx0⟩
              rcases hdy with ⟨cy0, hcy0⟩
              have hx1 : greenLeftEnd x m + 1 + d + 1 = 2 ^ (2 * j + 3) * cx0 + (d + 1) := by omega
              have hy1 : greenLeftEnd y m + 1 + d + 1 = 2 ^ (2 * j + 3) * cy0 + (d + 1) := by omega
              rw [hx1, hy1, Nat.mul_add_mod, Nat.mul_add_mod]
            cases h1 : isFreeAtLevel (greenLeftEnd x m + 1 + d) (2 * m + 1) <;>
              cases h2 : isFreeAtLevel (greenLeftEnd y m + 1 + d) (2 * m + 1)
            · rfl
            · exfalso
              have h2' := isFreeAtLevel_iff.1 h2
              have h1' : isFreeAtLevel (greenLeftEnd x m + 1 + d) (2 * m + 1) = true :=
                isFreeAtLevel_iff.2 (fun j hj => by
                  cases hin : inGreenL (greenLeftEnd x m + 1 + d) (2 * j + 1) with
                  | false => rfl
                  | true =>
                      rw [inGreenL_odd_iff, hmod_eq j hj, ← inGreenL_odd_iff] at hin
                      rw [h2' j hj] at hin; cases hin)
              rw [h1'] at h1; cases h1
            · exfalso
              have h1' := isFreeAtLevel_iff.1 h1
              have h2' : isFreeAtLevel (greenLeftEnd y m + 1 + d) (2 * m + 1) = true :=
                isFreeAtLevel_iff.2 (fun j hj => by
                  cases hin : inGreenL (greenLeftEnd y m + 1 + d) (2 * j + 1) with
                  | false => rfl
                  | true =>
                      rw [inGreenL_odd_iff, ← hmod_eq j hj, ← inGreenL_odd_iff] at hin
                      rw [h1' j hj] at hin; cases hin)
              rw [h2'] at h2; cases h2
            · rfl
          have hty_le_cx : countFreeBetween (greenLeftEnd y m) y (2 * m + 1) ≤
              countFreeBetween (greenLeftEnd x m) x (2 * m + 1) := by
            unfold countFreeBetween
            have hle_len : y - (greenLeftEnd y m + 1) ≤ x - (greenLeftEnd x m + 1) := by
              have h1 := hspY.1; have h2 := hspY.2.1; have h3 := hspL.1; omega
            have hfilt_eq :
                (List.range (y - (greenLeftEnd y m + 1))).filter
                  (fun k => isFreeAtLevel (greenLeftEnd y m + 1 + k) (2 * m + 1)) =
                (List.range (y - (greenLeftEnd y m + 1))).filter
                  (fun k => isFreeAtLevel (greenLeftEnd x m + 1 + k) (2 * m + 1)) := by
              congr 1; funext k; exact (hfree_same k).symm
            rw [hfilt_eq]
            obtain ⟨d, hd⟩ : ∃ d, x - (greenLeftEnd x m + 1) = (y - (greenLeftEnd y m + 1)) + d :=
              ⟨(x - (greenLeftEnd x m + 1)) - (y - (greenLeftEnd y m + 1)), by omega⟩
            rw [hd]
            clear hd hfilt_eq hle_len
            induction d with
            | zero => simp
            | succ d ih =>
                rw [← Nat.add_assoc, List.range_succ, List.filter_append, List.length_append]
                omega
          have hpos_le_ty := runTM_pos_le M (countFreeBetween (greenLeftEnd y m) y (2 * m + 1))
          have hobsC := obsColAt_inside_smallestGreen hsgL hngbL
          have hfreeX : isFreeAtLevel x (2 * m + 1) = true := by
            rw [isFreeAtLevel_iff]
            intro j hjm
            have hle : 2 * j + 3 ≤ 2 * m + 1 := by omega
            have hdvd : 2 ^ (2 * j + 3) ∣ 2 ^ (2 * m + 1) := Nat.pow_dvd_pow 2 hle
            have hP4 : 2 ^ (2 * m + 3) = 4 * 2 ^ (2 * m + 1) := by
              rw [Nat.pow_succ, Nat.pow_succ]; omega
            have h2 := Nat.div_add_mod (x + 2) (2 ^ (2 * m + 3))
            have hmx2 : (x + 2) % 2 ^ (2 * m + 3) = 3 * 2 ^ (2 * m + 1) := by
              rw [show x + 2 = greenLeftEnd x m + 2 * 2 ^ (2 * m + 1) + 1 by omega]
              exact hspL.2.2.2.1
            rw [hmx2] at h2
            rcases hdvd with ⟨c, hc⟩
            have hd_x2 : 2 ^ (2 * j + 3) ∣ x + 2 := by
              refine ⟨4 * c * ((x + 2) / 2 ^ (2 * m + 3)) + 3 * c, ?_⟩
              rw [hP4, hc] at h2 ⊢
              have hmul : 2 ^ (2 * j + 3) * (4 * c * ((x + 2) / (4 * (2 ^ (2 * j + 3) * c))) + 3 * c) =
                  4 * (2 ^ (2 * j + 3) * c) * ((x + 2) / (4 * (2 ^ (2 * j + 3) * c))) +
                  3 * (2 ^ (2 * j + 3) * c) := by
                rw [Nat.mul_add]; congr 1
                · rw [← Nat.mul_assoc, ← Nat.mul_assoc, Nat.mul_comm (2 ^ (2 * j + 3)) 4,
                    Nat.mul_assoc 4 (2 ^ (2 * j + 3)) c]
                · rw [← Nat.mul_assoc, Nat.mul_comm (2 ^ (2 * j + 3)) 3, Nat.mul_assoc]
              omega
            rcases hd_x2 with ⟨q0, hq0⟩
            have hq0pos : 0 < q0 := by
              by_contra h0; have : q0 = 0 := by omega
              subst this; simp at hq0
            have hx1_eq : x + 1 = 2 ^ (2 * j + 3) * (q0 - 1) + (2 ^ (2 * j + 3) - 1) := by
              have : 2 ^ (2 * j + 3) * q0 = 2 ^ (2 * j + 3) * (q0 - 1) + 2 ^ (2 * j + 3) := by
                rw [← Nat.mul_succ]; congr 1; omega
              have hposj : 0 < 2 ^ (2 * j + 3) := Nat.pow_pos (by omega)
              omega
            have hP4j : 2 ^ (2 * j + 3) = 4 * 2 ^ (2 * j + 1) := by
              rw [Nat.pow_succ, Nat.pow_succ]; omega
            have hLge2 : 2 ≤ 2 ^ (2 * j + 1) := by
              calc 2 = 2 ^ 1 := by decide
                _ ≤ 2 ^ (2 * j + 1) := Nat.pow_le_pow_right (by omega) (by omega)
            have hmodj : (x + 1) % 2 ^ (2 * j + 3) = 2 ^ (2 * j + 3) - 1 := by
              rw [hx1_eq, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
            cases hin : inGreenL x (2 * j + 1) with
            | false => rfl
            | true => rw [inGreenL_odd_iff] at hin; omega
          have hnobsC : (obsUpAt x y || obsDownAt x y) = false := by
            unfold obsColAt at hobsC; rw [hfreeX] at hobsC; exact hobsC
          simp only [hnobsC, hnobsL, Bool.not_false, Bool.and_true, ↓reduceIte]
          have hneq : countFreeBetween (greenLeftEnd x m) x (2 * m + 1) + 1 ≠
              (runTM M (countFreeBetween (greenLeftEnd y m) y (2 * m + 1))).2.1 := by omega
          split_ifs <;> omega
    · rfl

private theorem ite_pair_fst {P : Prop} [Decidable P] {α β : Type*} (x y : α × β) :
    (if P then x else y).1 = if P then x.1 else y.1 := by split_ifs <;> rfl

private theorem ite_pair_snd {P : Prop} [Decidable P] {α β : Type*} (x y : α × β) :
    (if P then x else y).2 = if P then x.2 else y.2 := by split_ifs <;> rfl

private theorem fwdTile_matchV {M : OneWayTM} (hWF : WFOneWayTM M) (hNH : ¬ TMHalts M)
    (x y : ℕ) : matchVD M (fwdTile M x y) (fwdTile M x (y + 1)) = true := by
  have hbB := fwdTile_rob M x y
  have hbT := fwdTile_rob M x (y + 1)
  unfold matchVD
  dsimp only
  rw [Bool.and_eq_true]; refine ⟨?_, ?_⟩
  · rw [Bool.and_eq_true]; refine ⟨?_, ?_⟩
    · rw [Bool.and_eq_true]; refine ⟨?_, ?_⟩
      · -- RobMatchV
        rw [robMatchVB_iff, hbB.2.1, hbT.2.1]
        exact robTileAt_matchV x y
      · -- Parity
        rw [hbB.2.2.1, hbT.2.2.1, hbB.2.2.2.1, hbT.2.2.2.1]
        simp only [Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨trivial, by omega⟩
    · -- Obstruction recurrences
      rw [hbB.2.1, hbT.2.1, hbB.2.2.2.2.1, hbT.2.2.2.2.1, hbB.2.2.2.2.2.1, hbT.2.2.2.2.2.1]
      rw [obsDownAt_step x y]
      simp [obsUpAt]
  · -- Col-active matching
    unfold isColActiveD isFreeD obsColD obsRowD
    rw [hbB.2.1, hbT.2.1, hbB.2.2.2.2.1, hbB.2.2.2.2.2.1,
      hbT.2.2.2.2.1, hbT.2.2.2.2.2.1, hbT.2.2.2.2.2.2.1, hbT.2.2.2.2.2.2.2]
    by_cases hCAT : ((!isGreenBorder (robTileAt x (y + 1))) && !(obsUpAt x (y + 1) || obsDownAt x (y + 1))) = true
    · simp only [hCAT, ↓reduceIte]
      have hngbT : isGreenBorder (robTileAt x (y + 1)) = false := by
        cases h : isGreenBorder (robTileAt x (y + 1)) with | false => rfl | true => simp [h] at hCAT
      have hnobsCT : (obsUpAt x (y + 1) || obsDownAt x (y + 1)) = false := by
        cases h : (obsUpAt x (y + 1) || obsDownAt x (y + 1)) with | false => rfl | true => simp [h] at hCAT
      by_cases hgbB : (greenBot (robTileAt x y) && (true && !(obsRightAt x (y + 1) || obsLeftAt x (y + 1)))) = true
      · simp only [hgbB, ↓reduceIte]
        have hgb : greenBot (robTileAt x y) = true := by
          cases h : greenBot (robTileAt x y) with | true => rfl | false => simp [h] at hgbB
        have hnobsRT : (obsRightAt x (y + 1) || obsLeftAt x (y + 1)) = false := by
          cases h : (obsRightAt x (y + 1) || obsLeftAt x (y + 1)) with
          | false => rfl | true => simp [h] at hgbB
        cases hsgT : smallestGreen x (y + 1) with
        | none =>
            exact False.elim (obsColAt_outside_imp_not_greenBot_below hsgT hngbT hgb)
        | some m =>
            rcases findSmallestGreenFrom_spec hsgT with ⟨_, _, hsxT, hsyT, _⟩
            have hspY := greenLeftEnd_spec hsyT
            have hy_eq : greenLeftEnd (y + 1) m = y := by
              by_contra hne
              have hlt : greenLeftEnd (y + 1) m < y := by omega
              have hsy := (hspY.2.2.2.2 y hlt (by omega)).1
              have hiny : inGreenL y (2 * m + 1) = true := by
                rw [strictInGreenL_odd_iff] at hsy; rw [inGreenL_odd_iff]; omega
              rcases (greenBot_robTileAt_iff x y).1 hgb with ⟨k, hinxk, hyk⟩
              have hkm : k < m := by
                by_contra hge
                by_cases heq : k = m
                · subst heq; rw [strictInGreenL_odd_iff] at hsy; omega
                · exact (laminar_odd_not_edge (by omega : m < k) hiny).1 hyk
              have hobsC := obsColAt_inside_smallestGreen hsgT hngbT
              unfold obsColAt at hobsC; rw [hnobsCT] at hobsC
              have hfreeX : isFreeAtLevel x (2 * m + 1) = true := by
                cases hf : isFreeAtLevel x (2 * m + 1) with
                | true => rfl | false => rw [hf] at hobsC; cases hobsC
              have := (isFreeAtLevel_iff.1 hfreeX) k hkm
              rw [this] at hinxk; cases hinxk
            have hty0 : countFreeBetween (greenLeftEnd (y + 1) m) (y + 1) (2 * m + 1) = 0 := by
              rw [hy_eq]; exact countFreeBetween_self y (2 * m + 1)
            unfold fwdTile
            simp only [hngbT, hsgT, hnobsCT, hnobsRT, hty0, Bool.false_eq_true,
              Bool.not_false, Bool.and_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq]
            unfold runTM runTMFrom initTape
            dsimp only
            set cx := countFreeBetween (greenLeftEnd x m) x (2 * m + 1)
            constructor
            · by_cases h0 : cx = 0
              · simp only [h0, ↓reduceIte, Nat.zero_min]
              · by_cases hle : cx ≤ M.1
                · have hmin : min cx (M.1 + 1) = cx := by omega
                  simp only [h0, hle, hmin, ↓reduceIte]
                · have hmin : min cx (M.1 + 1) = M.1 + 1 := by omega
                  have hne : M.1 + 1 ≠ 0 := by omega
                  have hnl : ¬ M.1 + 1 ≤ M.1 := by omega
                  simp only [h0, hle, hmin, hne, hnl, ↓reduceIte]
            · by_cases h0 : cx = 0
              · simp only [h0, ↓reduceIte, Nat.zero_min]
              · have hne : min cx (M.1 + 1) ≠ 0 := by omega
                simp only [h0, hne, ↓reduceIte]
      · have hgbBF : (greenBot (robTileAt x y) && (true && !(obsRightAt x (y + 1) || obsLeftAt x (y + 1)))) = false := by
          cases h : (greenBot (robTileAt x y) && (true && !(obsRightAt x (y + 1) || obsLeftAt x (y + 1)))) with
          | false => rfl | true => exact False.elim (hgbB h)
        simp only [hgbBF, Bool.false_eq_true, ↓reduceIte]
        by_cases hCAB : ((!isGreenBorder (robTileAt x y)) && !(obsUpAt x y || obsDownAt x y)) = true
        · simp only [hCAB, ↓reduceIte]
          have hngbB : isGreenBorder (robTileAt x y) = false := by
            cases h : isGreenBorder (robTileAt x y) with | false => rfl | true => simp [h] at hCAB
          have hnobsCB : (obsUpAt x y || obsDownAt x y) = false := by
            cases h : (obsUpAt x y || obsDownAt x y) with | false => rfl | true => simp [h] at hCAB
          have hsg_eq := smallestGreen_step_y hngbB hngbT
          cases hsgB : smallestGreen x y with
          | none =>
              have hsgT : smallestGreen x (y + 1) = none := by rw [hsg_eq, hsgB]
              unfold vTopD isFreeD obsColD obsRowD fwdTile
              simp only [hngbB, hngbT, hsgB, hsgT, Bool.false_eq_true, ↓reduceIte,
                robOfNat_natOfRob _ (robTileAt_valid _ _), Bool.not_false, hnobsCB, Bool.and_true]
              split_ifs <;> simp <;> omega
          | some m =>
              have hsgT : smallestGreen x (y + 1) = some m := by rw [hsg_eq, hsgB]
              rcases findSmallestGreenFrom_spec hsgB with ⟨_, _, _, hsyB, _⟩
              rcases findSmallestGreenFrom_spec hsgT with ⟨_, _, _, hsyT, _⟩
              have hspB := greenLeftEnd_spec hsyB
              have hyB_eq : greenLeftEnd (y + 1) m = greenLeftEnd y m := by
                have hy1_lt : y + 1 < greenLeftEnd y m + 2 * 2 ^ (2 * m + 1) := by
                  by_contra hge
                  have heq : y + 1 = greenLeftEnd y m + 2 * 2 ^ (2 * m + 1) := by omega
                  have htop : (y + 1 + 1) % 2 ^ (2 * m + 3) = 3 * 2 ^ (2 * m + 1) := by
                    rw [heq]; exact hspB.2.2.2.1
                  have hinx : inGreenL x (2 * m + 1) = true := by
                    rcases findSmallestGreenFrom_spec hsgT with ⟨_, _, hsxT, _, _⟩
                    rw [strictInGreenL_odd_iff] at hsxT; rw [inGreenL_odd_iff]; omega
                  have := (greenTop_robTileAt_iff x (y + 1)).2 ⟨m, hinx, htop⟩
                  simp [isGreenBorder, this] at hngbT
                exact (hspB.2.2.2.2 (y + 1) (by omega) hy1_lt).2
              have hobsRB := obsRowAt_inside_smallestGreen hsgB hngbB
              have hobsRT := obsRowAt_inside_smallestGreen hsgT hngbT
              unfold obsRowAt at hobsRB hobsRT
              have hty_step : countFreeBetween (greenLeftEnd (y + 1) m) (y + 1) (2 * m + 1) =
                  countFreeBetween (greenLeftEnd y m) y (2 * m + 1) +
                    if isFreeAtLevel y (2 * m + 1) then 1 else 0 := by
                rw [hyB_eq]; exact countFreeBetween_step hspB.1
              unfold vTopD isFreeD obsColD obsRowD fwdTile
              simp only [hngbB, hngbT, hsgB, hsgT, hnobsCB, hnobsCT, hobsRB, hobsRT, hty_step,
                Bool.false_eq_true, ↓reduceIte]
              set cx := countFreeBetween (greenLeftEnd x m) x (2 * m + 1)
              set ty := countFreeBetween (greenLeftEnd y m) y (2 * m + 1)
              have hnh := runTM_never_halts hWF hNH ty
              rcases hnh with ⟨hqlt, htrlt, hsyms, hzero, _⟩
              set q := (runTM M ty).1
              set pos := (runTM M ty).2.1
              set tape := (runTM M ty).2.2
              set tr := tmLookup M q (tape pos)
              have hstep_eq : runTM M (ty + 1) =
                  (tr.1, if tr.2.2 then pos + 1 else pos - 1,
                    fun i => if i = pos then tr.2.1 else tape i) := by
                change stepTM M (runTM M ty) = _
                unfold stepTM; dsimp only
                have hng : ¬ q ≥ M.2.1 := by omega
                simp [q, pos, tape, tr, hng]
              cases hfB : isFreeAtLevel y (2 * m + 1) with
              | false =>
                  cases hfT : isFreeAtLevel (y + 1) (2 * m + 1) <;>
                    (simp [robOfNat_natOfRob _ (robTileAt_valid _ _), hngbB, hnobsCB, hobsRB, hfB];
                     exact ⟨rfl, rfl⟩)
              | true =>
                  have hpos_dr : pos = 0 → tr.2.2 = true := by
                    intro hp0
                    have hsym1 : tape pos = 1 := by rw [hp0]; exact hzero
                    have := (hWF.2.2.2.2.1 q hqlt).2
                    simpa [tr, hsym1] using this
                  have hgoal :
                      ((runTM M (ty + 1)).2.2 cx =
                        (if cx = pos then tr.2.1 else tape cx)) ∧
                      ((if cx = (runTM M (ty + 1)).2.1 then (runTM M (ty + 1)).1 else M.2.1) =
                        (if cx = pos then M.2.1
                         else if M.2.1 ≤ (if cx = pos ∧ !tr.2.2 then tr.1 else if cx = pos + 1 ∧ tr.2.2 then M.2.1 + tr.1 else 2 * M.2.1) ∧
                              (if cx = pos ∧ !tr.2.2 then tr.1 else if cx = pos + 1 ∧ tr.2.2 then M.2.1 + tr.1 else 2 * M.2.1) < 2 * M.2.1 then
                           (if cx = pos ∧ !tr.2.2 then tr.1 else if cx = pos + 1 ∧ tr.2.2 then M.2.1 + tr.1 else 2 * M.2.1) - M.2.1
                         else if (if cx = pos ∧ tr.2.2 then M.2.1 + tr.1 else if cx + 1 = pos ∧ !tr.2.2 then tr.1 else 2 * M.2.1) < M.2.1 then
                           (if cx = pos ∧ tr.2.2 then M.2.1 + tr.1 else if cx + 1 = pos ∧ !tr.2.2 then tr.1 else 2 * M.2.1)
                         else M.2.1)) := by
                    rw [hstep_eq]; dsimp only
                    refine ⟨rfl, ?_⟩
                    cases hdr : tr.2.2 with
                    | true =>
                        by_cases hcp : cx = pos
                        · rw [hcp]; simp
                        · by_cases hcp1 : cx = pos + 1
                          · rw [hcp1]; simp [show M.2.1 ≤ M.2.1 + tr.1 by omega,
                              show M.2.1 + tr.1 < 2 * M.2.1 by omega]
                          · simp [hcp, hcp1]; intro h; omega
                    | false =>
                        have hpos_pos : 0 < pos := by
                          by_contra h0; have : pos = 0 := by omega
                          have := hpos_dr this; rw [hdr] at this; cases this
                        by_cases hcp : cx = pos
                        · rw [hcp]; simp [show pos ≠ pos - 1 by omega]
                        · by_cases hcm : cx + 1 = pos
                          · have heq : cx = pos - 1 := by omega
                            have h1 : pos - 1 ≠ pos := by omega
                            have h2 : pos - 1 + 1 = pos := by omega
                            simp [heq, h1, h2, htrlt]
                          · have hne : cx ≠ pos - 1 := by omega
                            simp [hcp, hcm, hne]; intro h; omega
                  cases hfT : isFreeAtLevel (y + 1) (2 * m + 1) <;>
                    simp only [Bool.not_false, Bool.not_true, Bool.and_true, Bool.and_false,
                      ↓reduceIte, Bool.false_eq_true,
                      robOfNat_natOfRob _ (robTileAt_valid _ _), hngbB, hnobsCB, hobsRB, hfB,
                      Bool.and_eq_true, decide_eq_true_eq]
                  · by_cases hcp : cx = pos
                    · simp only [hcp, ↓reduceIte] at hgoal
                      simp only [hcp, ↓reduceIte, hqlt]
                      exact hgoal
                    · have hqnl : ¬ M.2.1 < M.2.1 := Nat.lt_irrefl _
                      simp only [hcp, ↓reduceIte] at hgoal
                      simp only [hcp, ↓reduceIte, hqnl, ite_pair_fst, ite_pair_snd, ite_self]
                      exact hgoal
                  · by_cases hcp : cx = pos
                    · simp only [hcp, ↓reduceIte] at hgoal
                      simp only [hcp, ↓reduceIte, hqlt]
                      exact hgoal
                    · have hqnl : ¬ M.2.1 < M.2.1 := Nat.lt_irrefl _
                      simp only [hcp, ↓reduceIte] at hgoal
                      simp only [hcp, ↓reduceIte, hqnl, ite_pair_fst, ite_pair_snd, ite_self]
                      exact hgoal
        · have hCABF : ((!isGreenBorder (robTileAt x y)) && !(obsUpAt x y || obsDownAt x y)) = false := by
            cases h : ((!isGreenBorder (robTileAt x y)) && !(obsUpAt x y || obsDownAt x y)) with
            | false => rfl | true => exact False.elim (hCAB h)
          simp only [hCABF, Bool.false_eq_true, ↓reduceIte]
    · have hCATF : ((!isGreenBorder (robTileAt x (y + 1))) && !(obsUpAt x (y + 1) || obsDownAt x (y + 1))) = false := by
        cases h : ((!isGreenBorder (robTileAt x (y + 1))) && !(obsUpAt x (y + 1) || obsDownAt x (y + 1))) with
        | false => rfl | true => exact False.elim (hCAT h)
      simp only [hCATF, Bool.false_eq_true, ↓reduceIte]

private theorem not_halts_tilesPlane {M : OneWayTM} (hWF : WFOneWayTM M) (hNH : ¬ TMHalts M) :
    TilesPlane (tmToDomino M) := by
  refine ⟨fun x y => encodeTile M (fwdTile M x y), ?_, ?_, ?_⟩
  · intro x y
    exact encodeTile_lt M _ (fwdTile_inRange hWF hNH x y)
  · intro x y
    unfold tmToDomino; dsimp only
    rw [mem_allPairsFilter]
    have h1 := fwdTile_inRange hWF hNH x y
    have h2 := fwdTile_inRange hWF hNH (x + 1) y
    refine ⟨encodeTile_lt M _ h1, encodeTile_lt M _ h2, ?_⟩
    unfold pairOkH; dsimp only
    rw [decodeTile_encodeTile M _ h1, decodeTile_encodeTile M _ h2]
    rw [fwdTile_valid hWF hNH x y, fwdTile_valid hWF hNH (x + 1) y, fwdTile_matchH hWF hNH x y]
    rfl
  · intro x y
    unfold tmToDomino; dsimp only
    rw [mem_allPairsFilter]
    have h1 := fwdTile_inRange hWF hNH x y
    have h2 := fwdTile_inRange hWF hNH x (y + 1)
    refine ⟨encodeTile_lt M _ h1, encodeTile_lt M _ h2, ?_⟩
    unfold pairOkV; dsimp only
    rw [decodeTile_encodeTile M _ h1, decodeTile_encodeTile M _ h2]
    rw [fwdTile_valid hWF hNH x y, fwdTile_valid hWF hNH x (y + 1), fwdTile_matchV hWF hNH x y]
    rfl

/-! #### 3C. Robinson patch forcing and backward theorem (`TMHalts M → ∃ K, ¬ TilesSquare (tmToDomino M) K`) -/

private theorem swapRob_swapRob (t : RobTile) : swapRob (swapRob t) = t := by
  cases t <;> rfl

private theorem rob_hCol_eq (t : RobTile) : (robL t).2.1 = (robR t).2.1 := by
  cases t <;> rfl

private theorem rob_vCol_eq (t : RobTile) : (robB t).2.1 = (robT t).2.1 := by
  cases t <;> rfl

private theorem rob_hMeet {t : RobTile} (hv : robValid t = true)
    (hL : (robL t).1 = true) (hR : (robR t).1 = false) :
    ∃ vd g' ms hp, t = .vArm vd g' ms hp (robL t).2.1 ∧
      (robL t).2.2 = (robR t).2.2 ∧
      (∀ s, (robL t).2.2 = some s → hp = true ∧ vd = !s ∧ g' = !(robL t).2.1) := by
  cases t with
  | cross dH dV g => simp [robL] at hL
  | hArm hd g ms hp pc => simp [robL] at hL; simp [robR, hL] at hR
  | vArm vd g ms hp pc =>
      refine ⟨vd, g, ms, hp, rfl, rfl, ?_⟩
      intro s hs
      cases hp with
      | false => simp [robL] at hs
      | true =>
          simp [robL] at hs
          simp [robValid] at hv
          refine ⟨rfl, ?_, ?_⟩
          · cases vd <;> cases s <;> simp at hs ⊢
          · cases g <;> cases pc <;> simp [robL] at hv ⊢

private theorem rob_vMeet {t : RobTile} (hv : robValid t = true)
    (hB : (robB t).1 = true) (hT : (robT t).1 = false) :
    ∃ hd g' ms hp, t = .hArm hd g' ms hp (robB t).2.1 ∧
      (robB t).2.2 = (robT t).2.2 ∧
      (∀ s, (robB t).2.2 = some s → hp = true ∧ hd = !s ∧ g' = !(robB t).2.1) := by
  have hv' : robValid (swapRob t) = true := by rw [swapRob_valid]; exact hv
  have hL' : (robL (swapRob t)).1 = true := by rw [robL_swapRob]; exact hB
  have hR' : (robR (swapRob t)).1 = false := by rw [robR_swapRob]; exact hT
  rcases rob_hMeet hv' hL' hR' with ⟨hd, g', ms, hp, hsw, hms, hs⟩
  have ht : t = .hArm hd g' ms hp (robB t).2.1 := by
    have := congrArg swapRob hsw
    rw [swapRob_swapRob, robL_swapRob] at this
    exact this
  rw [robL_swapRob, robR_swapRob] at hms
  rw [robL_swapRob] at hs
  exact ⟨hd, g', ms, hp, ht, hms, hs⟩

private theorem rob_center {t : RobTile}
    (hL : (robL t).1 = false) (hR : (robR t).1 = true)
    (hB : (robB t).1 = false) (hT : (robT t).1 = true) :
    ∃ dH dV g, t = .cross dH dV g := by
  cases t with
  | cross dH dV g => exact ⟨dH, dV, g, rfl⟩
  | vArm _ _ _ _ _ => simp [robL] at hL
  | hArm _ _ _ _ _ => simp [robB] at hB

def patchOff (L : ℕ) (b : Bool) : ℕ := if b then 0 else 2 ^ (L + 2)

def IsPatch (r : ℕ → ℕ → RobTile) (L x y : ℕ) (dH dV : Bool) : Prop :=
  ∀ u v, u < 2 ^ (L + 2) - 1 → v < 2 ^ (L + 2) - 1 →
    r (x + u) (y + v) = robTileAt (u + patchOff L dH) (v + patchOff L dV)

private theorem lvl_lt_of_lt_pow_sub_one {u k : ℕ} (hu : u < 2 ^ k - 1) : lvl u < k := by
  by_contra hge
  have hd : 2 ^ k ∣ u + 1 := lvl_le_iff.1 (by omega)
  rcases hd with ⟨c, hc⟩
  cases c with
  | zero => simp at hc
  | succ c =>
      have : 2 ^ k * (c + 1) ≥ 2 ^ k := Nat.le_mul_of_pos_right _ (Nat.succ_pos c)
      omega

private theorem lvl_add_mul_pow {x m c : ℕ} (h : lvl x < m) :
    lvl (x + c * 2 ^ m) = lvl x := by
  have hd := two_pow_lvl_dvd x
  have ho := div_two_pow_lvl_odd x
  have hpos : 0 < 2 ^ lvl x := Nat.pow_pos (by omega)
  have hpow : 2 ^ m = 2 ^ lvl x * 2 ^ (m - lvl x) := by
    rw [← Nat.pow_add]; congr 1; omega
  rcases hd with ⟨q, hq⟩
  have hdiv : (x + 1) / 2 ^ lvl x = q := by rw [hq, Nat.mul_div_cancel_left _ hpos]
  rw [hdiv] at ho
  have heq : x + c * 2 ^ m + 1 = 2 ^ lvl x * (q + c * 2 ^ (m - lvl x)) := by
    rw [Nat.mul_add, ← hq, ← Nat.mul_assoc, Nat.mul_comm (2 ^ lvl x) c, Nat.mul_assoc, ← hpow]
    omega
  apply lvl_eq_iff.2
  refine ⟨⟨_, heq⟩, ?_⟩
  rw [heq, Nat.mul_div_cancel_left _ hpos]
  have h2 : 2 ∣ 2 ^ (m - lvl x) := by
    have : 1 ≤ m - lvl x := by omega
    simpa using Nat.pow_dvd_pow 2 this
  rcases h2 with ⟨k2, hk2⟩
  rw [hk2, ← Nat.mul_assoc, Nat.mul_comm c 2, Nat.mul_assoc]; omega

private theorem sdir_add_mul_pow {x m c : ℕ} (h : lvl x + 2 ≤ m) :
    sdir (x + c * 2 ^ m) = sdir x := by
  have hl : lvl (x + c * 2 ^ m) = lvl x := lvl_add_mul_pow (by omega)
  unfold sdir; rw [hl]
  have hpos : 0 < 2 ^ lvl x := Nat.pow_pos (by omega)
  have hpow : 2 ^ m = 2 ^ lvl x * 2 ^ (m - lvl x) := by
    rw [← Nat.pow_add]; congr 1; omega
  have heq : x + c * 2 ^ m + 1 = (x + 1) + 2 ^ lvl x * (c * 2 ^ (m - lvl x)) := by
    rw [hpow, ← Nat.mul_assoc, Nat.mul_comm c (2 ^ lvl x), Nat.mul_assoc]; omega
  rw [heq, Nat.add_mul_div_left _ _ hpos]
  have h4 : 4 ∣ 2 ^ (m - lvl x) := by
    have : 2 ≤ m - lvl x := by omega
    simpa using Nat.pow_dvd_pow 2 this
  rcases h4 with ⟨k4, hk4⟩
  rw [hk4, ← Nat.mul_assoc, Nat.mul_comm c 4, Nat.mul_assoc]; simp only [decide_eq_decide]; omega

private theorem vdirOf_hasVSide_add_mul_pow {x y m cx cy : ℕ}
    (hx : lvl x + 2 ≤ m) :
    vdirOf (x + cx * 2 ^ m) (y + cy * 2 ^ m) = vdirOf x y ∧
    hasVSide (x + cx * 2 ^ m) (y + cy * 2 ^ m) = hasVSide x y := by
  have hl : lvl (x + cx * 2 ^ m) = lvl x := lvl_add_mul_pow (by omega)
  have hpos : 0 < 2 ^ lvl x := Nat.pow_pos (by omega)
  have hpow : 2 ^ m = 2 ^ lvl x * 2 ^ (m - lvl x) := by
    rw [← Nat.pow_add]; congr 1; omega
  have heq : y + cy * 2 ^ m + 1 = (y + 1) + 2 ^ lvl x * (cy * 2 ^ (m - lvl x)) := by
    rw [hpow, ← Nat.mul_assoc, Nat.mul_comm cy (2 ^ lvl x), Nat.mul_assoc]; omega
  have h4 : 4 ∣ 2 ^ (m - lvl x) := by
    have : 2 ≤ m - lvl x := by omega
    simpa using Nat.pow_dvd_pow 2 this
  rcases h4 with ⟨k4, hk4⟩
  unfold vdirOf hasVSide
  rw [hl, heq, Nat.add_mul_div_left _ _ hpos, hk4, ← Nat.mul_assoc, Nat.mul_comm cy 4, Nat.mul_assoc]
  constructor <;> (simp only [decide_eq_decide]; omega)

private theorem robTileAt_add_mul_pow {x y m cx cy : ℕ}
    (hx : lvl x + 2 ≤ m) (hy : lvl y + 2 ≤ m) :
    robTileAt (x + cx * 2 ^ m) (y + cy * 2 ^ m) = robTileAt x y := by
  have hlx : lvl (x + cx * 2 ^ m) = lvl x := lvl_add_mul_pow (by omega)
  have hly : lvl (y + cy * 2 ^ m) = lvl y := lvl_add_mul_pow (by omega)
  have hsx : sdir (x + cx * 2 ^ m) = sdir x := sdir_add_mul_pow hx
  have hsy : sdir (y + cy * 2 ^ m) = sdir y := sdir_add_mul_pow hy
  have hxy := vdirOf_hasVSide_add_mul_pow (y := y) (cx := cx) (cy := cy) hx
  have hyx := vdirOf_hasVSide_add_mul_pow (y := x) (cx := cy) (cy := cx) hy
  unfold robTileAt hasHSide
  dsimp only
  rw [hlx, hly, hsx, hsy, hxy.1, hxy.2, hyx.1, hyx.2]

private theorem robTileAt_quadrant (L u v : ℕ) (qx qy dH' dV' : Bool)
    (hu : u < 2 ^ (L + 2) - 1) (hv : v < 2 ^ (L + 2) - 1) :
    robTileAt (u + (if qx then 0 else 2 ^ (L + 2)) + patchOff (L + 1) dH')
              (v + (if qy then 0 else 2 ^ (L + 2)) + patchOff (L + 1) dV') =
    robTileAt (u + patchOff L qx) (v + patchOff L qy) := by
  have hlu : lvl u < L + 2 := lvl_lt_of_lt_pow_sub_one hu
  have hlv : lvl v < L + 2 := lvl_lt_of_lt_pow_sub_one hv
  have hlu' : lvl (u + patchOff L qx) < L + 2 := by
    cases qx with
    | true => simpa [patchOff] using hlu
    | false =>
        have : u + patchOff L false = u + 1 * 2 ^ (L + 2) := by simp [patchOff]
        rw [this, lvl_add_mul_pow hlu]; exact hlu
  have hlv' : lvl (v + patchOff L qy) < L + 2 := by
    cases qy with
    | true => simpa [patchOff] using hlv
    | false =>
        have : v + patchOff L false = v + 1 * 2 ^ (L + 2) := by simp [patchOff]
        rw [this, lvl_add_mul_pow hlv]; exact hlv
  have hx_eq : u + (if qx then 0 else 2 ^ (L + 2)) + patchOff (L + 1) dH' =
      (u + patchOff L qx) + (if dH' then 0 else 1) * 2 ^ (L + 3) := by
    cases qx <;> cases dH' <;> simp [patchOff]
  have hy_eq : v + (if qy then 0 else 2 ^ (L + 2)) + patchOff (L + 1) dV' =
      (v + patchOff L qy) + (if dV' then 0 else 1) * 2 ^ (L + 3) := by
    cases qy <;> cases dV' <;> simp [patchOff]
  rw [hx_eq, hy_eq]
  exact robTileAt_add_mul_pow (by omega) (by omega)

private theorem lvl_sdir_patchMid (L : ℕ) (d : Bool) :
    lvl (2 ^ (L + 1) - 1 + patchOff L d) = L + 1 ∧
    sdir (2 ^ (L + 1) - 1 + patchOff L d) = d := by
  have hpos : 0 < 2 ^ (L + 1) := Nat.pow_pos (by omega)
  have h2 : 2 ^ (L + 2) = 2 * 2 ^ (L + 1) := by rw [Nat.pow_succ]; omega
  cases d with
  | true =>
      have heq : 2 ^ (L + 1) - 1 + patchOff L true + 1 = 2 ^ (L + 1) * 1 := by
        simp [patchOff]; omega
      have hl : lvl (2 ^ (L + 1) - 1 + patchOff L true) = L + 1 :=
        lvl_eq_iff.2 ⟨⟨1, heq⟩, by rw [heq, Nat.mul_div_cancel_left _ hpos]⟩
      refine ⟨hl, ?_⟩
      unfold sdir; rw [hl, heq, Nat.mul_div_cancel_left _ hpos]; decide
  | false =>
      have heq : 2 ^ (L + 1) - 1 + patchOff L false + 1 = 2 ^ (L + 1) * 3 := by
        simp [patchOff]; omega
      have hl : lvl (2 ^ (L + 1) - 1 + patchOff L false) = L + 1 :=
        lvl_eq_iff.2 ⟨⟨3, heq⟩, by rw [heq, Nat.mul_div_cancel_left _ hpos]⟩
      refine ⟨hl, ?_⟩
      unfold sdir; rw [hl, heq, Nat.mul_div_cancel_left _ hpos]; decide

private theorem robR_patch_center_right (L : ℕ) (dH dV : Bool) :
    robR (robTileAt (2 ^ (L + 2) - 2 + patchOff L dH) (2 ^ (L + 1) - 1 + patchOff L dV)) =
    (true, decide (L % 2 = 0), if dH then some dV else none) := by
  have hpos1 : 0 < 2 ^ (L + 1) := Nat.pow_pos (by omega)
  have hge2 : 2 ≤ 2 ^ (L + 1) := by
    calc 2 = 2 ^ 1 := by decide
      _ ≤ 2 ^ (L + 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have h2 : 2 ^ (L + 2) = 2 * 2 ^ (L + 1) := by rw [Nat.pow_succ]; omega
  have hmy := lvl_sdir_patchMid L dV
  have hxe : (2 ^ (L + 2) - 2 + patchOff L dH) % 2 = 0 := by
    cases dH <;> simp [patchOff] <;> omega
  have hlx : lvl (2 ^ (L + 2) - 2 + patchOff L dH) = 0 := lvl_even hxe
  have hne : (0 : ℕ) ≠ L + 1 := by omega
  have hnl : ¬ L + 1 < 0 := by omega
  have hpar : decide ((L + 1) % 2 = 1) = decide (L % 2 = 0) := by
    simp only [decide_eq_decide]; omega
  unfold robTileAt; dsimp only
  simp only [hlx, hmy.1, hne, hnl, ↓reduceIte, robR, hmy.2, hpar]
  unfold vdirOf hasHSide hasVSide
  rw [hmy.1]
  cases dH with
  | true =>
      have hdiv : (2 ^ (L + 2) - 2 + patchOff L true + 1) / 2 ^ (L + 1) = 1 := by
        have heq : 2 ^ (L + 2) - 2 + patchOff L true + 1 =
            (2 ^ (L + 1) - 1) + 2 ^ (L + 1) * 1 := by simp [patchOff]; omega
        rw [heq, Nat.add_mul_div_left _ _ hpos1, Nat.div_eq_of_lt (by omega)]
      rw [hdiv]; rfl
  | false =>
      have hdiv : (2 ^ (L + 2) - 2 + patchOff L false + 1) / 2 ^ (L + 1) = 3 := by
        have heq : 2 ^ (L + 2) - 2 + patchOff L false + 1 =
            (2 ^ (L + 1) - 1) + 2 ^ (L + 1) * 3 := by simp [patchOff]; omega
        rw [heq, Nat.add_mul_div_left _ _ hpos1, Nat.div_eq_of_lt (by omega)]
      rw [hdiv]; rfl

private theorem robL_patch_center_left (L : ℕ) (dH dV : Bool) :
    robL (robTileAt (0 + patchOff L dH) (2 ^ (L + 1) - 1 + patchOff L dV)) =
    (false, decide (L % 2 = 0), if !dH then some dV else none) := by
  have hpos1 : 0 < 2 ^ (L + 1) := Nat.pow_pos (by omega)
  have hge2 : 2 ≤ 2 ^ (L + 1) := by
    calc 2 = 2 ^ 1 := by decide
      _ ≤ 2 ^ (L + 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have h2 : 2 ^ (L + 2) = 2 * 2 ^ (L + 1) := by rw [Nat.pow_succ]; omega
  have hmy := lvl_sdir_patchMid L dV
  have hxe : (0 + patchOff L dH) % 2 = 0 := by
    cases dH <;> simp [patchOff]
  have hlx : lvl (0 + patchOff L dH) = 0 := lvl_even hxe
  have hne : (0 : ℕ) ≠ L + 1 := by omega
  have hnl : ¬ L + 1 < 0 := by omega
  have hpar : decide ((L + 1) % 2 = 1) = decide (L % 2 = 0) := by
    simp only [decide_eq_decide]; omega
  unfold robTileAt; dsimp only
  simp only [hlx, hmy.1, hne, hnl, ↓reduceIte, robL, hmy.2, hpar]
  unfold vdirOf hasHSide hasVSide
  rw [hmy.1]
  cases dH with
  | true =>
      have hdiv : (0 + patchOff L true + 1) / 2 ^ (L + 1) = 0 := by
        simp only [patchOff, ↓reduceIte, Nat.add_zero, Nat.zero_add]
        exact Nat.div_eq_of_lt (by omega)
      rw [hdiv]; rfl
  | false =>
      have hdiv : (0 + patchOff L false + 1) / 2 ^ (L + 1) = 2 := by
        have heq : 0 + patchOff L false + 1 = 1 + 2 ^ (L + 1) * 2 := by simp [patchOff]; omega
        rw [heq, Nat.add_mul_div_left _ _ hpos1, Nat.div_eq_of_lt (by omega)]
      rw [hdiv]; rfl

private theorem robT_patch_center_top (L : ℕ) (dH dV : Bool) :
    robT (robTileAt (2 ^ (L + 1) - 1 + patchOff L dH) (2 ^ (L + 2) - 2 + patchOff L dV)) =
    (true, decide (L % 2 = 0), if dV then some dH else none) := by
  rw [← robR_swapRob, ← robTileAt_swap]
  exact robR_patch_center_right L dV dH

private theorem robB_patch_center_bot (L : ℕ) (dH dV : Bool) :
    robB (robTileAt (2 ^ (L + 1) - 1 + patchOff L dH) (0 + patchOff L dV)) =
    (false, decide (L % 2 = 0), if !dV then some dH else none) := by
  rw [← robL_swapRob, ← robTileAt_swap]
  exact robL_patch_center_left L dV dH

/-! Abstract Robinson tiling square structure for clean induction and transpose symmetry. -/

structure RobSquare (K : ℕ) where
  r : ℕ → ℕ → RobTile
  valid : ∀ x y, x < K → y < K → robValid (r x y) = true
  matchH : ∀ x y, x + 1 < K → y < K → robR (r x y) = robL (r (x + 1) y)
  matchV : ∀ x y, x < K → y + 1 < K → robT (r x y) = robB (r x (y + 1))

def swapRobSquare {K : ℕ} (S : RobSquare K) : RobSquare K where
  r x y := swapRob (S.r y x)
  valid x y hx hy := by rw [swapRob_valid]; exact S.valid y x hy hx
  matchH x y hx hy := by rw [robR_swapRob, robL_swapRob]; exact S.matchV y x hy hx
  matchV x y hx hy := by rw [robT_swapRob, robB_swapRob]; exact S.matchH y x hy hx

private theorem isPatch_swap {K L x y : ℕ} {dH dV : Bool} {S : RobSquare K}
    (hp : IsPatch S.r L x y dH dV) :
    IsPatch (swapRobSquare S).r L y x dV dH := by
  intro u v hu hv
  change swapRob (S.r (x + v) (y + u)) = _
  rw [hp v u hv hu, ← robTileAt_swap]

private theorem row_hCol_const {K : ℕ} (S : RobSquare K) {y : ℕ} (hy : y < K) :
    ∀ x1 x2, x1 < K → x2 < K → (robL (S.r x1 y)).2.1 = (robL (S.r x2 y)).2.1 := by
  have h0 : ∀ x, x < K → (robL (S.r x y)).2.1 = (robL (S.r 0 y)).2.1 := by
    intro x
    induction x with
    | zero => intro _; rfl
    | succ x ih =>
        intro hx
        rw [← S.matchH x y hx hy, ← rob_hCol_eq]
        exact ih (by omega)
  intro x1 x2 h1 h2
  rw [h0 x1 h1, h0 x2 h2]

private theorem col_vCol_const {K : ℕ} (S : RobSquare K) {x : ℕ} (hx : x < K) :
    ∀ y1 y2, y1 < K → y2 < K → (robB (S.r x y1)).2.1 = (robB (S.r x y2)).2.1 := by
  have h := row_hCol_const (swapRobSquare S) hx
  intro y1 y2 h1 h2
  have := h y1 y2 h1 h2
  simpa [swapRobSquare, robL_swapRob] using this

/-! Adjacent patch horizontal/vertical meeting lemmas. -/

private theorem patch_pair_h {K L x y : ℕ} {dH1 dV1 dH2 dV2 : Bool}
    (S : RobSquare K)
    (hx : x + 2 * 2 ^ (L + 2) - 1 ≤ K) (hy : y + 2 ^ (L + 2) - 1 ≤ K)
    (hp1 : IsPatch S.r L x y dH1 dV1)
    (hp2 : IsPatch S.r L (x + 2 ^ (L + 2)) y dH2 dV2) :
    dH2 = !dH1 ∧
    (dH1 = true → dV1 = dV2 ∧
      (robB (S.r (x + 2 ^ (L + 2) - 1) (y + 2 ^ (L + 1) - 1))).2.1 = !decide (L % 2 = 0)) := by
  have hpos1 : 0 < 2 ^ (L + 1) := Nat.pow_pos (by omega)
  have hge2 : 2 ≤ 2 ^ (L + 1) := by
    calc 2 = 2 ^ 1 := by decide
      _ ≤ 2 ^ (L + 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have h2 : 2 ^ (L + 2) = 2 * 2 ^ (L + 1) := by rw [Nat.pow_succ]; omega
  set xg := x + 2 ^ (L + 2) - 1
  set yc := y + 2 ^ (L + 1) - 1
  have hxg_lt : xg < K := by omega
  have hyc_lt : yc < K := by omega
  have hL : robL (S.r xg yc) = (true, decide (L % 2 = 0), if dH1 then some dV1 else none) := by
    have h1 : x + (2 ^ (L + 2) - 2) + 1 = xg := by omega
    have hm := S.matchH (x + (2 ^ (L + 2) - 2)) yc (by omega) hyc_lt
    rw [h1] at hm
    rw [← hm, show yc = y + (2 ^ (L + 1) - 1) by omega, hp1 (2 ^ (L + 2) - 2) (2 ^ (L + 1) - 1) (by omega) (by omega)]
    exact robR_patch_center_right L dH1 dV1
  have hR : robR (S.r xg yc) = (false, decide (L % 2 = 0), if !dH2 then some dV2 else none) := by
    have h1 : xg + 1 = x + 2 ^ (L + 2) + 0 := by omega
    have hm := S.matchH xg yc (by omega) hyc_lt
    rw [h1] at hm
    rw [hm, show yc = y + (2 ^ (L + 1) - 1) by omega, hp2 0 (2 ^ (L + 1) - 1) (by omega) (by omega)]
    exact robL_patch_center_left L dH2 dV2
  have hL1 : (robL (S.r xg yc)).1 = true := by rw [hL]
  have hR1 : (robR (S.r xg yc)).1 = false := by rw [hR]
  rcases rob_hMeet (S.valid xg yc hxg_lt hyc_lt) hL1 hR1 with ⟨vd, g', ms, hp, htile, hms, hsome⟩
  rw [hL, hR] at hms
  dsimp only at hms
  constructor
  · cases dH1 <;> cases dH2 <;> simp at hms ⊢
  · intro hdH1
    rw [hdH1] at hms hL
    cases dH2 with
    | true => simp at hms
    | false =>
        simp at hms
        refine ⟨hms, ?_⟩
        have hs := hsome dV1 (by simp [hL])
        rw [htile]; dsimp only [robB]
        rw [hL] at hs; exact hs.2.2

private theorem patch_pair_v {K L x y : ℕ} {dH1 dV1 dH2 dV2 : Bool}
    (S : RobSquare K)
    (hx : x + 2 ^ (L + 2) - 1 ≤ K) (hy : y + 2 * 2 ^ (L + 2) - 1 ≤ K)
    (hp1 : IsPatch S.r L x y dH1 dV1)
    (hp2 : IsPatch S.r L x (y + 2 ^ (L + 2)) dH2 dV2) :
    dV2 = !dV1 ∧
    (dV1 = true → dH1 = dH2 ∧
      (robL (S.r (x + 2 ^ (L + 1) - 1) (y + 2 ^ (L + 2) - 1))).2.1 = !decide (L % 2 = 0)) := by
  have h := patch_pair_h (swapRobSquare S) hy hx (isPatch_swap hp1) (isPatch_swap hp2)
  refine ⟨h.1, fun hd => ?_⟩
  rcases h.2 hd with ⟨hh, hc⟩
  refine ⟨hh, ?_⟩
  simpa [swapRobSquare, robB_swapRob] using hc

/-! Assemble a single `Patch (L + 1)` from a facing 2x2 block of `Patch L`s. -/

private theorem vArm_col_const {K x : ℕ} (S : RobSquare K) (hx : x < K) :
    ∀ a d, a + d < K →
      (∀ v, a ≤ v → v ≤ a + d → ∃ vd g ms hp pc, S.r x v = .vArm vd g ms hp pc) →
      ∃ vd g ms, ∀ v, a ≤ v → v ≤ a + d → ∃ hp pc, S.r x v = .vArm vd g ms hp pc := by
  intro a d
  induction d with
  | zero =>
      intro hlt hall
      rcases hall a (Nat.le_refl _) (by omega) with ⟨vd, g, ms, hp, pc, h0⟩
      exact ⟨vd, g, ms, fun v h1 h2 => by
        have : v = a := by omega
        subst this; exact ⟨hp, pc, h0⟩⟩
  | succ d ih =>
      intro hlt hall
      rcases ih (by omega) (fun v h1 h2 => hall v h1 (by omega)) with ⟨vd, g, ms, hprev⟩
      rcases hprev (a + d) (by omega) (by omega) with ⟨hp1, pc1, heq1⟩
      rcases hall (a + d + 1) (by omega) (by omega) with ⟨vd2, g2, ms2, hp2, pc2, heq2⟩
      have hm := S.matchV x (a + d) hx (by omega)
      rw [heq1, heq2] at hm
      simp only [robT, robB, Prod.mk.injEq] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩
      refine ⟨vd, g, ms, fun v h1 h2 => ?_⟩
      by_cases hv : v ≤ a + d
      · exact hprev v h1 hv
      · have : v = a + d + 1 := by omega
        subst this; exact ⟨hp2, pc2, heq2⟩

private theorem hArm_row_const {K y : ℕ} (S : RobSquare K) (hy : y < K) :
    ∀ a d, a + d < K →
      (∀ u, a ≤ u → u ≤ a + d → ∃ hd g ms hp pc, S.r u y = .hArm hd g ms hp pc) →
      ∃ hd g ms, ∀ u, a ≤ u → u ≤ a + d → ∃ hp pc, S.r u y = .hArm hd g ms hp pc := by
  intro a d hlt hall
  have hsw : ∀ v, a ≤ v → v ≤ a + d →
      ∃ vd g ms hp pc, (swapRobSquare S).r y v = .vArm vd g ms hp pc := by
    intro v h1 h2
    rcases hall v h1 h2 with ⟨hd, g, ms, hp, pc, heq⟩
    exact ⟨hd, g, ms, hp, pc, by change swapRob (S.r v y) = _; rw [heq]; rfl⟩
  rcases vArm_col_const (swapRobSquare S) hy a d hlt hsw with ⟨hd, g, ms, hres⟩
  refine ⟨hd, g, ms, fun u h1 h2 => ?_⟩
  rcases hres u h1 h2 with ⟨hp, pc, heq⟩
  refine ⟨hp, pc, ?_⟩
  have := congrArg swapRob heq
  change swapRob (swapRob (S.r u y)) = RobTile.hArm hd g ms hp pc at this
  rw [swapRob_swapRob] at this
  exact this

private theorem assemble_patch_succ {K L x y : ℕ} (S : RobSquare K)
    (hx : x + 2 ^ (L + 3) - 1 ≤ K) (hy : y + 2 ^ (L + 3) - 1 ≤ K)
    (hBL : IsPatch S.r L x y true true)
    (hBR : IsPatch S.r L (x + 2 ^ (L + 2)) y false true)
    (hTL : IsPatch S.r L x (y + 2 ^ (L + 2)) true false)
    (hTR : IsPatch S.r L (x + 2 ^ (L + 2)) (y + 2 ^ (L + 2)) false false) :
    ∃ dH' dV', IsPatch S.r (L + 1) x y dH' dV' := by
  have hpos1 : 0 < 2 ^ (L + 1) := Nat.pow_pos (by omega)
  have hge2 : 2 ≤ 2 ^ (L + 1) := by
    calc 2 = 2 ^ 1 := by decide
      _ ≤ 2 ^ (L + 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have h2 : 2 ^ (L + 2) = 2 * 2 ^ (L + 1) := by rw [Nat.pow_succ]; omega
  have h3 : 2 ^ (L + 3) = 2 * 2 ^ (L + 2) := by rw [Nat.pow_succ]; omega
  set mid := 2 ^ (L + 2) - 1
  -- Quadrant helper: for any dH', dV', all 4 quadrants match `robTileAt (u + ox') (v + oy')`
  have hquad : ∀ dH' dV' u v, u < 2 ^ (L + 3) - 1 → v < 2 ^ (L + 3) - 1 →
      u ≠ mid → v ≠ mid →
      S.r (x + u) (y + v) = robTileAt (u + patchOff (L + 1) dH') (v + patchOff (L + 1) dV') := by
    intro dH' dV' u v hu hv hum hvm
    by_cases huL : u < mid
    · by_cases hvB : v < mid
      · have hq := robTileAt_quadrant L u v true true dH' dV' (by omega) (by omega)
        simp only [↓reduceIte, Nat.add_zero] at hq
        rw [hq]; exact hBL u v (by omega) (by omega)
      · have hv' : v - 2 ^ (L + 2) < 2 ^ (L + 2) - 1 := by omega
        have hq := robTileAt_quadrant L u (v - 2 ^ (L + 2)) true false dH' dV' (by omega) hv'
        simp only [↓reduceIte, Nat.add_zero, Bool.false_eq_true] at hq
        rw [show v - 2 ^ (L + 2) + 2 ^ (L + 2) = v by omega] at hq
        rw [hq, show y + v = y + 2 ^ (L + 2) + (v - 2 ^ (L + 2)) by omega]
        exact hTL u (v - 2 ^ (L + 2)) (by omega) hv'
    · have hu' : u - 2 ^ (L + 2) < 2 ^ (L + 2) - 1 := by omega
      by_cases hvB : v < mid
      · have hq := robTileAt_quadrant L (u - 2 ^ (L + 2)) v false true dH' dV' hu' (by omega)
        simp only [↓reduceIte, Nat.add_zero, Bool.false_eq_true] at hq
        rw [show u - 2 ^ (L + 2) + 2 ^ (L + 2) = u by omega] at hq
        rw [hq, show x + u = x + 2 ^ (L + 2) + (u - 2 ^ (L + 2)) by omega]
        exact hBR (u - 2 ^ (L + 2)) v hu' (by omega)
      · have hv' : v - 2 ^ (L + 2) < 2 ^ (L + 2) - 1 := by omega
        have hq := robTileAt_quadrant L (u - 2 ^ (L + 2)) (v - 2 ^ (L + 2)) false false dH' dV' hu' hv'
        simp only [Bool.false_eq_true, ↓reduceIte] at hq
        rw [show u - 2 ^ (L + 2) + 2 ^ (L + 2) = u by omega,
            show v - 2 ^ (L + 2) + 2 ^ (L + 2) = v by omega] at hq
        rw [hq, show x + u = x + 2 ^ (L + 2) + (u - 2 ^ (L + 2)) by omega,
            show y + v = y + 2 ^ (L + 2) + (v - 2 ^ (L + 2)) by omega]
        exact hTR (u - 2 ^ (L + 2)) (v - 2 ^ (L + 2)) hu' hv'
  -- Helper: on vertical separator `u = mid`, `v ≠ mid`, `robTileAt (mid + ox) (v + oy)` is `.vArm`
  have hmid_lvl : ∀ d, lvl (mid + patchOff (L + 1) d) = L + 2 := fun d =>
    (lvl_sdir_patchMid (L + 1) d).1
  have hv_lt_lvl : ∀ v d, v < 2 ^ (L + 3) - 1 → v ≠ mid →
      lvl (v + patchOff (L + 1) d) < L + 2 := by
    intro v d hv hvm
    have hlt3 : lvl v < L + 3 := lvl_lt_of_lt_pow_sub_one hv
    have hl : lvl (v + patchOff (L + 1) d) = lvl v := by
      cases d with
      | true => simp [patchOff]
      | false =>
          have : v + patchOff (L + 1) false = v + 1 * 2 ^ (L + 3) := by simp [patchOff]
          rw [this, lvl_add_mul_pow hlt3]
    rw [hl]
    by_contra hge
    have heq : lvl v = L + 2 := by omega
    rcases two_pow_lvl_dvd v with ⟨c, hc⟩
    rw [heq] at hc
    have hc1 : c = 1 := by
      cases c with
      | zero => simp at hc
      | succ c =>
          cases c with
          | zero => rfl
          | succ c =>
              have : 2 ^ (L + 2) * (c + 1 + 1) ≥ 2 ^ (L + 2) * 2 := Nat.mul_le_mul_left _ (by omega)
              omega
    subst hc1; omega
  -- Every cell `(x + mid, y + v)` with `v ≠ mid` is a `.vArm` matching `robL/robR` of `robTileAt`
  have hvSep_vArm : ∀ v, v < 2 ^ (L + 3) - 1 → v ≠ mid →
      ∃ vd g ms hp pc, S.r (x + mid) (y + v) = .vArm vd g ms hp pc ∧
        (∀ dH' dV', robL (S.r (x + mid) (y + v)) =
            robL (robTileAt (mid + patchOff (L + 1) dH') (v + patchOff (L + 1) dV')) ∧
          robR (S.r (x + mid) (y + v)) =
            robR (robTileAt (mid + patchOff (L + 1) dH') (v + patchOff (L + 1) dV'))) := by
    intro v hv hvm
    have hLR : ∀ dH' dV',
        robL (S.r (x + mid) (y + v)) =
          robL (robTileAt (mid + patchOff (L + 1) dH') (v + patchOff (L + 1) dV')) ∧
        robR (S.r (x + mid) (y + v)) =
          robR (robTileAt (mid + patchOff (L + 1) dH') (v + patchOff (L + 1) dV')) := by
      intro dH' dV'
      constructor
      · have hm := S.matchH (x + (mid - 1)) (y + v) (by omega) (by omega)
        rw [show x + (mid - 1) + 1 = x + mid by omega] at hm
        rw [← hm, hquad dH' dV' (mid - 1) v (by omega) hv (by omega) hvm]
        have hrm := robTileAt_matchH (mid - 1 + patchOff (L + 1) dH') (v + patchOff (L + 1) dV')
        rwa [show mid - 1 + patchOff (L + 1) dH' + 1 = mid + patchOff (L + 1) dH' by omega] at hrm
      · have hm := S.matchH (x + mid) (y + v) (by omega) (by omega)
        rw [show x + mid + 1 = x + (mid + 1) by omega] at hm
        rw [hm, hquad dH' dV' (mid + 1) v (by omega) hv (by omega) hvm]
        have hrm := robTileAt_matchH (mid + patchOff (L + 1) dH') (v + patchOff (L + 1) dV')
        rw [show mid + patchOff (L + 1) dH' + 1 = mid + 1 + patchOff (L + 1) dH' by omega] at hrm
        exact hrm.symm
    have hT0 := hLR true true
    have hlt0 := hv_lt_lvl v true hv hvm
    have hml0 := hmid_lvl true
    have hL1 : (robL (S.r (x + mid) (y + v))).1 = true := by
      rw [hT0.1]; unfold robTileAt; dsimp only
      have h1 : lvl (mid + patchOff (L + 1) true) ≠ lvl (v + patchOff (L + 1) true) := by omega
      have h2 : lvl (v + patchOff (L + 1) true) < lvl (mid + patchOff (L + 1) true) := by omega
      simp only [h1, h2, ↓reduceIte, robL]
    have hR1 : (robR (S.r (x + mid) (y + v))).1 = false := by
      rw [hT0.2]; unfold robTileAt; dsimp only
      have h1 : lvl (mid + patchOff (L + 1) true) ≠ lvl (v + patchOff (L + 1) true) := by omega
      have h2 : lvl (v + patchOff (L + 1) true) < lvl (mid + patchOff (L + 1) true) := by omega
      simp only [h1, h2, ↓reduceIte, robR]
    rcases rob_hMeet (S.valid (x + mid) (y + v) (by omega) (by omega)) hL1 hR1 with
      ⟨vd, g, ms, hp, htile, _, _⟩
    exact ⟨vd, g, ms, hp, (robL (S.r (x + mid) (y + v))).2.1, htile, hLR⟩
  -- Constant `(vd, g, ms)` on bottom half `[y, y + mid - 1]` and top half `[y + mid + 1, y + 2*mid]`
  rcases vArm_col_const S (x := x + mid) (by omega) y (mid - 1) (by omega) (fun v h1 h2 => by
    rcases hvSep_vArm (v - y) (by omega) (by omega) with ⟨vd, g, ms, hp, pc, heq, _⟩
    rw [show y + (v - y) = v by omega] at heq
    exact ⟨vd, g, ms, hp, pc, heq⟩) with ⟨vdB, gB, msB, hBotArm⟩
  rcases vArm_col_const S (x := x + mid) (by omega) (y + mid + 1) (mid - 1) (by omega) (fun v h1 h2 => by
    rcases hvSep_vArm (v - y) (by omega) (by omega) with ⟨vd, g, ms, hp, pc, heq, _⟩
    rw [show y + (v - y) = v by omega] at heq
    exact ⟨vd, g, ms, hp, pc, heq⟩) with ⟨vdT, gT, msT, hTopArm⟩
  -- Anchor bottom half at `v = 2^(L+1) - 1`: `vdB = false, gB = !decide (L % 2 = 0)`
  have hAnchorB : vdB = false ∧ gB = !decide (L % 2 = 0) := by
    set v0 := 2 ^ (L + 1) - 1
    rcases hBotArm (y + v0) (by omega) (by omega) with ⟨hp0, pc0, heq0⟩
    have hm := S.matchH (x + (mid - 1)) (y + v0) (by omega) (by omega)
    rw [show x + (mid - 1) + 1 = x + mid by omega] at hm
    have hL0 : robL (S.r (x + mid) (y + v0)) = (true, decide (L % 2 = 0), some true) := by
      rw [← hm, hBL (mid - 1) v0 (by omega) (by omega),
        show mid - 1 = 2 ^ (L + 2) - 2 by omega]
      exact robR_patch_center_right L true true
    have hR0 : robR (S.r (x + mid) (y + v0)) = (false, decide (L % 2 = 0), some true) := by
      have hm2 := S.matchH (x + mid) (y + v0) (by omega) (by omega)
      rw [show x + mid + 1 = x + 2 ^ (L + 2) + 0 by omega] at hm2
      rw [hm2, hBR 0 v0 (by omega) (by omega)]
      exact robL_patch_center_left L false true
    rcases rob_hMeet (S.valid (x + mid) (y + v0) (by omega) (by omega))
      (by rw [hL0]) (by rw [hR0]) with ⟨vd', g', ms', hp', ht', _, hs'⟩
    have hs1 := hs' true (by rw [hL0])
    rw [heq0] at ht'
    cases ht'
    rw [hL0] at hs1
    exact ⟨hs1.2.1, hs1.2.2⟩
  -- Anchor top half at `v = 2^(L+2) + 2^(L+1) - 1`: `vdT = true, gT = !decide (L % 2 = 0)`
  have hAnchorT : vdT = true ∧ gT = !decide (L % 2 = 0) := by
    set v1 := 2 ^ (L + 2) + 2 ^ (L + 1) - 1
    rcases hTopArm (y + v1) (by omega) (by omega) with ⟨hp1, pc1, heq1⟩
    have hm := S.matchH (x + (mid - 1)) (y + v1) (by omega) (by omega)
    rw [show x + (mid - 1) + 1 = x + mid by omega] at hm
    have hL1 : robL (S.r (x + mid) (y + v1)) = (true, decide (L % 2 = 0), some false) := by
      rw [← hm, show y + v1 = y + 2 ^ (L + 2) + (2 ^ (L + 1) - 1) by omega,
        hTL (mid - 1) (2 ^ (L + 1) - 1) (by omega) (by omega),
        show mid - 1 = 2 ^ (L + 2) - 2 by omega]
      exact robR_patch_center_right L true false
    have hR1 : robR (S.r (x + mid) (y + v1)) = (false, decide (L % 2 = 0), some false) := by
      have hm2 := S.matchH (x + mid) (y + v1) (by omega) (by omega)
      rw [show x + mid + 1 = x + 2 ^ (L + 2) + 0 by omega] at hm2
      rw [hm2, show y + v1 = y + 2 ^ (L + 2) + (2 ^ (L + 1) - 1) by omega,
        hTR 0 (2 ^ (L + 1) - 1) (by omega) (by omega)]
      exact robL_patch_center_left L false false
    rcases rob_hMeet (S.valid (x + mid) (y + v1) (by omega) (by omega))
      (by rw [hL1]) (by rw [hR1]) with ⟨vd', g', ms', hp', ht', _, hs'⟩
    have hs1 := hs' false (by rw [hL1])
    rw [heq1] at ht'
    cases ht'
    rw [hL1] at hs1
    exact ⟨hs1.2.1, hs1.2.2⟩
  -- Symmetric horizontal separator `v = mid`, `u ≠ mid`
  have hhSep_hArm : ∀ u, u < 2 ^ (L + 3) - 1 → u ≠ mid →
      ∃ hd g ms hp pc, S.r (x + u) (y + mid) = .hArm hd g ms hp pc ∧
        (∀ dH' dV', robB (S.r (x + u) (y + mid)) =
            robB (robTileAt (u + patchOff (L + 1) dH') (mid + patchOff (L + 1) dV')) ∧
          robT (S.r (x + u) (y + mid)) =
            robT (robTileAt (u + patchOff (L + 1) dH') (mid + patchOff (L + 1) dV'))) := by
    intro u hu hum
    have hBT : ∀ dH' dV',
        robB (S.r (x + u) (y + mid)) =
          robB (robTileAt (u + patchOff (L + 1) dH') (mid + patchOff (L + 1) dV')) ∧
        robT (S.r (x + u) (y + mid)) =
          robT (robTileAt (u + patchOff (L + 1) dH') (mid + patchOff (L + 1) dV')) := by
      intro dH' dV'
      constructor
      · have hm := S.matchV (x + u) (y + (mid - 1)) (by omega) (by omega)
        rw [show y + (mid - 1) + 1 = y + mid by omega] at hm
        rw [← hm, hquad dH' dV' u (mid - 1) hu (by omega) hum (by omega)]
        have hrm := robTileAt_matchV (u + patchOff (L + 1) dH') (mid - 1 + patchOff (L + 1) dV')
        rwa [show mid - 1 + patchOff (L + 1) dV' + 1 = mid + patchOff (L + 1) dV' by omega] at hrm
      · have hm := S.matchV (x + u) (y + mid) (by omega) (by omega)
        rw [show y + mid + 1 = y + (mid + 1) by omega] at hm
        rw [hm, hquad dH' dV' u (mid + 1) hu (by omega) hum (by omega)]
        have hrm := robTileAt_matchV (u + patchOff (L + 1) dH') (mid + patchOff (L + 1) dV')
        rw [show mid + patchOff (L + 1) dV' + 1 = mid + 1 + patchOff (L + 1) dV' by omega] at hrm
        exact hrm.symm
    have hT0 := hBT true true
    have hlt0 := hv_lt_lvl u true hu hum
    have hml0 := hmid_lvl true
    have hB1 : (robB (S.r (x + u) (y + mid))).1 = true := by
      rw [hT0.1]; unfold robTileAt; dsimp only
      have h1 : lvl (u + patchOff (L + 1) true) ≠ lvl (mid + patchOff (L + 1) true) := by omega
      have h2 : ¬ lvl (mid + patchOff (L + 1) true) < lvl (u + patchOff (L + 1) true) := by omega
      simp only [h1, h2, ↓reduceIte, robB]
    have hT1 : (robT (S.r (x + u) (y + mid))).1 = false := by
      rw [hT0.2]; unfold robTileAt; dsimp only
      have h1 : lvl (u + patchOff (L + 1) true) ≠ lvl (mid + patchOff (L + 1) true) := by omega
      have h2 : ¬ lvl (mid + patchOff (L + 1) true) < lvl (u + patchOff (L + 1) true) := by omega
      simp only [h1, h2, ↓reduceIte, robT]
    rcases rob_vMeet (S.valid (x + u) (y + mid) (by omega) (by omega)) hB1 hT1 with
      ⟨hd, g, ms, hp, htile, _, _⟩
    exact ⟨hd, g, ms, hp, (robB (S.r (x + u) (y + mid))).2.1, htile, hBT⟩
  rcases hArm_row_const S (y := y + mid) (by omega) x (mid - 1) (by omega) (fun u h1 h2 => by
    rcases hhSep_hArm (u - x) (by omega) (by omega) with ⟨hd, g, ms, hp, pc, heq, _⟩
    rw [show x + (u - x) = u by omega] at heq
    exact ⟨hd, g, ms, hp, pc, heq⟩) with ⟨hdL, gLH, msL, hLeftArm⟩
  rcases hArm_row_const S (y := y + mid) (by omega) (x + mid + 1) (mid - 1) (by omega) (fun u h1 h2 => by
    rcases hhSep_hArm (u - x) (by omega) (by omega) with ⟨hd, g, ms, hp, pc, heq, _⟩
    rw [show x + (u - x) = u by omega] at heq
    exact ⟨hd, g, ms, hp, pc, heq⟩) with ⟨hdR, gRH, msR, hRightArm⟩
  have hAnchorL : hdL = false ∧ gLH = !decide (L % 2 = 0) := by
    set u0 := 2 ^ (L + 1) - 1
    rcases hLeftArm (x + u0) (by omega) (by omega) with ⟨hp0, pc0, heq0⟩
    have hm := S.matchV (x + u0) (y + (mid - 1)) (by omega) (by omega)
    rw [show y + (mid - 1) + 1 = y + mid by omega] at hm
    have hB0 : robB (S.r (x + u0) (y + mid)) = (true, decide (L % 2 = 0), some true) := by
      rw [← hm, hBL u0 (mid - 1) (by omega) (by omega),
        show mid - 1 = 2 ^ (L + 2) - 2 by omega]
      exact robT_patch_center_top L true true
    have hT0 : robT (S.r (x + u0) (y + mid)) = (false, decide (L % 2 = 0), some true) := by
      have hm2 := S.matchV (x + u0) (y + mid) (by omega) (by omega)
      rw [show y + mid + 1 = y + 2 ^ (L + 2) + 0 by omega] at hm2
      rw [hm2, hTL u0 0 (by omega) (by omega)]
      exact robB_patch_center_bot L true false
    rcases rob_vMeet (S.valid (x + u0) (y + mid) (by omega) (by omega))
      (by rw [hB0]) (by rw [hT0]) with ⟨hd', g', ms', hp', ht', _, hs'⟩
    have hs1 := hs' true (by rw [hB0])
    rw [heq0] at ht'
    cases ht'
    rw [hB0] at hs1
    exact ⟨hs1.2.1, hs1.2.2⟩
  have hAnchorR : hdR = true ∧ gRH = !decide (L % 2 = 0) := by
    set u1 := 2 ^ (L + 2) + 2 ^ (L + 1) - 1
    rcases hRightArm (x + u1) (by omega) (by omega) with ⟨hp1, pc1, heq1⟩
    have hm := S.matchV (x + u1) (y + (mid - 1)) (by omega) (by omega)
    rw [show y + (mid - 1) + 1 = y + mid by omega] at hm
    have hB1 : robB (S.r (x + u1) (y + mid)) = (true, decide (L % 2 = 0), some false) := by
      rw [← hm, show x + u1 = x + 2 ^ (L + 2) + (2 ^ (L + 1) - 1) by omega,
        hBR (2 ^ (L + 1) - 1) (mid - 1) (by omega) (by omega),
        show mid - 1 = 2 ^ (L + 2) - 2 by omega]
      exact robT_patch_center_top L false true
    have hT1 : robT (S.r (x + u1) (y + mid)) = (false, decide (L % 2 = 0), some false) := by
      have hm2 := S.matchV (x + u1) (y + mid) (by omega) (by omega)
      rw [show y + mid + 1 = y + 2 ^ (L + 2) + 0 by omega] at hm2
      rw [hm2, show x + u1 = x + 2 ^ (L + 2) + (2 ^ (L + 1) - 1) by omega,
        hTR (2 ^ (L + 1) - 1) 0 (by omega) (by omega)]
      exact robB_patch_center_bot L false false
    rcases rob_vMeet (S.valid (x + u1) (y + mid) (by omega) (by omega))
      (by rw [hB1]) (by rw [hT1]) with ⟨hd', g', ms', hp', ht', _, hs'⟩
    have hs1 := hs' false (by rw [hB1])
    rw [heq1] at ht'
    cases ht'
    rw [hB1] at hs1
    exact ⟨hs1.2.1, hs1.2.2⟩
  -- Center cell `(x + mid, y + mid)` must be `.cross dH' dV' gC`
  rcases hBotArm (y + (mid - 1)) (by omega) (by omega) with ⟨_, _, hCB⟩
  rcases hTopArm (y + (mid + 1)) (by omega) (by omega) with ⟨_, _, hCT⟩
  rcases hLeftArm (x + (mid - 1)) (by omega) (by omega) with ⟨_, _, hCL⟩
  rcases hRightArm (x + (mid + 1)) (by omega) (by omega) with ⟨_, _, hCR⟩
  have hmcB := S.matchV (x + mid) (y + (mid - 1)) (by omega) (by omega)
  rw [show y + (mid - 1) + 1 = y + mid by omega, hCB] at hmcB
  have hmcT := S.matchV (x + mid) (y + mid) (by omega) (by omega)
  rw [show y + mid + 1 = y + (mid + 1) by omega, hCT] at hmcT
  have hmcL := S.matchH (x + (mid - 1)) (y + mid) (by omega) (by omega)
  rw [show x + (mid - 1) + 1 = x + mid by omega, hCL] at hmcL
  have hmcR := S.matchH (x + mid) (y + mid) (by omega) (by omega)
  rw [show x + mid + 1 = x + (mid + 1) by omega, hCR] at hmcR
  rcases rob_center
    (by rw [← hmcL]; simp [robR, hAnchorL.1])
    (by rw [hmcR]; simp [robL, hAnchorR.1])
    (by rw [← hmcB]; simp [robT, hAnchorB.1])
    (by rw [hmcT]; simp [robB, hAnchorT.1]) with ⟨dH', dV', gC, hCeq⟩
  rw [hCeq] at hmcB hmcT hmcL hmcR
  simp only [robT, robB, robR, robL, Prod.mk.injEq] at hmcB hmcT hmcL hmcR
  have hgC : gC = decide ((L + 1) % 2 = 0) := by
    have : gC = !decide (L % 2 = 0) := by rw [← hmcB.2.1, hAnchorB.2]
    rw [this]
    by_cases h : L % 2 = 0
    · have : (L + 1) % 2 ≠ 0 := by omega
      simp [h, this]
    · have : (L + 1) % 2 = 0 := by omega
      simp [h, this]
  have hmsB : msB = if !dV' then some dH' else none := hmcB.2.2
  have hmsT : msT = if dV' then some dH' else none := hmcT.2.2.symm
  have hmsL : msL = if !dH' then some dV' else none := hmcL.2.2
  have hmsR : msR = if dH' then some dV' else none := hmcR.2.2.symm
  have h3' : 2 ^ (L + 1 + 2) = 2 * 2 ^ (L + 2) := h3
  -- Helper: evaluate `vdirOf` and `hasVSide` on `(mid + ox', w + oy')` for `w < 2^(L+3)-1, w ≠ mid`
  have hdiv_sep : ∀ (d2 : Bool) (w : ℕ), w < 2 ^ (L + 3) - 1 → w ≠ mid →
      (w + patchOff (L + 1) d2 + 1) / 2 ^ (L + 2) =
        (if d2 then 0 else 2) + (if mid < w then 1 else 0) := by
    intro d2 w hw hwm
    have hpos2 : 0 < 2 ^ (L + 2) := Nat.pow_pos (by omega)
    by_cases hlt : w < mid
    · have hnm : ¬ mid < w := by omega
      simp only [hnm, ↓reduceIte, Nat.add_zero]
      cases d2 with
      | true => simp [patchOff]; omega
      | false =>
          have heq : w + patchOff (L + 1) false + 1 = (w + 1) + 2 ^ (L + 2) * 2 := by
            simp only [patchOff, Bool.false_eq_true, ↓reduceIte, h3']; omega
          rw [heq, Nat.add_mul_div_left _ _ hpos2, Nat.div_eq_of_lt (by omega)]
          simp only [Bool.false_eq_true, ↓reduceIte]
    · have hgt : mid < w := by omega
      simp only [hgt, ↓reduceIte]
      cases d2 with
      | true =>
          have heq : w + patchOff (L + 1) true + 1 = (w - mid) + 2 ^ (L + 2) * 1 := by
            simp only [patchOff, ↓reduceIte]; omega
          rw [heq, Nat.add_mul_div_left _ _ hpos2, Nat.div_eq_of_lt (by omega)]
          simp only [↓reduceIte]
      | false =>
          have heq : w + patchOff (L + 1) false + 1 = (w - mid) + 2 ^ (L + 2) * 3 := by
            simp only [patchOff, Bool.false_eq_true, ↓reduceIte, h3']; omega
          rw [heq, Nat.add_mul_div_left _ _ hpos2, Nat.div_eq_of_lt (by omega)]
          simp only [Bool.false_eq_true, ↓reduceIte]
  refine ⟨dH', dV', fun u v hu hv => ?_⟩
  have hu3 : u < 2 ^ (L + 3) - 1 := hu
  have hv3 : v < 2 ^ (L + 3) - 1 := hv
  have hpar : decide ((L + 2) % 2 = 1) = !decide (L % 2 = 0) := by
    by_cases h : L % 2 = 0
    · simp [h]
    · have : L % 2 = 1 := by omega
      simp [this]
  by_cases hum : u = mid
  · subst hum
    by_cases hvm : v = mid
    · subst hvm
      rw [hCeq, hgC]
      have hmx : lvl (mid + patchOff (L + 1) dH') = L + 2 ∧
          sdir (mid + patchOff (L + 1) dH') = dH' := lvl_sdir_patchMid (L + 1) dH'
      have hmy : lvl (mid + patchOff (L + 1) dV') = L + 2 ∧
          sdir (mid + patchOff (L + 1) dV') = dV' := lvl_sdir_patchMid (L + 1) dV'
      unfold robTileAt; dsimp only
      rw [hmx.1, hmy.1, hmx.2, hmy.2]
      simp only [↓reduceIte]
      congr 1; simp only [decide_eq_decide]; omega
    · -- Vertical separator `u = mid, v ≠ mid`
      rcases hvSep_vArm v hv3 hvm with ⟨_, _, _, _, _, _, hLR⟩
      have hL_eq := (hLR dH' dV').1
      have hmx : lvl (mid + patchOff (L + 1) dH') = L + 2 ∧
          sdir (mid + patchOff (L + 1) dH') = dH' := lvl_sdir_patchMid (L + 1) dH'
      have hltv := hv_lt_lvl v dV' hv3 hvm
      have hne : L + 2 ≠ lvl (v + patchOff (L + 1) dV') := by omega
      have hdiv := hdiv_sep dV' v hv3 hvm
      by_cases hvB : v < mid
      · rcases hBotArm (y + v) (by omega) (by omega) with ⟨hp, pc, heq⟩
        rw [heq] at hL_eq ⊢
        unfold robTileAt at hL_eq ⊢; dsimp only at hL_eq ⊢
        simp only [hmx.1, hne, hltv, ↓reduceIte, hmx.2, hpar] at hL_eq ⊢
        simp only [robL, Prod.mk.injEq] at hL_eq
        have hnm : ¬ mid < v := by omega
        have hvd : vdirOf (mid + patchOff (L + 1) dH') (v + patchOff (L + 1) dV') = false := by
          unfold vdirOf; rw [hmx.1, hdiv]; simp only [hnm, ↓reduceIte]
          cases dV' <;> decide
        have hvs : hasVSide (mid + patchOff (L + 1) dH') (v + patchOff (L + 1) dV') = !dV' := by
          unfold hasVSide; rw [hmx.1, hdiv]; simp only [hnm, ↓reduceIte]
          cases dV' <;> decide
        have hhp : hp = hasHSide (mid + patchOff (L + 1) dH') (v + patchOff (L + 1) dV') := by
          have hopt := hL_eq.2.2
          cases hp with
          | true =>
              cases h : hasHSide (mid + patchOff (L + 1) dH') (v + patchOff (L + 1) dV') with
              | true => rfl | false => rw [h] at hopt; simp at hopt
          | false =>
              cases h : hasHSide (mid + patchOff (L + 1) dH') (v + patchOff (L + 1) dV') with
              | false => rfl | true => rw [h] at hopt; simp at hopt
        rw [hAnchorB.1, hAnchorB.2, hmsB, hvd, hvs, hhp, hL_eq.2.1]
      · rcases hTopArm (y + v) (by omega) (by omega) with ⟨hp, pc, heq⟩
        rw [heq] at hL_eq ⊢
        unfold robTileAt at hL_eq ⊢; dsimp only at hL_eq ⊢
        simp only [hmx.1, hne, hltv, ↓reduceIte, hmx.2, hpar] at hL_eq ⊢
        simp only [robL, Prod.mk.injEq] at hL_eq
        have hgt : mid < v := by omega
        have hvd : vdirOf (mid + patchOff (L + 1) dH') (v + patchOff (L + 1) dV') = true := by
          unfold vdirOf; rw [hmx.1, hdiv]; simp only [hgt, ↓reduceIte]
          cases dV' <;> decide
        have hvs : hasVSide (mid + patchOff (L + 1) dH') (v + patchOff (L + 1) dV') = dV' := by
          unfold hasVSide; rw [hmx.1, hdiv]; simp only [hgt, ↓reduceIte]
          cases dV' <;> decide
        have hhp : hp = hasHSide (mid + patchOff (L + 1) dH') (v + patchOff (L + 1) dV') := by
          have hopt := hL_eq.2.2
          cases hp with
          | true =>
              cases h : hasHSide (mid + patchOff (L + 1) dH') (v + patchOff (L + 1) dV') with
              | true => rfl | false => rw [h] at hopt; simp at hopt
          | false =>
              cases h : hasHSide (mid + patchOff (L + 1) dH') (v + patchOff (L + 1) dV') with
              | false => rfl | true => rw [h] at hopt; simp at hopt
        rw [hAnchorT.1, hAnchorT.2, hmsT, hvd, hvs, hhp, hL_eq.2.1]
  · by_cases hvm : v = mid
    · subst hvm
      -- Horizontal separator `v = mid, u ≠ mid`
      rcases hhSep_hArm u hu3 hum with ⟨_, _, _, _, _, _, hBT⟩
      have hB_eq := (hBT dH' dV').1
      have hmy : lvl (mid + patchOff (L + 1) dV') = L + 2 ∧
          sdir (mid + patchOff (L + 1) dV') = dV' := lvl_sdir_patchMid (L + 1) dV'
      have hltu := hv_lt_lvl u dH' hu3 hum
      have hne : lvl (u + patchOff (L + 1) dH') ≠ L + 2 := by omega
      have hnl : ¬ L + 2 < lvl (u + patchOff (L + 1) dH') := by omega
      have hdiv := hdiv_sep dH' u hu3 hum
      by_cases huL : u < mid
      · rcases hLeftArm (x + u) (by omega) (by omega) with ⟨hp, pc, heq⟩
        rw [heq] at hB_eq ⊢
        unfold robTileAt at hB_eq ⊢; dsimp only at hB_eq ⊢
        simp only [hmy.1, hne, hnl, ↓reduceIte, hmy.2, hpar] at hB_eq ⊢
        simp only [robB, Prod.mk.injEq] at hB_eq
        have hnm : ¬ mid < u := by omega
        have hhd : vdirOf (mid + patchOff (L + 1) dV') (u + patchOff (L + 1) dH') = false := by
          unfold vdirOf; rw [hmy.1, hdiv]; simp only [hnm, ↓reduceIte]
          cases dH' <;> decide
        have hhs : hasHSide (u + patchOff (L + 1) dH') (mid + patchOff (L + 1) dV') = !dH' := by
          unfold hasHSide hasVSide; rw [hmy.1, hdiv]; simp only [hnm, ↓reduceIte]
          cases dH' <;> decide
        have hhp : hp = hasVSide (u + patchOff (L + 1) dH') (mid + patchOff (L + 1) dV') := by
          have hopt := hB_eq.2.2
          cases hp with
          | true =>
              cases h : hasVSide (u + patchOff (L + 1) dH') (mid + patchOff (L + 1) dV') with
              | true => rfl | false => rw [h] at hopt; simp at hopt
          | false =>
              cases h : hasVSide (u + patchOff (L + 1) dH') (mid + patchOff (L + 1) dV') with
              | false => rfl | true => rw [h] at hopt; simp at hopt
        rw [hAnchorL.1, hAnchorL.2, hmsL, hhd, hhs, hhp, hB_eq.2.1]
      · rcases hRightArm (x + u) (by omega) (by omega) with ⟨hp, pc, heq⟩
        rw [heq] at hB_eq ⊢
        unfold robTileAt at hB_eq ⊢; dsimp only at hB_eq ⊢
        simp only [hmy.1, hne, hnl, ↓reduceIte, hmy.2, hpar] at hB_eq ⊢
        simp only [robB, Prod.mk.injEq] at hB_eq
        have hgt : mid < u := by omega
        have hhd : vdirOf (mid + patchOff (L + 1) dV') (u + patchOff (L + 1) dH') = true := by
          unfold vdirOf; rw [hmy.1, hdiv]; simp only [hgt, ↓reduceIte]
          cases dH' <;> decide
        have hhs : hasHSide (u + patchOff (L + 1) dH') (mid + patchOff (L + 1) dV') = dH' := by
          unfold hasHSide hasVSide; rw [hmy.1, hdiv]; simp only [hgt, ↓reduceIte]
          cases dH' <;> decide
        have hhp : hp = hasVSide (u + patchOff (L + 1) dH') (mid + patchOff (L + 1) dV') := by
          have hopt := hB_eq.2.2
          cases hp with
          | true =>
              cases h : hasVSide (u + patchOff (L + 1) dH') (mid + patchOff (L + 1) dV') with
              | true => rfl | false => rw [h] at hopt; simp at hopt
          | false =>
              cases h : hasVSide (u + patchOff (L + 1) dH') (mid + patchOff (L + 1) dV') with
              | false => rfl | true => rw [h] at hopt; simp at hopt
        rw [hAnchorR.1, hAnchorR.2, hmsR, hhd, hhs, hhp, hB_eq.2.1]
    · exact hquad dH' dV' u v hu3 hv3 hum hvm

/-! Grid of `Patch L` squares and Zero-Fault-Line step via global color conservation. -/

def PatchGrid {K : ℕ} (S : RobSquare K) (L xL yL M : ℕ) : Prop :=
  xL + M * 2 ^ (L + 2) ≤ K ∧ yL + M * 2 ^ (L + 2) ≤ K ∧
  ∃ (dH dV : ℕ → ℕ → Bool),
    ∀ i j, i < M → j < M →
      IsPatch S.r L (xL + i * 2 ^ (L + 2)) (yL + j * 2 ^ (L + 2)) (dH i j) (dV i j)

private theorem no_vert_fault {K L xL yL M : ℕ} (S : RobSquare K)
    (hM : 7 ≤ M)
    (hxK : xL + M * 2 ^ (L + 2) ≤ K) (hyK : yL + M * 2 ^ (L + 2) ≤ K)
    (dH dV : ℕ → ℕ → Bool)
    (hgrid : ∀ i j, i < M → j < M →
      IsPatch S.r L (xL + i * 2 ^ (L + 2)) (yL + j * 2 ^ (L + 2)) (dH i j) (dV i j)) :
    ∀ i j, i + 1 < M → j < M → dV i j = dV (i + 1) j := by
  set step := 2 ^ (L + 2)
  have hstep_pos : 0 < step := Nat.pow_pos (by omega)
  have h2 : 2 ^ (L + 3) = 2 * step := by dsimp only [step]; rw [Nat.pow_succ]; omega
  -- Pair rules on the grid
  have hpairH : ∀ i j, i + 1 < M → j < M →
      dH (i + 1) j = !dH i j ∧ (dH i j = true → dV i j = dV (i + 1) j) := by
    intro i j hi hj
    have hle_x : xL + i * step + 2 * step - 1 ≤ K := by
      have : (i + 2) * step ≤ M * step := Nat.mul_le_mul_right step (by omega)
      rw [Nat.add_mul] at this; omega
    have hle_y : yL + j * step + step - 1 ≤ K := by
      have : (j + 1) * step ≤ M * step := Nat.mul_le_mul_right step (by omega)
      rw [Nat.add_mul] at this; omega
    have h1 := hgrid i j (by omega) hj
    have h2' := hgrid (i + 1) j hi hj
    rw [show xL + (i + 1) * step = xL + i * step + step by rw [Nat.add_mul]; omega] at h2'
    have hp := patch_pair_h S hle_x hle_y h1 h2'
    exact ⟨hp.1, fun hd => (hp.2 hd).1⟩
  have hpairV : ∀ i j, i < M → j + 1 < M →
      dV i (j + 1) = !dV i j ∧
      (dV i j = true → dH i j = dH i (j + 1) ∧
        ∀ x, x < K → (robL (S.r x (yL + (j + 1) * step - 1))).2.1 = !decide (L % 2 = 0)) := by
    intro i j hi hj
    have hle_x : xL + i * step + step - 1 ≤ K := by
      have : (i + 1) * step ≤ M * step := Nat.mul_le_mul_right step (by omega)
      rw [Nat.add_mul] at this; omega
    have hle_y : yL + j * step + 2 * step - 1 ≤ K := by
      have : (j + 2) * step ≤ M * step := Nat.mul_le_mul_right step (by omega)
      rw [Nat.add_mul] at this; omega
    have h1 := hgrid i j hi (by omega)
    have h2' := hgrid i (j + 1) hi hj
    rw [show yL + (j + 1) * step = yL + j * step + step by rw [Nat.add_mul]; omega] at h2'
    have hp := patch_pair_v S hle_x hle_y h1 h2'
    refine ⟨hp.1, fun hd => ?_⟩
    rcases hp.2 hd with ⟨hh, hc⟩
    refine ⟨hh, fun x hx => ?_⟩
    have hy_eq : yL + j * step + step - 1 = yL + (j + 1) * step - 1 := by
      rw [Nat.add_mul]; omega
    rw [hy_eq] at hc
    have hpos1 : 0 < 2 ^ (L + 1) := Nat.pow_pos (by omega)
    have h2s : step = 2 * 2 ^ (L + 1) := by dsimp only [step]; rw [Nat.pow_succ]; omega
    have hx0_lt : xL + i * step + 2 ^ (L + 1) - 1 < K := by omega
    have hy0_lt : yL + (j + 1) * step - 1 < K := by
      have : (j + 1) * step ≤ M * step := Nat.mul_le_mul_right step (by omega)
      omega
    rw [row_hCol_const S hy0_lt x (xL + i * step + 2 ^ (L + 1) - 1) hx hx0_lt]
    exact hc
  -- Prove contradiction if `dV i j ≠ dV (i + 1) j`
  intro i j hi hj
  by_contra hne
  have hneq_all : ∀ k, k < M → dV i k ≠ dV (i + 1) k := by
    have h0 : dV i 0 ≠ dV (i + 1) 0 := by
      have hstep : ∀ k, k < M → (dV i k ≠ dV (i + 1) k ↔ dV i 0 ≠ dV (i + 1) 0) := by
        intro k
        induction k with
        | zero => intro _; exact Iff.rfl
        | succ k ih =>
            intro hk
            have hv1 := (hpairV i k (by omega) hk).1
            have hv2 := (hpairV (i + 1) k hi hk).1
            rw [hv1, hv2, ← ih (by omega)]
            cases dV i k <;> cases dV (i + 1) k <;> simp
      exact (hstep j hj).1 hne
    intro k hk
    induction k with
    | zero => exact h0
    | succ k ih =>
        have hv1 := (hpairV i k (by omega) hk).1
        have hv2 := (hpairV (i + 1) k hi hk).1
        rw [hv1, hv2]
        have hprev := ih (by omega)
        cases h1 : dV i k <;> cases h2' : dV (i + 1) k <;> simp [h1, h2'] at hprev ⊢
  -- Every gap row `yg k` (`k + 1 < M`) has `hCol = !decide (L % 2 = 0)`
  have hcol_all : ∀ k, k + 1 < M → ∀ x, x < K →
      (robL (S.r x (yL + (k + 1) * step - 1))).2.1 = !decide (L % 2 = 0) := by
    intro k hk x hx
    have hnk := hneq_all k (by omega)
    cases hv1 : dV i k with
    | true => exact ((hpairV i k (by omega) hk).2 hv1).2 x hx
    | false =>
        have hv2 : dV (i + 1) k = true := by
          cases h2' : dV (i + 1) k with | true => rfl | false => rw [hv1, h2'] at hnk; exact False.elim (hnk rfl)
        exact ((hpairV (i + 1) k hi hk).2 hv2).2 x hx
  -- `dH i k = false` for all `k < M`
  have hdH_false : ∀ k, k < M → dH i k = false := by
    intro k hk
    cases h : dH i k with
    | false => rfl
    | true => exact False.elim (hneq_all k hk ((hpairH i k hi hk).2 h))
  -- Pick a facing column pair `(p, p + 1)` with `p + 1 < M` and `∀ k < M, dH p k = true ∧ dH (p + 1) k = false`
  obtain ⟨p, hpM, hpT, hpF⟩ :
      ∃ p, p + 1 < M ∧ (∀ k, k < M → dH p k = true) ∧ (∀ k, k < M → dH (p + 1) k = false) := by
    by_cases hi0 : 1 ≤ i
    · refine ⟨i - 1, by omega, fun k hk => ?_, fun k hk => ?_⟩
      · have h1 := (hpairH (i - 1) k (by omega) hk).1
        rw [show i - 1 + 1 = i by omega, hdH_false k hk] at h1
        cases h : dH (i - 1) k <;> simp [h] at h1 ⊢
      · rw [show i - 1 + 1 = i by omega]; exact hdH_false k hk
    · have hi_eq : i = 0 := by omega
      subst hi_eq
      refine ⟨1, by omega, fun k hk => ?_, fun k hk => ?_⟩
      · have h1 := (hpairH 0 k (by omega) hk).1
        rw [hdH_false k hk] at h1; exact h1
      · have h1 := (hpairH 0 k (by omega) hk).1
        have h2' := (hpairH 1 k (by omega) hk).1
        rw [hdH_false k hk] at h1; rw [h1] at h2'; exact h2'
  have hpV_eq : ∀ k, k < M → dV p k = dV (p + 1) k := fun k hk =>
    (hpairH p k hpM hk).2 (hpT k hk)
  -- Pick `j0 ≤ 1` with `dV p j0 = true`
  set j0 := if dV p 0 then 0 else 1
  have hj0T : dV p j0 = true := by
    dsimp only [j0]
    cases h0 : dV p 0 with
    | true => simp [h0]
    | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        have h1 := (hpairV p 0 (by omega) (by omega)).1
        rw [h0] at h1; exact h1
  -- Helper: assemble `Patch (L + 1)` at `(p, q)` whenever `q + 1 < M` and `dV p q = true`
  have hmk : ∀ q, q + 1 < M → dV p q = true →
      ∃ dH' dV', IsPatch S.r (L + 1) (xL + p * step) (yL + q * step) dH' dV' := by
    intro q hq hvq
    have hvq1 : dV p (q + 1) = false := by
      rw [(hpairV p q (by omega) hq).1, hvq]; rfl
    have hBL := hgrid p q (by omega) (by omega)
    have hBR := hgrid (p + 1) q hpM (by omega)
    have hTL := hgrid p (q + 1) (by omega) hq
    have hTR := hgrid (p + 1) (q + 1) hpM hq
    rw [hpT q (by omega), hvq] at hBL
    rw [hpF q (by omega), ← hpV_eq q (by omega), hvq,
      show xL + (p + 1) * step = xL + p * step + step by rw [Nat.add_mul]; omega] at hBR
    rw [hpT (q + 1) hq, hvq1,
      show yL + (q + 1) * step = yL + q * step + step by rw [Nat.add_mul]; omega] at hTL
    rw [hpF (q + 1) hq, ← hpV_eq (q + 1) hq, hvq1,
      show xL + (p + 1) * step = xL + p * step + step by rw [Nat.add_mul]; omega,
      show yL + (q + 1) * step = yL + q * step + step by rw [Nat.add_mul]; omega] at hTR
    have hbx : xL + p * step + 2 ^ (L + 3) - 1 ≤ K := by
      have : (p + 2) * step ≤ M * step := Nat.mul_le_mul_right step (by omega)
      rw [Nat.add_mul] at this; omega
    have hby : yL + q * step + 2 ^ (L + 3) - 1 ≤ K := by
      have : (q + 2) * step ≤ M * step := Nat.mul_le_mul_right step (by omega)
      rw [Nat.add_mul] at this; omega
    exact assemble_patch_succ S hbx hby hBL hBR hTL hTR
  have hj0_le : j0 ≤ 1 := by dsimp only [j0]; split_ifs <;> omega
  have hv2 : dV p (j0 + 2) = true := by
    have h1 := (hpairV p j0 (by omega) (by omega)).1
    have h2' := (hpairV p (j0 + 1) (by omega) (by omega)).1
    rw [h2', h1, hj0T]; rfl
  have hv4 : dV p (j0 + 4) = true := by
    have h1 := (hpairV p (j0 + 2) (by omega) (by omega)).1
    have h2' := (hpairV p (j0 + 3) (by omega) (by omega)).1
    rw [h2', h1, hv2]; rfl
  rcases hmk j0 (by omega) hj0T with ⟨dH1, dV1, hP1⟩
  rcases hmk (j0 + 2) (by omega) hv2 with ⟨dH2, dV2, hP2⟩
  rcases hmk (j0 + 4) (by omega) hv4 with ⟨dH3, dV3, hP3⟩
  have hP2' : IsPatch S.r (L + 1) (xL + p * step) (yL + j0 * step + 2 ^ (L + 3)) dH2 dV2 := by
    rwa [show yL + j0 * step + 2 ^ (L + 3) = yL + (j0 + 2) * step by rw [Nat.add_mul]; omega]
  have hP3' : IsPatch S.r (L + 1) (xL + p * step) (yL + (j0 + 2) * step + 2 ^ (L + 3)) dH3 dV3 := by
    rwa [show yL + (j0 + 2) * step + 2 ^ (L + 3) = yL + (j0 + 4) * step by
      rw [Nat.add_mul, Nat.add_mul, h2]; omega]
  have hbx : xL + p * step + 2 ^ (L + 3) - 1 ≤ K := by
    have : (p + 2) * step ≤ M * step := Nat.mul_le_mul_right step (by omega)
    rw [Nat.add_mul] at this; omega
  have hby1 : yL + j0 * step + 2 * 2 ^ (L + 3) - 1 ≤ K := by
    have : (j0 + 4) * step ≤ M * step := Nat.mul_le_mul_right step (by omega)
    have h4s : (j0 + 4) * step = j0 * step + 2 * 2 ^ (L + 3) := by rw [Nat.add_mul, h2]; omega
    rw [h4s] at this; omega
  have hby2 : yL + (j0 + 2) * step + 2 * 2 ^ (L + 3) - 1 ≤ K := by
    have : (j0 + 6) * step ≤ M * step := Nat.mul_le_mul_right step (by omega)
    have h6s : (j0 + 6) * step = (j0 + 2) * step + 2 * 2 ^ (L + 3) := by
      rw [Nat.add_mul, Nat.add_mul, h2]; omega
    rw [h6s] at this; omega
  have hp12 := patch_pair_v S hbx hby1 hP1 hP2'
  have hp23 := patch_pair_v S hbx hby2 hP2 hP3'
  have hflip : (!decide ((L + 1) % 2 = 0)) = decide (L % 2 = 0) := by
    by_cases h : L % 2 = 0
    · have : (L + 1) % 2 ≠ 0 := by omega
      simp [h, this]
    · have : (L + 1) % 2 = 0 := by omega
      simp [h, this]
  have h1' : 2 ^ (L + 1 + 1) = step := rfl
  have h2' : 2 ^ (L + 1 + 2) = 2 * step := h2
  cases hd1 : dV1 with
  | true =>
      have hc := (hp12.2 hd1).2
      rw [hflip, h1', h2'] at hc
      have hy_eq : yL + j0 * step + 2 * step - 1 = yL + (j0 + 1 + 1) * step - 1 := by
        rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]; omega
      rw [hy_eq] at hc
      have hbad := hcol_all (j0 + 1) (by omega) (xL + p * step + step - 1) (by omega)
      rw [hc] at hbad
      cases h : decide (L % 2 = 0) <;> simp [h] at hbad
  | false =>
      have hd2 : dV2 = true := by rw [hp12.1, hd1]; rfl
      have hc := (hp23.2 hd2).2
      rw [hflip, h1', h2'] at hc
      have hy_eq : yL + (j0 + 2) * step + 2 * step - 1 = yL + (j0 + 3 + 1) * step - 1 := by
        rw [Nat.add_mul, Nat.add_mul, Nat.add_mul, Nat.one_mul]; omega
      rw [hy_eq] at hc
      have hbad := hcol_all (j0 + 3) (by omega) (xL + p * step + step - 1) (by omega)
      rw [hc] at hbad
      cases h : decide (L % 2 = 0) <;> simp [h] at hbad

private theorem patchGrid_step {K L xL yL M : ℕ} (S : RobSquare K)
    (hM : 7 ≤ M) (hg : PatchGrid S L xL yL M) :
    ∃ xL' yL', PatchGrid S (L + 1) xL' yL' ((M - 1) / 2) := by
  rcases hg with ⟨hxK, hyK, dH, dV, hgrid⟩
  set step := 2 ^ (L + 2)
  have hstep_pos : 0 < step := Nat.pow_pos (by omega)
  have h2 : 2 ^ (L + 3) = 2 * step := by dsimp only [step]; rw [Nat.pow_succ]; omega
  -- No vertical fault lines -> `dV i j = dV 0 j`
  have hnoV := no_vert_fault S hM hxK hyK dH dV hgrid
  have hdV_indep : ∀ i j, i < M → j < M → dV i j = dV 0 j := by
    intro i j hi hj
    induction i with
    | zero => rfl
    | succ i ih => rw [← hnoV i j hi hj, ih (by omega)]
  -- No horizontal fault lines via transpose -> `dH i j = dH i 0`
  have hgridT : ∀ i j, i < M → j < M →
      IsPatch (swapRobSquare S).r L (yL + i * step) (xL + j * step) (dV j i) (dH j i) :=
    fun i j hi hj => isPatch_swap (hgrid j i hj hi)
  have hnoH := no_vert_fault (swapRobSquare S) hM hyK hxK (fun i j => dV j i) (fun i j => dH j i) hgridT
  have hdH_indep : ∀ i j, i < M → j < M → dH i j = dH i 0 := by
    intro i j hi hj
    induction j with
    | zero => rfl
    | succ j ih => rw [← hnoH j i hj hi, ih (by omega)]
  -- Alternating along row 0 and col 0
  have hdH_alt : ∀ i, i + 1 < M → dH (i + 1) 0 = !dH i 0 := by
    intro i hi
    have hle_x : xL + i * step + 2 * step - 1 ≤ K := by
      have : (i + 2) * step ≤ M * step := Nat.mul_le_mul_right step (by omega)
      rw [Nat.add_mul] at this; omega
    have hle_y : yL + 0 * step + step - 1 ≤ K := by
      have : 1 * step ≤ M * step := Nat.mul_le_mul_right step (by omega)
      omega
    have h1 := hgrid i 0 (by omega) (by omega)
    have h2' := hgrid (i + 1) 0 hi (by omega)
    rw [show xL + (i + 1) * step = xL + i * step + step by rw [Nat.add_mul]; omega] at h2'
    exact (patch_pair_h S hle_x hle_y h1 h2').1
  have hdV_alt : ∀ j, j + 1 < M → dV 0 (j + 1) = !dV 0 j := by
    intro j hj
    have hle_x : xL + 0 * step + step - 1 ≤ K := by
      have : 1 * step ≤ M * step := Nat.mul_le_mul_right step (by omega)
      omega
    have hle_y : yL + j * step + 2 * step - 1 ≤ K := by
      have : (j + 2) * step ≤ M * step := Nat.mul_le_mul_right step (by omega)
      rw [Nat.add_mul] at this; omega
    have h1 := hgrid 0 j (by omega) (by omega)
    have h2' := hgrid 0 (j + 1) (by omega) hj
    rw [show yL + (j + 1) * step = yL + j * step + step by rw [Nat.add_mul]; omega] at h2'
    exact (patch_pair_v S hle_x hle_y h1 h2').1
  have hdH_form : ∀ i, i < M → dH i 0 = if i % 2 = 0 then dH 0 0 else !dH 0 0 := by
    intro i
    induction i with
    | zero => intro _; simp
    | succ i ih =>
        intro hi
        rw [hdH_alt i hi, ih (by omega)]
        by_cases he : i % 2 = 0
        · have ho : (i + 1) % 2 ≠ 0 := by omega
          simp [he, ho]
        · have he' : (i + 1) % 2 = 0 := by omega
          simp [he, he']
  have hdV_form : ∀ j, j < M → dV 0 j = if j % 2 = 0 then dV 0 0 else !dV 0 0 := by
    intro j
    induction j with
    | zero => intro _; simp
    | succ j ih =>
        intro hj
        rw [hdV_alt j hj, ih (by omega)]
        by_cases he : j % 2 = 0
        · have ho : (j + 1) % 2 ≠ 0 := by omega
          simp [he, ho]
        · have he' : (j + 1) % 2 = 0 := by omega
          simp [he, he']
  set sx := if dH 0 0 then 0 else 1
  set sy := if dV 0 0 then 0 else 1
  set xL' := xL + sx * step
  set yL' := yL + sy * step
  set M' := (M - 1) / 2
  have hsx_le : sx ≤ 1 := by dsimp only [sx]; split_ifs <;> omega
  have hsy_le : sy ≤ 1 := by dsimp only [sy]; split_ifs <;> omega
  have hxK' : xL' + M' * 2 ^ (L + 3) ≤ K := by
    have : (sx + 2 * M') * step ≤ M * step := Nat.mul_le_mul_right step (by omega)
    have hm : M' * (2 * step) = 2 * (M' * step) := by
      rw [← Nat.mul_assoc, Nat.mul_comm M' 2, Nat.mul_assoc]
    rw [Nat.add_mul, Nat.mul_assoc] at this
    dsimp only [xL']; rw [h2, hm]; omega
  have hyK' : yL' + M' * 2 ^ (L + 3) ≤ K := by
    have : (sy + 2 * M') * step ≤ M * step := Nat.mul_le_mul_right step (by omega)
    have hm : M' * (2 * step) = 2 * (M' * step) := by
      rw [← Nat.mul_assoc, Nat.mul_comm M' 2, Nat.mul_assoc]
    rw [Nat.add_mul, Nat.mul_assoc] at this
    dsimp only [yL']; rw [h2, hm]; omega
  have hcell : ∀ i' j', i' < M' → j' < M' →
      ∃ dH' dV', IsPatch S.r (L + 1) (xL' + i' * 2 ^ (L + 3)) (yL' + j' * 2 ^ (L + 3)) dH' dV' := by
    intro i' j' hi' hj'
    set i0 := sx + 2 * i'
    set j0 := sy + 2 * j'
    have hi0 : i0 + 1 < M := by omega
    have hj0 : j0 + 1 < M := by omega
    have hdH0 : dH i0 0 = true := by
      rw [hdH_form i0 (by omega)]
      dsimp only [i0, sx]; by_cases h : dH 0 0 = true <;> simp [h, Nat.add_mod]
    have hdH1 : dH (i0 + 1) 0 = false := by rw [hdH_alt i0 hi0, hdH0]; rfl
    have hdV0 : dV 0 j0 = true := by
      rw [hdV_form j0 (by omega)]
      dsimp only [j0, sy]; by_cases h : dV 0 0 = true <;> simp [h, Nat.add_mod]
    have hdV1 : dV 0 (j0 + 1) = false := by rw [hdV_alt j0 hj0, hdV0]; rfl
    have hBL := hgrid i0 j0 (by omega) (by omega)
    have hBR := hgrid (i0 + 1) j0 hi0 (by omega)
    have hTL := hgrid i0 (j0 + 1) (by omega) hj0
    have hTR := hgrid (i0 + 1) (j0 + 1) hi0 hj0
    rw [hdH_indep i0 j0 (by omega) (by omega), hdH0, hdV_indep i0 j0 (by omega) (by omega), hdV0] at hBL
    rw [hdH_indep (i0 + 1) j0 hi0 (by omega), hdH1, hdV_indep (i0 + 1) j0 hi0 (by omega), hdV0] at hBR
    rw [hdH_indep i0 (j0 + 1) (by omega) hj0, hdH0, hdV_indep i0 (j0 + 1) (by omega) hj0, hdV1] at hTL
    rw [hdH_indep (i0 + 1) (j0 + 1) hi0 hj0, hdH1, hdV_indep (i0 + 1) (j0 + 1) hi0 hj0, hdV1] at hTR
    have hxe0 : xL + i0 * step = xL' + i' * 2 ^ (L + 3) := by
      have hm : (2 * i') * step = i' * (2 * step) := by
        rw [Nat.mul_comm 2 i', Nat.mul_assoc]
      dsimp only [i0, xL']; rw [h2, Nat.add_mul, hm]; omega
    have hye0 : yL + j0 * step = yL' + j' * 2 ^ (L + 3) := by
      have hm : (2 * j') * step = j' * (2 * step) := by
        rw [Nat.mul_comm 2 j', Nat.mul_assoc]
      dsimp only [j0, yL']; rw [h2, Nat.add_mul, hm]; omega
    have hxe1 : xL + (i0 + 1) * step = xL' + i' * 2 ^ (L + 3) + step := by
      rw [Nat.add_mul, Nat.one_mul, ← hxe0]; omega
    have hye1 : yL + (j0 + 1) * step = yL' + j' * 2 ^ (L + 3) + step := by
      rw [Nat.add_mul, Nat.one_mul, ← hye0]; omega
    rw [hxe0, hye0] at hBL
    rw [hxe1, hye0] at hBR
    rw [hxe0, hye1] at hTL
    rw [hxe1, hye1] at hTR
    have hbx : xL' + i' * 2 ^ (L + 3) + 2 ^ (L + 3) - 1 ≤ K := by
      have : (i' + 1) * 2 ^ (L + 3) ≤ M' * 2 ^ (L + 3) := Nat.mul_le_mul_right _ (by omega)
      rw [Nat.add_mul, Nat.one_mul] at this; omega
    have hby : yL' + j' * 2 ^ (L + 3) + 2 ^ (L + 3) - 1 ≤ K := by
      have : (j' + 1) * 2 ^ (L + 3) ≤ M' * 2 ^ (L + 3) := Nat.mul_le_mul_right _ (by omega)
      rw [Nat.add_mul, Nat.one_mul] at this; omega
    exact assemble_patch_succ S hbx hby hBL hBR hTL hTR
  refine ⟨xL', yL', hxK', hyK', ?_⟩
  let dH' : ℕ → ℕ → Bool := fun i' j' =>
    if h : i' < M' ∧ j' < M' then Classical.choose (hcell i' j' h.1 h.2) else false
  let dV' : ℕ → ℕ → Bool := fun i' j' =>
    if h : i' < M' ∧ j' < M' then Classical.choose (Classical.choose_spec (hcell i' j' h.1 h.2)) else false
  refine ⟨dH', dV', fun i' j' hi' hj' => ?_⟩
  have h := Classical.choose_spec (Classical.choose_spec (hcell i' j' hi' hj'))
  have h1 : dH' i' j' = Classical.choose (hcell i' j' hi' hj') := by
    simp [dH', hi', hj']
  have h2' : dV' i' j' = Classical.choose (Classical.choose_spec (hcell i' j' hi' hj')) := by
    simp [dV', hi', hj']
  rw [h1, h2']
  exact h

/-! Base level `L = 0` from parity tiles, and full induction to arbitrary odd level `2*m + 1`. -/

private theorem base_patch0 {K x y : ℕ} (S : RobSquare K)
    (hx : x + 3 ≤ K) (hy : y + 3 ≤ K)
    (h00 : S.r x y = .cross true true false)
    (h20 : S.r (x + 2) y = .cross false true false)
    (h02 : S.r x (y + 2) = .cross true false false)
    (h22 : S.r (x + 2) (y + 2) = .cross false false false) :
    ∃ dH dV, IsPatch S.r 0 x y dH dV := by
  have hm10L := S.matchH x y (by omega) (by omega)
  have hm10R := S.matchH (x + 1) y (by omega) (by omega)
  rw [h00] at hm10L; rw [show x + 1 + 1 = x + 2 by omega, h20] at hm10R
  rcases rob_hMeet (S.valid (x + 1) y (by omega) (by omega))
    (by rw [← hm10L]; rfl) (by rw [hm10R]; rfl) with ⟨vdB, gB, msB, hpB, h10, _, hsB⟩
  have hB' := hsB true (by rw [← hm10L]; rfl)
  rw [← hm10L] at hB'
  have h10' : S.r (x + 1) y = .vArm false true msB true false := by
    rw [h10, hB'.1, hB'.2.1, hB'.2.2, ← hm10L]; rfl
  have hm12L := S.matchH x (y + 2) (by omega) (by omega)
  have hm12R := S.matchH (x + 1) (y + 2) (by omega) (by omega)
  rw [h02] at hm12L; rw [show x + 1 + 1 = x + 2 by omega, h22] at hm12R
  rcases rob_hMeet (S.valid (x + 1) (y + 2) (by omega) (by omega))
    (by rw [← hm12L]; rfl) (by rw [hm12R]; rfl) with ⟨vdT, gT, msT, hpT, h12, _, hsT⟩
  have hT' := hsT false (by rw [← hm12L]; rfl)
  rw [← hm12L] at hT'
  have h12' : S.r (x + 1) (y + 2) = .vArm true true msT true false := by
    rw [h12, hT'.1, hT'.2.1, hT'.2.2, ← hm12L]; rfl
  have hm01B := S.matchV x y (by omega) (by omega)
  have hm01T := S.matchV x (y + 1) (by omega) (by omega)
  rw [h00] at hm01B; rw [show y + 1 + 1 = y + 2 by omega, h02] at hm01T
  rcases rob_vMeet (S.valid x (y + 1) (by omega) (by omega))
    (by rw [← hm01B]; rfl) (by rw [hm01T]; rfl) with ⟨hdL, gL, msL, hpL, h01, _, hsL⟩
  have hL' := hsL true (by rw [← hm01B]; rfl)
  rw [← hm01B] at hL'
  have h01' : S.r x (y + 1) = .hArm false true msL true false := by
    rw [h01, hL'.1, hL'.2.1, hL'.2.2, ← hm01B]; rfl
  have hm21B := S.matchV (x + 2) y (by omega) (by omega)
  have hm21T := S.matchV (x + 2) (y + 1) (by omega) (by omega)
  rw [h20] at hm21B; rw [show y + 1 + 1 = y + 2 by omega, h22] at hm21T
  rcases rob_vMeet (S.valid (x + 2) (y + 1) (by omega) (by omega))
    (by rw [← hm21B]; rfl) (by rw [hm21T]; rfl) with ⟨hdR, gR, msR, hpR, h21, _, hsR⟩
  have hR' := hsR false (by rw [← hm21B]; rfl)
  rw [← hm21B] at hR'
  have h21' : S.r (x + 2) (y + 1) = .hArm true true msR true false := by
    rw [h21, hR'.1, hR'.2.1, hR'.2.2, ← hm21B]; rfl
  have hmcB := S.matchV (x + 1) y (by omega) (by omega)
  have hmcT := S.matchV (x + 1) (y + 1) (by omega) (by omega)
  have hmcL := S.matchH x (y + 1) (by omega) (by omega)
  have hmcR := S.matchH (x + 1) (y + 1) (by omega) (by omega)
  rw [h10'] at hmcB
  rw [show y + 1 + 1 = y + 2 by omega, h12'] at hmcT
  rw [h01'] at hmcL
  rw [show x + 1 + 1 = x + 2 by omega, h21'] at hmcR
  rcases rob_center
    (by rw [← hmcL]; rfl) (by rw [hmcR]; rfl) (by rw [← hmcB]; rfl) (by rw [hmcT]; rfl)
    with ⟨dH, dV, gC, h11⟩
  rw [h11] at hmcB hmcT hmcL hmcR
  simp only [robT, robB, robR, robL, Prod.mk.injEq] at hmcB hmcT hmcL hmcR
  have hgC : gC = true := hmcB.2.1.symm
  subst hgC
  have hl0 : lvl 0 = 0 := lvl_even (by decide)
  have hl1 : lvl 1 = 1 := by rw [lvl_odd (by decide)]; exact congrArg (· + 1) hl0
  have hl2 : lvl 2 = 0 := lvl_even (by decide)
  have hl4 : lvl 4 = 0 := lvl_even (by decide)
  have hl5 : lvl 5 = 1 := by rw [lvl_odd (by decide)]; exact congrArg (· + 1) hl2
  have hl6 : lvl 6 = 0 := lvl_even (by decide)
  refine ⟨dH, dV, fun u v hu hv => ?_⟩
  rcases (show u = 0 ∨ u = 1 ∨ u = 2 by omega) with rfl | rfl | rfl <;>
    rcases (show v = 0 ∨ v = 1 ∨ v = 2 by omega) with rfl | rfl | rfl
  · simp only [Nat.add_zero, h00]; cases dH <;> cases dV <;>
      simp [robTileAt, patchOff, sdir, hl0, hl4]
  · simp only [Nat.add_zero, h01', hmcL.2.2]; cases dH <;> cases dV <;>
      simp [robTileAt, patchOff, sdir, vdirOf, hasVSide, hasHSide, hl0, hl1, hl4, hl5]
  · simp only [Nat.add_zero, h02]; cases dH <;> cases dV <;>
      simp [robTileAt, patchOff, sdir, hl0, hl2, hl4, hl6]
  · simp only [Nat.add_zero, h10', hmcB.2.2]; cases dH <;> cases dV <;>
      simp [robTileAt, patchOff, sdir, vdirOf, hasVSide, hasHSide, hl0, hl1, hl4, hl5]
  · rw [h11]; cases dH <;> cases dV <;>
      simp [robTileAt, patchOff, sdir, hl1, hl5]
  · rw [h12', ← hmcT.2.2]; cases dH <;> cases dV <;>
      simp [robTileAt, patchOff, sdir, vdirOf, hasVSide, hasHSide, hl1, hl2, hl5, hl6]
  · simp only [Nat.add_zero, h20]; cases dH <;> cases dV <;>
      simp [robTileAt, patchOff, sdir, hl0, hl2, hl4, hl6]
  · rw [h21', ← hmcR.2.2]; cases dH <;> cases dV <;>
      simp [robTileAt, patchOff, sdir, vdirOf, hasVSide, hasHSide, hl1, hl2, hl5, hl6]
  · rw [h22]; cases dH <;> cases dV <;>
      simp [robTileAt, patchOff, sdir, hl2, hl6]

private theorem exists_patch_level {K : ℕ} (S : RobSquare K) (L : ℕ)
    (h0 : ∃ x0 y0, PatchGrid S 0 x0 y0 (8 * 2 ^ L - 1)) :
    ∃ xL yL dH dV, xL + 2 ^ (L + 2) ≤ K ∧ yL + 2 ^ (L + 2) ≤ K ∧ IsPatch S.r L xL yL dH dV := by
  have hind : ∀ k, k ≤ L → ∃ xk yk, PatchGrid S k xk yk (8 * 2 ^ (L - k) - 1) := by
    intro k
    induction k with
    | zero =>
        intro _; simpa using h0
    | succ k ih =>
        intro hk
        rcases ih (by omega) with ⟨xk, yk, hgk⟩
        have hpow : 2 ^ (L - k) = 2 * 2 ^ (L - (k + 1)) := by
          have : L - k = (L - (k + 1)) + 1 := by omega
          rw [this, Nat.pow_succ]; omega
        have hge7 : 7 ≤ 8 * 2 ^ (L - k) - 1 := by
          have : 1 ≤ 2 ^ (L - k) := Nat.pow_pos (by omega)
          omega
        rcases patchGrid_step S hge7 hgk with ⟨xk', yk', hgk'⟩
        have hdiv : (8 * 2 ^ (L - k) - 1 - 1) / 2 = 8 * 2 ^ (L - (k + 1)) - 1 := by
          have : 1 ≤ 2 ^ (L - (k + 1)) := Nat.pow_pos (by omega)
          omega
        rw [hdiv] at hgk'
        exact ⟨xk', yk', hgk'⟩
  rcases hind L (Nat.le_refl L) with ⟨xL, yL, hxK, hyK, dH, dV, hgrid⟩
  have h1 : 1 ≤ 8 * 2 ^ (L - L) - 1 := by simp
  refine ⟨xL, yL, dH 0 0, dV 0 0, ?_, ?_, ?_⟩
  · have : 1 * 2 ^ (L + 2) ≤ (8 * 2 ^ (L - L) - 1) * 2 ^ (L + 2) := Nat.mul_le_mul_right _ h1
    omega
  · have : 1 * 2 ^ (L + 2) ≤ (8 * 2 ^ (L - L) - 1) * 2 ^ (L + 2) := Nat.mul_le_mul_right _ h1
    omega
  · simpa using hgrid 0 0 (by omega) (by omega)

/-! Free-grid counting and TM simulation inside an odd-level Robinson patch `Patch (2*m + 1)`. -/

private theorem list_range_add (a b : ℕ) :
    List.range (a + b) = List.range a ++ (List.range b).map (fun k => a + k) := by
  induction b with
  | zero => simp
  | succ b ih =>
      rw [← Nat.add_assoc, List.range_succ, ih, List.range_succ, List.map_append,
        List.map_singleton, List.append_assoc]

private theorem isFreeAtLevel_add_mul_pow (u m c : ℕ) :
    isFreeAtLevel (u + c * 2 ^ (2 * m + 1)) (2 * m + 1) = isFreeAtLevel u (2 * m + 1) := by
  have hmod : ∀ j, j < m →
      (u + c * 2 ^ (2 * m + 1) + 1) % 2 ^ (2 * j + 3) = (u + 1) % 2 ^ (2 * j + 3) := by
    intro j hj
    have hd : 2 ^ (2 * j + 3) ∣ 2 ^ (2 * m + 1) := Nat.pow_dvd_pow 2 (by omega)
    rcases hd with ⟨k, hk⟩
    have heq : u + c * 2 ^ (2 * m + 1) + 1 = (u + 1) + 2 ^ (2 * j + 3) * (c * k) := by
      rw [hk, ← Nat.mul_assoc, Nat.mul_comm c (2 ^ (2 * j + 3)), Nat.mul_assoc]; omega
    rw [heq, Nat.add_mul_mod_self_left]
  cases h1 : isFreeAtLevel (u + c * 2 ^ (2 * m + 1)) (2 * m + 1) <;>
    cases h2 : isFreeAtLevel u (2 * m + 1)
  · rfl
  · exfalso
    have h2' := isFreeAtLevel_iff.1 h2
    have h1' : isFreeAtLevel (u + c * 2 ^ (2 * m + 1)) (2 * m + 1) = true :=
      isFreeAtLevel_iff.2 fun j hj => by
        cases hin : inGreenL (u + c * 2 ^ (2 * m + 1)) (2 * j + 1) with
        | false => rfl
        | true =>
            rw [inGreenL_odd_iff, hmod j hj, ← inGreenL_odd_iff] at hin
            rw [h2' j hj] at hin; cases hin
    rw [h1'] at h1; cases h1
  · exfalso
    have h1' := isFreeAtLevel_iff.1 h1
    have h2' : isFreeAtLevel u (2 * m + 1) = true :=
      isFreeAtLevel_iff.2 fun j hj => by
        cases hin : inGreenL u (2 * j + 1) with
        | false => rfl
        | true =>
            rw [inGreenL_odd_iff, ← hmod j hj, ← inGreenL_odd_iff] at hin
            rw [h1' j hj] at hin; cases hin
    rw [h2'] at h2; cases h2
  · rfl

private theorem isFreeAtLevel_succ_iff {u m : ℕ} :
    isFreeAtLevel u (2 * (m + 1) + 1) = (isFreeAtLevel u (2 * m + 1) && !inGreenL u (2 * m + 1)) := by
  cases h1 : isFreeAtLevel u (2 * (m + 1) + 1) with
  | true =>
      have hall := isFreeAtLevel_iff.1 h1
      have hpre : isFreeAtLevel u (2 * m + 1) = true :=
        isFreeAtLevel_iff.2 fun j hj => hall j (by omega)
      have hm : inGreenL u (2 * m + 1) = false := hall m (by omega)
      rw [hpre, hm]; rfl
  | false =>
      cases h2 : isFreeAtLevel u (2 * m + 1) with
      | false => rfl
      | true =>
          cases h3 : inGreenL u (2 * m + 1) with
          | true => rfl
          | false =>
              exfalso
              have hpre := isFreeAtLevel_iff.1 h2
              have h1' : isFreeAtLevel u (2 * (m + 1) + 1) = true :=
                isFreeAtLevel_iff.2 fun j hj => by
                  by_cases hjm : j < m
                  · exact hpre j hjm
                  · have : j = m := by omega
                    subst this; exact h3
              rw [h1'] at h1; cases h1

private theorem list_filter_map_length {α β : Type*} (f : α → β) (p : β → Bool) (l : List α) :
    ((l.map f).filter p).length = (l.filter (fun a => p (f a))).length := by
  induction l with
  | nil => rfl
  | cons a tl ih =>
      simp only [List.map_cons, List.filter_cons]
      cases p (f a) <;> simp [ih]

private theorem list_filter_eq_of_mem {α : Type*} {p q : α → Bool} {l : List α}
    (h : ∀ a ∈ l, p a = q a) : l.filter p = l.filter q := by
  induction l with
  | nil => rfl
  | cons a tl ih =>
      simp only [List.filter_cons, h a (by simp)]
      cases q a <;> simp [ih (fun x hx => h x (by simp [hx]))]

private theorem list_filter_false_eq_nil {α : Type*} {p : α → Bool} {l : List α}
    (h : ∀ a ∈ l, p a = false) : l.filter p = [] := by
  induction l with
  | nil => rfl
  | cons a tl ih =>
      simp only [List.filter_cons, h a (by simp)]
      exact ih (fun x hx => h x (by simp [hx]))

private theorem countFreePrefix (m : ℕ) :
    ((List.range (2 ^ (2 * m + 1) - 1)).filter (fun k => isFreeAtLevel k (2 * m + 1))).length =
      2 ^ m := by
  induction m with
  | zero =>
      have h0 : isFreeAtLevel 0 1 = true := isFreeAtLevel_iff (u := 0) (m := 0) |>.2 fun j hj => by omega
      simp [h0]
  | succ m ih =>
      set L := 2 ^ (2 * m + 1)
      have hLpos : 0 < L := Nat.pow_pos (by omega)
      have h4L : 2 ^ (2 * (m + 1) + 1) = 4 * L := by
        dsimp only [L]; rw [show 2 * (m + 1) + 1 = (2 * m + 1) + 2 by omega, Nat.pow_succ, Nat.pow_succ]; omega
      have hP4 : 2 ^ (2 * m + 3) = 4 * L := h4L
      have hsplit : 2 ^ (2 * (m + 1) + 1) - 1 = (L - 1) + ((2 * L + 1) + (L - 1)) := by omega
      rw [hsplit, list_range_add, list_range_add, List.map_append, List.filter_append,
        List.filter_append, List.length_append, List.length_append,
        list_filter_map_length, list_filter_map_length]
      have hP1 : ((List.range (L - 1)).filter (fun k => isFreeAtLevel k (2 * (m + 1) + 1))).length = 2 ^ m := by
        rw [list_filter_eq_of_mem (q := fun k => isFreeAtLevel k (2 * m + 1))]
        · exact ih
        · intro k hk
          rw [List.mem_range] at hk
          rw [isFreeAtLevel_succ_iff]
          have hng : inGreenL k (2 * m + 1) = false := by
            cases h : inGreenL k (2 * m + 1) with
            | false => rfl
            | true =>
                rw [inGreenL_odd_iff] at h
                have hm : (k + 1) % 2 ^ (2 * m + 3) = k + 1 := Nat.mod_eq_of_lt (by omega)
                rw [hm] at h; omega
          simp [hng]
      have hP2 : ((List.range (2 * L + 1)).filter
          (fun a => isFreeAtLevel (L - 1 + a) (2 * (m + 1) + 1))).length = 0 := by
        rw [list_filter_false_eq_nil]
        · rfl
        · intro a ha
          rw [List.mem_range] at ha
          rw [isFreeAtLevel_succ_iff]
          have hg : inGreenL (L - 1 + a) (2 * m + 1) = true := by
            rw [inGreenL_odd_iff]
            have hm : (L - 1 + a + 1) % 2 ^ (2 * m + 3) = L + a := by
              have hlt : L + a < 2 ^ (2 * m + 3) := by omega
              rw [show L - 1 + a + 1 = L + a by omega, Nat.mod_eq_of_lt hlt]
            rw [hm]; omega
          simp [hg]
      have hP3 : ((List.range (L - 1)).filter
          (fun a => isFreeAtLevel (L - 1 + (2 * L + 1 + a)) (2 * (m + 1) + 1))).length = 2 ^ m := by
        rw [list_filter_eq_of_mem (q := fun a => isFreeAtLevel a (2 * m + 1))]
        · exact ih
        · intro a ha
          rw [List.mem_range] at ha
          rw [isFreeAtLevel_succ_iff]
          have heq : L - 1 + (2 * L + 1 + a) = a + 3 * L := by omega
          rw [heq]
          have hng : inGreenL (a + 3 * L) (2 * m + 1) = false := by
            cases h : inGreenL (a + 3 * L) (2 * m + 1) with
            | false => rfl
            | true =>
                rw [inGreenL_odd_iff] at h
                have hm : (a + 3 * L + 1) % 2 ^ (2 * m + 3) = a + 3 * L + 1 :=
                  Nat.mod_eq_of_lt (by omega)
                rw [hm] at h; omega
          have hper : isFreeAtLevel (a + 3 * L) (2 * m + 1) = isFreeAtLevel a (2 * m + 1) :=
            isFreeAtLevel_add_mul_pow a m 3
          simp [hng, hper]
      have hmap : (((List.range (L - 1)).map (fun k => 2 * L + 1 + k)).filter
          (fun a => isFreeAtLevel (L - 1 + a) (2 * (m + 1) + 1))).length = 2 ^ m := by
        rw [list_filter_map_length]; exact hP3
      rw [hP1, hP2, hmap, Nat.pow_succ]; omega

private theorem countFreeBetween_green (m : ℕ) :
    countFreeBetween (2 ^ (2 * m + 1) - 1) (3 * 2 ^ (2 * m + 1) - 1) (2 * m + 1) =
      2 ^ (m + 1) + 1 := by
  set L := 2 ^ (2 * m + 1)
  have hLpos : 0 < L := Nat.pow_pos (by omega)
  unfold countFreeBetween
  have hlen : 3 * L - 1 - (L - 1 + 1) = (L - 1) + (1 + (L - 1)) := by omega
  have hstart : L - 1 + 1 = L := by omega
  rw [hlen, hstart, list_range_add, list_range_add, List.map_append, List.filter_append,
    List.filter_append, List.length_append, List.length_append,
    list_filter_map_length, list_filter_map_length]
  have h1 : ((List.range (L - 1)).filter (fun k => isFreeAtLevel (L + k) (2 * m + 1))).length = 2 ^ m := by
    rw [list_filter_eq_of_mem (q := fun k => isFreeAtLevel k (2 * m + 1))]
    · exact countFreePrefix m
    · intro k _; rw [show L + k = k + 1 * L by omega]; exact isFreeAtLevel_add_mul_pow k m 1
  have h2 : ((List.range 1).filter (fun a => isFreeAtLevel (L + (L - 1 + a)) (2 * m + 1))).length = 1 := by
    have hf : isFreeAtLevel (L + (L - 1 + 0)) (2 * m + 1) = true := by
      rw [isFreeAtLevel_iff]
      intro j hj
      cases hin : inGreenL (L + (L - 1 + 0)) (2 * j + 1) with
      | false => rfl
      | true =>
          rw [inGreenL_odd_iff] at hin
          have hd : 2 ^ (2 * j + 3) ∣ L := Nat.pow_dvd_pow 2 (by omega)
          rcases hd with ⟨c, hc⟩
          have heq : L + (L - 1 + 0) + 1 = 2 ^ (2 * j + 3) * (2 * c) := by
            rw [hc, ← Nat.mul_assoc, Nat.mul_comm (2 ^ (2 * j + 3)) 2, Nat.mul_assoc]; omega
          rw [heq, Nat.mul_mod_right] at hin
          have hposj : 0 < 2 ^ (2 * j + 1) := Nat.pow_pos (by omega)
          omega
    rw [List.range_one, List.filter_cons, hf]; rfl
  have h3 : (((List.range (L - 1)).map (fun k => 1 + k)).filter
      (fun a => isFreeAtLevel (L + (L - 1 + a)) (2 * m + 1))).length = 2 ^ m := by
    rw [list_filter_map_length]
    rw [list_filter_eq_of_mem (q := fun k => isFreeAtLevel k (2 * m + 1))]
    · exact countFreePrefix m
    · intro k _; rw [show L + (L - 1 + (1 + k)) = k + 2 * L by omega]
      exact isFreeAtLevel_add_mul_pow k m 2
  rw [h1, h2, h3, Nat.pow_succ]; omega

private theorem isFreeAtLevel_green_first (m : ℕ) :
    isFreeAtLevel (2 ^ (2 * m + 1)) (2 * m + 1) = true := by
  rw [isFreeAtLevel_iff]
  intro j hj
  cases hin : inGreenL (2 ^ (2 * m + 1)) (2 * j + 1) with
  | false => rfl
  | true =>
      rw [inGreenL_odd_iff] at hin
      have hd : 2 ^ (2 * j + 3) ∣ 2 ^ (2 * m + 1) := Nat.pow_dvd_pow 2 (by omega)
      rcases hd with ⟨c, hc⟩
      have hlt : 1 < 2 ^ (2 * j + 3) := by
        calc 1 < 2 ^ 1 := by decide
          _ ≤ 2 ^ (2 * j + 3) := Nat.pow_le_pow_right (by omega) (by omega)
      have hm : (2 ^ (2 * m + 1) + 1) % 2 ^ (2 * j + 3) = 1 := by
        rw [hc, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
      have hge2 : 2 ≤ 2 ^ (2 * j + 1) := by
        calc 2 = 2 ^ 1 := by decide
          _ ≤ 2 ^ (2 * j + 1) := Nat.pow_le_pow_right (by omega) (by omega)
      rw [hm] at hin; omega

private theorem countFreeBetween_mono {a b c L : ℕ} (hab : a < b) (hbc : b ≤ c) :
    countFreeBetween a b L ≤ countFreeBetween a c L := by
  obtain ⟨d, rfl⟩ : ∃ d, c = b + d := ⟨c - b, by omega⟩
  induction d with
  | zero => exact Nat.le_refl _
  | succ d ih =>
      rw [← Nat.add_assoc, countFreeBetween_step (by omega)]
      have := ih (by omega); omega

private theorem countFreeBetween_strict_of_free {a b c L : ℕ} (hab : a < b) (hbc : b < c)
    (hf : isFreeAtLevel b L = true) :
    countFreeBetween a b L + 1 ≤ countFreeBetween a c L := by
  have h1 := countFreeBetween_step (L := L) hab
  rw [hf] at h1; simp only [↓reduceIte] at h1
  have h2 := countFreeBetween_mono (L := L) (by omega : a < b + 1) (by omega : b + 1 ≤ c)
  omega

private theorem countFreeBetween_surj {a b L i : ℕ} (hab : a < b)
    (hi : i < countFreeBetween a b L) :
    ∃ u, a < u ∧ u < b ∧ isFreeAtLevel u L = true ∧ countFreeBetween a u L = i := by
  obtain ⟨d, rfl⟩ : ∃ d, b = a + 1 + d := ⟨b - a - 1, by omega⟩
  induction d with
  | zero =>
      rw [Nat.add_zero, countFreeBetween_self] at hi; omega
  | succ d ih =>
      rw [← Nat.add_assoc, countFreeBetween_step (by omega)] at hi
      by_cases hlt : i < countFreeBetween a (a + 1 + d) L
      · rcases ih (by omega) hlt with ⟨u, h1, h2, h3, h4⟩
        exact ⟨u, h1, by omega, h3, h4⟩
      · cases hf : isFreeAtLevel (a + 1 + d) L with
        | false => rw [hf] at hi; simp at hi; omega
        | true =>
            rw [hf] at hi; simp only [↓reduceIte] at hi
            exact ⟨a + 1 + d, by omega, by omega, hf, by omega⟩

private theorem countFreeBetween_unique_free {a u1 u2 L : ℕ} (h1 : a < u1) (h2 : a < u2)
    (hf1 : isFreeAtLevel u1 L = true) (hf2 : isFreeAtLevel u2 L = true)
    (heq : countFreeBetween a u1 L = countFreeBetween a u2 L) : u1 = u2 := by
  by_contra hne
  by_cases hlt : u1 < u2
  · have := countFreeBetween_strict_of_free h1 hlt hf1; omega
  · have := countFreeBetween_strict_of_free h2 (by omega : u2 < u1) hf2; omega

/-! Extract `RobSquare` and `PatchGrid 0` from `TilesSquare (tmToDomino M) K`. -/

private theorem tilesSquare_props {M : OneWayTM} {K : ℕ} (hK : 2 ≤ K)
    (hTS : TilesSquare (tmToDomino M) K) :
    ∃ (d : ℕ → ℕ → TileData) (S : RobSquare K),
      (∀ x y, S.r x y = robOfNat (d x y).robIdx) ∧
      (∀ x y, x < K → y < K → TileInRange M (d x y)) ∧
      (∀ x y, x < K → y < K → tileValidD M (d x y) = true) ∧
      (∀ x y, x + 1 < K → y < K → matchHD M (d x y) (d (x + 1) y) = true) ∧
      (∀ x y, x < K → y + 1 < K → matchVD M (d x y) (d x (y + 1)) = true) := by
  rcases hTS with ⟨f, hlt, hH, hV⟩
  let d : ℕ → ℕ → TileData := fun x y =>
    if h : x < K ∧ y < K then decodeTile M (f ⟨x, h.1⟩ ⟨y, h.2⟩) else decodeTile M 0
  have hd_eq : ∀ x y (hx : x < K) (hy : y < K), d x y = decodeTile M (f ⟨x, hx⟩ ⟨y, hy⟩) := by
    intro x y hx hy; simp [d, hx, hy]
  have hIR : ∀ x y, x < K → y < K → TileInRange M (d x y) := fun x y hx hy => by
    rw [hd_eq x y hx hy]
    exact decodeTile_inRange M (f ⟨x, hx⟩ ⟨y, hy⟩) (hlt ⟨x, hx⟩ ⟨y, hy⟩)
  have hPairH : ∀ x y, x + 1 < K → y < K →
      tileValidD M (d x y) = true ∧ tileValidD M (d (x + 1) y) = true ∧
      matchHD M (d x y) (d (x + 1) y) = true := by
    intro x y hx hy
    have hmem := hH ⟨x, by omega⟩ ⟨y, hy⟩ hx
    unfold tmToDomino at hmem; dsimp only at hmem
    rw [mem_allPairsFilter] at hmem
    have hp := hmem.2.2
    unfold pairOkH at hp; dsimp only at hp
    rw [Bool.and_eq_true, Bool.and_eq_true] at hp
    rw [hd_eq x y (by omega) hy, hd_eq (x + 1) y hx hy]
    exact ⟨hp.1.1, hp.1.2, hp.2⟩
  have hPairV : ∀ x y, x < K → y + 1 < K →
      tileValidD M (d x y) = true ∧ tileValidD M (d x (y + 1)) = true ∧
      matchVD M (d x y) (d x (y + 1)) = true := by
    intro x y hx hy
    have hmem := hV ⟨x, hx⟩ ⟨y, by omega⟩ hy
    unfold tmToDomino at hmem; dsimp only at hmem
    rw [mem_allPairsFilter] at hmem
    have hp := hmem.2.2
    unfold pairOkV at hp; dsimp only at hp
    rw [Bool.and_eq_true, Bool.and_eq_true] at hp
    rw [hd_eq x y hx (by omega), hd_eq x (y + 1) hx hy]
    exact ⟨hp.1.1, hp.1.2, hp.2⟩
  have hVal : ∀ x y, x < K → y < K → tileValidD M (d x y) = true := by
    intro x y hx hy
    by_cases hx1 : x + 1 < K
    · exact (hPairH x y hx1 hy).1
    · have hx0 : 0 < x := by omega
      have h := (hPairH (x - 1) y (by omega) hy).2.1
      rwa [show x - 1 + 1 = x by omega] at h
  have hMH : ∀ x y, x + 1 < K → y < K → matchHD M (d x y) (d (x + 1) y) = true :=
    fun x y hx hy => (hPairH x y hx hy).2.2
  have hMV : ∀ x y, x < K → y + 1 < K → matchVD M (d x y) (d x (y + 1)) = true :=
    fun x y hx hy => (hPairV x y hx hy).2.2
  let S : RobSquare K := {
    r := fun x y => robOfNat (d x y).robIdx
    valid := fun x y _ _ => robOfNat_valid _
    matchH := fun x y hx hy => by
      have hm := hMH x y hx hy
      unfold matchHD at hm; dsimp only at hm
      simp only [Bool.and_eq_true] at hm
      exact (robMatchHB_iff _ _).1 hm.1.1.1.1
    matchV := fun x y hx hy => by
      have hm := hMV x y hx hy
      unfold matchVD at hm; dsimp only at hm
      simp only [Bool.and_eq_true] at hm
      exact (robMatchVB_iff _ _).1 hm.1.1.1
  }
  exact ⟨d, S, fun _ _ => rfl, hIR, hVal, hMH, hMV⟩

private theorem tilesSquare_patchGrid0 {M : OneWayTM} {K M0 : ℕ}
    (d : ℕ → ℕ → TileData) (S : RobSquare K)
    (hr : ∀ x y, S.r x y = robOfNat (d x y).robIdx)
    (hK : 4 * M0 + 4 ≤ K)
    (hIR : ∀ x y, x < K → y < K → TileInRange M (d x y))
    (hVal : ∀ x y, x < K → y < K → tileValidD M (d x y) = true)
    (hMH : ∀ x y, x + 1 < K → y < K → matchHD M (d x y) (d (x + 1) y) = true)
    (hMV : ∀ x y, x < K → y + 1 < K → matchVD M (d x y) (d x (y + 1)) = true) :
    ∃ x0 y0, PatchGrid S 0 x0 y0 M0 := by
  have hpx_step : ∀ x y, x + 1 < K → y < K →
      (d (x + 1) y).px = ((d x y).px + 1) % 4 ∧ (d (x + 1) y).py = (d x y).py := by
    intro x y hx hy
    have hm := hMH x y hx hy
    unfold matchHD at hm; dsimp only at hm
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hm
    exact hm.1.1.1.2
  have hpy_step : ∀ x y, x < K → y + 1 < K →
      (d x (y + 1)).px = (d x y).px ∧ (d x (y + 1)).py = ((d x y).py + 1) % 4 := by
    intro x y hx hy
    have hm := hMV x y hx hy
    unfold matchVD at hm; dsimp only at hm
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hm
    exact hm.1.1.2
  have hpx_all : ∀ x y, x < K → y < K → (d x y).px = ((d 0 0).px + x) % 4 := by
    intro x y hx hy
    induction y with
    | zero =>
        induction x with
        | zero =>
            have h0 := (hIR 0 0 (by omega) (by omega)).2.1
            omega
        | succ x ihx =>
            rw [(hpx_step x 0 hx (by omega)).1, ihx (by omega)]
            omega
    | succ y ihy =>
        rw [(hpy_step x y hx hy).1, ihy (by omega)]
  have hpy_all : ∀ x y, x < K → y < K → (d x y).py = ((d 0 0).py + y) % 4 := by
    intro x y hx hy
    induction y with
    | zero =>
        induction x with
        | zero =>
            have h0 := (hIR 0 0 (by omega) (by omega)).2.2.1
            omega
        | succ x ihx =>
            rw [(hpx_step x 0 hx (by omega)).2, ihx (by omega)]
    | succ y ihy =>
        rw [(hpy_step x y hx hy).2, ihy (by omega)]
        omega
  set x0 := (4 - (d 0 0).px) % 4
  set y0 := (4 - (d 0 0).py) % 4
  have h0x := (hIR 0 0 (by omega) (by omega)).2.1
  have h0y := (hIR 0 0 (by omega) (by omega)).2.2.1
  have hx0_lt : x0 < 4 := Nat.mod_lt _ (by omega)
  have hy0_lt : y0 < 4 := Nat.mod_lt _ (by omega)
  have hpar_eq : ∀ a b, x0 + a < K → y0 + b < K →
      (d (x0 + a) (y0 + b)).px = a % 4 ∧ (d (x0 + a) (y0 + b)).py = b % 4 := by
    intro a b ha hb
    rw [hpx_all _ _ ha hb, hpy_all _ _ ha hb]
    dsimp only [x0, y0]; constructor <;> omega
  have heven_cross : ∀ a b, x0 + a < K → y0 + b < K → a % 2 = 0 → b % 2 = 0 →
      S.r (x0 + a) (y0 + b) = .cross (decide (a % 4 = 0)) (decide (b % 4 = 0)) false := by
    intro a b ha hb hae hbe
    have hp := hpar_eq a b ha hb
    have hv := hVal (x0 + a) (y0 + b) ha hb
    unfold tileValidD at hv; dsimp only at hv
    rw [Bool.and_eq_true] at hv
    have hv1 := hv.1
    rw [hp.1, hp.2] at hv1
    have hcond : a % 4 % 2 = 0 ∧ b % 4 % 2 = 0 := by omega
    simp only [hcond, and_self, ↓reduceIte, decide_eq_true_eq] at hv1
    rw [hr, hv1]
    exact robOfNat_natOfRob _ rfl
  have hcell : ∀ i j, i < M0 → j < M0 →
      ∃ dH dV, IsPatch S.r 0 (x0 + i * 2 ^ (0 + 2)) (y0 + j * 2 ^ (0 + 2)) dH dV := by
    intro i j hi hj
    have hbx : x0 + i * 4 + 3 ≤ K := by omega
    have hby : y0 + j * 4 + 3 ≤ K := by omega
    have h00 : S.r (x0 + i * 4) (y0 + j * 4) = .cross true true false := by
      simpa using heven_cross (i * 4) (j * 4) (by omega) (by omega) (by omega) (by omega)
    have h20 : S.r (x0 + i * 4 + 2) (y0 + j * 4) = .cross false true false := by
      have := heven_cross (i * 4 + 2) (j * 4) (by omega) (by omega) (by omega) (by omega)
      have h1 : (i * 4 + 2) % 4 ≠ 0 := by omega
      have h2 : (j * 4) % 4 = 0 := by omega
      simpa [Nat.add_assoc, h1, h2] using this
    have h02 : S.r (x0 + i * 4) (y0 + j * 4 + 2) = .cross true false false := by
      have := heven_cross (i * 4) (j * 4 + 2) (by omega) (by omega) (by omega) (by omega)
      have h1 : (i * 4) % 4 = 0 := by omega
      have h2 : (j * 4 + 2) % 4 ≠ 0 := by omega
      simpa [Nat.add_assoc, h1, h2] using this
    have h22 : S.r (x0 + i * 4 + 2) (y0 + j * 4 + 2) = .cross false false false := by
      have := heven_cross (i * 4 + 2) (j * 4 + 2) (by omega) (by omega) (by omega) (by omega)
      have h1 : (i * 4 + 2) % 4 ≠ 0 := by omega
      have h2 : (j * 4 + 2) % 4 ≠ 0 := by omega
      simpa [Nat.add_assoc, h1, h2] using this
    exact base_patch0 S hbx hby h00 h20 h02 h22
  refine ⟨x0, y0, by omega, by omega, ?_⟩
  let dH : ℕ → ℕ → Bool := fun i j =>
    if h : i < M0 ∧ j < M0 then Classical.choose (hcell i j h.1 h.2) else false
  let dV : ℕ → ℕ → Bool := fun i j =>
    if h : i < M0 ∧ j < M0 then Classical.choose (Classical.choose_spec (hcell i j h.1 h.2)) else false
  refine ⟨dH, dV, fun i j hi hj => ?_⟩
  have h := Classical.choose_spec (Classical.choose_spec (hcell i j hi hj))
  have h1 : dH i j = Classical.choose (hcell i j hi hj) := by simp [dH, hi, hj]
  have h2 : dV i j = Classical.choose (Classical.choose_spec (hcell i j hi hj)) := by simp [dV, hi, hj]
  rw [h1, h2]; exact h

/-! Well-ordering helper for least halting step of a halting `OneWayTM`. -/

private theorem exists_least_halt {M : OneWayTM} (hWF : WFOneWayTM M) (hH : TMHalts M) :
    ∃ t0, (∀ t, t ≤ t0 → (runTM M t).1 < M.2.1) ∧ M.2.1 ≤ (runTM M (t0 + 1)).1 := by
  have hleast : ∀ n, M.2.1 ≤ (runTM M n).1 →
      ∃ t, M.2.1 ≤ (runTM M t).1 ∧ ∀ s, s < t → (runTM M s).1 < M.2.1 := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
        intro hn
        by_cases hall : ∀ s, s < n → (runTM M s).1 < M.2.1
        · exact ⟨n, hn, hall⟩
        · have hex : ∃ s, s < n ∧ M.2.1 ≤ (runTM M s).1 := by
            by_contra hnone
            exact hall (fun s hs => by
              by_contra hge
              exact hnone ⟨s, hs, by omega⟩)
          rcases hex with ⟨s, hsn, hs⟩
          exact ih s hsn hs
  rcases hH with ⟨n, hn⟩
  rcases hleast n (by omega) with ⟨tH, htH, hmin⟩
  have ht0 : 0 < tH := by
    by_contra h0
    have : tH = 0 := by omega
    subst this
    have hQ : 0 < M.2.1 := hWF.2.1
    simp [runTM, runTMFrom] at htH; omega
  refine ⟨tH - 1, fun t ht => hmin t (by omega), ?_⟩
  rwa [show tH - 1 + 1 = tH by omega]

private theorem lt_two_pow_succ (n : ℕ) : n < 2 ^ (n + 1) := by
  induction n with
  | zero => decide
  | succ n ih => rw [Nat.pow_succ]; omega

/-! Main backward theorem: if `M` halts, some finite square `K x K` cannot be tiled by `tmToDomino M`. -/

private theorem halts_not_tilesSquare {M : OneWayTM} (hWF : WFOneWayTM M) (hH : TMHalts M) :
    ∃ K, ¬ TilesSquare (tmToDomino M) K := by
  rcases exists_least_halt hWF hH with ⟨t0, hpre, hhalt⟩
  set m := t0
  set M0 := 8 * 2 ^ (2 * m + 1) - 1
  set K := 4 * M0 + 4
  refine ⟨K, fun hTS => ?_⟩
  rcases tilesSquare_props (by omega : 2 ≤ K) hTS with ⟨d, S, hr, hIR, hVal, hMH, hMV⟩
  have hpg0 := tilesSquare_patchGrid0 d S hr (Nat.le_refl K) hIR hVal hMH hMV
  rcases exists_patch_level S (2 * m + 1) hpg0 with ⟨xP, yP, dH, dV, hxP, hyP, hPatch⟩
  -- Inside `Patch (2*m + 1)`: define the Green square `G_{2m+1}` = `[u0, u1] x [u0, u1]`
  set L := 2 ^ (2 * m + 1)
  set P := 2 ^ (2 * m + 3)
  set u0 := L - 1
  set u1 := 3 * L - 1
  set ox := patchOff (2 * m + 1) dH
  set oy := patchOff (2 * m + 1) dV
  have hLpos : 0 < L := Nat.pow_pos (by omega)
  have hLge2 : 2 ≤ L := by
    dsimp only [L]
    calc 2 = 2 ^ 1 := by decide
      _ ≤ 2 ^ (2 * m + 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have hP4 : P = 4 * L := by
    dsimp only [P, L]; rw [Nat.pow_succ, Nat.pow_succ]; omega
  have hP' : 2 ^ (2 * m + 1 + 2) = 4 * L := hP4
  have hox_eq : ox = (if dH then 0 else 1) * P := by
    dsimp only [ox, P]; cases dH <;> simp [patchOff]
  have hoy_eq : oy = (if dV then 0 else 1) * P := by
    dsimp only [oy, P]; cases dV <;> simp [patchOff]
  have hox_mod : ∀ u, (u + ox + 1) % P = (u + 1) % P := by
    intro u; rw [hox_eq, show u + (if dH then 0 else 1) * P + 1 = (u + 1) + P * (if dH then 0 else 1) by
      rw [Nat.mul_comm]; omega, Nat.add_mul_mod_self_left]
  have hoy_mod : ∀ v, (v + oy + 1) % P = (v + 1) % P := by
    intro v; rw [hoy_eq, show v + (if dV then 0 else 1) * P + 1 = (v + 1) + P * (if dV then 0 else 1) by
      rw [Nat.mul_comm]; omega, Nat.add_mul_mod_self_left]
  have hfree_ox : ∀ u, isFreeAtLevel (u + ox) (2 * m + 1) = isFreeAtLevel u (2 * m + 1) := by
    intro u
    rw [hox_eq, hP4, show u + (if dH then 0 else 1) * (4 * L) = u + ((if dH then 0 else 1) * 4) * L by
      rw [Nat.mul_assoc]]
    exact isFreeAtLevel_add_mul_pow u m _
  have hfree_oy : ∀ v, isFreeAtLevel (v + oy) (2 * m + 1) = isFreeAtLevel v (2 * m + 1) := by
    intro v
    rw [hoy_eq, hP4, show v + (if dV then 0 else 1) * (4 * L) = v + ((if dV then 0 else 1) * 4) * L by
      rw [Nat.mul_assoc]]
    exact isFreeAtLevel_add_mul_pow v m _
  have hR_eq : ∀ u v, u ≤ u1 → v ≤ u1 →
      S.r (xP + u) (yP + v) = robTileAt (u + ox) (v + oy) :=
    fun u v hu hv => hPatch u v (by omega) (by omega)
  -- Closed-interval `inGreenL` and open-interval `strictInGreenL`
  have hin_ox : ∀ u, u0 ≤ u → u ≤ u1 → inGreenL (u + ox) (2 * m + 1) = true := by
    intro u h1 h2
    rw [inGreenL_odd_iff]
    have hm : (u + ox + 1) % P = u + 1 := by rw [hox_mod, Nat.mod_eq_of_lt (by omega)]
    dsimp only [P, L] at hm ⊢; omega
  have hin_oy : ∀ v, u0 ≤ v → v ≤ u1 → inGreenL (v + oy) (2 * m + 1) = true := by
    intro v h1 h2
    rw [inGreenL_odd_iff]
    have hm : (v + oy + 1) % P = v + 1 := by rw [hoy_mod, Nat.mod_eq_of_lt (by omega)]
    dsimp only [P, L] at hm ⊢; omega
  have hstr_ox : ∀ u, u0 < u → u < u1 → strictInGreenL (u + ox) (2 * m + 1) = true := by
    intro u h1 h2
    rw [strictInGreenL_odd_iff]
    have hm : (u + ox + 1) % P = u + 1 := by rw [hox_mod, Nat.mod_eq_of_lt (by omega)]
    dsimp only [P, L] at hm ⊢; omega
  have hstr_oy : ∀ v, u0 < v → v < u1 → strictInGreenL (v + oy) (2 * m + 1) = true := by
    intro v h1 h2
    rw [strictInGreenL_odd_iff]
    have hm : (v + oy + 1) % P = v + 1 := by rw [hoy_mod, Nat.mod_eq_of_lt (by omega)]
    dsimp only [P, L] at hm ⊢; omega
  -- Green borders on all 4 edges of `G_{2m+1}`
  have hGBot : ∀ u, u0 ≤ u → u ≤ u1 → greenBot (S.r (xP + u) (yP + u0)) = true := by
    intro u h1 h2
    rw [hR_eq u u0 h2 (by omega), greenBot_robTileAt_iff]
    refine ⟨m, hin_ox u h1 h2, ?_⟩
    have hm : (u0 + oy + 1) % P = L := by rw [hoy_mod, show u0 + 1 = L by omega, Nat.mod_eq_of_lt (by omega)]
    exact hm
  have hGTop : ∀ u, u0 ≤ u → u ≤ u1 → greenTop (S.r (xP + u) (yP + u1)) = true := by
    intro u h1 h2
    rw [hR_eq u u1 h2 (by omega), greenTop_robTileAt_iff]
    refine ⟨m, hin_ox u h1 h2, ?_⟩
    have hm : (u1 + oy + 1) % P = 3 * L := by rw [hoy_mod, show u1 + 1 = 3 * L by omega, Nat.mod_eq_of_lt (by omega)]
    exact hm
  have hGLeft : ∀ v, u0 ≤ v → v ≤ u1 → greenLeft (S.r (xP + u0) (yP + v)) = true := by
    intro v h1 h2
    rw [hR_eq u0 v (by omega) h2, greenLeft_robTileAt_iff]
    refine ⟨m, hin_oy v h1 h2, ?_⟩
    have hm : (u0 + ox + 1) % P = L := by rw [hox_mod, show u0 + 1 = L by omega, Nat.mod_eq_of_lt (by omega)]
    exact hm
  have hGRight : ∀ v, u0 ≤ v → v ≤ u1 → greenRight (S.r (xP + u1) (yP + v)) = true := by
    intro v h1 h2
    rw [hR_eq u1 v (by omega) h2, greenRight_robTileAt_iff]
    refine ⟨m, hin_oy v h1 h2, ?_⟩
    have hm : (u1 + ox + 1) % P = 3 * L := by rw [hox_mod, show u1 + 1 = 3 * L by omega, Nat.mod_eq_of_lt (by omega)]
    exact hm
  -- Helper: extract obs recurrences from `hMV` and `hMH`
  have hObsV_step : ∀ x y, x < K → y + 1 < K →
      (d x (y + 1)).obsU = (if greenBot (S.r x y) then false else if greenTop (S.r x y) then true else (d x y).obsU) ∧
      (d x y).obsD = (if greenTop (S.r x (y + 1)) then false else if greenBot (S.r x (y + 1)) then true else (d x (y + 1)).obsD) := by
    intro x y hx hy
    have hm := hMV x y hx hy
    unfold matchVD at hm; dsimp only at hm
    simp only [Bool.and_eq_true, beq_iff_eq] at hm
    rw [← hr, ← hr] at hm
    exact hm.1.2
  have hObsH_step : ∀ x y, x + 1 < K → y < K →
      (d (x + 1) y).obsR = (if greenLeft (S.r x y) then false else if greenRight (S.r x y) then true else (d x y).obsR) ∧
      (d x y).obsL = (if greenRight (S.r (x + 1) y) then false else if greenLeft (S.r (x + 1) y) then true else (d (x + 1) y).obsL) := by
    intro x y hx hy
    have hm := hMH x y hx hy
    unfold matchHD at hm; dsimp only at hm
    simp only [Bool.and_eq_true, beq_iff_eq] at hm
    rw [← hr, ← hr] at hm
    exact hm.1.1.2
  -- Obstruction bits forced inside `(u0, u1) x (u0, u1)` to match `obsUpAt/obsDownAt/obsRightAt/obsLeftAt`
  have hObsU : ∀ u v, u0 < u → u < u1 → u0 < v → v < u1 →
      (d (xP + u) (yP + v)).obsU = obsUpAt (u + ox) (v + oy) := by
    intro u v hu1 hu2 hv1 hv2
    obtain ⟨k, rfl⟩ : ∃ k, v = u0 + 1 + k := ⟨v - u0 - 1, by omega⟩
    induction k with
    | zero =>
        rw [Nat.add_zero]
        have hs := (hObsV_step (xP + u) (yP + u0) (by omega) (by omega)).1
        rw [hGBot u (by omega) (by omega)] at hs
        have hgb : greenBot (robTileAt (u + ox) (u0 + oy)) = true := by
          rw [← hR_eq u u0 (by omega) (by omega)]; exact hGBot u (by omega) (by omega)
        have hob : obsUpAt (u + ox) (u0 + 1 + oy) = false := by
          rw [show u0 + 1 + oy = (u0 + oy) + 1 by omega]; simp [obsUpAt, hgb]
        rw [show yP + (u0 + 1) = yP + u0 + 1 by omega, hs, hob]; rfl
    | succ k ih =>
        have hs := (hObsV_step (xP + u) (yP + (u0 + 1 + k)) (by omega) (by omega)).1
        rw [show yP + (u0 + 1 + (k + 1)) = yP + (u0 + 1 + k) + 1 by omega, hs, ih (by omega) (by omega),
          hR_eq u (u0 + 1 + k) (by omega) (by omega),
          show u0 + 1 + (k + 1) + oy = (u0 + 1 + k + oy) + 1 by omega]
        rfl
  have hObsD : ∀ u v, u0 < u → u < u1 → u0 < v → v < u1 →
      (d (xP + u) (yP + v)).obsD = obsDownAt (u + ox) (v + oy) := by
    intro u v hu1 hu2 hv1 hv2
    obtain ⟨k, hk⟩ : ∃ k, u1 = v + 1 + k := ⟨u1 - v - 1, by omega⟩
    induction k generalizing v with
    | zero =>
        have hv_eq : v + 1 = u1 := by omega
        have hs := (hObsV_step (xP + u) (yP + v) (by omega) (by omega)).2
        rw [show yP + v + 1 = yP + u1 by omega, hGTop u (by omega) (by omega)] at hs
        have hgt : greenTop (robTileAt (u + ox) (u1 + oy)) = true := by
          rw [← hR_eq u u1 (by omega) (by omega)]; exact hGTop u (by omega) (by omega)
        rw [obsDownAt_step, show v + oy + 1 = u1 + oy by omega, hgt]; exact hs
    | succ k ih =>
        have hs := (hObsV_step (xP + u) (yP + v) (by omega) (by omega)).2
        rw [show yP + v + 1 = yP + (v + 1) by omega] at hs
        rw [hs, ih (v + 1) (by omega) (by omega) (by omega),
          hR_eq u (v + 1) (by omega) (by omega), obsDownAt_step (u + ox) (v + oy),
          show v + oy + 1 = v + 1 + oy by omega]
  have hObsR : ∀ u v, u0 < u → u < u1 → u0 < v → v < u1 →
      (d (xP + u) (yP + v)).obsR = obsRightAt (u + ox) (v + oy) := by
    intro u v hu1 hu2 hv1 hv2
    obtain ⟨k, rfl⟩ : ∃ k, u = u0 + 1 + k := ⟨u - u0 - 1, by omega⟩
    induction k with
    | zero =>
        rw [Nat.add_zero]
        have hs := (hObsH_step (xP + u0) (yP + v) (by omega) (by omega)).1
        rw [hGLeft v (by omega) (by omega)] at hs
        have hgl : greenLeft (robTileAt (u0 + ox) (v + oy)) = true := by
          rw [← hR_eq u0 v (by omega) (by omega)]; exact hGLeft v (by omega) (by omega)
        have hob : obsRightAt (u0 + 1 + ox) (v + oy) = false := by
          rw [show u0 + 1 + ox = (u0 + ox) + 1 by omega, obsRightAt_step, hgl]; rfl
        rw [show xP + (u0 + 1) = xP + u0 + 1 by omega, hs, hob]; rfl
    | succ k ih =>
        have hs := (hObsH_step (xP + (u0 + 1 + k)) (yP + v) (by omega) (by omega)).1
        rw [show xP + (u0 + 1 + (k + 1)) = xP + (u0 + 1 + k) + 1 by omega, hs, ih (by omega) (by omega),
          hR_eq (u0 + 1 + k) v (by omega) (by omega),
          show u0 + 1 + (k + 1) + ox = (u0 + 1 + k + ox) + 1 by omega, obsRightAt_step]
  have hObsL : ∀ u v, u0 < u → u < u1 → u0 < v → v < u1 →
      (d (xP + u) (yP + v)).obsL = obsLeftAt (u + ox) (v + oy) := by
    intro u v hu1 hu2 hv1 hv2
    obtain ⟨k, hk⟩ : ∃ k, u1 = u + 1 + k := ⟨u1 - u - 1, by omega⟩
    induction k generalizing u with
    | zero =>
        have hu_eq : u + 1 = u1 := by omega
        have hs := (hObsH_step (xP + u) (yP + v) (by omega) (by omega)).2
        rw [show xP + u + 1 = xP + u1 by omega, hGRight v (by omega) (by omega)] at hs
        have hgr : greenRight (robTileAt (u1 + ox) (v + oy)) = true := by
          rw [← hR_eq u1 v (by omega) (by omega)]; exact hGRight v (by omega) (by omega)
        rw [obsLeftAt_step, show u + ox + 1 = u1 + ox by omega, hgr]; exact hs
    | succ k ih =>
        have hs := (hObsH_step (xP + u) (yP + v) (by omega) (by omega)).2
        rw [show xP + u + 1 = xP + (u + 1) by omega] at hs
        rw [hs, ih (u + 1) (by omega) (by omega) (by omega),
          hR_eq (u + 1) v (by omega) (by omega), obsLeftAt_step (u + ox) (v + oy),
          show u + ox + 1 = u + 1 + ox by omega]
  -- Classification on free rows / free columns inside `(u0, u1) x (u0, u1)`
  have hInnerClass : ∀ u v, u0 < u → u < u1 → u0 < v → v < u1 →
      (isFreeAtLevel u (2 * m + 1) = true ∨ isFreeAtLevel v (2 * m + 1) = true) →
      isGreenBorder (S.r (xP + u) (yP + v)) = false ∧
      obsColD (d (xP + u) (yP + v)) = !isFreeAtLevel u (2 * m + 1) ∧
      obsRowD (d (xP + u) (yP + v)) = !isFreeAtLevel v (2 * m + 1) := by
    intro u v hu1 hu2 hv1 hv2 hfree
    have hsg : smallestGreen (u + ox) (v + oy) = some m := by
      have hnone : ∀ j, j < m → ¬ (strictInGreenL (u + ox) (2 * j + 1) = true ∧
          strictInGreenL (v + oy) (2 * j + 1) = true) := by
        intro j hjm ⟨hsu, hsv⟩
        rcases hfree with hfu | hfv
        · rw [← hfree_ox] at hfu
          have hni := (isFreeAtLevel_iff.1 hfu) j hjm
          have hi : inGreenL (u + ox) (2 * j + 1) = true := by
            rw [strictInGreenL_odd_iff] at hsu; rw [inGreenL_odd_iff]; omega
          rw [hi] at hni; cases hni
        · rw [← hfree_oy] at hfv
          have hni := (isFreeAtLevel_iff.1 hfv) j hjm
          have hi : inGreenL (v + oy) (2 * j + 1) = true := by
            rw [strictInGreenL_odd_iff] at hsv; rw [inGreenL_odd_iff]; omega
          rw [hi] at hni; cases hni
      cases h : smallestGreen (u + ox) (v + oy) with
      | none =>
          exact False.elim ((smallestGreen_none_iff.1 h) m ⟨hstr_ox u hu1 hu2, hstr_oy v hv1 hv2⟩)
      | some m' =>
          rcases findSmallestGreenFrom_spec h with ⟨_, _, hsu', hsv', hmin'⟩
          have hle1 : m' ≤ m := by
            by_contra hgt
            exact hmin' m (Nat.zero_le _) (by omega) ⟨hstr_ox u hu1 hu2, hstr_oy v hv1 hv2⟩
          have hle2 : m ≤ m' := by
            by_contra hlt
            exact hnone m' (by omega) ⟨hsu', hsv'⟩
          congr 1; omega
    have hngb : isGreenBorder (robTileAt (u + ox) (v + oy)) = false := by
      have hnot_in_small : ∀ k, k < m → ¬ (inGreenL (u + ox) (2 * k + 1) = true ∧
          inGreenL (v + oy) (2 * k + 1) = true) := by
        intro k hkm ⟨hiu, hiv⟩
        rcases hfree with hfu | hfv
        · rw [← hfree_ox] at hfu; rw [(isFreeAtLevel_iff.1 hfu) k hkm] at hiu; cases hiu
        · rw [← hfree_oy] at hfv; rw [(isFreeAtLevel_iff.1 hfv) k hkm] at hiv; cases hiv
      have hnb : greenBot (robTileAt (u + ox) (v + oy)) = false := by
        cases h : greenBot (robTileAt (u + ox) (v + oy)) with
        | false => rfl
        | true =>
            exfalso
            rcases (greenBot_robTileAt_iff _ _).1 h with ⟨k, hiu, hvk⟩
            by_cases hkm : k < m
            · have hLk : 0 < 2 ^ (2 * k + 1) := Nat.pow_pos (by omega)
              exact hnot_in_small k hkm ⟨hiu, by rw [inGreenL_odd_iff]; omega⟩
            · by_cases heq : k = m
              · rw [heq] at hvk; have hs := hstr_oy v hv1 hv2; rw [strictInGreenL_odd_iff] at hs; omega
              · exact (laminar_odd_not_edge (by omega : m < k) (hin_oy v (by omega) (by omega))).1 hvk
      have hnt : greenTop (robTileAt (u + ox) (v + oy)) = false := by
        cases h : greenTop (robTileAt (u + ox) (v + oy)) with
        | false => rfl
        | true =>
            exfalso
            rcases (greenTop_robTileAt_iff _ _).1 h with ⟨k, hiu, hvk⟩
            by_cases hkm : k < m
            · have hLk : 0 < 2 ^ (2 * k + 1) := Nat.pow_pos (by omega)
              exact hnot_in_small k hkm ⟨hiu, by rw [inGreenL_odd_iff]; omega⟩
            · by_cases heq : k = m
              · rw [heq] at hvk; have hs := hstr_oy v hv1 hv2; rw [strictInGreenL_odd_iff] at hs; omega
              · exact (laminar_odd_not_edge (by omega : m < k) (hin_oy v (by omega) (by omega))).2 hvk
      have hnl : greenLeft (robTileAt (u + ox) (v + oy)) = false := by
        cases h : greenLeft (robTileAt (u + ox) (v + oy)) with
        | false => rfl
        | true =>
            exfalso
            rcases (greenLeft_robTileAt_iff _ _).1 h with ⟨k, hiv, huk⟩
            by_cases hkm : k < m
            · have hLk : 0 < 2 ^ (2 * k + 1) := Nat.pow_pos (by omega)
              exact hnot_in_small k hkm ⟨by rw [inGreenL_odd_iff]; omega, hiv⟩
            · by_cases heq : k = m
              · rw [heq] at huk; have hs := hstr_ox u hu1 hu2; rw [strictInGreenL_odd_iff] at hs; omega
              · exact (laminar_odd_not_edge (by omega : m < k) (hin_ox u (by omega) (by omega))).1 huk
      have hnr : greenRight (robTileAt (u + ox) (v + oy)) = false := by
        cases h : greenRight (robTileAt (u + ox) (v + oy)) with
        | false => rfl
        | true =>
            exfalso
            rcases (greenRight_robTileAt_iff _ _).1 h with ⟨k, hiv, huk⟩
            by_cases hkm : k < m
            · have hLk : 0 < 2 ^ (2 * k + 1) := Nat.pow_pos (by omega)
              exact hnot_in_small k hkm ⟨by rw [inGreenL_odd_iff]; omega, hiv⟩
            · by_cases heq : k = m
              · rw [heq] at huk; have hs := hstr_ox u hu1 hu2; rw [strictInGreenL_odd_iff] at hs; omega
              · exact (laminar_odd_not_edge (by omega : m < k) (hin_ox u (by omega) (by omega))).2 huk
      simp [isGreenBorder, hnb, hnt, hnl, hnr]
    refine ⟨?_, ?_, ?_⟩
    · rw [hR_eq u v (by omega) (by omega)]; exact hngb
    · unfold obsColD
      rw [hObsU u v hu1 hu2 hv1 hv2, hObsD u v hu1 hu2 hv1 hv2]
      have hc := obsColAt_inside_smallestGreen hsg hngb
      unfold obsColAt at hc; rw [hc, hfree_ox]
    · unfold obsRowD
      rw [hObsR u v hu1 hu2 hv1 hv2, hObsL u v hu1 hu2 hv1 hv2]
      have hr' := obsRowAt_inside_smallestGreen hsg hngb
      unfold obsRowAt at hr'; rw [hr', hfree_oy]
  -- Convenient wrappers for free row / free col flags
  have hFreeRowFlags : ∀ u v, u0 < u → u < u1 → u0 < v → v < u1 →
      isFreeAtLevel v (2 * m + 1) = true →
      isRowActiveD (d (xP + u) (yP + v)) = true ∧
      isFreeD (d (xP + u) (yP + v)) = isFreeAtLevel u (2 * m + 1) ∧
      isHWireD (d (xP + u) (yP + v)) = !isFreeAtLevel u (2 * m + 1) := by
    intro u v hu1 hu2 hv1 hv2 hfv
    rcases hInnerClass u v hu1 hu2 hv1 hv2 (Or.inr hfv) with ⟨hngb, hcol, hrow⟩
    unfold isRowActiveD isFreeD isHWireD
    rw [← hr, hngb, hcol, hrow, hfv]
    cases isFreeAtLevel u (2 * m + 1) <;> simp
  have hFreeColFlags : ∀ u v, u0 < u → u < u1 → u0 < v → v < u1 →
      isFreeAtLevel u (2 * m + 1) = true →
      isColActiveD (d (xP + u) (yP + v)) = true ∧
      isFreeD (d (xP + u) (yP + v)) = isFreeAtLevel v (2 * m + 1) := by
    intro u v hu1 hu2 hv1 hv2 hfu
    rcases hInnerClass u v hu1 hu2 hv1 hv2 (Or.inl hfu) with ⟨hngb, hcol, hrow⟩
    unfold isColActiveD isFreeD
    rw [← hr, hngb, hcol, hrow, hfu]
    cases isFreeAtLevel v (2 * m + 1) <;> simp
  -- Horizontal wire / edge propagation on any free row `v`
  have hRowStep : ∀ u v, u0 < u → u + 1 < u1 → u0 < v → v < u1 →
      isFreeAtLevel v (2 * m + 1) = true →
      (d (xP + (u + 1)) (yP + v)).hL = (d (xP + u) (yP + v)).hR ∧
      (d (xP + (u + 1)) (yP + v)).initCnt =
        if isFreeAtLevel u (2 * m + 1) then min ((d (xP + u) (yP + v)).initCnt + 1) (M.1 + 1)
        else (d (xP + u) (yP + v)).initCnt := by
    intro u v hu1 hu2 hv1 hv2 hfv
    have hm := hMH (xP + u) (yP + v) (by omega) (by omega)
    rw [show xP + u + 1 = xP + (u + 1) by omega] at hm
    unfold matchHD at hm; dsimp only at hm
    simp only [Bool.and_eq_true] at hm
    have hrow := hm.1.2
    have hFL := hFreeRowFlags u v hu1 (by omega) hv1 hv2 hfv
    have hFR := hFreeRowFlags (u + 1) v (by omega) hu2 hv1 hv2 hfv
    have hngl : greenLeft (robOfNat (d (xP + u) (yP + v)).robIdx) = false := by
      rw [← hr]
      have hgb := (hInnerClass u v hu1 (by omega) hv1 hv2 (Or.inr hfv)).1
      cases h : greenLeft (S.r (xP + u) (yP + v)) with
      | false => rfl | true => simp [isGreenBorder, h] at hgb
    simp only [hFR.1, hngl, hFL.1, hFL.2.1, Bool.false_eq_true, ↓reduceIte,
      Bool.and_eq_true, decide_eq_true_eq] at hrow
    exact ⟨hrow.1.symm, hrow.2⟩
  have hRowLeftEdge : ∀ v, u0 < v → v < u1 → isFreeAtLevel v (2 * m + 1) = true →
      (d (xP + (u0 + 1)) (yP + v)).hL = 2 * M.2.1 ∧
      (d (xP + (u0 + 1)) (yP + v)).initCnt = 0 := by
    intro v hv1 hv2 hfv
    have hm := hMH (xP + u0) (yP + v) (by omega) (by omega)
    rw [show xP + u0 + 1 = xP + (u0 + 1) by omega] at hm
    unfold matchHD at hm; dsimp only at hm
    simp only [Bool.and_eq_true] at hm
    have hrow := hm.1.2
    have hFR := hFreeRowFlags (u0 + 1) v (by omega) (by omega) hv1 hv2 hfv
    have hgl : greenLeft (robOfNat (d (xP + u0) (yP + v)).robIdx) = true := by
      rw [← hr]; exact hGLeft v (by omega) (by omega)
    simp only [hFR.1, hgl, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hrow
    exact hrow
  have hRowRightEdge : ∀ v, u0 < v → v < u1 → isFreeAtLevel v (2 * m + 1) = true →
      M.2.1 ≤ (d (xP + (u1 - 1)) (yP + v)).hR := by
    intro v hv1 hv2 hfv
    have hm := hMH (xP + (u1 - 1)) (yP + v) (by omega) (by omega)
    rw [show xP + (u1 - 1) + 1 = xP + u1 by omega] at hm
    unfold matchHD at hm; dsimp only at hm
    simp only [Bool.and_eq_true] at hm
    have hre := hm.2
    have hFL := hFreeRowFlags (u1 - 1) v (by omega) (by omega) hv1 hv2 hfv
    have hgr : greenRight (robOfNat (d (xP + u1) (yP + v)).robIdx) = true := by
      rw [← hr]; exact hGRight v (by omega) (by omega)
    simp only [hFL.1, hgr, and_self, ↓reduceIte, decide_eq_true_eq] at hre
    exact hre
  have hHWire_eq : ∀ u v, u0 < u → u < u1 → u0 < v → v < u1 →
      isFreeAtLevel v (2 * m + 1) = true → isFreeAtLevel u (2 * m + 1) = false →
      (d (xP + u) (yP + v)).hR = (d (xP + u) (yP + v)).hL := by
    intro u v hu1 hu2 hv1 hv2 hfv hnfu
    have hv := hVal (xP + u) (yP + v) (by omega) (by omega)
    unfold tileValidD at hv; dsimp only at hv
    rw [Bool.and_eq_true] at hv
    have htm := hv.2
    have hF := hFreeRowFlags u v hu1 hu2 hv1 hv2 hfv
    rw [hF.2.1, hF.2.2, hnfu] at htm
    simp only [Bool.false_eq_true, Bool.not_false, ↓reduceIte, decide_eq_true_eq] at htm
    exact htm
  -- Propagation of `hR/hL` across a gap of non-free columns `(a, b)` on free row `v`
  have hGapProp : ∀ v a b, u0 < a → a < b → b < u1 → u0 < v → v < u1 →
      isFreeAtLevel v (2 * m + 1) = true →
      (∀ w, a < w → w < b → isFreeAtLevel w (2 * m + 1) = false) →
      (d (xP + b) (yP + v)).hL = (d (xP + a) (yP + v)).hR := by
    intro v a b ha hab hb hv1 hv2 hfv hgap
    obtain ⟨k, rfl⟩ : ∃ k, b = a + 1 + k := ⟨b - a - 1, by omega⟩
    induction k with
    | zero =>
        rw [Nat.add_zero]
        exact (hRowStep a v ha (by omega) hv1 hv2 hfv).1
    | succ k ih =>
        rw [show a + 1 + (k + 1) = (a + 1 + k) + 1 by omega,
          (hRowStep (a + 1 + k) v (by omega) (by omega) hv1 hv2 hfv).1,
          hHWire_eq (a + 1 + k) v (by omega) (by omega) hv1 hv2 hfv (hgap _ (by omega) (by omega))]
        exact ih (by omega) (by omega) (fun w h1 h2 => hgap w h1 (by omega))
  -- Propagation of `vSym/vHead` across a gap of non-free rows `(a, b)` on free column `u`
  have hColStep : ∀ u v, u0 < u → u < u1 → u0 < v → v + 1 < u1 →
      isFreeAtLevel u (2 * m + 1) = true →
      (d (xP + u) (yP + (v + 1))).vSym = (vTopD M (d (xP + u) (yP + v))).1 ∧
      (d (xP + u) (yP + (v + 1))).vHead = (vTopD M (d (xP + u) (yP + v))).2 := by
    intro u v hu1 hu2 hv1 hv2 hfu
    have hm := hMV (xP + u) (yP + v) (by omega) (by omega)
    rw [show yP + v + 1 = yP + (v + 1) by omega] at hm
    unfold matchVD at hm; dsimp only at hm
    simp only [Bool.and_eq_true] at hm
    have hcol := hm.2
    have hFB := hFreeColFlags u v hu1 hu2 hv1 (by omega) hfu
    have hFT := hFreeColFlags u (v + 1) hu1 hu2 (by omega) hv2 hfu
    have hngb : greenBot (robOfNat (d (xP + u) (yP + v)).robIdx) = false := by
      rw [← hr]
      have hgb := (hInnerClass u v hu1 hu2 hv1 (by omega) (Or.inl hfu)).1
      cases h : greenBot (S.r (xP + u) (yP + v)) with
      | false => rfl | true => simp [isGreenBorder, h] at hgb
    simp only [hFT.1, hngb, Bool.false_eq_true, false_and, hFB.1, ↓reduceIte,
      Bool.and_eq_true, decide_eq_true_eq] at hcol
    exact hcol
  have hColGapProp : ∀ u a b, u0 < u → u < u1 → u0 < a → a < b → b < u1 →
      isFreeAtLevel u (2 * m + 1) = true →
      (∀ w, a < w → w < b → isFreeAtLevel w (2 * m + 1) = false) →
      (d (xP + u) (yP + b)).vSym = (vTopD M (d (xP + u) (yP + a))).1 ∧
      (d (xP + u) (yP + b)).vHead = (vTopD M (d (xP + u) (yP + a))).2 := by
    intro u a b hu1 hu2 ha hab hb hfu hgap
    obtain ⟨k, rfl⟩ : ∃ k, b = a + 1 + k := ⟨b - a - 1, by omega⟩
    induction k with
    | zero =>
        rw [Nat.add_zero]
        exact hColStep u a hu1 hu2 ha (by omega) hfu
    | succ k ih =>
        have hs := hColStep u (a + 1 + k) hu1 hu2 (by omega) (by omega) hfu
        have hnf : isFreeD (d (xP + u) (yP + (a + 1 + k))) = false := by
          rw [(hFreeColFlags u (a + 1 + k) hu1 hu2 (by omega) (by omega) hfu).2]
          exact hgap _ (by omega) (by omega)
        have hvt : vTopD M (d (xP + u) (yP + (a + 1 + k))) =
            ((d (xP + u) (yP + (a + 1 + k))).vSym, (d (xP + u) (yP + (a + 1 + k))).vHead) := by
          unfold vTopD; simp [hnf]
        rw [hvt] at hs
        rw [show a + 1 + (k + 1) = (a + 1 + k) + 1 by omega, hs.1, hs.2]
        exact ih (by omega) (by omega) (fun w h1 h2 => hgap w h1 (by omega))
  -- Free-index `initCnt` on row `u0 + 1`
  have hInitCnt : ∀ u, u0 < u → u < u1 →
      (d (xP + u) (yP + (u0 + 1))).initCnt = min (countFreeBetween u0 u (2 * m + 1)) (M.1 + 1) := by
    intro u hu1 hu2
    have hfv0 : isFreeAtLevel (u0 + 1) (2 * m + 1) = true := by
      rw [show u0 + 1 = 2 ^ (2 * m + 1) by omega]; exact isFreeAtLevel_green_first m
    obtain ⟨k, rfl⟩ : ∃ k, u = u0 + 1 + k := ⟨u - u0 - 1, by omega⟩
    induction k with
    | zero =>
        rw [Nat.add_zero, countFreeBetween_self, Nat.zero_min]
        exact (hRowLeftEdge (u0 + 1) (by omega) (by omega) hfv0).2
    | succ k ih =>
        rw [show u0 + 1 + (k + 1) = (u0 + 1 + k) + 1 by omega,
          (hRowStep (u0 + 1 + k) (u0 + 1) (by omega) (by omega) (by omega) (by omega) hfv0).2,
          ih (by omega) (by omega), countFreeBetween_step (by omega)]
        cases isFreeAtLevel (u0 + 1 + k) (2 * m + 1) with
        | false => simp
        | true => simp
  -- Main TM simulation invariant on `t ≤ t0`!
  have hSim : ∀ t, t ≤ t0 → ∀ i u v, i ≤ 2 ^ (m + 1) →
      u0 < u → u < u1 → isFreeAtLevel u (2 * m + 1) = true → countFreeBetween u0 u (2 * m + 1) = i →
      u0 < v → v < u1 → isFreeAtLevel v (2 * m + 1) = true → countFreeBetween u0 v (2 * m + 1) = t →
      (d (xP + u) (yP + v)).vSym = (runTM M t).2.2 i ∧
      (d (xP + u) (yP + v)).vHead = if i = (runTM M t).2.1 then (runTM M t).1 else M.2.1 := by
    intro t
    induction t with
    | zero =>
        intro _ i u v _ hu1 hu2 hfu hcu hv1 hv2 hfv hcv
        have hfv0 : isFreeAtLevel (u0 + 1) (2 * m + 1) = true := by
          rw [show u0 + 1 = 2 ^ (2 * m + 1) by omega]; exact isFreeAtLevel_green_first m
        have hv_eq : v = u0 + 1 :=
          countFreeBetween_unique_free hv1 (by omega) hfv hfv0 (by rw [hcv, countFreeBetween_self])
        subst hv_eq
        have hm := hMV (xP + u) (yP + u0) (by omega) (by omega)
        rw [show yP + u0 + 1 = yP + (u0 + 1) by omega] at hm
        unfold matchVD at hm; dsimp only at hm
        simp only [Bool.and_eq_true] at hm
        have hcol := hm.2
        have hFT := hFreeColFlags u (u0 + 1) hu1 hu2 (by omega) (by omega) hfu
        have hgb : greenBot (robOfNat (d (xP + u) (yP + u0)).robIdx) = true := by
          rw [← hr]; exact hGBot u (by omega) (by omega)
        simp only [hFT.1, hgb, hFT.2, hfv0, and_self, ↓reduceIte,
          Bool.and_eq_true, decide_eq_true_eq] at hcol
        rw [hInitCnt u hu1 hu2, hcu] at hcol
        unfold runTM runTMFrom initTape; dsimp only
        rw [hcol.1, hcol.2]
        constructor
        · by_cases hi0 : i = 0
          · simp [hi0]
          · by_cases hile : i ≤ M.1
            · have hmin : min i (M.1 + 1) = i := by omega
              simp [hi0, hile, hmin]
            · have hmin : min i (M.1 + 1) = M.1 + 1 := by omega
              have hnl : ¬ M.1 + 1 ≤ M.1 := by omega
              simp [hi0, hile, hmin, hnl]
        · by_cases hi0 : i = 0
          · simp [hi0]
          · have hne : min i (M.1 + 1) ≠ 0 := by omega
            simp [hi0, hne]
    | succ t ih =>
        intro ht1 i u v' hi hu1 hu2 hfu hcu hv'1 hv'2 hfv' hcv'
        have ht_le : t ≤ t0 := by omega
        have ht_lt : t < 2 ^ (m + 1) := by have := lt_two_pow_succ m; omega
        have hcnt_all : countFreeBetween u0 u1 (2 * m + 1) = 2 ^ (m + 1) + 1 :=
          countFreeBetween_green m
        -- Find the free row `v` for step `t`
        rcases countFreeBetween_surj (a := u0) (b := u1) (L := 2 * m + 1) (i := t)
          (by omega) (by omega) with ⟨v, hv1, hv2, hfv, hcv⟩
        have hv_lt_v' : v < v' := by
          by_contra hge
          by_cases heq : v = v'
          · subst heq; omega
          · have := countFreeBetween_strict_of_free hv'1 (by omega : v' < v) hfv'; omega
        have hv_gap : ∀ w, v < w → w < v' → isFreeAtLevel w (2 * m + 1) = false := by
          intro w hw1 hw2
          cases hf : isFreeAtLevel w (2 * m + 1) with
          | false => rfl
          | true =>
              exfalso
              have h1 := countFreeBetween_strict_of_free hv1 hw1 hfv
              have h2 := countFreeBetween_strict_of_free (by omega : u0 < w) hw2 hf
              omega
        -- Find the free column `uP` for `pos = (runTM M t).2.1`
        set q := (runTM M t).1
        set pos := (runTM M t).2.1
        set tape := (runTM M t).2.2
        set tr := tmLookup M q (tape pos)
        have hqlt : q < M.2.1 := hpre t ht_le
        have hpos_le : pos ≤ t := runTM_pos_le M t
        have hpos_lt : pos < 2 ^ (m + 1) := by omega
        rcases countFreeBetween_surj (a := u0) (b := u1) (L := 2 * m + 1) (i := pos)
          (by omega) (by omega) with ⟨uP, huP1, huP2, hfuP, hcuP⟩
        have hinv := runTM_invariants hWF t
        have hstep_eq : runTM M (t + 1) =
            (tr.1, if tr.2.2 then pos + 1 else pos - 1, fun j => if j = pos then tr.2.1 else tape j) := by
          change stepTM M (runTM M t) = _
          unfold stepTM; dsimp only
          have hng : ¬ q ≥ M.2.1 := by omega
          simp [q, pos, tape, tr, hng]
        have htrlt : tr.1 < M.2.1 := by
          have h1 := hpre (t + 1) ht1
          rw [hstep_eq] at h1; exact h1
        have hpos_dr : pos = 0 → tr.2.2 = true := by
          intro hp0
          have hsym1 : tape pos = 1 := by rw [hp0]; exact (hinv.2.2 0).2 rfl
          have := (hWF.2.2.2.2.1 q hqlt).2
          simpa [tr, hsym1] using this
        -- Helper: tileValidD constraints on any free cell `(xP + w, yP + v)` on row `v`
        have hValidAtPos :
            (if tr.2.2 then (d (xP + uP) (yP + v)).hL = 2 * M.2.1 ∧ (d (xP + uP) (yP + v)).hR = M.2.1 + tr.1
             else (d (xP + uP) (yP + v)).hL = tr.1 ∧ (d (xP + uP) (yP + v)).hR = 2 * M.2.1) := by
          have hI := ih ht_le pos uP v (by omega) huP1 huP2 hfuP hcuP hv1 hv2 hfv hcv
          have hvd := hVal (xP + uP) (yP + v) (by omega) (by omega)
          unfold tileValidD at hvd; dsimp only at hvd
          rw [Bool.and_eq_true] at hvd
          have htm := hvd.2
          have hF := hFreeRowFlags uP v huP1 huP2 hv1 hv2 hfv
          rw [hF.2.1, hfuP, hI.1, hI.2] at htm
          simp only [↓reduceIte, hqlt, Bool.and_eq_true] at htm
          have htm2 := htm.2
          cases hdr : tr.2.2 <;> simp [tr, hdr] at htm2 ⊢ <;> exact htm2
        have hValidNotPos : ∀ w, u0 < w → w < u1 → isFreeAtLevel w (2 * m + 1) = true → w ≠ uP →
            M.2.1 ≤ (d (xP + w) (yP + v)).hL ∧
            ¬ (M.2.1 ≤ (d (xP + w) (yP + v)).hR ∧ (d (xP + w) (yP + v)).hR < 2 * M.2.1) ∧
            ((d (xP + w) (yP + v)).hL = 2 * M.2.1 ∨ (d (xP + w) (yP + v)).hR = 2 * M.2.1) := by
          intro w hw1 hw2 hfw hne
          set iw := countFreeBetween u0 w (2 * m + 1)
          have hiw_le : iw ≤ 2 ^ (m + 1) := by
            have := countFreeBetween_strict_of_free hw1 hw2 hfw; omega
          have hiw_ne : iw ≠ pos := fun heq =>
            hne (countFreeBetween_unique_free hw1 huP1 hfw hfuP (by rw [hcuP]; exact heq))
          have hI := ih ht_le iw w v hiw_le hw1 hw2 hfw rfl hv1 hv2 hfv hcv
          have hvd := hVal (xP + w) (yP + v) (by omega) (by omega)
          unfold tileValidD at hvd; dsimp only at hvd
          rw [Bool.and_eq_true] at hvd
          have htm := hvd.2
          have hF := hFreeRowFlags w v hw1 hw2 hv1 hv2 hfv
          rw [hF.2.1, hfw, hI.2] at htm
          have hnl : ¬ M.2.1 < M.2.1 := Nat.lt_irrefl _
          simp only [hiw_ne, ↓reduceIte, hnl, Bool.and_eq_true, decide_eq_true_eq] at htm
          exact ⟨htm.1.1, htm.1.2, htm.2⟩
        -- Downward induction right of `uP`: `∀ w ∈ (uP, u1), M.2.1 ≤ hR(w)`
        have hRight_geQ : ∀ w, uP < w → w < u1 → M.2.1 ≤ (d (xP + w) (yP + v)).hR := by
          intro w hw1 hw2
          obtain ⟨k, hk⟩ : ∃ k, u1 = w + 1 + k := ⟨u1 - w - 1, by omega⟩
          induction k generalizing w with
          | zero =>
              have hw_eq : w = u1 - 1 := by omega
              rw [hw_eq]; exact hRowRightEdge v hv1 hv2 hfv
          | succ k ihk =>
              have hstep := (hRowStep w v (by omega) (by omega) hv1 hv2 hfv).1
              cases hfw1 : isFreeAtLevel (w + 1) (2 * m + 1) with
              | true =>
                  have hnp := (hValidNotPos (w + 1) (by omega) (by omega) hfw1 (by omega)).1
                  omega
              | false =>
                  have hhw := hHWire_eq (w + 1) v (by omega) (by omega) hv1 hv2 hfv hfw1
                  have hge := ihk (w + 1) (by omega) (by omega) (by omega)
                  omega
        -- Hence every free `w > uP` has `hR(w) = 2 * M.2.1`
        have hRight_free_hR : ∀ w, uP < w → w < u1 → isFreeAtLevel w (2 * m + 1) = true →
            (d (xP + w) (yP + v)).hR = 2 * M.2.1 := by
          intro w hw1 hw2 hfw
          have hge := hRight_geQ w hw1 hw2
          have hlt := (hIR (xP + w) (yP + v) (by omega) (by omega)).2.2.2.2.2.2.1
          have hnot := (hValidNotPos w (by omega) hw2 hfw (by omega)).2.1
          omega
        -- Upward induction left of `uP`: `∀ w ∈ (u0, uP], ¬ (M.2.1 ≤ hL(w) ∧ hL(w) < 2 * M.2.1)`
        have hLeft_notMid : ∀ w, u0 < w → w ≤ uP →
            ¬ (M.2.1 ≤ (d (xP + w) (yP + v)).hL ∧ (d (xP + w) (yP + v)).hL < 2 * M.2.1) := by
          intro w hw1 hw2
          obtain ⟨k, rfl⟩ : ∃ k, w = u0 + 1 + k := ⟨w - u0 - 1, by omega⟩
          induction k with
          | zero =>
              rw [Nat.add_zero, (hRowLeftEdge v hv1 hv2 hfv).1]; omega
          | succ k ihk =>
              rw [show u0 + 1 + (k + 1) = (u0 + 1 + k) + 1 by omega,
                (hRowStep (u0 + 1 + k) v (by omega) (by omega) hv1 hv2 hfv).1]
              cases hfw : isFreeAtLevel (u0 + 1 + k) (2 * m + 1) with
              | true =>
                  exact (hValidNotPos (u0 + 1 + k) (by omega) (by omega) hfw (by omega)).2.1
              | false =>
                  rw [hHWire_eq (u0 + 1 + k) v (by omega) (by omega) hv1 hv2 hfv hfw]
                  exact ihk (by omega) (by omega)
        -- Hence every free `w < uP` has `hL(w) = 2 * M.2.1`
        have hLeft_free_hL : ∀ w, u0 < w → w < uP → isFreeAtLevel w (2 * m + 1) = true →
            (d (xP + w) (yP + v)).hL = 2 * M.2.1 := by
          intro w hw1 hw2 hfw
          have hge := (hValidNotPos w hw1 (by omega) hfw (by omega)).1
          have hlt := (hIR (xP + w) (yP + v) (by omega) (by omega)).2.2.2.2.2.1
          have hnot := hLeft_notMid w hw1 (by omega)
          omega
        -- Propagate vertically from `v` to `v'` on column `u`
        have hColProp := hColGapProp u v v' hu1 hu2 hv1 hv_lt_v' hv'2 hfu hv_gap
        have hI_u := ih ht_le i u v hi hu1 hu2 hfu hcu hv1 hv2 hfv hcv
        have hF_u := hFreeRowFlags u v hu1 hu2 hv1 hv2 hfv
        rw [hColProp.1, hColProp.2]
        unfold vTopD; rw [hF_u.2.1, hfu, hI_u.1, hI_u.2]
        simp only [↓reduceIte]
        rw [hstep_eq]; dsimp only
        -- Evaluate the 4 cases on `i` vs `pos`
        by_cases hip : i = pos
        · subst hip
          have hu_eq : u = uP := countFreeBetween_unique_free hu1 huP1 hfu hfuP (by rw [hcu, hcuP])
          subst hu_eq
          simp only [↓reduceIte, hqlt]
          refine ⟨rfl, ?_⟩
          cases hdr : tr.2.2 with
          | true => simp
          | false =>
              have hpos_pos : 0 < pos := by
                by_contra h0; have : pos = 0 := by omega
                have := hpos_dr this; rw [hdr] at this; cases this
              simp [show pos ≠ pos - 1 by omega]
        · have hnl : ¬ M.2.1 < M.2.1 := Nat.lt_irrefl _
          simp only [hip, ↓reduceIte, hnl]
          by_cases hgt : pos < i
          · -- `uP < u`: `hR(u) = 2 * M.2.1`
            have huP_lt_u : uP < u := by
              by_contra hle
              by_cases heq : u = uP
              · subst heq; omega
              · have := countFreeBetween_strict_of_free hu1 (by omega : u < uP) hfu; omega
            have hhR_u : (d (xP + u) (yP + v)).hR = 2 * M.2.1 :=
              hRight_free_hR u huP_lt_u hu2 hfu
            by_cases hip1 : i = pos + 1
            · -- `u` is the very next free column after `uP` -> `hL(u) = hR(uP)`
              have hgap_Pu : ∀ w, uP < w → w < u → isFreeAtLevel w (2 * m + 1) = false := by
                intro w hw1 hw2
                cases hf : isFreeAtLevel w (2 * m + 1) with
                | false => rfl
                | true =>
                    exfalso
                    have h1 := countFreeBetween_strict_of_free huP1 hw1 hfuP
                    have h2 := countFreeBetween_strict_of_free (by omega : u0 < w) hw2 hf
                    omega
              have hhL_u : (d (xP + u) (yP + v)).hL = (d (xP + uP) (yP + v)).hR :=
                hGapProp v uP u huP1 huP_lt_u hu2 hv1 hv2 hfv hgap_Pu
              cases hdr : tr.2.2 with
              | true =>
                  rw [hdr] at hValidAtPos; simp only [↓reduceIte] at hValidAtPos
                  rw [hhL_u, hValidAtPos.2]
                  simp [hip1, show M.2.1 ≤ M.2.1 + tr.1 by omega, show M.2.1 + tr.1 < 2 * M.2.1 by omega]
              | false =>
                  rw [hdr] at hValidAtPos; simp only [Bool.false_eq_true, ↓reduceIte] at hValidAtPos
                  rw [hhL_u, hValidAtPos.2, hhR_u]
                  have hne' : i ≠ pos - 1 := by omega
                  have hnl2 : ¬ 2 * M.2.1 < M.2.1 := by omega
                  simp [hne', hnl2]
            · -- `pos + 1 < i`: find free column `uPrev` at index `i - 1 > pos` -> `hL(u) = hR(uPrev) = 2 * M.2.1`
              rcases countFreeBetween_surj (a := u0) (b := u1) (L := 2 * m + 1) (i := i - 1)
                (by omega) (by omega) with ⟨uPrev, huPr1, huPr2, hfuPr, hcuPr⟩
              have huP_lt_Pr : uP < uPrev := by
                by_contra hle
                by_cases heq : uPrev = uP
                · subst heq; omega
                · have := countFreeBetween_strict_of_free huPr1 (by omega : uPrev < uP) hfuPr; omega
              have huPr_lt_u : uPrev < u := by
                by_contra hle
                by_cases heq : u = uPrev
                · subst heq; omega
                · have := countFreeBetween_strict_of_free hu1 (by omega : u < uPrev) hfu; omega
              have hgap_Pru : ∀ w, uPrev < w → w < u → isFreeAtLevel w (2 * m + 1) = false := by
                intro w hw1 hw2
                cases hf : isFreeAtLevel w (2 * m + 1) with
                | false => rfl
                | true =>
                    exfalso
                    have h1 := countFreeBetween_strict_of_free huPr1 hw1 hfuPr
                    have h2 := countFreeBetween_strict_of_free (by omega : u0 < w) hw2 hf
                    omega
              have hhL_u : (d (xP + u) (yP + v)).hL = 2 * M.2.1 := by
                rw [hGapProp v uPrev u huPr1 huPr_lt_u hu2 hv1 hv2 hfv hgap_Pru]
                exact hRight_free_hR uPrev huP_lt_Pr huPr2 hfuPr
              rw [hhL_u, hhR_u]
              have hnl2 : ¬ 2 * M.2.1 < M.2.1 := by omega
              cases hdr : tr.2.2 <;> simp [hnl2, show i ≠ pos + 1 by omega, show i ≠ pos - 1 by omega]
          · -- `i < pos`, so `u < uP` and `hL(u) = 2 * M.2.1`
            have hi_lt : i < pos := by omega
            have hu_lt_uP : u < uP := by
              by_contra hge
              by_cases heq : uP = u
              · subst heq; omega
              · have := countFreeBetween_strict_of_free huP1 (by omega : uP < u) hfuP; omega
            have hhL_u : (d (xP + u) (yP + v)).hL = 2 * M.2.1 :=
              hLeft_free_hL u hu1 hu_lt_uP hfu
            by_cases hipm : i + 1 = pos
            · -- `u` is immediately before `uP` -> `hR(u) = hL(uP)`
              have hgap_uP : ∀ w, u < w → w < uP → isFreeAtLevel w (2 * m + 1) = false := by
                intro w hw1 hw2
                cases hf : isFreeAtLevel w (2 * m + 1) with
                | false => rfl
                | true =>
                    exfalso
                    have h1 := countFreeBetween_strict_of_free hu1 hw1 hfu
                    have h2 := countFreeBetween_strict_of_free (by omega : u0 < w) hw2 hf
                    omega
              have hhR_u : (d (xP + u) (yP + v)).hR = (d (xP + uP) (yP + v)).hL :=
                (hGapProp v u uP hu1 hu_lt_uP huP2 hv1 hv2 hfv hgap_uP).symm
              cases hdr : tr.2.2 with
              | true =>
                  rw [hdr] at hValidAtPos; simp only [↓reduceIte] at hValidAtPos
                  rw [hhL_u, hhR_u, hValidAtPos.1]
                  have hnl2 : ¬ 2 * M.2.1 < M.2.1 := by omega
                  simp [hnl2, show i ≠ pos + 1 by omega]
              | false =>
                  rw [hdr] at hValidAtPos; simp only [Bool.false_eq_true, ↓reduceIte] at hValidAtPos
                  rw [hhL_u, hhR_u, hValidAtPos.1]
                  simp [htrlt, show i = pos - 1 by omega]
            · -- `i + 1 < pos`: find free column `uNext` at index `i + 1 < pos` -> `hR(u) = hL(uNext) = 2 * M.2.1`
              rcases countFreeBetween_surj (a := u0) (b := u1) (L := 2 * m + 1) (i := i + 1)
                (by omega) (by omega) with ⟨uNext, huNx1, huNx2, hfuNx, hcuNx⟩
              have hu_lt_Nx : u < uNext := by
                by_contra hge
                by_cases heq : uNext = u
                · subst heq; omega
                · have := countFreeBetween_strict_of_free huNx1 (by omega : uNext < u) hfuNx; omega
              have huNx_lt_P : uNext < uP := by
                by_contra hge
                by_cases heq : uP = uNext
                · subst heq; omega
                · have := countFreeBetween_strict_of_free huP1 (by omega : uP < uNext) hfuP; omega
              have hgap_uNx : ∀ w, u < w → w < uNext → isFreeAtLevel w (2 * m + 1) = false := by
                intro w hw1 hw2
                cases hf : isFreeAtLevel w (2 * m + 1) with
                | false => rfl
                | true =>
                    exfalso
                    have h1 := countFreeBetween_strict_of_free hu1 hw1 hfu
                    have h2 := countFreeBetween_strict_of_free (by omega : u0 < w) hw2 hf
                    omega
              have hhR_u : (d (xP + u) (yP + v)).hR = 2 * M.2.1 := by
                rw [← hGapProp v u uNext hu1 hu_lt_Nx huNx2 hv1 hv2 hfv hgap_uNx]
                exact hLeft_free_hL uNext huNx1 huNx_lt_P hfuNx
              rw [hhL_u, hhR_u]
              have hnl2 : ¬ 2 * M.2.1 < M.2.1 := by omega
              cases hdr : tr.2.2 <;> simp [hnl2, show i ≠ pos + 1 by omega, show i ≠ pos - 1 by omega]
  -- Final contradiction at step `t0` and head position `pos0 = (runTM M t0).2.1`!
  have hcnt_all : countFreeBetween u0 u1 (2 * m + 1) = 2 ^ (m + 1) + 1 :=
    countFreeBetween_green m
  have ht0_lt : t0 < 2 ^ (m + 1) := lt_two_pow_succ m
  have hpos0_le : (runTM M t0).2.1 ≤ t0 := runTM_pos_le M t0
  rcases countFreeBetween_surj (a := u0) (b := u1) (L := 2 * m + 1) (i := (runTM M t0).2.1)
    (by omega) (by omega) with ⟨uH, huH1, huH2, hfuH, hcuH⟩
  rcases countFreeBetween_surj (a := u0) (b := u1) (L := 2 * m + 1) (i := t0)
    (by omega) (by omega) with ⟨vH, hvH1, hvH2, hfvH, hcvH⟩
  have hSimH := hSim t0 (Nat.le_refl _) (runTM M t0).2.1 uH vH (by omega)
    huH1 huH2 hfuH hcuH hvH1 hvH2 hfvH hcvH
  have hq0_lt : (runTM M t0).1 < M.2.1 := hpre t0 (Nat.le_refl _)
  have hvd := hVal (xP + uH) (yP + vH) (by omega) (by omega)
  unfold tileValidD at hvd; dsimp only at hvd
  rw [Bool.and_eq_true] at hvd
  have htm := hvd.2
  have hF := hFreeRowFlags uH vH huH1 huH2 hvH1 hvH2 hfvH
  rw [hF.2.1, hfuH, hSimH.1, hSimH.2] at htm
  simp only [↓reduceIte, hq0_lt, Bool.and_eq_true, decide_eq_true_eq] at htm
  have hlt_tr : (tmLookup M (runTM M t0).1 ((runTM M t0).2.2 (runTM M t0).2.1)).1 < M.2.1 := htm.1
  have hstep_halt : (runTM M (t0 + 1)).1 =
      (tmLookup M (runTM M t0).1 ((runTM M t0).2.2 (runTM M t0).2.1)).1 := by
    change (stepTM M (runTM M t0)).1 = _
    unfold stepTM; dsimp only
    have hng : ¬ (runTM M t0).1 ≥ M.2.1 := by omega
    simp [hng]
  dsimp only [m] at hhalt
  omega

/-!
### Section 4: Universal frame condition `phiOfDomino` and non-tiling decidability (`FinMeta`)

Given a domino system `D = (ℓ, H, V)` with `1 ≤ ℓ`, `phiOfDomino D : UnivSentence` encodes
Michaliszyn's pair-color universal frame axioms on auxiliary chains of `ℓ + 1` edges
(`ℓ + 2` auxiliary nodes `z_0, c_1, ..., c_ℓ, z_{ℓ+1}`), plus a guarded strict transitive irreflexive order
`Lt(x, y) := R(x, z_{ℓ+1}^y)` containing `S` to rule out cycles on finite grids.
-/

/-! #### 4A. `Primrec` utilities, `phiOfDomino`, `primrec_phiOfDomino`, and `finMeta_of_bounded` -/

private theorem primrec_nat_pow : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) := by
  have hstep : Primrec₂ fun (p : ℕ × ℕ) (q : ℕ × ℕ) => q.1 * p.1 :=
    Primrec₂.mk (Primrec.nat_mul.comp (Primrec.fst.comp Primrec.snd) (Primrec.fst.comp Primrec.fst))
  have hfold := Primrec.list_foldl (Primrec.list_range.comp Primrec.snd) (Primrec.const 1) hstep
  refine hfold.of_eq fun p => ?_
  rcases p with ⟨a, b⟩
  induction b with
  | zero => rfl
  | succ b ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih]
      dsimp only; rw [Nat.pow_succ]

private theorem primrec_list_any_param {α β : Type*} [Primcodable α] [Primcodable β]
    {l : α → List β} {p : α × β → Bool} (hl : Primrec l) (hp : Primrec p) :
    Primrec fun a => (l a).any (fun b => p (a, b)) := by
  have hstep : Primrec₂ fun (a : α) (q : Bool × β) => q.1 || p (a, q.2) :=
    primrec_bool_or.comp (Primrec.fst.comp Primrec.snd)
      (hp.comp (Primrec.fst.pair (Primrec.snd.comp Primrec.snd)))
  have h := Primrec.list_foldl hl (Primrec.const false) hstep
  refine h.of_eq fun a => ?_
  have hfold : ∀ (xs : List β) (acc : Bool),
      xs.foldl (fun b y => b || p (a, y)) acc = (acc || xs.any (fun y => p (a, y))) := by
    intro xs
    induction xs with
    | nil => intro acc; simp
    | cons x tl ih =>
        intro acc
        simp only [List.foldl_cons, List.any_cons, ih, Bool.or_assoc]
  simpa using hfold (l a) false

private theorem primrec_bool_any_lt {α : Type*} [Primcodable α]
    {f : α → ℕ} {p : α × ℕ → Bool} (hf : Primrec f) (hp : Primrec p) :
    Primrec fun a => (List.range (f a)).any (fun k => p (a, k)) :=
  primrec_list_any_param (Primrec.list_range.comp hf) hp

private theorem primrec_bool_all_lt {α : Type*} [Primcodable α]
    {f : α → ℕ} {p : α × ℕ → Bool} (hf : Primrec f) (hp : Primrec p) :
    Primrec fun a => (List.range (f a)).all (fun k => p (a, k)) := by
  have h := primrec_bool_not.comp (primrec_bool_any_lt hf (primrec_bool_not.comp hp))
  refine h.of_eq fun a => ?_
  generalize f a = n
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [List.range_succ, List.any_append, List.all_append]
      simp only [List.any_cons, List.any_nil, Bool.or_false, List.all_cons, List.all_nil,
        Bool.and_true, Bool.not_or, Bool.not_not]
      rw [ih]

private theorem primrec_list_all_param {α β : Type*} [Primcodable α] [Primcodable β]
    {l : α → List β} {p : α × β → Bool} (hl : Primrec l) (hp : Primrec p) :
    Primrec fun a => (l a).all (fun b => p (a, b)) := by
  have h := primrec_bool_not.comp (primrec_list_any_param hl (primrec_bool_not.comp hp))
  refine h.of_eq fun a => ?_
  induction l a with
  | nil => rfl
  | cons x tl ih =>
      simp only [List.any_cons, List.all_cons, Bool.not_or, Bool.not_not, ih]

private theorem primrec_list_mem_param {α β : Type*} [Primcodable α] [Primcodable β] [DecidableEq β]
    {x : α → β} {l : α → List β} (hx : Primrec x) (hl : Primrec l) :
    Primrec fun a => decide (x a ∈ l a) := by
  have hp : Primrec fun q : α × β => decide (q.2 = x q.1) :=
    primrec_decide (PrimrecRel.comp Primrec.eq Primrec.snd (hx.comp Primrec.fst))
  refine (primrec_list_any_param hl hp).of_eq fun a => ?_
  cases h : decide (x a ∈ l a) with
  | true =>
      rw [decide_eq_true_eq] at h
      exact List.any_eq_true.2 ⟨x a, h, decide_eq_true rfl⟩
  | false =>
      rw [decide_eq_false_iff_not] at h
      cases h2 : (l a).any (fun b => decide (b = x a)) with
      | false => rfl
      | true =>
          rcases List.any_eq_true.1 h2 with ⟨b, hb, heq⟩
          rw [decide_eq_true_eq] at heq; subst heq; exact False.elim (h hb)

/-! Literal and block-layout helpers for `phiOfDomino`. -/

def litR (pos : Bool) (i j : ℕ) : Literal := (pos, false, i, j)
def litEq (pos : Bool) (i j : ℕ) : Literal := (pos, true, i, j)

def blk (ℓ k : ℕ) : ℕ := k * (ℓ + 3)
def wVar (ℓ k : ℕ) : ℕ := blk ℓ k
def z0Var (ℓ k : ℕ) : ℕ := blk ℓ k + 1
def colVar (ℓ k a : ℕ) : ℕ := blk ℓ k + a + 2
def ltVar (ℓ k : ℕ) : ℕ := blk ℓ k + ℓ + 2

def ownGuard (ℓ k : ℕ) : List Literal :=
  let x := blk ℓ k
  let b := x + 1
  [litR false x x, litR false x b] ++
    (List.range (ℓ + 2)).map (fun i => litR true (b + i) (b + i)) ++
    (List.range (ℓ + 1)).map (fun i => litR false (b + i) (b + i + 1))

def phiAuxClauses (ℓ : ℕ) : UnivSentence :=
  [ [litR true 0 0, litR false 0 1, litR false 1 1],
    [litR true 0 0, litR false 0 1, litR false 0 2, litEq true 1 2],
    [litR true 0 0, litR true 1 1, litR false 0 2, litR false 1 2, litEq true 0 1],
    (List.range (ℓ + 3)).map (fun i => litR true i i) ++
      (List.range (ℓ + 2)).map (fun i => litR false i (i + 1)) ]

def phiOwnerClauses (ℓ : ℕ) : UnivSentence :=
  let g01 := ownGuard ℓ 0 ++ ownGuard ℓ 1
  [ g01 ++ [litEq false (z0Var ℓ 0) (z0Var ℓ 1), litEq true (wVar ℓ 0) (wVar ℓ 1)],
    g01 ++ [litEq false (wVar ℓ 0) (wVar ℓ 1), litEq true (z0Var ℓ 0) (z0Var ℓ 1)] ]

def phiColorExClauses (ℓ : ℕ) : UnivSentence :=
  let g01 := ownGuard ℓ 0 ++ ownGuard ℓ 1
  let cols := (List.range ℓ).map (fun c => litR true (wVar ℓ 0) (colVar ℓ 1 c))
  ((List.range ℓ).map (fun a =>
    (List.range ℓ).map (fun b =>
      g01 ++ [litR false (wVar ℓ 0) (colVar ℓ 0 a), litR false (wVar ℓ 1) (colVar ℓ 1 b)] ++ cols))).flatten

def phiColorUniqClauses (ℓ : ℕ) : UnivSentence :=
  let g01 := ownGuard ℓ 0 ++ ownGuard ℓ 1
  ((List.range ℓ).map (fun c1 =>
    ((List.range ℓ).filter (fun c2 => decide (c1 < c2))).map (fun c2 =>
      g01 ++ [litR false (wVar ℓ 0) (colVar ℓ 1 c1), litR false (wVar ℓ 0) (colVar ℓ 1 c2)]))).flatten

def phiEdgeRootClauses (ℓ : ℕ) : UnivSentence :=
  let g01 := ownGuard ℓ 0 ++ ownGuard ℓ 1
  let g012 := g01 ++ ownGuard ℓ 2
  [ g01 ++ [litR false (wVar ℓ 0) (wVar ℓ 1), litEq true (wVar ℓ 0) (wVar ℓ 1)] ++
      (List.range ℓ).map (fun c => litR true (wVar ℓ 1) (colVar ℓ 1 c)),
    g012 ++ (List.range ℓ).map (fun c => litR true (wVar ℓ 0) (colVar ℓ 0 c)) ++
      [litR false (wVar ℓ 0) (wVar ℓ 1), litR false (wVar ℓ 1) (wVar ℓ 2),
       litR true (wVar ℓ 0) (wVar ℓ 2)] ]

def phiHorizClauses (D : Domino) : UnivSentence :=
  let ℓ := D.1
  let H := D.2.1
  let g012 := ownGuard ℓ 0 ++ ownGuard ℓ 1 ++ ownGuard ℓ 2
  ((List.range ℓ).map (fun c1 =>
    ((List.range ℓ).filter (fun c2 => !decide ((c1, c2) ∈ H))).map (fun c2 =>
      g012 ++ [litR false (wVar ℓ 0) (wVar ℓ 1), litEq true (wVar ℓ 0) (wVar ℓ 1),
               litR false (wVar ℓ 0) (colVar ℓ 2 c1), litR false (wVar ℓ 1) (colVar ℓ 2 c2)]))).flatten

def phiVertClauses (D : Domino) : UnivSentence :=
  let ℓ := D.1
  let V := D.2.2
  let g012 := ownGuard ℓ 0 ++ ownGuard ℓ 1 ++ ownGuard ℓ 2
  ((List.range ℓ).map (fun c1 =>
    ((List.range ℓ).filter (fun c2 => !decide ((c1, c2) ∈ V))).map (fun c2 =>
      g012 ++ [litR false (wVar ℓ 1) (wVar ℓ 2), litEq true (wVar ℓ 1) (wVar ℓ 2),
               litR false (wVar ℓ 0) (colVar ℓ 1 c1), litR false (wVar ℓ 0) (colVar ℓ 2 c2)]))).flatten

def phiDegInterClauses (ℓ : ℕ) : UnivSentence :=
  let g03 := ownGuard ℓ 0 ++ ownGuard ℓ 1 ++ ownGuard ℓ 2 ++ ownGuard ℓ 3
  let g06 := g03 ++ ownGuard ℓ 4 ++ ownGuard ℓ 5 ++ ownGuard ℓ 6
  let degCls := (List.range ℓ).map (fun a =>
    g03 ++
      [litR false (wVar ℓ 0) (colVar ℓ 0 a),
       litR false (wVar ℓ 0) (wVar ℓ 1), litEq true (wVar ℓ 0) (wVar ℓ 1),
       litR false (wVar ℓ 0) (wVar ℓ 2), litEq true (wVar ℓ 0) (wVar ℓ 2),
       litR false (wVar ℓ 0) (wVar ℓ 3), litEq true (wVar ℓ 0) (wVar ℓ 3),
       litEq true (wVar ℓ 1) (wVar ℓ 2), litEq true (wVar ℓ 1) (wVar ℓ 3),
       litEq true (wVar ℓ 2) (wVar ℓ 3)])
  let interCls := (List.range ℓ).map (fun a =>
    g06 ++
      [litR false (wVar ℓ 0) (colVar ℓ 0 a),
       litR false (wVar ℓ 0) (wVar ℓ 1), litEq true (wVar ℓ 0) (wVar ℓ 1),
       litR false (wVar ℓ 0) (wVar ℓ 2), litEq true (wVar ℓ 0) (wVar ℓ 2),
       litEq true (wVar ℓ 1) (wVar ℓ 2),
       litR false (wVar ℓ 1) (wVar ℓ 3), litEq true (wVar ℓ 1) (wVar ℓ 3),
       litR false (wVar ℓ 1) (wVar ℓ 4), litEq true (wVar ℓ 1) (wVar ℓ 4),
       litEq true (wVar ℓ 3) (wVar ℓ 4),
       litR false (wVar ℓ 2) (wVar ℓ 5), litEq true (wVar ℓ 2) (wVar ℓ 5),
       litR false (wVar ℓ 2) (wVar ℓ 6), litEq true (wVar ℓ 2) (wVar ℓ 6),
       litEq true (wVar ℓ 5) (wVar ℓ 6),
       litEq true (wVar ℓ 3) (wVar ℓ 5), litEq true (wVar ℓ 3) (wVar ℓ 6),
       litEq true (wVar ℓ 4) (wVar ℓ 5), litEq true (wVar ℓ 4) (wVar ℓ 6)])
  degCls ++ interCls

def phiLtClauses (ℓ : ℕ) : UnivSentence :=
  let g0 := ownGuard ℓ 0
  let g01 := g0 ++ ownGuard ℓ 1
  let g012 := g01 ++ ownGuard ℓ 2
  [ g0 ++ [litR false (wVar ℓ 0) (ltVar ℓ 0)],
    g012 ++ [litR false (wVar ℓ 0) (ltVar ℓ 1), litR false (wVar ℓ 1) (ltVar ℓ 2),
             litR true (wVar ℓ 0) (ltVar ℓ 2)] ] ++
  (List.range ℓ).map (fun a =>
    g01 ++ [litR false (wVar ℓ 0) (colVar ℓ 0 a),
            litR false (wVar ℓ 0) (wVar ℓ 1), litEq true (wVar ℓ 0) (wVar ℓ 1),
            litR true (wVar ℓ 0) (ltVar ℓ 1)])

def phiOfDomino (D : Domino) : UnivSentence :=
  phiAuxClauses D.1 ++ phiOwnerClauses D.1 ++ phiColorExClauses D.1 ++
    phiColorUniqClauses D.1 ++ phiEdgeRootClauses D.1 ++ phiHorizClauses D ++
    phiVertClauses D ++ phiDegInterClauses D.1 ++ phiLtClauses D.1

/-! Primitivity of `phiOfDomino`. -/

private theorem primrec_litR {α : Type*} [Primcodable α] (pos : Bool)
    {fi fj : α → ℕ} (hi : Primrec fi) (hj : Primrec fj) :
    Primrec fun a => litR pos (fi a) (fj a) :=
  (Primrec.const pos).pair ((Primrec.const false).pair (hi.pair hj))

private theorem primrec_litEq {α : Type*} [Primcodable α] (pos : Bool)
    {fi fj : α → ℕ} (hi : Primrec fi) (hj : Primrec fj) :
    Primrec fun a => litEq pos (fi a) (fj a) :=
  (Primrec.const pos).pair ((Primrec.const true).pair (hi.pair hj))

private theorem primrec_blk : Primrec₂ blk :=
  Primrec.nat_mul.comp Primrec.snd (Primrec.nat_add.comp Primrec.fst (Primrec.const 3))

private theorem primrec_ownGuard (k : ℕ) : Primrec fun ℓ => ownGuard ℓ k := by
  have hx : Primrec fun ℓ => blk ℓ k := primrec_blk.comp Primrec.id (Primrec.const k)
  have hb : Primrec fun ℓ => blk ℓ k + 1 := Primrec.succ.comp hx
  have h0 : Primrec fun ℓ => [litR false (blk ℓ k) (blk ℓ k), litR false (blk ℓ k) (blk ℓ k + 1)] :=
    Primrec.list_cons.comp (primrec_litR false hx hx)
      (Primrec.list_cons.comp (primrec_litR false hx hb) (Primrec.const []))
  have h1 : Primrec fun ℓ => (List.range (ℓ + 2)).map (fun i => litR true (blk ℓ k + 1 + i) (blk ℓ k + 1 + i)) :=
    Primrec.list_map (Primrec.list_range.comp (Primrec.nat_add.comp Primrec.id (Primrec.const 2)))
      (Primrec₂.mk (primrec_litR true
        (Primrec.nat_add.comp (hb.comp Primrec.fst) Primrec.snd)
        (Primrec.nat_add.comp (hb.comp Primrec.fst) Primrec.snd)))
  have h2 : Primrec fun ℓ => (List.range (ℓ + 1)).map
      (fun i => litR false (blk ℓ k + 1 + i) (blk ℓ k + 1 + i + 1)) :=
    Primrec.list_map (Primrec.list_range.comp Primrec.succ)
      (Primrec₂.mk (primrec_litR false
        (Primrec.nat_add.comp (hb.comp Primrec.fst) Primrec.snd)
        (Primrec.succ.comp (Primrec.nat_add.comp (hb.comp Primrec.fst) Primrec.snd))))
  exact Primrec.list_append.comp (Primrec.list_append.comp h0 h1) h2

private theorem primrec_list_cons_seq {α β : Type*} [Primcodable α] [Primcodable β]
    {f : α → β} {g : α → List β} (hf : Primrec f) (hg : Primrec g) :
    Primrec fun a => f a :: g a :=
  Primrec.list_cons.comp hf hg

private theorem primrec_phiOfDomino : Primrec phiOfDomino := by
  have hW : ∀ k, Primrec fun ℓ => wVar ℓ k := fun k => primrec_blk.comp Primrec.id (Primrec.const k)
  have hZ : ∀ k, Primrec fun ℓ => z0Var ℓ k := fun k => Primrec.succ.comp (hW k)
  have hC : ∀ k, Primrec₂ fun ℓ a => colVar ℓ k a := fun k =>
    Primrec.nat_add.comp (Primrec.nat_add.comp ((hW k).comp Primrec.fst) Primrec.snd) (Primrec.const 2)
  have hLt : ∀ k, Primrec fun ℓ => ltVar ℓ k := fun k =>
    Primrec.nat_add.comp (Primrec.nat_add.comp (hW k) Primrec.id) (Primrec.const 2)
  have hG0 := primrec_ownGuard 0
  have hG1 := primrec_ownGuard 1
  have hG2 := primrec_ownGuard 2
  have hG3 := primrec_ownGuard 3
  have hG4 := primrec_ownGuard 4
  have hG5 := primrec_ownGuard 5
  have hG6 := primrec_ownGuard 6
  have hG01 : Primrec fun ℓ => ownGuard ℓ 0 ++ ownGuard ℓ 1 := Primrec.list_append.comp hG0 hG1
  have hG012 : Primrec fun ℓ => ownGuard ℓ 0 ++ ownGuard ℓ 1 ++ ownGuard ℓ 2 :=
    Primrec.list_append.comp hG01 hG2
  have hG03 : Primrec fun ℓ => ownGuard ℓ 0 ++ ownGuard ℓ 1 ++ ownGuard ℓ 2 ++ ownGuard ℓ 3 :=
    Primrec.list_append.comp hG012 hG3
  have hG06 : Primrec fun ℓ =>
      ownGuard ℓ 0 ++ ownGuard ℓ 1 ++ ownGuard ℓ 2 ++ ownGuard ℓ 3 ++
      ownGuard ℓ 4 ++ ownGuard ℓ 5 ++ ownGuard ℓ 6 :=
    Primrec.list_append.comp (Primrec.list_append.comp (Primrec.list_append.comp hG03 hG4) hG5) hG6
  have hAux : Primrec phiAuxClauses := by
    have hc4 : Primrec fun ℓ =>
        (List.range (ℓ + 3)).map (fun i => litR true i i) ++
        (List.range (ℓ + 2)).map (fun i => litR false i (i + 1)) :=
      Primrec.list_append.comp
        (Primrec.list_map (Primrec.list_range.comp (Primrec.nat_add.comp Primrec.id (Primrec.const 3)))
          (Primrec₂.mk (primrec_litR true Primrec.snd Primrec.snd)))
        (Primrec.list_map (Primrec.list_range.comp (Primrec.nat_add.comp Primrec.id (Primrec.const 2)))
          (Primrec₂.mk (primrec_litR false Primrec.snd (Primrec.succ.comp Primrec.snd))))
    exact primrec_list_cons_seq (Primrec.const _)
      (primrec_list_cons_seq (Primrec.const _)
        (primrec_list_cons_seq (Primrec.const _)
          (primrec_list_cons_seq hc4 (Primrec.const []))))
  have hOwner : Primrec phiOwnerClauses :=
    primrec_list_cons_seq
      (Primrec.list_append.comp hG01
        (primrec_list_cons_seq (primrec_litEq false (hZ 0) (hZ 1))
          (primrec_list_cons_seq (primrec_litEq true (hW 0) (hW 1)) (Primrec.const []))))
      (primrec_list_cons_seq
        (Primrec.list_append.comp hG01
          (primrec_list_cons_seq (primrec_litEq false (hW 0) (hW 1))
            (primrec_list_cons_seq (primrec_litEq true (hZ 0) (hZ 1)) (Primrec.const []))))
        (Primrec.const []))
  have hColEx : Primrec phiColorExClauses := by
    have hCols : Primrec fun ℓ => (List.range ℓ).map (fun c => litR true (wVar ℓ 0) (colVar ℓ 1 c)) :=
      Primrec.list_map Primrec.list_range
        (Primrec₂.mk (primrec_litR true ((hW 0).comp Primrec.fst) (hC 1)))
    have hInner : Primrec₂ fun (p : ℕ × ℕ) (b : ℕ) =>
        ownGuard p.1 0 ++ ownGuard p.1 1 ++
          [litR false (wVar p.1 0) (colVar p.1 0 p.2),
           litR false (wVar p.1 1) (colVar p.1 1 b)] ++
          (List.range p.1).map (fun c => litR true (wVar p.1 0) (colVar p.1 1 c)) :=
      Primrec.list_append.comp
        (Primrec.list_append.comp
          (hG01.comp (Primrec.fst.comp Primrec.fst))
          (primrec_list_cons_seq
            (primrec_litR false ((hW 0).comp (Primrec.fst.comp Primrec.fst))
              ((hC 0).comp (Primrec.fst.comp Primrec.fst) (Primrec.snd.comp Primrec.fst)))
            (primrec_list_cons_seq
              (primrec_litR false ((hW 1).comp (Primrec.fst.comp Primrec.fst))
                ((hC 1).comp (Primrec.fst.comp Primrec.fst) Primrec.snd))
              (Primrec.const []))))
        (hCols.comp (Primrec.fst.comp Primrec.fst))
    have hMid : Primrec₂ fun (ℓ : ℕ) (a : ℕ) =>
        (List.range ℓ).map (fun b =>
          ownGuard ℓ 0 ++ ownGuard ℓ 1 ++
            [litR false (wVar ℓ 0) (colVar ℓ 0 a),
             litR false (wVar ℓ 1) (colVar ℓ 1 b)] ++
            (List.range ℓ).map (fun c => litR true (wVar ℓ 0) (colVar ℓ 1 c))) :=
      Primrec.list_map (Primrec.list_range.comp Primrec.fst) hInner
    exact primrec_list_flatten.comp (Primrec.list_map Primrec.list_range hMid)
  have hColUniq : Primrec phiColorUniqClauses := by
    have hFilt : Primrec fun p : ℕ × ℕ =>
        (List.range p.1).filter (fun c2 => decide (p.2 < c2)) :=
      primrec_list_filter (Primrec.list_range.comp Primrec.fst)
        (primrec_decide (PrimrecRel.comp Primrec.nat_lt (Primrec.snd.comp Primrec.fst) Primrec.snd))
    have hInner : Primrec₂ fun (p : ℕ × ℕ) (c2 : ℕ) =>
        ownGuard p.1 0 ++ ownGuard p.1 1 ++
          [litR false (wVar p.1 0) (colVar p.1 1 p.2),
           litR false (wVar p.1 0) (colVar p.1 1 c2)] :=
      Primrec.list_append.comp
        (hG01.comp (Primrec.fst.comp Primrec.fst))
        (primrec_list_cons_seq
          (primrec_litR false ((hW 0).comp (Primrec.fst.comp Primrec.fst))
            ((hC 1).comp (Primrec.fst.comp Primrec.fst) (Primrec.snd.comp Primrec.fst)))
          (primrec_list_cons_seq
            (primrec_litR false ((hW 0).comp (Primrec.fst.comp Primrec.fst))
              ((hC 1).comp (Primrec.fst.comp Primrec.fst) Primrec.snd))
            (Primrec.const [])))
    have hMid : Primrec₂ fun (ℓ : ℕ) (c1 : ℕ) =>
        ((List.range ℓ).filter (fun c2 => decide (c1 < c2))).map (fun c2 =>
          ownGuard ℓ 0 ++ ownGuard ℓ 1 ++
            [litR false (wVar ℓ 0) (colVar ℓ 1 c1),
             litR false (wVar ℓ 0) (colVar ℓ 1 c2)]) :=
      Primrec.list_map hFilt hInner
    exact primrec_list_flatten.comp (Primrec.list_map Primrec.list_range hMid)
  have hEdgeRoot : Primrec phiEdgeRootClauses := by
    have hc1 : Primrec fun ℓ =>
        ownGuard ℓ 0 ++ ownGuard ℓ 1 ++
          [litR false (wVar ℓ 0) (wVar ℓ 1), litEq true (wVar ℓ 0) (wVar ℓ 1)] ++
          (List.range ℓ).map (fun c => litR true (wVar ℓ 1) (colVar ℓ 1 c)) :=
      Primrec.list_append.comp
        (Primrec.list_append.comp hG01
          (primrec_list_cons_seq (primrec_litR false (hW 0) (hW 1))
            (primrec_list_cons_seq (primrec_litEq true (hW 0) (hW 1)) (Primrec.const []))))
        (Primrec.list_map Primrec.list_range
          (Primrec₂.mk (primrec_litR true ((hW 1).comp Primrec.fst) (hC 1))))
    have hc2 : Primrec fun ℓ =>
        ownGuard ℓ 0 ++ ownGuard ℓ 1 ++ ownGuard ℓ 2 ++
          (List.range ℓ).map (fun c => litR true (wVar ℓ 0) (colVar ℓ 0 c)) ++
          [litR false (wVar ℓ 0) (wVar ℓ 1), litR false (wVar ℓ 1) (wVar ℓ 2),
           litR true (wVar ℓ 0) (wVar ℓ 2)] :=
      Primrec.list_append.comp
        (Primrec.list_append.comp hG012
          (Primrec.list_map Primrec.list_range
            (Primrec₂.mk (primrec_litR true ((hW 0).comp Primrec.fst) (hC 0)))))
        (primrec_list_cons_seq (primrec_litR false (hW 0) (hW 1))
          (primrec_list_cons_seq (primrec_litR false (hW 1) (hW 2))
            (primrec_list_cons_seq (primrec_litR true (hW 0) (hW 2)) (Primrec.const []))))
    exact primrec_list_cons_seq hc1 (primrec_list_cons_seq hc2 (Primrec.const []))
  have hHoriz : Primrec phiHorizClauses := by
    have hFilt : Primrec fun p : Domino × ℕ =>
        (List.range p.1.1).filter (fun c2 => !decide ((p.2, c2) ∈ p.1.2.1)) :=
      primrec_list_filter (Primrec.list_range.comp (Primrec.fst.comp Primrec.fst))
        (primrec_bool_not.comp (primrec_list_mem_param
          ((Primrec.snd.comp Primrec.fst).pair Primrec.snd)
          (Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)))))
    have hL : Primrec fun q : (Domino × ℕ) × ℕ => q.1.1.1 :=
      Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
    have hInner : Primrec₂ fun (p : Domino × ℕ) (c2 : ℕ) =>
        ownGuard p.1.1 0 ++ ownGuard p.1.1 1 ++ ownGuard p.1.1 2 ++
          [litR false (wVar p.1.1 0) (wVar p.1.1 1),
           litEq true (wVar p.1.1 0) (wVar p.1.1 1),
           litR false (wVar p.1.1 0) (colVar p.1.1 2 p.2),
           litR false (wVar p.1.1 1) (colVar p.1.1 2 c2)] :=
      Primrec.list_append.comp (hG012.comp hL)
        (primrec_list_cons_seq (primrec_litR false ((hW 0).comp hL) ((hW 1).comp hL))
          (primrec_list_cons_seq (primrec_litEq true ((hW 0).comp hL) ((hW 1).comp hL))
            (primrec_list_cons_seq
              (primrec_litR false ((hW 0).comp hL)
                ((hC 2).comp hL (Primrec.snd.comp Primrec.fst)))
              (primrec_list_cons_seq
                (primrec_litR false ((hW 1).comp hL) ((hC 2).comp hL Primrec.snd))
                (Primrec.const [])))))
    have hMid : Primrec₂ fun (D : Domino) (c1 : ℕ) =>
        ((List.range D.1).filter (fun c2 => !decide ((c1, c2) ∈ D.2.1))).map (fun c2 =>
          ownGuard D.1 0 ++ ownGuard D.1 1 ++ ownGuard D.1 2 ++
            [litR false (wVar D.1 0) (wVar D.1 1),
             litEq true (wVar D.1 0) (wVar D.1 1),
             litR false (wVar D.1 0) (colVar D.1 2 c1),
             litR false (wVar D.1 1) (colVar D.1 2 c2)]) :=
      Primrec.list_map hFilt hInner
    exact primrec_list_flatten.comp
      (Primrec.list_map (Primrec.list_range.comp Primrec.fst) hMid)
  have hVert : Primrec phiVertClauses := by
    have hFilt : Primrec fun p : Domino × ℕ =>
        (List.range p.1.1).filter (fun c2 => !decide ((p.2, c2) ∈ p.1.2.2)) :=
      primrec_list_filter (Primrec.list_range.comp (Primrec.fst.comp Primrec.fst))
        (primrec_bool_not.comp (primrec_list_mem_param
          ((Primrec.snd.comp Primrec.fst).pair Primrec.snd)
          (Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)))))
    have hL : Primrec fun q : (Domino × ℕ) × ℕ => q.1.1.1 :=
      Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
    have hInner : Primrec₂ fun (p : Domino × ℕ) (c2 : ℕ) =>
        ownGuard p.1.1 0 ++ ownGuard p.1.1 1 ++ ownGuard p.1.1 2 ++
          [litR false (wVar p.1.1 1) (wVar p.1.1 2),
           litEq true (wVar p.1.1 1) (wVar p.1.1 2),
           litR false (wVar p.1.1 0) (colVar p.1.1 1 p.2),
           litR false (wVar p.1.1 0) (colVar p.1.1 2 c2)] :=
      Primrec.list_append.comp (hG012.comp hL)
        (primrec_list_cons_seq (primrec_litR false ((hW 1).comp hL) ((hW 2).comp hL))
          (primrec_list_cons_seq (primrec_litEq true ((hW 1).comp hL) ((hW 2).comp hL))
            (primrec_list_cons_seq
              (primrec_litR false ((hW 0).comp hL)
                ((hC 1).comp hL (Primrec.snd.comp Primrec.fst)))
              (primrec_list_cons_seq
                (primrec_litR false ((hW 0).comp hL) ((hC 2).comp hL Primrec.snd))
                (Primrec.const [])))))
    have hMid : Primrec₂ fun (D : Domino) (c1 : ℕ) =>
        ((List.range D.1).filter (fun c2 => !decide ((c1, c2) ∈ D.2.2))).map (fun c2 =>
          ownGuard D.1 0 ++ ownGuard D.1 1 ++ ownGuard D.1 2 ++
            [litR false (wVar D.1 1) (wVar D.1 2),
             litEq true (wVar D.1 1) (wVar D.1 2),
             litR false (wVar D.1 0) (colVar D.1 1 c1),
             litR false (wVar D.1 0) (colVar D.1 2 c2)]) :=
      Primrec.list_map hFilt hInner
    exact primrec_list_flatten.comp
      (Primrec.list_map (Primrec.list_range.comp Primrec.fst) hMid)
  have hDegInter : Primrec phiDegInterClauses := by
    have hWFst : ∀ k, Primrec fun p : ℕ × ℕ => wVar p.1 k := fun k => (hW k).comp Primrec.fst
    have hDegBody : Primrec₂ fun (ℓ a : ℕ) =>
        ownGuard ℓ 0 ++ ownGuard ℓ 1 ++ ownGuard ℓ 2 ++ ownGuard ℓ 3 ++
          [litR false (wVar ℓ 0) (colVar ℓ 0 a),
           litR false (wVar ℓ 0) (wVar ℓ 1), litEq true (wVar ℓ 0) (wVar ℓ 1),
           litR false (wVar ℓ 0) (wVar ℓ 2), litEq true (wVar ℓ 0) (wVar ℓ 2),
           litR false (wVar ℓ 0) (wVar ℓ 3), litEq true (wVar ℓ 0) (wVar ℓ 3),
           litEq true (wVar ℓ 1) (wVar ℓ 2), litEq true (wVar ℓ 1) (wVar ℓ 3),
           litEq true (wVar ℓ 2) (wVar ℓ 3)] :=
      Primrec.list_append.comp (hG03.comp Primrec.fst)
        (primrec_list_cons_seq (primrec_litR false (hWFst 0) (hC 0))
          (primrec_list_cons_seq (primrec_litR false (hWFst 0) (hWFst 1))
            (primrec_list_cons_seq (primrec_litEq true (hWFst 0) (hWFst 1))
              (primrec_list_cons_seq (primrec_litR false (hWFst 0) (hWFst 2))
                (primrec_list_cons_seq (primrec_litEq true (hWFst 0) (hWFst 2))
                  (primrec_list_cons_seq (primrec_litR false (hWFst 0) (hWFst 3))
                    (primrec_list_cons_seq (primrec_litEq true (hWFst 0) (hWFst 3))
                      (primrec_list_cons_seq (primrec_litEq true (hWFst 1) (hWFst 2))
                        (primrec_list_cons_seq (primrec_litEq true (hWFst 1) (hWFst 3))
                          (primrec_list_cons_seq (primrec_litEq true (hWFst 2) (hWFst 3))
                            (Primrec.const [])))))))))))
    have hInterBody : Primrec₂ fun (ℓ a : ℕ) =>
        ownGuard ℓ 0 ++ ownGuard ℓ 1 ++ ownGuard ℓ 2 ++ ownGuard ℓ 3 ++
          ownGuard ℓ 4 ++ ownGuard ℓ 5 ++ ownGuard ℓ 6 ++
          [litR false (wVar ℓ 0) (colVar ℓ 0 a),
           litR false (wVar ℓ 0) (wVar ℓ 1), litEq true (wVar ℓ 0) (wVar ℓ 1),
           litR false (wVar ℓ 0) (wVar ℓ 2), litEq true (wVar ℓ 0) (wVar ℓ 2),
           litEq true (wVar ℓ 1) (wVar ℓ 2),
           litR false (wVar ℓ 1) (wVar ℓ 3), litEq true (wVar ℓ 1) (wVar ℓ 3),
           litR false (wVar ℓ 1) (wVar ℓ 4), litEq true (wVar ℓ 1) (wVar ℓ 4),
           litEq true (wVar ℓ 3) (wVar ℓ 4),
           litR false (wVar ℓ 2) (wVar ℓ 5), litEq true (wVar ℓ 2) (wVar ℓ 5),
           litR false (wVar ℓ 2) (wVar ℓ 6), litEq true (wVar ℓ 2) (wVar ℓ 6),
           litEq true (wVar ℓ 5) (wVar ℓ 6),
           litEq true (wVar ℓ 3) (wVar ℓ 5), litEq true (wVar ℓ 3) (wVar ℓ 6),
           litEq true (wVar ℓ 4) (wVar ℓ 5), litEq true (wVar ℓ 4) (wVar ℓ 6)] :=
      Primrec.list_append.comp (hG06.comp Primrec.fst)
        (primrec_list_cons_seq (primrec_litR false (hWFst 0) (hC 0))
          (primrec_list_cons_seq (primrec_litR false (hWFst 0) (hWFst 1))
            (primrec_list_cons_seq (primrec_litEq true (hWFst 0) (hWFst 1))
              (primrec_list_cons_seq (primrec_litR false (hWFst 0) (hWFst 2))
                (primrec_list_cons_seq (primrec_litEq true (hWFst 0) (hWFst 2))
                  (primrec_list_cons_seq (primrec_litEq true (hWFst 1) (hWFst 2))
                    (primrec_list_cons_seq (primrec_litR false (hWFst 1) (hWFst 3))
                      (primrec_list_cons_seq (primrec_litEq true (hWFst 1) (hWFst 3))
                        (primrec_list_cons_seq (primrec_litR false (hWFst 1) (hWFst 4))
                          (primrec_list_cons_seq (primrec_litEq true (hWFst 1) (hWFst 4))
                            (primrec_list_cons_seq (primrec_litEq true (hWFst 3) (hWFst 4))
                              (primrec_list_cons_seq (primrec_litR false (hWFst 2) (hWFst 5))
                                (primrec_list_cons_seq (primrec_litEq true (hWFst 2) (hWFst 5))
                                  (primrec_list_cons_seq (primrec_litR false (hWFst 2) (hWFst 6))
                                    (primrec_list_cons_seq (primrec_litEq true (hWFst 2) (hWFst 6))
                                      (primrec_list_cons_seq (primrec_litEq true (hWFst 5) (hWFst 6))
                                        (primrec_list_cons_seq (primrec_litEq true (hWFst 3) (hWFst 5))
                                          (primrec_list_cons_seq (primrec_litEq true (hWFst 3) (hWFst 6))
                                            (primrec_list_cons_seq (primrec_litEq true (hWFst 4) (hWFst 5))
                                              (primrec_list_cons_seq (primrec_litEq true (hWFst 4) (hWFst 6))
                                                (Primrec.const [])))))))))))))))))))))
    have hDeg := Primrec.list_map Primrec.list_range hDegBody
    have hInter := Primrec.list_map Primrec.list_range hInterBody
    exact Primrec.list_append.comp hDeg hInter
  have hLtCls : Primrec phiLtClauses := by
    have hWFst : ∀ k, Primrec fun p : ℕ × ℕ => wVar p.1 k := fun k => (hW k).comp Primrec.fst
    have hc1 := Primrec.list_append.comp hG0
      (primrec_list_cons_seq (primrec_litR false (hW 0) (hLt 0)) (Primrec.const []))
    have hc2 := Primrec.list_append.comp hG012
      (primrec_list_cons_seq (primrec_litR false (hW 0) (hLt 1))
        (primrec_list_cons_seq (primrec_litR false (hW 1) (hLt 2))
          (primrec_list_cons_seq (primrec_litR true (hW 0) (hLt 2)) (Primrec.const []))))
    have hMapBody : Primrec₂ fun (ℓ a : ℕ) =>
        ownGuard ℓ 0 ++ ownGuard ℓ 1 ++
          [litR false (wVar ℓ 0) (colVar ℓ 0 a),
           litR false (wVar ℓ 0) (wVar ℓ 1), litEq true (wVar ℓ 0) (wVar ℓ 1),
           litR true (wVar ℓ 0) (ltVar ℓ 1)] :=
      Primrec.list_append.comp (hG01.comp Primrec.fst)
        (primrec_list_cons_seq (primrec_litR false (hWFst 0) (hC 0))
          (primrec_list_cons_seq (primrec_litR false (hWFst 0) (hWFst 1))
            (primrec_list_cons_seq (primrec_litEq true (hWFst 0) (hWFst 1))
              (primrec_list_cons_seq (primrec_litR true (hWFst 0) ((hLt 1).comp Primrec.fst))
                (Primrec.const ([] : List Literal))))))
    have hMap := Primrec.list_map Primrec.list_range hMapBody
    exact Primrec.list_append.comp
      (primrec_list_cons_seq hc1 (primrec_list_cons_seq hc2 (Primrec.const ([] : UnivSentence)))) hMap
  have hFst : Primrec (Prod.fst : Domino → ℕ) := Primrec.fst
  have h1 := hAux.comp hFst
  have h2 := hOwner.comp hFst
  have h3 := hColEx.comp hFst
  have h4 := hColUniq.comp hFst
  have h5 := hEdgeRoot.comp hFst
  have h8 := hDegInter.comp hFst
  have h9 := hLtCls.comp hFst
  exact Primrec.list_append.comp
    (Primrec.list_append.comp
      (Primrec.list_append.comp
        (Primrec.list_append.comp
          (Primrec.list_append.comp
            (Primrec.list_append.comp
              (Primrec.list_append.comp
                (Primrec.list_append.comp h1 h2) h3) h4) h5) hHoriz) hVert) h8) h9

/-! General bounded finite-model decider: any `Primrec` size bound on `FinSat Φ` implies `FinMeta Φ`. -/

def bitAt (c i : ℕ) : Bool := decide ((c / 2 ^ i) % 2 = 1)

def encodeBitsBool (f : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | k + 1 => encodeBitsBool f k + if f k then 2 ^ k else 0

private theorem encodeBitsBool_lt (f : ℕ → Bool) (k : ℕ) : encodeBitsBool f k < 2 ^ k := by
  induction k with
  | zero => simp [encodeBitsBool]
  | succ k ih =>
      unfold encodeBitsBool; rw [Nat.pow_succ]
      cases f k <;> simp <;> omega

private theorem bitAt_encodeBitsBool (f : ℕ → Bool) (k i : ℕ) (hi : i < k) :
    bitAt (encodeBitsBool f k) i = f i := by
  induction k with
  | zero => omega
  | succ k ih =>
      unfold encodeBitsBool bitAt
      have hpos : 0 < 2 ^ i := Nat.pow_pos (by omega)
      by_cases heq : i = k
      · subst heq
        have hlt := encodeBitsBool_lt f i
        cases hf : f i with
        | false => simp [Nat.div_eq_of_lt hlt]
        | true =>
            have h1 : (encodeBitsBool f i + 2 ^ i) / 2 ^ i = 1 := by
              rw [show encodeBitsBool f i + 2 ^ i = encodeBitsBool f i + 2 ^ i * 1 by omega,
                Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt hlt]
            simp [h1]
      · have hlt : i < k := by omega
        have hd : 2 ^ (i + 1) ∣ 2 ^ k := Nat.pow_dvd_pow 2 (by omega)
        rcases hd with ⟨c, hc⟩
        cases hf : f k with
        | false =>
            simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
            exact ih hlt
        | true =>
            have heq' : encodeBitsBool f k + 2 ^ k = encodeBitsBool f k + 2 ^ i * (2 * c) := by
              rw [hc, Nat.pow_succ, Nat.mul_assoc]
            simp only [↓reduceIte]
            rw [heq', Nat.add_mul_div_left _ _ hpos, show (encodeBitsBool f k / 2 ^ i + 2 * c) % 2 =
              (encodeBitsBool f k / 2 ^ i) % 2 by omega]
            exact ih hlt

def encodeAssign {N : ℕ} (a : ℕ → Fin N) : ℕ → ℕ
  | 0 => 0
  | V + 1 => encodeAssign a V + (a V).1 * N ^ V

private theorem encodeAssign_lt {N : ℕ} (a : ℕ → Fin N) (V : ℕ) :
    encodeAssign a V < N ^ V := by
  induction V with
  | zero => simp [encodeAssign]
  | succ V ih =>
      unfold encodeAssign; rw [Nat.pow_succ]
      have ha : (a V).1 + 1 ≤ N := (a V).2
      have h1 : N ^ V + (a V).1 * N ^ V = ((a V).1 + 1) * N ^ V := by
        rw [Nat.add_mul, Nat.one_mul]; omega
      have h2 : ((a V).1 + 1) * N ^ V ≤ N * N ^ V := Nat.mul_le_mul_right _ ha
      rw [Nat.mul_comm (N ^ V) N]; omega

private theorem valOf_encodeAssign {N : ℕ} (hN : 0 < N) (a : ℕ → Fin N) (V i : ℕ) (hi : i < V) :
    (encodeAssign a V / N ^ i) % N = (a i).1 := by
  induction V with
  | zero => omega
  | succ V ih =>
      unfold encodeAssign
      have hpos : 0 < N ^ i := Nat.pow_pos hN
      by_cases heq : i = V
      · subst heq
        have hlt := encodeAssign_lt a i
        rw [Nat.mul_comm (a i).1 (N ^ i), Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt hlt,
          Nat.zero_add, Nat.mod_eq_of_lt (a i).2]
      · have hlt : i < V := by omega
        have hpow : N ^ V = N ^ i * (N * N ^ (V - i - 1)) := by
          rw [← Nat.mul_assoc, ← Nat.pow_succ, ← Nat.pow_add]; congr 1; omega
        have heq' : encodeAssign a V + (a V).1 * N ^ V =
            encodeAssign a V + N ^ i * (N * ((a V).1 * N ^ (V - i - 1))) := by
          congr 1; rw [hpow, ← Nat.mul_assoc, Nat.mul_comm (a V).1 (N ^ i), Nat.mul_assoc]
          congr 1; rw [← Nat.mul_assoc, Nat.mul_comm (a V).1 N, Nat.mul_assoc]
        rw [heq', Nat.add_mul_div_left _ _ hpos, Nat.add_mul_mod_self_left]
        exact ih hlt

def maxVarSentence (Φ : UnivSentence) : ℕ :=
  Φ.foldl (fun m cl => cl.foldl (fun m l => max m (max (l.2.2.1 + 1) (l.2.2.2 + 1))) m) 0

private theorem maxVarSentence_spec {Φ : UnivSentence} {cl : List Literal} {l : Literal}
    (hcl : cl ∈ Φ) (hl : l ∈ cl) :
    l.2.2.1 < maxVarSentence Φ ∧ l.2.2.2 < maxVarSentence Φ := by
  have hcl_mono : ∀ (ls : List Literal) (acc : ℕ),
      acc ≤ ls.foldl (fun m x => max m (max (x.2.2.1 + 1) (x.2.2.2 + 1))) acc := by
    intro ls
    induction ls with
    | nil => intro acc; exact Nat.le_refl _
    | cons x tl ih =>
        intro acc; simp only [List.foldl_cons]
        exact Nat.le_trans (Nat.le_max_left _ _) (ih _)
  have hcl_mem : ∀ (ls : List Literal) (acc : ℕ), l ∈ ls →
      l.2.2.1 < ls.foldl (fun m x => max m (max (x.2.2.1 + 1) (x.2.2.2 + 1))) acc ∧
      l.2.2.2 < ls.foldl (fun m x => max m (max (x.2.2.1 + 1) (x.2.2.2 + 1))) acc := by
    intro ls
    induction ls with
    | nil => intro _ h; cases h
    | cons x tl ih =>
        intro acc h
        simp only [List.foldl_cons]
        rcases List.mem_cons.1 h with rfl | htl
        · have hle := hcl_mono tl (max acc (max (l.2.2.1 + 1) (l.2.2.2 + 1)))
          have h1 : l.2.2.1 + 1 ≤ max acc (max (l.2.2.1 + 1) (l.2.2.2 + 1)) :=
            Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)
          have h2 : l.2.2.2 + 1 ≤ max acc (max (l.2.2.1 + 1) (l.2.2.2 + 1)) :=
            Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)
          omega
        · exact ih _ htl
  have hph_mono : ∀ (cs : UnivSentence) (acc : ℕ),
      acc ≤ cs.foldl (fun m c => c.foldl (fun m x => max m (max (x.2.2.1 + 1) (x.2.2.2 + 1))) m) acc := by
    intro cs
    induction cs with
    | nil => intro acc; exact Nat.le_refl _
    | cons c tl ih =>
        intro acc; simp only [List.foldl_cons]
        exact Nat.le_trans (hcl_mono c acc) (ih _)
  have hph_mem : ∀ (cs : UnivSentence) (acc : ℕ), cl ∈ cs →
      l.2.2.1 < cs.foldl (fun m c => c.foldl (fun m x => max m (max (x.2.2.1 + 1) (x.2.2.2 + 1))) m) acc ∧
      l.2.2.2 < cs.foldl (fun m c => c.foldl (fun m x => max m (max (x.2.2.1 + 1) (x.2.2.2 + 1))) m) acc := by
    intro cs
    induction cs with
    | nil => intro _ h; cases h
    | cons c tl ih =>
        intro acc h
        simp only [List.foldl_cons]
        rcases List.mem_cons.1 h with rfl | htl
        · have hm := hcl_mem cl acc hl
          have hle := hph_mono tl (cl.foldl (fun m x => max m (max (x.2.2.1 + 1) (x.2.2.2 + 1))) acc)
          omega
        · exact ih _ htl
  exact hph_mem Φ 0 hcl

def maxPropToks (φ : List Token) : ℕ :=
  φ.foldl (fun m t => match t with | .inl p => max m (p + 1) | .inr _ => m) 0

private theorem maxPropToks_spec {φ : List Token} {p : ℕ} (hp : Sum.inl p ∈ φ) :
    p < maxPropToks φ := by
  have hmono : ∀ (ts : List Token) (acc : ℕ),
      acc ≤ ts.foldl (fun m t => match t with | .inl q => max m (q + 1) | .inr _ => m) acc := by
    intro ts
    induction ts with
    | nil => intro acc; exact Nat.le_refl _
    | cons t tl ih =>
        intro acc; simp only [List.foldl_cons]
        cases t with
        | inl q => exact Nat.le_trans (Nat.le_max_left _ _) (ih _)
        | inr _ => exact ih _
  have hmem : ∀ (ts : List Token) (acc : ℕ), Sum.inl p ∈ ts →
      p < ts.foldl (fun m t => match t with | .inl q => max m (q + 1) | .inr _ => m) acc := by
    intro ts
    induction ts with
    | nil => intro _ h; cases h
    | cons t tl ih =>
        intro acc h; simp only [List.foldl_cons]
        rcases List.mem_cons.1 h with rfl | htl
        · dsimp only
          have hle := hmono tl (max acc (p + 1))
          have h1 : p + 1 ≤ max acc (p + 1) := Nat.le_max_right _ _
          omega
        · exact ih _ htl
  exact hmem φ 0 hp

def litHoldsBool (N rCode aCode : ℕ) (l : Literal) : Bool :=
  let vi := (aCode / N ^ l.2.2.1) % N
  let vj := (aCode / N ^ l.2.2.2) % N
  let atom := if l.2.1 then decide (vi = vj) else bitAt rCode (vi * N + vj)
  if l.1 then atom else !atom

def frameSatBool (Φ : UnivSentence) (N rCode : ℕ) : Bool :=
  let V := maxVarSentence Φ
  (List.range (N ^ V)).all (fun aCode =>
    Φ.all (fun cl => cl.any (fun l => litHoldsBool N rCode aCode l)))

def relOfCode (N rCode : ℕ) (u v : Fin N) : Prop :=
  bitAt rCode (u.1 * N + v.1) = true

def valOfCode (N P pCode : ℕ) (u : Fin N) (p : ℕ) : Prop :=
  if p < P then bitAt pCode (u.1 * P + p) = true else False

private theorem frameSatBool_iff {Φ : UnivSentence} {N rCode : ℕ} (hN : 0 < N) :
    frameSatBool Φ N rCode = true ↔ FrameSat (relOfCode N rCode) Φ := by
  unfold frameSatBool FrameSat
  simp only [List.all_eq_true, List.mem_range, List.any_eq_true]
  constructor
  · intro hall a cl hcl
    set V := maxVarSentence Φ
    have hcode_lt : encodeAssign a V < N ^ V := encodeAssign_lt a V
    rcases hall (encodeAssign a V) hcode_lt cl hcl with ⟨l, hl, hlb⟩
    refine ⟨l, hl, ?_⟩
    have hvars := maxVarSentence_spec hcl hl
    have hvi : (encodeAssign a V / N ^ l.2.2.1) % N = (a l.2.2.1).1 :=
      valOf_encodeAssign hN a V l.2.2.1 hvars.1
    have hvj : (encodeAssign a V / N ^ l.2.2.2) % N = (a l.2.2.2).1 :=
      valOf_encodeAssign hN a V l.2.2.2 hvars.2
    rcases l with ⟨pos, isEq, i, j⟩
    unfold litHoldsBool at hlb; dsimp only at hlb hvi hvj
    rw [hvi, hvj] at hlb
    unfold litHolds relOfCode; dsimp only
    cases pos <;> cases isEq <;> simp [Fin.ext_iff] at hlb ⊢ <;> exact hlb
  · intro hsat aCode haCode cl hcl
    let a : ℕ → Fin N := fun k => ⟨(aCode / N ^ k) % N, Nat.mod_lt _ hN⟩
    rcases hsat a cl hcl with ⟨l, hl, hlh⟩
    refine ⟨l, hl, ?_⟩
    rcases l with ⟨pos, isEq, i, j⟩
    unfold litHolds relOfCode at hlh; dsimp only [a] at hlh
    unfold litHoldsBool; dsimp only
    cases pos <;> cases isEq <;> simp [Fin.ext_iff] at hlh ⊢ <;> exact hlh

def maskProp (N P pCode p : ℕ) : ℕ :=
  encodeBitsBool (fun w => bitAt pCode (w * P + p)) N

def maskNeg (N m : ℕ) : ℕ :=
  encodeBitsBool (fun w => !bitAt m w) N

def maskOr (N m2 m1 : ℕ) : ℕ :=
  encodeBitsBool (fun w => bitAt m2 w || bitAt m1 w) N

def maskDia (N rCode m : ℕ) : ℕ :=
  encodeBitsBool (fun w => (List.range N).any (fun v => bitAt rCode (w * N + v) && bitAt m v)) N

def stepTokBool (N P rCode pCode : ℕ) (st : Bool × List ℕ) (t : Token) : Bool × List ℕ :=
  if !st.1 then (false, [])
  else match t with
  | .inl p => (true, maskProp N P pCode p :: st.2)
  | .inr c =>
      if c.1 = 0 then
        match st.2 with
        | m :: tl => (true, maskNeg N m :: tl)
        | [] => (false, [])
      else if c.1 = 1 then
        match st.2 with
        | m1 :: m2 :: tl => (true, maskOr N m2 m1 :: tl)
        | _ => (false, [])
      else
        match st.2 with
        | m :: tl => (true, maskDia N rCode m :: tl)
        | [] => (false, [])

def satMaskBool (N P rCode pCode : ℕ) (φ : List Token) : Bool :=
  let res := φ.foldl (stepTokBool N P rCode pCode) (true, [])
  if res.1 then
    match res.2 with
    | [m] => (List.range N).any (fun w => bitAt m w)
    | _ => false
  else false

private theorem foldl_stepTokBool_corr {N P rCode pCode : ℕ} (φ : List Token)
    (hP : ∀ p, Sum.inl p ∈ φ → p < P) :
    ∀ (stP : Option (List (Fin N → Prop))) (stB : Bool × List ℕ),
      (match stP with
       | none => stB.1 = false
       | some ls => stB.1 = true ∧ ls.length = stB.2.length ∧
           ∀ (k : ℕ) (hk1 : k < ls.length) (hk2 : k < stB.2.length) (w : Fin N),
             ls[k] w ↔ bitAt (stB.2[k]) w.1 = true) →
      let rP := φ.foldl (stepTok (relOfCode N rCode) (valOfCode N P pCode)) stP
      let rB := φ.foldl (stepTokBool N P rCode pCode) stB
      match rP with
      | none => rB.1 = false
      | some ls => rB.1 = true ∧ ls.length = rB.2.length ∧
          ∀ (k : ℕ) (hk1 : k < ls.length) (hk2 : k < rB.2.length) (w : Fin N),
            ls[k] w ↔ bitAt (rB.2[k]) w.1 = true := by
  induction φ with
  | nil => intro stP stB h; exact h
  | cons t tl ih =>
      intro stP stB hinv
      simp only [List.foldl_cons]
      apply ih (fun p hp => hP p (List.mem_cons_of_mem _ hp))
      cases stP with
      | none =>
          simp only [stepTok, stepTokBool, hinv, Bool.not_false, ↓reduceIte]
      | some ls =>
          rcases hinv with ⟨hB1, hlen, hcorr⟩
          rcases stB with ⟨sb, ms⟩
          dsimp only at hB1 hlen hcorr
          subst hB1
          cases t with
          | inl p =>
              have hpP : p < P := hP p (List.mem_cons_self ..)
              simp only [stepTok, stepTokBool, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
              refine ⟨trivial, by simp [hlen], fun k hk1 hk2 w => ?_⟩
              cases k with
              | zero =>
                  simp only [List.getElem_cons_zero, valOfCode, hpP, ↓reduceIte, maskProp,
                    bitAt_encodeBitsBool _ N w.1 w.2]
              | succ k =>
                  simp only [List.getElem_cons_succ]
                  exact hcorr k (by simp at hk1; omega) (by simp at hk2; omega) w
          | inr c =>
              rcases c with ⟨cv, hcv⟩
              rcases (show cv = 0 ∨ cv = 1 ∨ cv = 2 by omega) with rfl | rfl | rfl
              · cases ls with
                | nil =>
                    cases ms with
                    | nil => rfl
                    | cons _ _ => simp at hlen
                | cons f ls' =>
                    cases ms with
                    | nil => simp at hlen
                    | cons m ms' =>
                        simp only [stepTok, stepTokBool, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                        refine ⟨trivial, by simp at hlen ⊢; exact hlen, fun k hk1 hk2 w => ?_⟩
                        cases k with
                        | zero =>
                            have h0 := hcorr 0 (by simp) (by simp) w
                            simp only [List.getElem_cons_zero, maskNeg,
                              bitAt_encodeBitsBool _ N w.1 w.2] at h0 ⊢
                            cases hbm : bitAt m w.1 <;> simp [hbm] at h0 ⊢ <;> exact h0
                        | succ k =>
                            simp only [List.getElem_cons_succ]
                            exact hcorr (k + 1) (by simp at hk1 ⊢; omega) (by simp at hk2 ⊢; omega) w
              · cases ls with
                | nil =>
                    cases ms with | nil => rfl | cons _ _ => simp at hlen
                | cons f ls1 =>
                    cases ls1 with
                    | nil =>
                        cases ms with
                        | nil => simp at hlen
                        | cons m ms1 =>
                            cases ms1 with | nil => rfl | cons _ _ => simp at hlen
                    | cons g ls2 =>
                        cases ms with
                        | nil => simp at hlen
                        | cons m1 ms1 =>
                            cases ms1 with
                            | nil => simp at hlen
                            | cons m2 ms2 =>
                                simp only [stepTok, stepTokBool, Bool.not_true, Bool.false_eq_true,
                                  Nat.one_ne_zero, ↓reduceIte]
                                refine ⟨trivial, by simp at hlen ⊢; omega, fun k hk1 hk2 w => ?_⟩
                                cases k with
                                | zero =>
                                    have h0 := hcorr 0 (by simp) (by simp) w
                                    have h1 := hcorr 1 (by simp) (by simp) w
                                    simp only [List.getElem_cons_zero, List.getElem_cons_succ,
                                      maskOr, bitAt_encodeBitsBool _ N w.1 w.2, Bool.or_eq_true] at h0 h1 ⊢
                                    exact ⟨fun ho => ho.elim (Or.inl ∘ h1.1) (Or.inr ∘ h0.1),
                                      fun ho => ho.elim (Or.inl ∘ h1.2) (Or.inr ∘ h0.2)⟩
                                | succ k =>
                                    simp only [List.getElem_cons_succ]
                                    exact hcorr (k + 2) (by simp at hk1 ⊢; omega) (by simp at hk2 ⊢; omega) w
              · cases ls with
                | nil =>
                    cases ms with | nil => rfl | cons _ _ => simp at hlen
                | cons f ls' =>
                    cases ms with
                    | nil => simp at hlen
                    | cons m ms' =>
                        have h20 : (2 : ℕ) ≠ 0 := by decide
                        have h21 : (2 : ℕ) ≠ 1 := by decide
                        simp only [stepTok, stepTokBool, Bool.not_true, Bool.false_eq_true,
                          h20, h21, ↓reduceIte]
                        refine ⟨trivial, by simp at hlen ⊢; exact hlen, fun k hk1 hk2 w => ?_⟩
                        cases k with
                        | zero =>
                            simp only [List.getElem_cons_zero, maskDia,
                              bitAt_encodeBitsBool _ N w.1 w.2, List.any_eq_true, List.mem_range,
                              Bool.and_eq_true]
                            constructor
                            · rintro ⟨v, hrv, hfv⟩
                              have h0 := hcorr 0 (by simp) (by simp) v
                              simp only [List.getElem_cons_zero] at h0
                              exact ⟨v.1, v.2, hrv, h0.1 hfv⟩
                            · rintro ⟨v, hv, hrv, hmv⟩
                              have h0 := hcorr 0 (by simp) (by simp) ⟨v, hv⟩
                              simp only [List.getElem_cons_zero] at h0
                              exact ⟨⟨v, hv⟩, hrv, h0.2 hmv⟩
                        | succ k =>
                            simp only [List.getElem_cons_succ]
                            exact hcorr (k + 1) (by simp at hk1 ⊢; omega) (by simp at hk2 ⊢; omega) w

private theorem satMaskBool_iff {N P rCode pCode : ℕ} {φ : List Token}
    (hP : ∀ p, Sum.inl p ∈ φ → p < P) :
    satMaskBool N P rCode pCode φ = true ↔
      ∃ (f : Fin N → Prop) (w : Fin N),
        truthSet (relOfCode N rCode) (valOfCode N P pCode) φ = some f ∧ f w := by
  have hc := foldl_stepTokBool_corr (N := N) (P := P) (rCode := rCode) (pCode := pCode) φ hP
    (some []) (true, []) ⟨rfl, rfl, fun k hk _ _ => by simp at hk⟩
  unfold satMaskBool truthSet
  dsimp only at hc ⊢
  cases hPfold : φ.foldl (stepTok (relOfCode N rCode) (valOfCode N P pCode)) (some []) with
  | none =>
      rw [hPfold] at hc
      simp [hc]
  | some ls =>
      rw [hPfold] at hc
      rcases hc with ⟨hB1, hlen, hcorr⟩
      rw [hB1]; simp only [↓reduceIte]
      cases ls with
      | nil =>
          cases hms : (φ.foldl (stepTokBool N P rCode pCode) (true, [])).2 with
          | nil => simp
          | cons _ _ => rw [hms] at hlen; simp at hlen
      | cons f ls1 =>
          cases ls1 with
          | nil =>
              cases hms : (φ.foldl (stepTokBool N P rCode pCode) (true, [])).2 with
              | nil => rw [hms] at hlen; simp at hlen
              | cons m ms1 =>
                  cases ms1 with
                  | nil =>
                      simp only [List.any_eq_true, List.mem_range, Option.some.injEq]
                      constructor
                      · rintro ⟨w, hw, hmw⟩
                        refine ⟨f, ⟨w, hw⟩, rfl, ?_⟩
                        have h0 := hcorr 0 (by simp) (by rw [hms]; simp) ⟨w, hw⟩
                        simp only [List.getElem_cons_zero, hms] at h0
                        exact h0.2 hmw
                      · rintro ⟨f', w, heq, hfw⟩
                        subst heq
                        have h0 := hcorr 0 (by simp) (by rw [hms]; simp) w
                        simp only [List.getElem_cons_zero, hms] at h0
                        exact ⟨w.1, w.2, h0.1 hfw⟩
                  | cons _ _ => rw [hms] at hlen; simp at hlen
          | cons _ _ =>
              cases hms : (φ.foldl (stepTokBool N P rCode pCode) (true, [])).2 with
              | nil => rw [hms] at hlen; simp at hlen
              | cons m ms1 =>
                  cases ms1 with
                  | nil => rw [hms] at hlen; simp at hlen
                  | cons _ _ => simp

private theorem truthSet_val_congr {N : ℕ} (R : Fin N → Fin N → Prop)
    (π₁ π₂ : Fin N → ℕ → Prop) (φ : List Token)
    (heq : ∀ w p, Sum.inl p ∈ φ → (π₁ w p ↔ π₂ w p)) :
    truthSet R π₁ φ = truthSet R π₂ φ := by
  have hfold : ∀ (ts : List Token) (st : Option (List (Fin N → Prop))),
      (∀ w p, Sum.inl p ∈ ts → (π₁ w p ↔ π₂ w p)) →
      ts.foldl (stepTok R π₁) st = ts.foldl (stepTok R π₂) st := by
    intro ts
    induction ts with
    | nil => intro st _; rfl
    | cons t tl ih =>
        intro st h
        simp only [List.foldl_cons]
        have hstep : stepTok R π₁ st t = stepTok R π₂ st t := by
          cases st with
          | none => rfl
          | some ls =>
              cases t with
              | inl p =>
                  simp only [stepTok, Option.some.injEq, List.cons.injEq, and_true]
                  funext w; exact propext (h w p (List.mem_cons_self ..))
              | inr c =>
                  rcases c with ⟨cv, hcv⟩
                  rcases (show cv = 0 ∨ cv = 1 ∨ cv = 2 by omega) with rfl | rfl | rfl <;>
                    cases ls with
                    | nil => rfl
                    | cons f ls1 =>
                        cases ls1 <;> rfl
        rw [hstep]
        exact ih _ (fun w p hp => h w p (List.mem_cons_of_mem _ hp))
  unfold truthSet
  rw [hfold φ (some []) heq]

def decFinSatBounded (Φ : UnivSentence) (B : List Token → ℕ) (φ : List Token) : Bool :=
  let P := maxPropToks φ
  (List.range (B φ + 1)).any (fun N =>
    decide (0 < N) &&
    (List.range (2 ^ (N * N))).any (fun rCode =>
      frameSatBool Φ N rCode &&
      (List.range (2 ^ (N * P))).any (fun pCode =>
        satMaskBool N P rCode pCode φ)))

private theorem primrec_encodeBitsBool {α : Type*} [Primcodable α]
    {f : α × ℕ → Bool} {n : α → ℕ} (hf : Primrec f) (hn : Primrec n) :
    Primrec fun a => encodeBitsBool (fun k => f (a, k)) (n a) := by
  have hstep : Primrec₂ fun (a : α) (q : ℕ × ℕ) =>
      q.1 + if f (a, q.2) then 2 ^ q.2 else 0 :=
    Primrec₂.mk (Primrec.nat_add.comp (Primrec.fst.comp Primrec.snd)
      (primrec_cond (hf.comp (Primrec.fst.pair (Primrec.snd.comp Primrec.snd)))
        (primrec_nat_pow.comp (Primrec.const 2) (Primrec.snd.comp Primrec.snd))
        (Primrec.const 0)))
  have hfold := Primrec.list_foldl (Primrec.list_range.comp hn) (Primrec.const 0) hstep
  refine hfold.of_eq fun a => ?_
  generalize n a = k
  induction k with
  | zero => rfl
  | succ k ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih]
      rfl

private theorem primrec_bitAt : Primrec₂ bitAt :=
  primrec_decide (PrimrecRel.comp Primrec.eq
    (Primrec.nat_mod.comp
      (Primrec.nat_div.comp Primrec.fst (primrec_nat_pow.comp (Primrec.const 2) Primrec.snd))
      (Primrec.const 2))
    (Primrec.const 1))

private theorem primrec_maxPropToks : Primrec maxPropToks := by
  have hInl : Primrec₂ fun (q : (List Token × ℕ) × Token) (p : ℕ) => max q.1.2 (p + 1) :=
    Primrec.nat_max.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
      (Primrec.succ.comp Primrec.snd)
  have hInr : Primrec₂ fun (q : (List Token × ℕ) × Token) (_ : Fin 3) => q.1.2 :=
    Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
  have hsum : Primrec fun q : (List Token × ℕ) × Token =>
      match q.2 with | .inl p => max q.1.2 (p + 1) | .inr _ => q.1.2 :=
    (Primrec.sumCasesOn Primrec.snd hInl hInr).of_eq fun q => by cases q.2 <;> rfl
  have hstep : Primrec₂ fun (φ : List Token) (q : ℕ × Token) =>
      match q.2 with | .inl p => max q.1 (p + 1) | .inr _ => q.1 :=
    hsum.comp ((Primrec.fst.pair (Primrec.fst.comp Primrec.snd)).pair
      (Primrec.snd.comp Primrec.snd))
  exact Primrec.list_foldl Primrec.id (Primrec.const 0) hstep

private theorem primrec_frameSatBool (Φ : UnivSentence) :
    Primrec fun p : ℕ × ℕ => frameSatBool Φ p.1 p.2 := by
  have hLit : Primrec fun q : ((ℕ × ℕ) × ℕ) × Literal =>
      litHoldsBool q.1.1.1 q.1.1.2 q.1.2 q.2 := by
    have hN : Primrec fun q : ((ℕ × ℕ) × ℕ) × Literal => q.1.1.1 :=
      Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
    have hR : Primrec fun q : ((ℕ × ℕ) × ℕ) × Literal => q.1.1.2 :=
      Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
    have hA : Primrec fun q : ((ℕ × ℕ) × ℕ) × Literal => q.1.2 :=
      Primrec.snd.comp Primrec.fst
    have hPos : Primrec fun q : ((ℕ × ℕ) × ℕ) × Literal => q.2.1 :=
      Primrec.fst.comp Primrec.snd
    have hEq : Primrec fun q : ((ℕ × ℕ) × ℕ) × Literal => q.2.2.1 :=
      Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
    have hI : Primrec fun q : ((ℕ × ℕ) × ℕ) × Literal => q.2.2.2.1 :=
      Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
    have hJ : Primrec fun q : ((ℕ × ℕ) × ℕ) × Literal => q.2.2.2.2 :=
      Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
    have hVi := Primrec.nat_mod.comp (Primrec.nat_div.comp hA (primrec_nat_pow.comp hN hI)) hN
    have hVj := Primrec.nat_mod.comp (Primrec.nat_div.comp hA (primrec_nat_pow.comp hN hJ)) hN
    have hAtom := primrec_cond hEq
      (primrec_decide (PrimrecRel.comp Primrec.eq hVi hVj))
      (primrec_bitAt.comp hR (Primrec.nat_add.comp (Primrec.nat_mul.comp hVi hN) hVj))
    exact primrec_cond hPos hAtom (primrec_bool_not.comp hAtom)
  have hCl : Primrec fun q : ((ℕ × ℕ) × ℕ) × List Literal =>
      q.2.any (fun l => litHoldsBool q.1.1.1 q.1.1.2 q.1.2 l) :=
    primrec_list_any_param Primrec.snd (hLit.comp ((Primrec.fst.comp Primrec.fst).pair Primrec.snd))
  have hPhi : Primrec fun q : (ℕ × ℕ) × ℕ =>
      Φ.all (fun cl => cl.any (fun l => litHoldsBool q.1.1 q.1.2 q.2 l)) :=
    primrec_list_all_param (Primrec.const Φ) hCl
  exact primrec_bool_all_lt
    (primrec_nat_pow.comp Primrec.fst (Primrec.const (maxVarSentence Φ))) hPhi

private theorem primrec_maskProp :
    Primrec fun a : (ℕ × ℕ) × (ℕ × ℕ) => maskProp a.1.1 a.1.2 a.2.1 a.2.2 :=
  primrec_encodeBitsBool
    (primrec_bitAt.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))
      (Primrec.nat_add.comp
        (Primrec.nat_mul.comp Primrec.snd (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)))
        (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))))
    (Primrec.fst.comp Primrec.fst)

private theorem primrec_maskNeg : Primrec fun a : ℕ × ℕ => maskNeg a.1 a.2 :=
  primrec_encodeBitsBool
    (primrec_bool_not.comp (primrec_bitAt.comp (Primrec.snd.comp Primrec.fst) Primrec.snd))
    Primrec.fst

private theorem primrec_maskOr : Primrec fun a : (ℕ × ℕ) × ℕ => maskOr a.1.1 a.1.2 a.2 :=
  primrec_encodeBitsBool
    (primrec_bool_or.comp
      (primrec_bitAt.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)) Primrec.snd)
      (primrec_bitAt.comp (Primrec.snd.comp Primrec.fst) Primrec.snd))
    (Primrec.fst.comp Primrec.fst)

private theorem primrec_maskDia : Primrec fun a : (ℕ × ℕ) × ℕ => maskDia a.1.1 a.1.2 a.2 := by
  have hAny := primrec_bool_any_lt
    (f := fun b : ((ℕ × ℕ) × ℕ) × ℕ => b.1.1.1)
    (p := fun q : (((ℕ × ℕ) × ℕ) × ℕ) × ℕ =>
      bitAt q.1.1.1.2 (q.1.2 * q.1.1.1.1 + q.2) && bitAt q.1.1.2 q.2)
    (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
    (primrec_bool_and.comp
      (primrec_bitAt.comp
        (Primrec.snd.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))
        (Primrec.nat_add.comp
          (Primrec.nat_mul.comp (Primrec.snd.comp Primrec.fst)
            (Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))))
          Primrec.snd))
      (primrec_bitAt.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)) Primrec.snd))
  exact primrec_encodeBitsBool hAny (Primrec.fst.comp Primrec.fst)

private def listHead0 (l : List ℕ) : ℕ :=
  match l with | [] => 0 | m :: _ => m

private theorem primrec_listHead0 : Primrec listHead0 := by
  have hcons : Primrec₂ fun (_ : List ℕ) (p : ℕ × List ℕ) => p.1 := Primrec.fst.comp Primrec.snd
  exact (Primrec.list_casesOn Primrec.id (Primrec.const 0) hcons).of_eq fun l => by cases l <;> rfl

private theorem primrec_stepTokBool_inr :
    Primrec fun q : (((ℕ × ℕ) × (ℕ × ℕ)) × (Bool × List ℕ)) × Fin 3 =>
      let N := q.1.1.1.1
      let rC := q.1.1.2.1
      let ms := q.1.2.2
      if q.2.1 = 0 then
        if 1 ≤ ms.length then (true, maskNeg N (listHead0 ms) :: ms.tail) else (false, ([] : List ℕ))
      else if q.2.1 = 1 then
        if 2 ≤ ms.length then (true, maskOr N (listHead0 ms.tail) (listHead0 ms) :: ms.tail.tail)
        else (false, ([] : List ℕ))
      else
        if 1 ≤ ms.length then (true, maskDia N rC (listHead0 ms) :: ms.tail) else (false, ([] : List ℕ)) := by
  let P4 := (ℕ × ℕ) × (ℕ × ℕ)
  let Q := (P4 × (Bool × List ℕ)) × Fin 3
  have hN : Primrec fun q : Q => q.1.1.1.1 :=
    Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
  have hR : Primrec fun q : Q => q.1.1.2.1 :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
  have hMs : Primrec fun q : Q => q.1.2.2 :=
    Primrec.snd.comp (Primrec.snd.comp Primrec.fst)
  have hTail : Primrec fun q : Q => q.1.2.2.tail := Primrec.list_tail.comp hMs
  have hTail2 : Primrec fun q : Q => q.1.2.2.tail.tail := Primrec.list_tail.comp hTail
  have hLen : Primrec fun q : Q => q.1.2.2.length := Primrec.list_length.comp hMs
  have hHd : Primrec fun q : Q => listHead0 q.1.2.2 := primrec_listHead0.comp hMs
  have hHd2 : Primrec fun q : Q => listHead0 q.1.2.2.tail := primrec_listHead0.comp hTail
  have hCv : Primrec fun q : Q => q.2.1 := Primrec.fin_val.comp Primrec.snd
  have hCase0 := Primrec.ite (PrimrecRel.comp Primrec.nat_le (Primrec.const 1) hLen)
    ((Primrec.const true).pair (Primrec.list_cons.comp (primrec_maskNeg.comp (hN.pair hHd)) hTail))
    (Primrec.const (false, ([] : List ℕ)))
  have hCase1 := Primrec.ite (PrimrecRel.comp Primrec.nat_le (Primrec.const 2) hLen)
    ((Primrec.const true).pair
      (Primrec.list_cons.comp (primrec_maskOr.comp ((hN.pair hHd2).pair hHd)) hTail2))
    (Primrec.const (false, ([] : List ℕ)))
  have hCase2 := Primrec.ite (PrimrecRel.comp Primrec.nat_le (Primrec.const 1) hLen)
    ((Primrec.const true).pair
      (Primrec.list_cons.comp (primrec_maskDia.comp ((hN.pair hR).pair hHd)) hTail))
    (Primrec.const (false, ([] : List ℕ)))
  exact Primrec.ite (PrimrecRel.comp Primrec.eq hCv (Primrec.const 0)) hCase0
    (Primrec.ite (PrimrecRel.comp Primrec.eq hCv (Primrec.const 1)) hCase1 hCase2)

private theorem primrec_stepTokBool :
    Primrec fun s : ((ℕ × ℕ) × (ℕ × ℕ)) × (Bool × List ℕ) × Token =>
      stepTokBool s.1.1.1 s.1.1.2 s.1.2.1 s.1.2.2 s.2.1 s.2.2 := by
  let P4 := (ℕ × ℕ) × (ℕ × ℕ)
  let S := P4 × (Bool × List ℕ) × Token
  have hInl : Primrec₂ fun (s : S) (p : ℕ) =>
      (true, maskProp s.1.1.1 s.1.1.2 s.1.2.2 p :: s.2.1.2) :=
    (Primrec.const true).pair
      (Primrec.list_cons.comp
        (primrec_maskProp.comp
          ((Primrec.fst.comp (Primrec.fst.comp Primrec.fst)).pair
            ((Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))).pair Primrec.snd)))
        (Primrec.snd.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))))
  have hInr : Primrec₂ fun (s : S) (c : Fin 3) =>
      let N := s.1.1.1
      let rC := s.1.2.1
      let ms := s.2.1.2
      if c.1 = 0 then
        if 1 ≤ ms.length then (true, maskNeg N (listHead0 ms) :: ms.tail) else (false, ([] : List ℕ))
      else if c.1 = 1 then
        if 2 ≤ ms.length then (true, maskOr N (listHead0 ms.tail) (listHead0 ms) :: ms.tail.tail)
        else (false, ([] : List ℕ))
      else
        if 1 ≤ ms.length then (true, maskDia N rC (listHead0 ms) :: ms.tail) else (false, ([] : List ℕ)) :=
    primrec_stepTokBool_inr.comp
      (((Primrec.fst.comp Primrec.fst).pair (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))).pair
        Primrec.snd)
  have hMatch := Primrec.sumCasesOn (Primrec.snd.comp Primrec.snd) hInl hInr
  refine (primrec_cond (primrec_bool_not.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.snd)))
    (Primrec.const (false, ([] : List ℕ))) hMatch).of_eq ?_
  rintro ⟨⟨⟨N, P⟩, ⟨rC, pC⟩⟩, ⟨sb, ms⟩, tok⟩
  unfold stepTokBool
  cases sb with
  | false => rfl
  | true =>
      cases tok with
      | inl p => rfl
      | inr c =>
          dsimp only
          by_cases h0 : c.1 = 0
          · simp only [h0, ↓reduceIte]; cases ms <;> rfl
          · by_cases h1 : c.1 = 1
            · simp only [h1, Nat.one_ne_zero, ↓reduceIte]
              cases ms with
              | nil => rfl
              | cons m1 tl1 => cases tl1 <;> rfl
            · simp only [h0, h1, ↓reduceIte]; cases ms <;> rfl

private theorem primrec_satMaskBool :
    Primrec fun q : ((ℕ × ℕ) × (ℕ × ℕ)) × List Token =>
      satMaskBool q.1.1.1 q.1.1.2 q.1.2.1 q.1.2.2 q.2 := by
  let P4 := (ℕ × ℕ) × (ℕ × ℕ)
  have hFoldStep : Primrec₂ fun (q : P4 × List Token) (stTok : (Bool × List ℕ) × Token) =>
      stepTokBool q.1.1.1 q.1.1.2 q.1.2.1 q.1.2.2 stTok.1 stTok.2 :=
    primrec_stepTokBool.comp ((Primrec.fst.comp Primrec.fst).pair Primrec.snd)
  have hFold : Primrec fun q : P4 × List Token =>
      q.2.foldl (stepTokBool q.1.1.1 q.1.1.2 q.1.2.1 q.1.2.2) (true, []) :=
    Primrec.list_foldl Primrec.snd (Primrec.const (true, [])) hFoldStep
  have hAny : Primrec fun q : P4 × List Token =>
      (List.range q.1.1.1).any (fun w => bitAt (listHead0 (q.2.foldl (stepTokBool q.1.1.1 q.1.1.2 q.1.2.1 q.1.2.2) (true, [])).2) w) :=
    primrec_bool_any_lt
      (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
      (primrec_bitAt.comp (primrec_listHead0.comp ((Primrec.snd.comp hFold).comp Primrec.fst)) Primrec.snd)
  have hCond : Primrec fun q : P4 × List Token =>
      (q.2.foldl (stepTokBool q.1.1.1 q.1.1.2 q.1.2.1 q.1.2.2) (true, [])).1 &&
      decide ((q.2.foldl (stepTokBool q.1.1.1 q.1.1.2 q.1.2.1 q.1.2.2) (true, [])).2.length = 1) :=
    primrec_bool_and.comp (Primrec.fst.comp hFold)
      (primrec_decide (PrimrecRel.comp Primrec.eq (Primrec.list_length.comp (Primrec.snd.comp hFold)) (Primrec.const 1)))
  refine (primrec_cond hCond hAny (Primrec.const false)).of_eq ?_
  rintro ⟨⟨⟨N, P⟩, ⟨rC, pC⟩⟩, φ⟩
  unfold satMaskBool
  dsimp only
  cases h : φ.foldl (stepTokBool N P rC pC) (true, []) with
  | mk b ms =>
      cases b with
      | false => rfl
      | true =>
          cases ms with
          | nil => rfl
          | cons m tl => cases tl <;> rfl

private theorem primrec_decFinSatBounded (Φ : UnivSentence) (B : List Token → ℕ) (hB : Primrec B) :
    Primrec (decFinSatBounded Φ B) := by
  have hMaxP := primrec_maxPropToks
  have hFrame := primrec_frameSatBool Φ
  have hSatMask := primrec_satMaskBool
  have hPCodeLoop : Primrec fun q : (List Token × ℕ) × ℕ =>
      (List.range (2 ^ (q.1.2 * maxPropToks q.1.1))).any (fun pCode =>
        satMaskBool q.1.2 (maxPropToks q.1.1) q.2 pCode q.1.1) :=
    primrec_bool_any_lt
      (primrec_nat_pow.comp (Primrec.const 2)
        (Primrec.nat_mul.comp (Primrec.snd.comp Primrec.fst) (hMaxP.comp (Primrec.fst.comp Primrec.fst))))
      (hSatMask.comp
        ((((Primrec.snd.comp (Primrec.fst.comp Primrec.fst)).pair
            (hMaxP.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))).pair
          ((Primrec.snd.comp Primrec.fst).pair Primrec.snd)).pair
          (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))))
  have hRCodeLoop : Primrec fun q : List Token × ℕ =>
      (List.range (2 ^ (q.2 * q.2))).any (fun rCode =>
        frameSatBool Φ q.2 rCode &&
        (List.range (2 ^ (q.2 * maxPropToks q.1))).any (fun pCode =>
          satMaskBool q.2 (maxPropToks q.1) rCode pCode q.1)) :=
    primrec_bool_any_lt
      (primrec_nat_pow.comp (Primrec.const 2) (Primrec.nat_mul.comp Primrec.snd Primrec.snd))
      (primrec_bool_and.comp
        (hFrame.comp ((Primrec.snd.comp Primrec.fst).pair Primrec.snd))
        hPCodeLoop)
  exact primrec_bool_any_lt
    (Primrec.succ.comp hB)
    (primrec_bool_and.comp
      (primrec_decide (PrimrecRel.comp Primrec.nat_lt (Primrec.const 0) Primrec.snd))
      hRCodeLoop)

private theorem finMeta_of_bounded (Φ : UnivSentence) (B : List Token → ℕ) (hB : Primrec B)
    (hBound : ∀ φ, FinSat Φ φ → ∃ (N : ℕ), N ≤ B φ ∧
      ∃ (R : Fin N → Fin N → Prop) (π : Fin N → ℕ → Prop) (f : Fin N → Prop) (w : Fin N),
        FrameSat R Φ ∧ truthSet R π φ = some f ∧ f w) :
    FinMeta Φ := by
  have hPred : PrimrecPred (FinSat Φ) := by
    have hDec : PrimrecPred (fun φ => decFinSatBounded Φ B φ = true) :=
      PrimrecRel.comp Primrec.eq (primrec_decFinSatBounded Φ B hB) (Primrec.const true)
    have heq : (fun φ => decFinSatBounded Φ B φ = true) = FinSat Φ := by
      funext φ; apply propext
      constructor
      · intro h
        unfold decFinSatBounded at h
        simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq] at h
        rcases h with ⟨N, _, hNpos, rCode, _, hfs, pCode, _, hsm⟩
        have hfs' := (frameSatBool_iff hNpos).1 hfs
        have hsm' := (satMaskBool_iff (fun p hp => maxPropToks_spec hp)).1 hsm
        rcases hsm' with ⟨f, w, hts, hfw⟩
        exact ⟨N, relOfCode N rCode, valOfCode N (maxPropToks φ) pCode, f, w, hfs', hts, hfw⟩
      · intro hsat
        rcases hBound φ hsat with ⟨N, hNle, R, π, f, w, hfs, hts, hfw⟩
        have hNpos : 0 < N := Nat.lt_of_le_of_lt (Nat.zero_le _) w.2
        classical
        set P := maxPropToks φ
        let rCode := encodeBitsBool (fun idx =>
          if h : idx / N < N then decide (R ⟨idx / N, h⟩ ⟨idx % N, Nat.mod_lt _ hNpos⟩) else false) (N * N)
        let pCode := encodeBitsBool (fun idx =>
          if h : idx / P < N then decide (π ⟨idx / P, h⟩ (idx % P)) else false) (N * P)
        have hR_eq : relOfCode N rCode = R := by
          funext u v; apply propext
          unfold relOfCode
          have hidx : u.1 * N + v.1 < N * N := by
            have h1 : (u.1 + 1) * N ≤ N * N := Nat.mul_le_mul_right N u.2
            rw [Nat.add_mul, Nat.one_mul] at h1; omega
          dsimp only [rCode]
          rw [bitAt_encodeBitsBool _ (N * N) (u.1 * N + v.1) hidx]
          have hdiv : (u.1 * N + v.1) / N = u.1 := by
            rw [Nat.mul_comm u.1 N, Nat.add_comm, Nat.add_mul_div_left _ _ hNpos, Nat.div_eq_of_lt v.2, Nat.zero_add]
          have hmod : (u.1 * N + v.1) % N = v.1 := by
            rw [Nat.mul_comm u.1 N, Nat.mul_add_mod, Nat.mod_eq_of_lt v.2]
          have hu_lt : (u.1 * N + v.1) / N < N := by rw [hdiv]; exact u.2
          simp only [hu_lt, ↓reduceDIte, decide_eq_true_eq]
          have h1 : (⟨(u.1 * N + v.1) / N, hu_lt⟩ : Fin N) = u := Fin.ext hdiv
          have h2 : (⟨(u.1 * N + v.1) % N, Nat.mod_lt _ hNpos⟩ : Fin N) = v := Fin.ext hmod
          rw [h1, h2]
        have hP_congr : ∀ u p, Sum.inl p ∈ φ → (valOfCode N P pCode u p ↔ π u p) := by
          intro u p hp
          have hpP : p < P := maxPropToks_spec hp
          have hPpos : 0 < P := Nat.lt_of_le_of_lt (Nat.zero_le _) hpP
          unfold valOfCode; simp only [hpP, ↓reduceIte]
          have hidx : u.1 * P + p < N * P := by
            have h1 : (u.1 + 1) * P ≤ N * P := Nat.mul_le_mul_right P u.2
            rw [Nat.add_mul, Nat.one_mul] at h1; omega
          dsimp only [pCode]
          rw [bitAt_encodeBitsBool _ (N * P) (u.1 * P + p) hidx]
          have hdiv : (u.1 * P + p) / P = u.1 := by
            rw [Nat.mul_comm u.1 P, Nat.add_comm, Nat.add_mul_div_left _ _ hPpos, Nat.div_eq_of_lt hpP, Nat.zero_add]
          have hmod : (u.1 * P + p) % P = p := by
            rw [Nat.mul_comm u.1 P, Nat.mul_add_mod, Nat.mod_eq_of_lt hpP]
          have hu_lt : (u.1 * P + p) / P < N := by rw [hdiv]; exact u.2
          simp only [hu_lt, ↓reduceDIte, decide_eq_true_eq]
          have h1 : (⟨(u.1 * P + p) / P, hu_lt⟩ : Fin N) = u := Fin.ext hdiv
          rw [h1, hmod]
        unfold decFinSatBounded
        simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq]
        refine ⟨N, by omega, hNpos, rCode, encodeBitsBool_lt _ _, ?_, pCode, encodeBitsBool_lt _ _, ?_⟩
        · exact (frameSatBool_iff hNpos).2 (by rw [hR_eq]; exact hfs)
        · exact (satMaskBool_iff (fun p hp => maxPropToks_spec hp)).2
            ⟨f, w, by rw [hR_eq, truthSet_val_congr R (valOfCode N P pCode) π φ hP_congr]; exact hts, hfw⟩
    rwa [← heq]
  exact hPred.computablePred


/-! #### 4B. Semantics of `phiOfDomino`, walkbound, and `not_tilesSquare_finMeta` -/

private theorem litHolds_litR_true {N : ℕ} (R : Fin N → Fin N → Prop) (a : ℕ → Fin N) (i j : ℕ) :
    litHolds R a (litR true i j) ↔ R (a i) (a j) := by simp [litR, litHolds]

private theorem litHolds_litR_false {N : ℕ} (R : Fin N → Fin N → Prop) (a : ℕ → Fin N) (i j : ℕ) :
    litHolds R a (litR false i j) ↔ ¬ R (a i) (a j) := by simp [litR, litHolds]

private theorem litHolds_litEq_true {N : ℕ} (R : Fin N → Fin N → Prop) (a : ℕ → Fin N) (i j : ℕ) :
    litHolds R a (litEq true i j) ↔ a i = a j := by simp [litEq, litHolds]

private theorem litHolds_litEq_false {N : ℕ} (R : Fin N → Fin N → Prop) (a : ℕ → Fin N) (i j : ℕ) :
    litHolds R a (litEq false i j) ↔ a i ≠ a j := by simp [litEq, litHolds]

private theorem fin3_cases (c : Fin 3) : c = 0 ∨ c = 1 ∨ c = 2 := by
  rcases c with ⟨v, hv⟩
  rcases (show v = 0 ∨ v = 1 ∨ v = 2 by omega) with rfl | rfl | rfl
  · left; rfl
  · right; left; rfl
  · right; right; rfl

private theorem frameSat_append_left {N : ℕ} {R : Fin N → Fin N → Prop} {Φ₁ Φ₂ : UnivSentence}
    (h : FrameSat R (Φ₁ ++ Φ₂)) : FrameSat R Φ₁ :=
  fun a cl hcl => h a cl (List.mem_append_left _ hcl)

private theorem frameSat_append_right {N : ℕ} {R : Fin N → Fin N → Prop} {Φ₁ Φ₂ : UnivSentence}
    (h : FrameSat R (Φ₁ ++ Φ₂)) : FrameSat R Φ₂ :=
  fun a cl hcl => h a cl (List.mem_append_right _ hcl)

private theorem frameSat_append_iff {N : ℕ} {R : Fin N → Fin N → Prop} {Φ₁ Φ₂ : UnivSentence} :
    FrameSat R (Φ₁ ++ Φ₂) ↔ FrameSat R Φ₁ ∧ FrameSat R Φ₂ :=
  ⟨fun h => ⟨frameSat_append_left h, frameSat_append_right h⟩,
   fun ⟨h1, h2⟩ a cl hcl => by
     rcases List.mem_append.1 hcl with hcl1 | hcl2
     · exact h1 a cl hcl1
     · exact h2 a cl hcl2⟩

def OwnPred {N : ℕ} (R : Fin N → Fin N → Prop) (ℓ : ℕ) (x : Fin N) (ch : Fin (ℓ + 2) → Fin N) : Prop :=
  R x x ∧ R x (ch ⟨0, by omega⟩) ∧
    (∀ i : Fin (ℓ + 2), ¬ R (ch i) (ch i)) ∧
    (∀ (i : ℕ) (hi : i < ℓ + 1), R (ch ⟨i, by omega⟩) (ch ⟨i + 1, by omega⟩))

def Complete {N : ℕ} (R : Fin N → Fin N → Prop) (ℓ : ℕ) (x : Fin N) : Prop :=
  ∃ ch, OwnPred R ℓ x ch

def blockAssign {N ℓ : ℕ} (dflt : Fin N) (xs : ℕ → Fin N)
    (chs : ℕ → Fin (ℓ + 2) → Fin N) (v : ℕ) : Fin N :=
  let k := v / (ℓ + 3)
  let r := v % (ℓ + 3)
  if r = 0 then xs k
  else if h : r - 1 < ℓ + 2 then chs k ⟨r - 1, h⟩
  else dflt

private theorem blockAssign_wVar {N ℓ : ℕ} (dflt : Fin N) (xs : ℕ → Fin N)
    (chs : ℕ → Fin (ℓ + 2) → Fin N) (k : ℕ) :
    blockAssign dflt xs chs (wVar ℓ k) = xs k := by
  unfold blockAssign wVar blk
  have hpos : 0 < ℓ + 3 := by omega
  rw [Nat.mul_div_cancel _ hpos, Nat.mul_mod_left]
  rfl

private theorem blockAssign_chain {N ℓ : ℕ} (dflt : Fin N) (xs : ℕ → Fin N)
    (chs : ℕ → Fin (ℓ + 2) → Fin N) (k i : ℕ) (hi : i < ℓ + 2) :
    blockAssign dflt xs chs (blk ℓ k + 1 + i) = chs k ⟨i, hi⟩ := by
  unfold blockAssign blk
  have hpos : 0 < ℓ + 3 := by omega
  have h1 : k * (ℓ + 3) + 1 + i = (i + 1) + (ℓ + 3) * k := by rw [Nat.mul_comm]; omega
  have hdiv : (k * (ℓ + 3) + 1 + i) / (ℓ + 3) = k := by
    rw [h1, Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt (by omega), Nat.zero_add]
  have hmod : (k * (ℓ + 3) + 1 + i) % (ℓ + 3) = i + 1 := by
    rw [h1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  dsimp only
  rw [hdiv, hmod]
  have hne : i + 1 ≠ 0 := by omega
  have hsub : i + 1 - 1 = i := by omega
  simp only [hne, ↓reduceIte, hsub, hi, ↓reduceDIte]

private theorem blockAssign_z0Var {N ℓ : ℕ} (dflt : Fin N) (xs : ℕ → Fin N)
    (chs : ℕ → Fin (ℓ + 2) → Fin N) (k : ℕ) :
    blockAssign dflt xs chs (z0Var ℓ k) = chs k ⟨0, by omega⟩ := by
  simpa [z0Var] using blockAssign_chain dflt xs chs k 0 (by omega)

private theorem blockAssign_colVar {N ℓ : ℕ} (dflt : Fin N) (xs : ℕ → Fin N)
    (chs : ℕ → Fin (ℓ + 2) → Fin N) (k c : ℕ) (hc : c < ℓ) :
    blockAssign dflt xs chs (colVar ℓ k c) = chs k ⟨c + 1, by omega⟩ := by
  have heq : colVar ℓ k c = blk ℓ k + 1 + (c + 1) := by unfold colVar; omega
  rw [heq]; exact blockAssign_chain dflt xs chs k (c + 1) (by omega)

private theorem blockAssign_ltVar {N ℓ : ℕ} (dflt : Fin N) (xs : ℕ → Fin N)
    (chs : ℕ → Fin (ℓ + 2) → Fin N) (k : ℕ) :
    blockAssign dflt xs chs (ltVar ℓ k) = chs k ⟨ℓ + 1, by omega⟩ := by
  have heq : ltVar ℓ k = blk ℓ k + 1 + (ℓ + 1) := by unfold ltVar; omega
  rw [heq]; exact blockAssign_chain dflt xs chs k (ℓ + 1) (by omega)

private theorem ownGuard_all_false {N ℓ k : ℕ} {R : Fin N → Fin N → Prop} {a : ℕ → Fin N}
    {x : Fin N} {ch : Fin (ℓ + 2) → Fin N}
    (hown : OwnPred R ℓ x ch)
    (hx : a (blk ℓ k) = x)
    (hch : ∀ (i : ℕ) (hi : i < ℓ + 2), a (blk ℓ k + 1 + i) = ch ⟨i, hi⟩) :
    ∀ l ∈ ownGuard ℓ k, ¬ litHolds R a l := by
  intro l hl
  unfold ownGuard at hl
  rcases List.mem_append.1 hl with hl01 | hl2
  · rcases List.mem_append.1 hl01 with hl0 | hl1
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hl0
      rcases hl0 with rfl | rfl
      · rw [litHolds_litR_false, hx]; exact not_not.2 hown.1
      · have h0 := hch 0 (by omega)
        simp only [Nat.add_zero] at h0
        rw [litHolds_litR_false, hx, h0]; exact not_not.2 hown.2.1
    · rcases List.mem_map.1 hl1 with ⟨i, hi, rfl⟩
      rw [List.mem_range] at hi
      rw [litHolds_litR_true, hch i hi]
      exact hown.2.2.1 ⟨i, hi⟩
  · rcases List.mem_map.1 hl2 with ⟨i, hi, rfl⟩
    rw [List.mem_range] at hi
    have h1 := hch i (by omega)
    have h2 : a (blk ℓ k + 1 + i + 1) = ch ⟨i + 1, by omega⟩ := by
      rw [show blk ℓ k + 1 + i + 1 = blk ℓ k + 1 + (i + 1) by omega]
      exact hch (i + 1) (by omega)
    rw [litHolds_litR_false, h1, h2]
    exact not_not.2 (hown.2.2.2 i hi)

private theorem ownGuard_all_false_blockAssign {N ℓ k : ℕ} {R : Fin N → Fin N → Prop}
    {dflt : Fin N} {xs : ℕ → Fin N} {chs : ℕ → Fin (ℓ + 2) → Fin N}
    (hown : OwnPred R ℓ (xs k) (chs k)) :
    ∀ l ∈ ownGuard ℓ k, ¬ litHolds R (blockAssign dflt xs chs) l :=
  ownGuard_all_false hown (blockAssign_wVar dflt xs chs k)
    (fun i hi => blockAssign_chain dflt xs chs k i hi)

private theorem exists_lit_elim_append {N : ℕ} {R : Fin N → Fin N → Prop} {a : ℕ → Fin N}
    {g rest : List Literal} (hex : ∃ l ∈ g ++ rest, litHolds R a l)
    (hg : ∀ l ∈ g, ¬ litHolds R a l) :
    ∃ l ∈ rest, litHolds R a l := by
  rcases hex with ⟨l, hl, hok⟩
  rcases List.mem_append.1 hl with hlg | hlr
  · exact False.elim (hg l hlg hok)
  · exact ⟨l, hlr, hok⟩

private theorem ownGuard_of_all_false {N ℓ k : ℕ} {R : Fin N → Fin N → Prop} {a : ℕ → Fin N}
    (h : ∀ l ∈ ownGuard ℓ k, ¬ litHolds R a l) :
    OwnPred R ℓ (a (blk ℓ k)) (fun i => a (blk ℓ k + 1 + i.1)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h1 := h (litR false (blk ℓ k) (blk ℓ k)) (by unfold ownGuard; simp)
    rw [litHolds_litR_false, not_not] at h1; exact h1
  · have h1 := h (litR false (blk ℓ k) (blk ℓ k + 1)) (by unfold ownGuard; simp)
    rw [litHolds_litR_false, not_not] at h1
    simpa only [Nat.add_zero] using h1
  · intro ⟨i, hi⟩
    have h1 := h (litR true (blk ℓ k + 1 + i) (blk ℓ k + 1 + i)) (by
      unfold ownGuard
      exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map.2 ⟨i, List.mem_range.2 hi, rfl⟩)))
    rwa [litHolds_litR_true] at h1
  · intro i hi
    have h1 := h (litR false (blk ℓ k + 1 + i) (blk ℓ k + 1 + i + 1)) (by
      unfold ownGuard
      exact List.mem_append_right _ (List.mem_map.2 ⟨i, List.mem_range.2 hi, rfl⟩))
    rw [litHolds_litR_false, not_not] at h1
    simpa only [Nat.add_assoc] using h1

private theorem phi_aux_closed {N : ℕ} {R : Fin N → Fin N → Prop} {ℓ : ℕ}
    (hAux : FrameSat R (phiAuxClauses ℓ)) {u v : Fin N} (hu : ¬ R u u) (huv : R u v) :
    ¬ R v v := by
  let a : ℕ → Fin N := fun k => if k = 0 then u else v
  have h := hAux a [litR true 0 0, litR false 0 1, litR false 1 1] (by unfold phiAuxClauses; simp)
  rcases h with ⟨l, hl, hok⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl | rfl
  · rw [litHolds_litR_true] at hok; exact False.elim (hu hok)
  · rw [litHolds_litR_false] at hok; exact False.elim (hok huv)
  · rwa [litHolds_litR_false] at hok

private theorem phi_aux_func {N : ℕ} {R : Fin N → Fin N → Prop} {ℓ : ℕ}
    (hAux : FrameSat R (phiAuxClauses ℓ)) {u v₁ v₂ : Fin N}
    (hu : ¬ R u u) (h1 : R u v₁) (h2 : R u v₂) : v₁ = v₂ := by
  let a : ℕ → Fin N := fun k => if k = 0 then u else if k = 1 then v₁ else v₂
  have h := hAux a [litR true 0 0, litR false 0 1, litR false 0 2, litEq true 1 2]
    (by unfold phiAuxClauses; simp)
  rcases h with ⟨l, hl, hok⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl | rfl | rfl
  · rw [litHolds_litR_true] at hok; exact False.elim (hu hok)
  · rw [litHolds_litR_false] at hok; exact False.elim (hok h1)
  · rw [litHolds_litR_false] at hok; exact False.elim (hok h2)
  · rwa [litHolds_litEq_true] at hok

private theorem phi_aux_inj {N : ℕ} {R : Fin N → Fin N → Prop} {ℓ : ℕ}
    (hAux : FrameSat R (phiAuxClauses ℓ)) {u₁ u₂ v : Fin N}
    (hu1 : ¬ R u₁ u₁) (hu2 : ¬ R u₂ u₂) (h1 : R u₁ v) (h2 : R u₂ v) : u₁ = u₂ := by
  let a : ℕ → Fin N := fun k => if k = 0 then u₁ else if k = 1 then u₂ else v
  have h := hAux a [litR true 0 0, litR true 1 1, litR false 0 2, litR false 1 2, litEq true 0 1]
    (by unfold phiAuxClauses; simp)
  rcases h with ⟨l, hl, hok⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl | rfl | rfl | rfl
  · rw [litHolds_litR_true] at hok; exact False.elim (hu1 hok)
  · rw [litHolds_litR_true] at hok; exact False.elim (hu2 hok)
  · rw [litHolds_litR_false] at hok; exact False.elim (hok h1)
  · rw [litHolds_litR_false] at hok; exact False.elim (hok h2)
  · rwa [litHolds_litEq_true] at hok

private theorem phi_aux_no_long_path {N : ℕ} {R : Fin N → Fin N → Prop} {ℓ : ℕ}
    (hAux : FrameSat R (phiAuxClauses ℓ)) (p : Fin (ℓ + 3) → Fin N)
    (haux : ∀ i, ¬ R (p i) (p i))
    (hedge : ∀ (i : ℕ) (hi : i < ℓ + 2), R (p ⟨i, by omega⟩) (p ⟨i + 1, by omega⟩)) :
    False := by
  let a : ℕ → Fin N := fun k => if h : k < ℓ + 3 then p ⟨k, h⟩ else p ⟨0, by omega⟩
  have hcl : ((List.range (ℓ + 3)).map (fun i => litR true i i) ++
      (List.range (ℓ + 2)).map (fun i => litR false i (i + 1))) ∈ phiAuxClauses ℓ := by
    unfold phiAuxClauses; simp
  rcases hAux a _ hcl with ⟨l, hl, hok⟩
  rcases List.mem_append.1 hl with hl1 | hl2
  · rcases List.mem_map.1 hl1 with ⟨i, hi, rfl⟩
    rw [List.mem_range] at hi
    rw [litHolds_litR_true] at hok
    simp only [a, hi, ↓reduceDIte] at hok
    exact haux ⟨i, hi⟩ hok
  · rcases List.mem_map.1 hl2 with ⟨i, hi, rfl⟩
    rw [List.mem_range] at hi
    have hi1 : i < ℓ + 3 := by omega
    have hi2 : i + 1 < ℓ + 3 := by omega
    rw [litHolds_litR_false] at hok
    simp only [a, hi1, hi2, ↓reduceDIte] at hok
    exact hok (hedge i hi)

private theorem phi_extract_groups {N : ℕ} {R : Fin N → Fin N → Prop} {D : Domino}
    (hSat : FrameSat R (phiOfDomino D)) :
    FrameSat R (phiAuxClauses D.1) ∧
    FrameSat R (phiOwnerClauses D.1) ∧
    FrameSat R (phiColorExClauses D.1) ∧
    FrameSat R (phiColorUniqClauses D.1) ∧
    FrameSat R (phiEdgeRootClauses D.1) ∧
    FrameSat R (phiHorizClauses D) ∧
    FrameSat R (phiVertClauses D) ∧
    FrameSat R (phiDegInterClauses D.1) ∧
    FrameSat R (phiLtClauses D.1) := by
  unfold phiOfDomino at hSat
  have h1 := frameSat_append_left hSat; have h9 := frameSat_append_right hSat
  have h2 := frameSat_append_left h1; have h8 := frameSat_append_right h1
  have h3 := frameSat_append_left h2; have h7 := frameSat_append_right h2
  have h4 := frameSat_append_left h3; have h6 := frameSat_append_right h3
  have h5 := frameSat_append_left h4; have h5r := frameSat_append_right h4
  have h6' := frameSat_append_left h5; have h4r := frameSat_append_right h5
  have h7' := frameSat_append_left h6'; have h3r := frameSat_append_right h6'
  have h8' := frameSat_append_left h7'; have h2r := frameSat_append_right h7'
  exact ⟨h8', h2r, h3r, h4r, h5r, h6, h7, h8, h9⟩

private theorem phi_owner_z0_eq {N : ℕ} {R : Fin N → Fin N → Prop} {ℓ : ℕ}
    (hOwner : FrameSat R (phiOwnerClauses ℓ)) {x : Fin N} {ch₁ ch₂ : Fin (ℓ + 2) → Fin N}
    (h1 : OwnPred R ℓ x ch₁) (h2 : OwnPred R ℓ x ch₂) :
    ch₁ ⟨0, by omega⟩ = ch₂ ⟨0, by omega⟩ := by
  let xs : ℕ → Fin N := fun _ => x
  let chs : ℕ → Fin (ℓ + 2) → Fin N := fun k => if k = 0 then ch₁ else ch₂
  let a := blockAssign x xs chs
  have hcl : ownGuard ℓ 0 ++ ownGuard ℓ 1 ++
      [litEq false (wVar ℓ 0) (wVar ℓ 1), litEq true (z0Var ℓ 0) (z0Var ℓ 1)] ∈ phiOwnerClauses ℓ := by
    unfold phiOwnerClauses; simp
  have hex := exists_lit_elim_append (hOwner a _ hcl) (fun l hl => by
    rcases List.mem_append.1 hl with h0 | h1'
    · exact ownGuard_all_false_blockAssign (k := 0) (by simpa [xs, chs] using h1) l h0
    · exact ownGuard_all_false_blockAssign (k := 1) (by simpa [xs, chs] using h2) l h1')
  rcases hex with ⟨l, hl, hok⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl
  · rw [litHolds_litEq_false] at hok
    simp only [a, blockAssign_wVar, xs] at hok; exact False.elim (hok rfl)
  · rw [litHolds_litEq_true] at hok
    simpa [a, blockAssign_z0Var, chs] using hok

private theorem phi_owner_inj_z0 {N : ℕ} {R : Fin N → Fin N → Prop} {ℓ : ℕ}
    (hOwner : FrameSat R (phiOwnerClauses ℓ)) {x₁ x₂ : Fin N} {ch₁ ch₂ : Fin (ℓ + 2) → Fin N}
    (h1 : OwnPred R ℓ x₁ ch₁) (h2 : OwnPred R ℓ x₂ ch₂)
    (hz : ch₁ ⟨0, by omega⟩ = ch₂ ⟨0, by omega⟩) : x₁ = x₂ := by
  let xs : ℕ → Fin N := fun k => if k = 0 then x₁ else x₂
  let chs : ℕ → Fin (ℓ + 2) → Fin N := fun k => if k = 0 then ch₁ else ch₂
  let a := blockAssign x₁ xs chs
  have hcl : ownGuard ℓ 0 ++ ownGuard ℓ 1 ++
      [litEq false (z0Var ℓ 0) (z0Var ℓ 1), litEq true (wVar ℓ 0) (wVar ℓ 1)] ∈ phiOwnerClauses ℓ := by
    unfold phiOwnerClauses; simp
  have hex := exists_lit_elim_append (hOwner a _ hcl) (fun l hl => by
    rcases List.mem_append.1 hl with h0 | h1'
    · exact ownGuard_all_false_blockAssign (k := 0) (by simpa [xs, chs] using h1) l h0
    · exact ownGuard_all_false_blockAssign (k := 1) (by simpa [xs, chs] using h2) l h1')
  rcases hex with ⟨l, hl, hok⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl
  · rw [litHolds_litEq_false] at hok
    simp only [a, blockAssign_z0Var, chs] at hok; exact False.elim (hok hz)
  · rw [litHolds_litEq_true] at hok
    simpa [a, blockAssign_wVar, xs] using hok

private theorem phi_owner_chain_eq {N : ℕ} {R : Fin N → Fin N → Prop} {ℓ : ℕ}
    (hAux : FrameSat R (phiAuxClauses ℓ)) (hOwner : FrameSat R (phiOwnerClauses ℓ))
    {x : Fin N} {ch₁ ch₂ : Fin (ℓ + 2) → Fin N}
    (h1 : OwnPred R ℓ x ch₁) (h2 : OwnPred R ℓ x ch₂) : ch₁ = ch₂ := by
  have hz0 := phi_owner_z0_eq hOwner h1 h2
  funext ⟨i, hi⟩
  induction i with
  | zero => exact hz0
  | succ i ih =>
      have hprev := ih (by omega)
      have he1 := h1.2.2.2 i (by omega)
      have he2 := h2.2.2.2 i (by omega)
      rw [← hprev] at he2
      exact phi_aux_func hAux (h1.2.2.1 ⟨i, by omega⟩) he1 he2

private theorem phi_owner_chains_disjoint {N : ℕ} {R : Fin N → Fin N → Prop} {ℓ : ℕ}
    (hAux : FrameSat R (phiAuxClauses ℓ)) (hOwner : FrameSat R (phiOwnerClauses ℓ))
    {x₁ x₂ : Fin N} {ch₁ ch₂ : Fin (ℓ + 2) → Fin N}
    (h1 : OwnPred R ℓ x₁ ch₁) (h2 : OwnPred R ℓ x₂ ch₂)
    {i j : Fin (ℓ + 2)} (heq : ch₁ i = ch₂ j) : x₁ = x₂ ∧ i = j := by
  have hno_lt : ∀ (xa xb : Fin N) (cha chb : Fin (ℓ + 2) → Fin N),
      OwnPred R ℓ xa cha → OwnPred R ℓ xb chb →
      ∀ (ia ib : Fin (ℓ + 2)), cha ia = chb ib → ia.1 < ib.1 → False := by
    intro xa xb cha chb ha hb ia ib hce hlt
    let p : Fin (ℓ + 3) → Fin N := fun k =>
      if h : k.1 ≤ ib.1 then chb ⟨k.1, by omega⟩
      else cha ⟨ia.1 + (k.1 - ib.1), by omega⟩
    refine phi_aux_no_long_path hAux p ?_ ?_
    · intro k
      dsimp only [p]
      split_ifs
      · exact hb.2.2.1 _
      · exact ha.2.2.1 _
    · intro k hk
      dsimp only [p]
      by_cases h1k : k + 1 ≤ ib.1
      · have h0k : k ≤ ib.1 := by omega
        simp only [h0k, h1k, ↓reduceDIte]
        exact hb.2.2.2 k (by omega)
      · by_cases h0k : k ≤ ib.1
        · have hkeq : k = ib.1 := by omega
          simp only [h0k, h1k, ↓reduceDIte]
          have h1s : (⟨k, by omega⟩ : Fin (ℓ + 2)) = ib := Fin.ext hkeq
          have h2s : (⟨ia.1 + (k + 1 - ib.1), by omega⟩ : Fin (ℓ + 2)) = ⟨ia.1 + 1, by omega⟩ :=
            Fin.ext (by dsimp only; omega)
          rw [h1s, ← hce, h2s]
          exact ha.2.2.2 ia.1 (by omega)
        · simp only [h0k, h1k, ↓reduceDIte]
          have h3s : (⟨ia.1 + (k + 1 - ib.1), by omega⟩ : Fin (ℓ + 2)) =
              ⟨ia.1 + (k - ib.1) + 1, by omega⟩ := Fin.ext (by dsimp only; omega)
          rw [h3s]
          exact ha.2.2.2 (ia.1 + (k - ib.1)) (by omega)
  have hij_eq : i = j := by
    by_cases hlt : i.1 < j.1
    · exact False.elim (hno_lt x₁ x₂ ch₁ ch₂ h1 h2 i j heq hlt)
    · by_cases hgt : j.1 < i.1
      · exact False.elim (hno_lt x₂ x₁ ch₂ ch₁ h2 h1 j i heq.symm hgt)
      · exact Fin.ext (by omega)
  subst hij_eq
  have hz0 : ∀ (k : ℕ) (hk : k < ℓ + 2), ch₁ ⟨k, hk⟩ = ch₂ ⟨k, hk⟩ → ch₁ ⟨0, by omega⟩ = ch₂ ⟨0, by omega⟩ := by
    intro k
    induction k with
    | zero => intro _ h; exact h
    | succ k ih =>
        intro hk heqk
        have heq_prev : ch₁ ⟨k, by omega⟩ = ch₂ ⟨k, by omega⟩ := by
          have e1 := h1.2.2.2 k (by omega)
          have e2 := h2.2.2.2 k (by omega)
          rw [← heqk] at e2
          exact phi_aux_inj hAux (h1.2.2.1 ⟨k, by omega⟩) (h2.2.2.1 ⟨k, by omega⟩) e1 e2
        exact ih (by omega) heq_prev
  exact ⟨phi_owner_inj_z0 hOwner h1 h2 (hz0 i.1 i.2 heq), rfl⟩

private theorem phi_edge_target_G {N : ℕ} {R : Fin N → Fin N → Prop} {ℓ : ℕ}
    (hER : FrameSat R (phiEdgeRootClauses ℓ)) {x y : Fin N} {chx chy : Fin (ℓ + 2) → Fin N}
    (hx : OwnPred R ℓ x chx) (hy : OwnPred R ℓ y chy) (hxy : R x y) (hne : x ≠ y) :
    ∃ (c : ℕ) (hc : c < ℓ), R y (chy ⟨c + 1, by omega⟩) := by
  let xs : ℕ → Fin N := fun k => if k = 0 then x else y
  let chs : ℕ → Fin (ℓ + 2) → Fin N := fun k => if k = 0 then chx else chy
  let a := blockAssign x xs chs
  have hcl : ownGuard ℓ 0 ++ ownGuard ℓ 1 ++
      [litR false (wVar ℓ 0) (wVar ℓ 1), litEq true (wVar ℓ 0) (wVar ℓ 1)] ++
      (List.range ℓ).map (fun c => litR true (wVar ℓ 1) (colVar ℓ 1 c)) ∈ phiEdgeRootClauses ℓ := by
    unfold phiEdgeRootClauses; simp
  have hex := hER a _ hcl
  rw [List.append_assoc] at hex
  have hex1 := exists_lit_elim_append hex (fun l hl => by
    rcases List.mem_append.1 hl with h0 | h1'
    · exact ownGuard_all_false_blockAssign (k := 0) (by simpa [xs, chs] using hx) l h0
    · exact ownGuard_all_false_blockAssign (k := 1) (by simpa [xs, chs] using hy) l h1')
  rcases hex1 with ⟨l, hl, hok⟩
  rcases List.mem_append.1 hl with hl1 | hl2
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hl1
    rcases hl1 with rfl | rfl
    · rw [litHolds_litR_false] at hok; simp only [a, blockAssign_wVar, xs] at hok; exact False.elim (hok hxy)
    · rw [litHolds_litEq_true] at hok; simp only [a, blockAssign_wVar, xs] at hok; exact False.elim (hne hok)
  · rcases List.mem_map.1 hl2 with ⟨c, hc, rfl⟩
    rw [List.mem_range] at hc
    rw [litHolds_litR_true] at hok
    simp only [a, blockAssign_wVar, blockAssign_colVar _ _ _ 1 c hc, xs, chs] at hok
    exact ⟨c, hc, hok⟩

private theorem phi_B_trans {N : ℕ} {R : Fin N → Fin N → Prop} {ℓ : ℕ}
    (hER : FrameSat R (phiEdgeRootClauses ℓ)) {x y z : Fin N} {chx chy chz : Fin (ℓ + 2) → Fin N}
    (hx : OwnPred R ℓ x chx) (hy : OwnPred R ℓ y chy) (hz : OwnPred R ℓ z chz)
    (hxB : ∀ (c : ℕ) (hc : c < ℓ), ¬ R x (chx ⟨c + 1, by omega⟩)) (hxy : R x y) (hyz : R y z) : R x z := by
  let xs : ℕ → Fin N := fun k => if k = 0 then x else if k = 1 then y else z
  let chs : ℕ → Fin (ℓ + 2) → Fin N := fun k => if k = 0 then chx else if k = 1 then chy else chz
  let a := blockAssign x xs chs
  have hcl : ownGuard ℓ 0 ++ ownGuard ℓ 1 ++ ownGuard ℓ 2 ++
      (List.range ℓ).map (fun c => litR true (wVar ℓ 0) (colVar ℓ 0 c)) ++
      [litR false (wVar ℓ 0) (wVar ℓ 1), litR false (wVar ℓ 1) (wVar ℓ 2),
       litR true (wVar ℓ 0) (wVar ℓ 2)] ∈ phiEdgeRootClauses ℓ := by
    unfold phiEdgeRootClauses; simp
  have hex := hER a _ hcl
  rw [List.append_assoc] at hex
  have hex1 := exists_lit_elim_append hex (fun l hl => by
    rcases List.mem_append.1 hl with h01 | h2'
    · rcases List.mem_append.1 h01 with h0 | h1'
      · exact ownGuard_all_false_blockAssign (k := 0) (by simpa [xs, chs] using hx) l h0
      · exact ownGuard_all_false_blockAssign (k := 1) (by simpa [xs, chs] using hy) l h1'
    · exact ownGuard_all_false_blockAssign (k := 2) (by simpa [xs, chs] using hz) l h2')
  rcases hex1 with ⟨l, hl, hok⟩
  rcases List.mem_append.1 hl with hl1 | hl2
  · rcases List.mem_map.1 hl1 with ⟨c, hc, rfl⟩
    rw [List.mem_range] at hc
    rw [litHolds_litR_true] at hok
    simp only [a, blockAssign_wVar, blockAssign_colVar _ _ _ 0 c hc, xs, chs] at hok
    exact False.elim (hxB c hc hok)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hl2
    rcases hl2 with rfl | rfl | rfl
    · rw [litHolds_litR_false] at hok; simp only [a, blockAssign_wVar, xs] at hok; exact False.elim (hok hxy)
    · rw [litHolds_litR_false] at hok; simp only [a, blockAssign_wVar, xs] at hok; exact False.elim (hok hyz)
    · rw [litHolds_litR_true] at hok; simpa [a, blockAssign_wVar, xs] using hok

private theorem phi_color_exists {N : ℕ} {R : Fin N → Fin N → Prop} {ℓ : ℕ}
    (hCE : FrameSat R (phiColorExClauses ℓ)) {x y : Fin N} {chx chy : Fin (ℓ + 2) → Fin N}
    (hx : OwnPred R ℓ x chx) (hy : OwnPred R ℓ y chy)
    {ca cb : ℕ} (hca : ca < ℓ) (hcb : cb < ℓ)
    (hxa : R x (chx ⟨ca + 1, by omega⟩)) (hyb : R y (chy ⟨cb + 1, by omega⟩)) :
    ∃ (c : ℕ) (hc : c < ℓ), R x (chy ⟨c + 1, by omega⟩) := by
  let xs : ℕ → Fin N := fun k => if k = 0 then x else y
  let chs : ℕ → Fin (ℓ + 2) → Fin N := fun k => if k = 0 then chx else chy
  let a := blockAssign x xs chs
  have hcl : ownGuard ℓ 0 ++ ownGuard ℓ 1 ++
      [litR false (wVar ℓ 0) (colVar ℓ 0 ca), litR false (wVar ℓ 1) (colVar ℓ 1 cb)] ++
      (List.range ℓ).map (fun c => litR true (wVar ℓ 0) (colVar ℓ 1 c)) ∈ phiColorExClauses ℓ := by
    unfold phiColorExClauses
    rw [List.mem_flatten]
    refine ⟨_, List.mem_map.2 ⟨ca, List.mem_range.2 hca, rfl⟩,
      List.mem_map.2 ⟨cb, List.mem_range.2 hcb, rfl⟩⟩
  have hex := hCE a _ hcl
  rw [List.append_assoc] at hex
  have hex1 := exists_lit_elim_append hex (fun l hl => by
    rcases List.mem_append.1 hl with h0 | h1'
    · exact ownGuard_all_false_blockAssign (k := 0) (by simpa [xs, chs] using hx) l h0
    · exact ownGuard_all_false_blockAssign (k := 1) (by simpa [xs, chs] using hy) l h1')
  rcases hex1 with ⟨l, hl, hok⟩
  rcases List.mem_append.1 hl with hl1 | hl2
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hl1
    rcases hl1 with rfl | rfl
    · rw [litHolds_litR_false] at hok
      simp only [a, blockAssign_wVar, blockAssign_colVar _ _ _ 0 ca hca, xs, chs] at hok
      exact False.elim (hok hxa)
    · rw [litHolds_litR_false] at hok
      simp only [a, blockAssign_wVar, blockAssign_colVar _ _ _ 1 cb hcb, xs, chs] at hok
      exact False.elim (hok hyb)
  · rcases List.mem_map.1 hl2 with ⟨c, hc, rfl⟩
    rw [List.mem_range] at hc
    rw [litHolds_litR_true] at hok
    simp only [a, blockAssign_wVar, blockAssign_colVar _ _ _ 1 c hc, xs, chs] at hok
    exact ⟨c, hc, hok⟩

private theorem phi_color_unique {N : ℕ} {R : Fin N → Fin N → Prop} {ℓ : ℕ}
    (hCU : FrameSat R (phiColorUniqClauses ℓ)) {x y : Fin N} {chx chy : Fin (ℓ + 2) → Fin N}
    (hx : OwnPred R ℓ x chx) (hy : OwnPred R ℓ y chy)
    {c₁ c₂ : ℕ} (hc1 : c₁ < ℓ) (hc2 : c₂ < ℓ)
    (h1 : R x (chy ⟨c₁ + 1, by omega⟩)) (h2 : R x (chy ⟨c₂ + 1, by omega⟩)) : c₁ = c₂ := by
  have hno_lt : ∀ (a b : ℕ) (ha : a < ℓ) (hb : b < ℓ), a < b →
      R x (chy ⟨a + 1, by omega⟩) → R x (chy ⟨b + 1, by omega⟩) → False := by
    intro ca cb hca hcb hlt ha hb
    let xs : ℕ → Fin N := fun k => if k = 0 then x else y
    let chs : ℕ → Fin (ℓ + 2) → Fin N := fun k => if k = 0 then chx else chy
    let asn := blockAssign x xs chs
    have hcl : ownGuard ℓ 0 ++ ownGuard ℓ 1 ++
        [litR false (wVar ℓ 0) (colVar ℓ 1 ca), litR false (wVar ℓ 0) (colVar ℓ 1 cb)] ∈
        phiColorUniqClauses ℓ := by
      unfold phiColorUniqClauses
      rw [List.mem_flatten]
      refine ⟨_, List.mem_map.2 ⟨ca, List.mem_range.2 hca, rfl⟩,
        List.mem_map.2 ⟨cb, List.mem_filter.2 ⟨List.mem_range.2 hcb, decide_eq_true hlt⟩, rfl⟩⟩
    have hex := exists_lit_elim_append (hCU asn _ hcl) (fun l hl => by
      rcases List.mem_append.1 hl with h0 | h1'
      · exact ownGuard_all_false_blockAssign (k := 0) (by simpa [xs, chs] using hx) l h0
      · exact ownGuard_all_false_blockAssign (k := 1) (by simpa [xs, chs] using hy) l h1')
    rcases hex with ⟨l, hl, hok⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl
    · rw [litHolds_litR_false] at hok
      simp only [asn, blockAssign_wVar, blockAssign_colVar _ _ _ 1 ca hca, xs, chs] at hok
      exact hok ha
    · rw [litHolds_litR_false] at hok
      simp only [asn, blockAssign_wVar, blockAssign_colVar _ _ _ 1 cb hcb, xs, chs] at hok
      exact hok hb
  by_cases hlt : c₁ < c₂
  · exact False.elim (hno_lt c₁ c₂ hc1 hc2 hlt h1 h2)
  · by_cases hgt : c₂ < c₁
    · exact False.elim (hno_lt c₂ c₁ hc2 hc1 hgt h2 h1)
    · omega

private theorem phi_horiz_valid {N : ℕ} {R : Fin N → Fin N → Prop} {D : Domino}
    (hH : FrameSat R (phiHorizClauses D)) {x y z : Fin N} {chx chy chz : Fin (D.1 + 2) → Fin N}
    (hx : OwnPred R D.1 x chx) (hy : OwnPred R D.1 y chy) (hz : OwnPred R D.1 z chz)
    (hxy : R x y) (hne : x ≠ y)
    {c₁ c₂ : ℕ} (hc1 : c₁ < D.1) (hc2 : c₂ < D.1)
    (h1 : R x (chz ⟨c₁ + 1, by omega⟩))
    (h2 : R y (chz ⟨c₂ + 1, by omega⟩)) : (c₁, c₂) ∈ D.2.1 := by
  by_contra hnot
  let xs : ℕ → Fin N := fun k => if k = 0 then x else if k = 1 then y else z
  let chs : ℕ → Fin (D.1 + 2) → Fin N := fun k => if k = 0 then chx else if k = 1 then chy else chz
  let a := blockAssign x xs chs
  have hcl : ownGuard D.1 0 ++ ownGuard D.1 1 ++ ownGuard D.1 2 ++
      [litR false (wVar D.1 0) (wVar D.1 1), litEq true (wVar D.1 0) (wVar D.1 1),
       litR false (wVar D.1 0) (colVar D.1 2 c₁), litR false (wVar D.1 1) (colVar D.1 2 c₂)] ∈
      phiHorizClauses D := by
    unfold phiHorizClauses
    rw [List.mem_flatten]
    refine ⟨_, List.mem_map.2 ⟨c₁, List.mem_range.2 hc1, rfl⟩,
      List.mem_map.2 ⟨c₂, List.mem_filter.2 ⟨List.mem_range.2 hc2, by simp [hnot]⟩, rfl⟩⟩
  have hex := exists_lit_elim_append (hH a _ hcl) (fun l hl => by
    rcases List.mem_append.1 hl with h01 | h2'
    · rcases List.mem_append.1 h01 with h0 | h1'
      · exact ownGuard_all_false_blockAssign (k := 0) (by simpa [xs, chs] using hx) l h0
      · exact ownGuard_all_false_blockAssign (k := 1) (by simpa [xs, chs] using hy) l h1'
    · exact ownGuard_all_false_blockAssign (k := 2) (by simpa [xs, chs] using hz) l h2')
  rcases hex with ⟨l, hl, hok⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl | rfl | rfl
  · rw [litHolds_litR_false] at hok; simp only [a, blockAssign_wVar, xs] at hok; exact hok hxy
  · rw [litHolds_litEq_true] at hok; simp only [a, blockAssign_wVar, xs] at hok; exact hne hok
  · rw [litHolds_litR_false] at hok
    simp only [a, blockAssign_wVar, blockAssign_colVar _ _ _ 2 c₁ hc1, xs, chs] at hok
    exact hok h1
  · rw [litHolds_litR_false] at hok
    simp only [a, blockAssign_wVar, blockAssign_colVar _ _ _ 2 c₂ hc2, xs, chs] at hok
    exact hok h2

private theorem phi_vert_valid {N : ℕ} {R : Fin N → Fin N → Prop} {D : Domino}
    (hV : FrameSat R (phiVertClauses D)) {x y z : Fin N} {chx chy chz : Fin (D.1 + 2) → Fin N}
    (hx : OwnPred R D.1 x chx) (hy : OwnPred R D.1 y chy) (hz : OwnPred R D.1 z chz)
    (hyz : R y z) (hne : y ≠ z)
    {c₁ c₂ : ℕ} (hc1 : c₁ < D.1) (hc2 : c₂ < D.1)
    (h1 : R x (chy ⟨c₁ + 1, by omega⟩))
    (h2 : R x (chz ⟨c₂ + 1, by omega⟩)) : (c₁, c₂) ∈ D.2.2 := by
  by_contra hnot
  let xs : ℕ → Fin N := fun k => if k = 0 then x else if k = 1 then y else z
  let chs : ℕ → Fin (D.1 + 2) → Fin N := fun k => if k = 0 then chx else if k = 1 then chy else chz
  let a := blockAssign x xs chs
  have hcl : ownGuard D.1 0 ++ ownGuard D.1 1 ++ ownGuard D.1 2 ++
      [litR false (wVar D.1 1) (wVar D.1 2), litEq true (wVar D.1 1) (wVar D.1 2),
       litR false (wVar D.1 0) (colVar D.1 1 c₁), litR false (wVar D.1 0) (colVar D.1 2 c₂)] ∈
      phiVertClauses D := by
    unfold phiVertClauses
    rw [List.mem_flatten]
    refine ⟨_, List.mem_map.2 ⟨c₁, List.mem_range.2 hc1, rfl⟩,
      List.mem_map.2 ⟨c₂, List.mem_filter.2 ⟨List.mem_range.2 hc2, by simp [hnot]⟩, rfl⟩⟩
  have hex := exists_lit_elim_append (hV a _ hcl) (fun l hl => by
    rcases List.mem_append.1 hl with h01 | h2'
    · rcases List.mem_append.1 h01 with h0 | h1'
      · exact ownGuard_all_false_blockAssign (k := 0) (by simpa [xs, chs] using hx) l h0
      · exact ownGuard_all_false_blockAssign (k := 1) (by simpa [xs, chs] using hy) l h1'
    · exact ownGuard_all_false_blockAssign (k := 2) (by simpa [xs, chs] using hz) l h2')
  rcases hex with ⟨l, hl, hok⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl | rfl | rfl
  · rw [litHolds_litR_false] at hok; simp only [a, blockAssign_wVar, xs] at hok; exact hok hyz
  · rw [litHolds_litEq_true] at hok; simp only [a, blockAssign_wVar, xs] at hok; exact hne hok
  · rw [litHolds_litR_false] at hok
    simp only [a, blockAssign_wVar, blockAssign_colVar _ _ _ 1 c₁ hc1, xs, chs] at hok
    exact hok h1
  · rw [litHolds_litR_false] at hok
    simp only [a, blockAssign_wVar, blockAssign_colVar _ _ _ 2 c₂ hc2, xs, chs] at hok
    exact hok h2

private theorem phi_G_deg2 {N : ℕ} {R : Fin N → Fin N → Prop} {ℓ : ℕ}
    (hDI : FrameSat R (phiDegInterClauses ℓ))
    {x y₁ y₂ y₃ : Fin N} {chx ch1 ch2 ch3 : Fin (ℓ + 2) → Fin N}
    (hx : OwnPred R ℓ x chx) (h1 : OwnPred R ℓ y₁ ch1)
    (h2 : OwnPred R ℓ y₂ ch2) (h3 : OwnPred R ℓ y₃ ch3)
    {ca : ℕ} (hca : ca < ℓ) (hxa : R x (chx ⟨ca + 1, by omega⟩))
    (e1 : R x y₁) (n1 : x ≠ y₁) (e2 : R x y₂) (n2 : x ≠ y₂) (e3 : R x y₃) (n3 : x ≠ y₃) :
    y₁ = y₂ ∨ y₁ = y₃ ∨ y₂ = y₃ := by
  let xs : ℕ → Fin N := fun k => if k = 0 then x else if k = 1 then y₁ else if k = 2 then y₂ else y₃
  let chs : ℕ → Fin (ℓ + 2) → Fin N :=
    fun k => if k = 0 then chx else if k = 1 then ch1 else if k = 2 then ch2 else ch3
  let a := blockAssign x xs chs
  have hcl : ownGuard ℓ 0 ++ ownGuard ℓ 1 ++ ownGuard ℓ 2 ++ ownGuard ℓ 3 ++
      [litR false (wVar ℓ 0) (colVar ℓ 0 ca),
       litR false (wVar ℓ 0) (wVar ℓ 1), litEq true (wVar ℓ 0) (wVar ℓ 1),
       litR false (wVar ℓ 0) (wVar ℓ 2), litEq true (wVar ℓ 0) (wVar ℓ 2),
       litR false (wVar ℓ 0) (wVar ℓ 3), litEq true (wVar ℓ 0) (wVar ℓ 3),
       litEq true (wVar ℓ 1) (wVar ℓ 2), litEq true (wVar ℓ 1) (wVar ℓ 3),
       litEq true (wVar ℓ 2) (wVar ℓ 3)] ∈ phiDegInterClauses ℓ := by
    unfold phiDegInterClauses
    exact List.mem_append_left _ (List.mem_map.2 ⟨ca, List.mem_range.2 hca, rfl⟩)
  have hex := exists_lit_elim_append (hDI a _ hcl) (fun l hl => by
    rcases List.mem_append.1 hl with h012 | h3'
    · rcases List.mem_append.1 h012 with h01 | h2'
      · rcases List.mem_append.1 h01 with h0 | h1'
        · exact ownGuard_all_false_blockAssign (k := 0) (by simpa [xs, chs] using hx) l h0
        · exact ownGuard_all_false_blockAssign (k := 1) (by simpa [xs, chs] using h1) l h1'
      · exact ownGuard_all_false_blockAssign (k := 2) (by simpa [xs, chs] using h2) l h2'
    · exact ownGuard_all_false_blockAssign (k := 3) (by simpa [xs, chs] using h3) l h3')
  rcases hex with ⟨l, hl, hok⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [litHolds_litR_false] at hok
    simp only [a, blockAssign_wVar, blockAssign_colVar _ _ _ 0 ca hca, xs, chs] at hok
    exact False.elim (hok hxa)
  · rw [litHolds_litR_false] at hok; simp only [a, blockAssign_wVar, xs] at hok; exact False.elim (hok e1)
  · rw [litHolds_litEq_true] at hok; simp only [a, blockAssign_wVar, xs] at hok; exact False.elim (n1 hok)
  · rw [litHolds_litR_false] at hok; simp only [a, blockAssign_wVar, xs] at hok; exact False.elim (hok e2)
  · rw [litHolds_litEq_true] at hok; simp only [a, blockAssign_wVar, xs] at hok; exact False.elim (n2 hok)
  · rw [litHolds_litR_false] at hok; simp only [a, blockAssign_wVar, xs] at hok; exact False.elim (hok e3)
  · rw [litHolds_litEq_true] at hok; simp only [a, blockAssign_wVar, xs] at hok; exact False.elim (n3 hok)
  · rw [litHolds_litEq_true] at hok; left; simpa [a, blockAssign_wVar, xs] using hok
  · rw [litHolds_litEq_true] at hok; right; left; simpa [a, blockAssign_wVar, xs] using hok
  · rw [litHolds_litEq_true] at hok; right; right; simpa [a, blockAssign_wVar, xs] using hok

private theorem phi_G_inter {N : ℕ} {R : Fin N → Fin N → Prop} {ℓ : ℕ}
    (hDI : FrameSat R (phiDegInterClauses ℓ))
    {x y₁ y₂ z₁ z₂ w₁ w₂ : Fin N} {chx chy1 chy2 chz1 chz2 chw1 chw2 : Fin (ℓ + 2) → Fin N}
    (hx : OwnPred R ℓ x chx) (hy1 : OwnPred R ℓ y₁ chy1) (hy2 : OwnPred R ℓ y₂ chy2)
    (hz1 : OwnPred R ℓ z₁ chz1) (hz2 : OwnPred R ℓ z₂ chz2)
    (hw1 : OwnPred R ℓ w₁ chw1) (hw2 : OwnPred R ℓ w₂ chw2)
    {ca : ℕ} (hca : ca < ℓ) (hxa : R x (chx ⟨ca + 1, by omega⟩))
    (e01 : R x y₁) (n01 : x ≠ y₁) (e02 : R x y₂) (n02 : x ≠ y₂) (n12 : y₁ ≠ y₂)
    (e13 : R y₁ z₁) (n13 : y₁ ≠ z₁) (e14 : R y₁ z₂) (n14 : y₁ ≠ z₂) (n34 : z₁ ≠ z₂)
    (e25 : R y₂ w₁) (n25 : y₂ ≠ w₁) (e26 : R y₂ w₂) (n26 : y₂ ≠ w₂) (n56 : w₁ ≠ w₂) :
    z₁ = w₁ ∨ z₁ = w₂ ∨ z₂ = w₁ ∨ z₂ = w₂ := by
  let xs : ℕ → Fin N := fun k =>
    match k with | 0 => x | 1 => y₁ | 2 => y₂ | 3 => z₁ | 4 => z₂ | 5 => w₁ | _ => w₂
  let chs : ℕ → Fin (ℓ + 2) → Fin N := fun k =>
    match k with | 0 => chx | 1 => chy1 | 2 => chy2 | 3 => chz1 | 4 => chz2 | 5 => chw1 | _ => chw2
  let a := blockAssign x xs chs
  have hcl : ownGuard ℓ 0 ++ ownGuard ℓ 1 ++ ownGuard ℓ 2 ++ ownGuard ℓ 3 ++
      ownGuard ℓ 4 ++ ownGuard ℓ 5 ++ ownGuard ℓ 6 ++
      [litR false (wVar ℓ 0) (colVar ℓ 0 ca),
       litR false (wVar ℓ 0) (wVar ℓ 1), litEq true (wVar ℓ 0) (wVar ℓ 1),
       litR false (wVar ℓ 0) (wVar ℓ 2), litEq true (wVar ℓ 0) (wVar ℓ 2),
       litEq true (wVar ℓ 1) (wVar ℓ 2),
       litR false (wVar ℓ 1) (wVar ℓ 3), litEq true (wVar ℓ 1) (wVar ℓ 3),
       litR false (wVar ℓ 1) (wVar ℓ 4), litEq true (wVar ℓ 1) (wVar ℓ 4),
       litEq true (wVar ℓ 3) (wVar ℓ 4),
       litR false (wVar ℓ 2) (wVar ℓ 5), litEq true (wVar ℓ 2) (wVar ℓ 5),
       litR false (wVar ℓ 2) (wVar ℓ 6), litEq true (wVar ℓ 2) (wVar ℓ 6),
       litEq true (wVar ℓ 5) (wVar ℓ 6),
       litEq true (wVar ℓ 3) (wVar ℓ 5), litEq true (wVar ℓ 3) (wVar ℓ 6),
       litEq true (wVar ℓ 4) (wVar ℓ 5), litEq true (wVar ℓ 4) (wVar ℓ 6)] ∈ phiDegInterClauses ℓ := by
    unfold phiDegInterClauses
    exact List.mem_append_right _ (List.mem_map.2 ⟨ca, List.mem_range.2 hca, rfl⟩)
  have hex := exists_lit_elim_append (hDI a _ hcl) (fun l hl => by
    rcases List.mem_append.1 hl with h05 | h6'
    · rcases List.mem_append.1 h05 with h04 | h5'
      · rcases List.mem_append.1 h04 with h03 | h4'
        · rcases List.mem_append.1 h03 with h02 | h3'
          · rcases List.mem_append.1 h02 with h01 | h2'
            · rcases List.mem_append.1 h01 with h0 | h1'
              · exact ownGuard_all_false_blockAssign (k := 0) hx l h0
              · exact ownGuard_all_false_blockAssign (k := 1) hy1 l h1'
            · exact ownGuard_all_false_blockAssign (k := 2) hy2 l h2'
          · exact ownGuard_all_false_blockAssign (k := 3) hz1 l h3'
        · exact ownGuard_all_false_blockAssign (k := 4) hz2 l h4'
      · exact ownGuard_all_false_blockAssign (k := 5) hw1 l h5'
    · exact ownGuard_all_false_blockAssign (k := 6) hw2 l h6')
  rcases hex with ⟨l, hl, hok⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [litHolds_litR_false] at hok
    simp only [a, blockAssign_wVar, blockAssign_colVar _ _ _ 0 ca hca, xs, chs] at hok
    exact False.elim (hok hxa)
  · rw [litHolds_litR_false] at hok; simp only [a, blockAssign_wVar, xs] at hok; exact False.elim (hok e01)
  · rw [litHolds_litEq_true] at hok; simp only [a, blockAssign_wVar, xs] at hok; exact False.elim (n01 hok)
  · rw [litHolds_litR_false] at hok; simp only [a, blockAssign_wVar, xs] at hok; exact False.elim (hok e02)
  · rw [litHolds_litEq_true] at hok; simp only [a, blockAssign_wVar, xs] at hok; exact False.elim (n02 hok)
  · rw [litHolds_litEq_true] at hok; simp only [a, blockAssign_wVar, xs] at hok; exact False.elim (n12 hok)
  · rw [litHolds_litR_false] at hok; simp only [a, blockAssign_wVar, xs] at hok; exact False.elim (hok e13)
  · rw [litHolds_litEq_true] at hok; simp only [a, blockAssign_wVar, xs] at hok; exact False.elim (n13 hok)
  · rw [litHolds_litR_false] at hok; simp only [a, blockAssign_wVar, xs] at hok; exact False.elim (hok e14)
  · rw [litHolds_litEq_true] at hok; simp only [a, blockAssign_wVar, xs] at hok; exact False.elim (n14 hok)
  · rw [litHolds_litEq_true] at hok; simp only [a, blockAssign_wVar, xs] at hok; exact False.elim (n34 hok)
  · rw [litHolds_litR_false] at hok; simp only [a, blockAssign_wVar, xs] at hok; exact False.elim (hok e25)
  · rw [litHolds_litEq_true] at hok; simp only [a, blockAssign_wVar, xs] at hok; exact False.elim (n25 hok)
  · rw [litHolds_litR_false] at hok; simp only [a, blockAssign_wVar, xs] at hok; exact False.elim (hok e26)
  · rw [litHolds_litEq_true] at hok; simp only [a, blockAssign_wVar, xs] at hok; exact False.elim (n26 hok)
  · rw [litHolds_litEq_true] at hok; simp only [a, blockAssign_wVar, xs] at hok; exact False.elim (n56 hok)
  · rw [litHolds_litEq_true] at hok; left; simpa only [a, blockAssign_wVar, xs] using hok
  · rw [litHolds_litEq_true] at hok; right; left; simpa only [a, blockAssign_wVar, xs] using hok
  · rw [litHolds_litEq_true] at hok; right; right; left; simpa only [a, blockAssign_wVar, xs] using hok
  · rw [litHolds_litEq_true] at hok; right; right; right; simpa only [a, blockAssign_wVar, xs] using hok

private theorem phi_lt_irrefl {N : ℕ} {R : Fin N → Fin N → Prop} {ℓ : ℕ}
    (hLt : FrameSat R (phiLtClauses ℓ)) {x : Fin N} {chx : Fin (ℓ + 2) → Fin N}
    (hx : OwnPred R ℓ x chx) : ¬ R x (chx ⟨ℓ + 1, by omega⟩) := by
  let a := blockAssign x (fun _ => x) (fun _ => chx)
  have hcl : ownGuard ℓ 0 ++ [litR false (wVar ℓ 0) (ltVar ℓ 0)] ∈ phiLtClauses ℓ := by
    unfold phiLtClauses; simp
  have hex := exists_lit_elim_append (hLt a _ hcl) (ownGuard_all_false_blockAssign (k := 0) hx)
  rcases hex with ⟨l, hl, hok⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
  subst hl
  rw [litHolds_litR_false] at hok
  simpa only [a, blockAssign_wVar, blockAssign_ltVar] using hok

private theorem phi_lt_trans {N : ℕ} {R : Fin N → Fin N → Prop} {ℓ : ℕ}
    (hLt : FrameSat R (phiLtClauses ℓ)) {x y z : Fin N} {chx chy chz : Fin (ℓ + 2) → Fin N}
    (hx : OwnPred R ℓ x chx) (hy : OwnPred R ℓ y chy) (hz : OwnPred R ℓ z chz)
    (hxy : R x (chy ⟨ℓ + 1, by omega⟩)) (hyz : R y (chz ⟨ℓ + 1, by omega⟩)) :
    R x (chz ⟨ℓ + 1, by omega⟩) := by
  let xs : ℕ → Fin N := fun k => if k = 0 then x else if k = 1 then y else z
  let chs : ℕ → Fin (ℓ + 2) → Fin N := fun k => if k = 0 then chx else if k = 1 then chy else chz
  let a := blockAssign x xs chs
  have hcl : ownGuard ℓ 0 ++ ownGuard ℓ 1 ++ ownGuard ℓ 2 ++
      [litR false (wVar ℓ 0) (ltVar ℓ 1), litR false (wVar ℓ 1) (ltVar ℓ 2),
       litR true (wVar ℓ 0) (ltVar ℓ 2)] ∈ phiLtClauses ℓ := by
    unfold phiLtClauses; simp
  have hex := exists_lit_elim_append (hLt a _ hcl) (fun l hl => by
    rcases List.mem_append.1 hl with h01 | h2'
    · rcases List.mem_append.1 h01 with h0 | h1'
      · exact ownGuard_all_false_blockAssign (k := 0) (by simpa [xs, chs] using hx) l h0
      · exact ownGuard_all_false_blockAssign (k := 1) (by simpa [xs, chs] using hy) l h1'
    · exact ownGuard_all_false_blockAssign (k := 2) (by simpa [xs, chs] using hz) l h2')
  rcases hex with ⟨l, hl, hok⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl | rfl
  · rw [litHolds_litR_false] at hok
    simp only [a, blockAssign_wVar, blockAssign_ltVar, xs, chs] at hok
    exact False.elim (hok hxy)
  · rw [litHolds_litR_false] at hok
    simp only [a, blockAssign_wVar, blockAssign_ltVar, xs, chs] at hok
    exact False.elim (hok hyz)
  · rw [litHolds_litR_true] at hok
    simpa [a, blockAssign_wVar, blockAssign_ltVar, xs, chs] using hok

private theorem phi_G_edge_lt {N : ℕ} {R : Fin N → Fin N → Prop} {ℓ : ℕ}
    (hLt : FrameSat R (phiLtClauses ℓ)) {x y : Fin N} {chx chy : Fin (ℓ + 2) → Fin N}
    (hx : OwnPred R ℓ x chx) (hy : OwnPred R ℓ y chy)
    {ca : ℕ} (hca : ca < ℓ) (hxa : R x (chx ⟨ca + 1, by omega⟩))
    (hxy : R x y) (hne : x ≠ y) : R x (chy ⟨ℓ + 1, by omega⟩) := by
  let xs : ℕ → Fin N := fun k => if k = 0 then x else y
  let chs : ℕ → Fin (ℓ + 2) → Fin N := fun k => if k = 0 then chx else chy
  let a := blockAssign x xs chs
  have hcl : ownGuard ℓ 0 ++ ownGuard ℓ 1 ++
      [litR false (wVar ℓ 0) (colVar ℓ 0 ca),
       litR false (wVar ℓ 0) (wVar ℓ 1), litEq true (wVar ℓ 0) (wVar ℓ 1),
       litR true (wVar ℓ 0) (ltVar ℓ 1)] ∈ phiLtClauses ℓ := by
    unfold phiLtClauses
    exact List.mem_append_right _ (List.mem_map.2 ⟨ca, List.mem_range.2 hca, rfl⟩)
  have hex := exists_lit_elim_append (hLt a _ hcl) (fun l hl => by
    rcases List.mem_append.1 hl with h0 | h1'
    · exact ownGuard_all_false_blockAssign (k := 0) (by simpa [xs, chs] using hx) l h0
    · exact ownGuard_all_false_blockAssign (k := 1) (by simpa [xs, chs] using hy) l h1')
  rcases hex with ⟨l, hl, hok⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl | rfl | rfl
  · rw [litHolds_litR_false] at hok
    simp only [a, blockAssign_wVar, blockAssign_colVar _ _ _ 0 ca hca, xs, chs] at hok
    exact False.elim (hok hxa)
  · rw [litHolds_litR_false] at hok; simp only [a, blockAssign_wVar, xs] at hok; exact False.elim (hok hxy)
  · rw [litHolds_litEq_true] at hok; simp only [a, blockAssign_wVar, xs] at hok; exact False.elim (hne hok)
  · rw [litHolds_litR_true] at hok
    simpa [a, blockAssign_wVar, blockAssign_ltVar, xs, chs] using hok

/-! Walkbound: if `¬ TilesSquare D K`, no strict complete walk of `K` edges exists. -/

private theorem two_le_of_not_tilesSquare {D : Domino} {K : ℕ}
    (hℓ : 1 ≤ D.1) (hNo : ¬ TilesSquare D K) : 2 ≤ K := by
  by_contra hlt
  have hK : K = 0 ∨ K = 1 := by omega
  rcases hK with rfl | rfl
  · exact hNo ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  · exact hNo ⟨fun _ _ => 0, fun _ _ => by dsimp only; omega,
      fun i _ hi => by omega, fun _ j hj => by omega⟩

private theorem phi_no_strict_walk {N : ℕ} {R : Fin N → Fin N → Prop} {D : Domino} {K : ℕ}
    (hSat : FrameSat R (phiOfDomino D)) (hNo : ¬ TilesSquare D K)
    (s : Fin (K + 1) → Fin N)
    (hcomp : ∀ i, Complete R D.1 (s i))
    (hstep : ∀ (i : ℕ) (hi : i < K), R (s ⟨i, by omega⟩) (s ⟨i + 1, by omega⟩) ∧
      s ⟨i, by omega⟩ ≠ s ⟨i + 1, by omega⟩) : False := by
  classical
  have hg := phi_extract_groups hSat
  let ch : Fin (K + 1) → Fin (D.1 + 2) → Fin N := fun i => Classical.choose (hcomp i)
  have hown : ∀ i, OwnPred R D.1 (s i) (ch i) := fun i => Classical.choose_spec (hcomp i)
  have hG : ∀ i : Fin K, ∃ (c : ℕ) (hc : c < D.1),
      R (s ⟨i.1 + 1, by omega⟩) (ch ⟨i.1 + 1, by omega⟩ ⟨c + 1, by omega⟩) := by
    intro i
    have hs := hstep i.1 i.2
    exact phi_edge_target_G hg.2.2.2.2.1 (hown ⟨i.1, by omega⟩) (hown ⟨i.1 + 1, by omega⟩) hs.1 hs.2
  have hCol : ∀ i j : Fin K, ∃ (c : ℕ) (hc : c < D.1),
      R (s ⟨i.1 + 1, by omega⟩) (ch ⟨j.1 + 1, by omega⟩ ⟨c + 1, by omega⟩) := by
    intro i j
    rcases hG i with ⟨ca, hca, hxa⟩
    rcases hG j with ⟨cb, hcb, hyb⟩
    exact phi_color_exists hg.2.2.1 (hown ⟨i.1 + 1, by omega⟩) (hown ⟨j.1 + 1, by omega⟩) hca hcb hxa hyb
  let f : Fin K → Fin K → ℕ := fun i j => Classical.choose (hCol i j)
  have hf_lt : ∀ i j, f i j < D.1 := fun i j => (Classical.choose_spec (hCol i j)).1
  have hf_R : ∀ i j, R (s ⟨i.1 + 1, by omega⟩) (ch ⟨j.1 + 1, by omega⟩ ⟨f i j + 1, by have := hf_lt i j; omega⟩) :=
    fun i j => (Classical.choose_spec (hCol i j)).2
  refine hNo ⟨f, hf_lt, ?_, ?_⟩
  · intro i j hi
    have hs := hstep (i.1 + 1) hi
    exact phi_horiz_valid hg.2.2.2.2.2.1
      (hown ⟨i.1 + 1, by omega⟩) (hown ⟨i.1 + 2, by omega⟩) (hown ⟨j.1 + 1, by omega⟩)
      hs.1 hs.2 (hf_lt i j) (hf_lt ⟨i.1 + 1, hi⟩ j) (hf_R i j) (hf_R ⟨i.1 + 1, hi⟩ j)
  · intro i j hj
    have hs := hstep (j.1 + 1) hj
    exact phi_vert_valid hg.2.2.2.2.2.2.1
      (hown ⟨i.1 + 1, by omega⟩) (hown ⟨j.1 + 1, by omega⟩) (hown ⟨j.1 + 2, by omega⟩)
      hs.1 hs.2 (hf_lt i j) (hf_lt i ⟨j.1 + 1, hj⟩) (hf_R i j) (hf_R i ⟨j.1 + 1, hj⟩)

/-! Prefix-stack modal filtration lemma (`truthSet_proj_corr`). -/

private theorem foldl_stepTok_none {N : ℕ} {R : Fin N → Fin N → Prop} {π : Fin N → ℕ → Prop}
    (ts : List Token) : ts.foldl (stepTok R π) none = none := by
  induction ts with
  | nil => rfl
  | cons t tl ih => simp only [List.foldl_cons, stepTok, ih]

private theorem foldl_stepTok_take_some {N : ℕ} {R : Fin N → Fin N → Prop} {π : Fin N → ℕ → Prop}
    {φ : List Token} {ls : List (Fin N → Prop)}
    (h : φ.foldl (stepTok R π) (some []) = some ls) (k : ℕ) :
    ∃ stk, (φ.take k).foldl (stepTok R π) (some []) = some stk := by
  have hsplit : φ = φ.take k ++ φ.drop k := (List.take_append_drop k φ).symm
  rw [hsplit, List.foldl_append] at h
  cases htake : (φ.take k).foldl (stepTok R π) (some []) with
  | none => rw [htake, foldl_stepTok_none] at h; cases h
  | some stk => exact ⟨stk, rfl⟩

private theorem stepTok_some_nonempty {N : ℕ} {R : Fin N → Fin N → Prop} {π : Fin N → ℕ → Prop}
    {st : List (Fin N → Prop)} {t : Token} {res : List (Fin N → Prop)}
    (h : stepTok R π (some st) t = some res) : res ≠ [] := by
  cases t with
  | inl p => simp only [stepTok, Option.some.injEq] at h; subst h; simp
  | inr c =>
      rcases fin3_cases c with rfl | rfl | rfl
      · cases st with
        | nil => simp [stepTok] at h
        | cons _ _ => simp only [stepTok, Option.some.injEq] at h; subst h; simp
      · cases st with
        | nil => simp [stepTok] at h
        | cons _ tl =>
            cases tl with
            | nil => simp [stepTok] at h
            | cons _ _ => simp only [stepTok, Option.some.injEq] at h; subst h; simp
      · cases st with
        | nil => simp [stepTok] at h
        | cons _ _ => simp only [stepTok, Option.some.injEq] at h; subst h; simp

private theorem foldl_take_succ_eq {α β : Type*} (f : β → α → β) (init : β) (l : List α)
    (k : ℕ) (hk : k < l.length) :
    (l.take (k + 1)).foldl f init = f ((l.take k).foldl f init) l[k] := by
  rw [List.take_succ_eq_append_getElem hk, List.foldl_append, List.foldl_cons, List.foldl_nil]

private theorem truthSet_proj_corr {N N' : ℕ}
    {R : Fin N → Fin N → Prop} {π : Fin N → ℕ → Prop}
    {R' : Fin N' → Fin N' → Prop} {π' : Fin N' → ℕ → Prop}
    {φ : List Token} {f : Fin N → Prop}
    (hTs : truthSet R π φ = some f)
    (proj : Fin N' → Fin N)
    (hAtom : ∀ u' p, Sum.inl p ∈ φ → (π' u' p ↔ π (proj u') p))
    (hBack : ∀ (k : ℕ) (hk : k < φ.length) (g : Fin N → Prop) (tl : List (Fin N → Prop)),
      φ[k] = Sum.inr 2 →
      (φ.take k).foldl (stepTok R π) (some []) = some (g :: tl) →
      ∀ u' : Fin N', (∃ v, R (proj u') v ∧ g v) → ∃ v' : Fin N', R' u' v' ∧ g (proj v'))
    (hForth : ∀ (k : ℕ) (hk : k < φ.length) (g : Fin N → Prop) (tl : List (Fin N → Prop)),
      φ[k] = Sum.inr 2 →
      (φ.take k).foldl (stepTok R π) (some []) = some (g :: tl) →
      ∀ u' v' : Fin N', R' u' v' → g (proj v') → ∃ v, R (proj u') v ∧ g v) :
    ∃ f' : Fin N' → Prop, truthSet R' π' φ = some f' ∧ ∀ u', f' u' ↔ f (proj u') := by
  have hMain : φ.foldl (stepTok R π) (some []) = some [f] := by
    unfold truthSet at hTs
    cases h : φ.foldl (stepTok R π) (some []) with
    | none => rw [h] at hTs; cases hTs
    | some ls =>
        rw [h] at hTs
        cases ls with
        | nil => cases hTs
        | cons g tl =>
            cases tl with
            | nil => simp at hTs; subst hTs; rfl
            | cons _ _ => cases hTs
  have hInd : ∀ k ≤ φ.length, ∀ stk,
      (φ.take k).foldl (stepTok R π) (some []) = some stk →
      ∃ stk', (φ.take k).foldl (stepTok R' π') (some []) = some stk' ∧
        stk'.length = stk.length ∧
        ∀ (i : ℕ) (hi1 : i < stk'.length) (hi2 : i < stk.length) (u' : Fin N'),
          stk'[i] u' ↔ stk[i] (proj u') := by
    intro k
    induction k with
    | zero =>
        intro _ stk hstk
        simp only [List.take_zero, List.foldl_nil, Option.some.injEq] at hstk
        subst hstk
        exact ⟨[], rfl, rfl, fun i hi _ _ => by simp at hi⟩
    | succ k ih =>
        intro hk stk1 hstk1
        have hklt : k < φ.length := by omega
        rcases foldl_stepTok_take_some hMain k with ⟨stk, hstk⟩
        rcases ih (by omega) stk hstk with ⟨stk', hstk', hlen, hcorr⟩
        rw [foldl_take_succ_eq _ _ _ k hklt, hstk] at hstk1
        rw [foldl_take_succ_eq _ _ _ k hklt, hstk']
        cases htok : φ[k] with
        | inl p =>
            rw [htok] at hstk1
            simp only [stepTok, Option.some.injEq] at hstk1 ⊢
            subst hstk1
            refine ⟨_, rfl, by simp [hlen], fun i hi1 hi2 u' => ?_⟩
            cases i with
            | zero =>
                simp only [List.getElem_cons_zero]
                have hmem : Sum.inl p ∈ φ := by rw [← htok]; exact List.getElem_mem hklt
                exact hAtom u' p hmem
            | succ i =>
                simp only [List.getElem_cons_succ]
                exact hcorr i (by simp at hi1; omega) (by simp at hi2; omega) u'
        | inr c =>
            rw [htok] at hstk1
            rcases fin3_cases c with rfl | rfl | rfl
            · cases stk with
              | nil => simp [stepTok] at hstk1
              | cons g tl =>
                  cases stk' with
                  | nil => simp at hlen
                  | cons g' tl' =>
                      simp only [stepTok, Option.some.injEq] at hstk1 ⊢
                      subst hstk1
                      refine ⟨_, rfl, by simp at hlen ⊢; exact hlen, fun i hi1 hi2 u' => ?_⟩
                      cases i with
                      | zero =>
                          simp only [List.getElem_cons_zero]
                          exact not_congr (hcorr 0 (by simp) (by simp) u')
                      | succ i =>
                          simp only [List.getElem_cons_succ]
                          exact hcorr (i + 1) (by simp at hi1 ⊢; omega) (by simp at hi2 ⊢; omega) u'
            · cases stk with
              | nil => simp [stepTok] at hstk1
              | cons g1 tl1 =>
                  cases tl1 with
                  | nil => simp [stepTok] at hstk1
                  | cons g2 tl2 =>
                      cases stk' with
                      | nil => simp at hlen
                      | cons g1' tl1' =>
                          cases tl1' with
                          | nil => simp at hlen
                          | cons g2' tl2' =>
                              simp only [stepTok, Option.some.injEq] at hstk1 ⊢
                              subst hstk1
                              refine ⟨_, rfl, by simp at hlen ⊢; omega, fun i hi1 hi2 u' => ?_⟩
                              cases i with
                              | zero =>
                                  simp only [List.getElem_cons_zero]
                                  have h0 := hcorr 0 (by simp) (by simp) u'
                                  have h1 := hcorr 1 (by simp) (by simp) u'
                                  simp only [List.getElem_cons_zero, List.getElem_cons_succ] at h0 h1
                                  exact or_congr h1 h0
                              | succ i =>
                                  simp only [List.getElem_cons_succ]
                                  exact hcorr (i + 2) (by simp at hi1 ⊢; omega) (by simp at hi2 ⊢; omega) u'
            · cases stk with
              | nil => simp [stepTok] at hstk1
              | cons g tl =>
                  cases stk' with
                  | nil => simp at hlen
                  | cons g' tl' =>
                      simp only [stepTok, Option.some.injEq] at hstk1 ⊢
                      subst hstk1
                      refine ⟨_, rfl, by simp at hlen ⊢; exact hlen, fun i hi1 hi2 u' => ?_⟩
                      cases i with
                      | zero =>
                          simp only [List.getElem_cons_zero]
                          constructor
                          · rintro ⟨v', hrv', hgv'⟩
                            have h0 := hcorr 0 (by simp) (by simp) v'
                            simp only [List.getElem_cons_zero] at h0
                            exact hForth k hklt g tl htok hstk u' v' hrv' (h0.1 hgv')
                          · intro hex
                            rcases hBack k hklt g tl htok hstk u' hex with ⟨v', hrv', hgv⟩
                            have h0 := hcorr 0 (by simp) (by simp) v'
                            simp only [List.getElem_cons_zero] at h0
                            exact ⟨v', hrv', h0.2 hgv⟩
                      | succ i =>
                          simp only [List.getElem_cons_succ]
                          exact hcorr (i + 1) (by simp at hi1 ⊢; omega) (by simp at hi2 ⊢; omega) u'
  have hEnd := hInd φ.length (Nat.le_refl _) [f] (by simpa [List.take_length] using hMain)
  rcases hEnd with ⟨stk', hstk', hlen, hcorr⟩
  rw [List.take_length] at hstk'
  cases stk' with
  | nil => simp at hlen
  | cons f' tl' =>
      cases tl' with
      | nil =>
          refine ⟨f', ?_, fun u' => ?_⟩
          · unfold truthSet; rw [hstk']
          · simpa using hcorr 0 (by simp) (by simp) u'
      | cons _ _ => simp at hlen

/-! Auxiliary tail decomposition and factored bounded-model filtration (`not_tilesSquare_finMeta`). -/

noncomputable def auxNext {N : ℕ} (R : Fin N → Fin N → Prop) (u : Fin N) : Option (Fin N) := by
  classical
  exact if h : ∃ v, R u v then some (Classical.choose h) else none

noncomputable def auxIter {N : ℕ} (R : Fin N → Fin N → Prop) (u : Fin N) : ℕ → Option (Fin N)
  | 0 => some u
  | k + 1 => match auxIter R u k with | none => none | some v => auxNext R v

private theorem auxIter_some_prev {N : ℕ} {R : Fin N → Fin N → Prop} {u v : Fin N} {k : ℕ}
    (h : auxIter R u (k + 1) = some v) :
    ∃ w, auxIter R u k = some w ∧ R w v := by
  unfold auxIter at h
  cases hk : auxIter R u k with
  | none => rw [hk] at h; cases h
  | some w =>
      rw [hk] at h
      dsimp only at h
      unfold auxNext at h
      split_ifs at h with hex
      · simp only [Option.some.injEq] at h
        subst h
        exact ⟨w, rfl, Classical.choose_spec hex⟩

private theorem auxIter_some_le {N : ℕ} {R : Fin N → Fin N → Prop} {u : Fin N} {k j : ℕ}
    (hjk : j ≤ k) (h : (auxIter R u k).isSome = true) : (auxIter R u j).isSome = true := by
  induction k with
  | zero =>
      have hj : j = 0 := by omega
      subst hj; exact h
  | succ k ih =>
      by_cases hje : j = k + 1
      · subst hje; exact h
      · cases hkv : auxIter R u (k + 1) with
        | none => rw [hkv] at h; cases h
        | some v =>
            rcases auxIter_some_prev hkv with ⟨w, hw, _⟩
            exact ih (by omega) (by rw [hw]; rfl)

private theorem auxIter_aux_of_aux {N ℓ : ℕ} {R : Fin N → Fin N → Prop}
    (hAux : FrameSat R (phiAuxClauses ℓ)) {u : Fin N} (hu : ¬ R u u) :
    ∀ k v, auxIter R u k = some v → ¬ R v v := by
  intro k
  induction k with
  | zero =>
      intro v hv
      simp only [auxIter, Option.some.injEq] at hv; subst hv; exact hu
  | succ k ih =>
      intro v hv
      rcases auxIter_some_prev hv with ⟨w, hw, hwv⟩
      exact phi_aux_closed hAux (ih w hw) hwv

private theorem auxIter_none_top {N ℓ : ℕ} {R : Fin N → Fin N → Prop}
    (hAux : FrameSat R (phiAuxClauses ℓ)) {u : Fin N} (hu : ¬ R u u) :
    auxIter R u (ℓ + 2) = none := by
  cases htop : auxIter R u (ℓ + 2) with
  | none => rfl
  | some vtop =>
      exfalso
      have hsome : ∀ i : Fin (ℓ + 3), ∃ v, auxIter R u i.1 = some v := by
        intro i
        have hs := auxIter_some_le (j := i.1) (k := ℓ + 2) (by omega) (by rw [htop]; rfl)
        cases hv : auxIter R u i.1 with
        | none => rw [hv] at hs; cases hs
        | some v => exact ⟨v, rfl⟩
      classical
      let p : Fin (ℓ + 3) → Fin N := fun i => Classical.choose (hsome i)
      have hp : ∀ i, auxIter R u i.1 = some (p i) := fun i => Classical.choose_spec (hsome i)
      refine phi_aux_no_long_path hAux p (fun i => auxIter_aux_of_aux hAux hu i.1 (p i) (hp i)) ?_
      intro i hi
      rcases auxIter_some_prev (hp ⟨i + 1, by omega⟩) with ⟨w, hw, hwv⟩
      have hwi : w = p ⟨i, by omega⟩ := by
        have h1 := hp ⟨i, by omega⟩; rw [hw] at h1; exact Option.some.inj h1
      rwa [← hwi]

noncomputable def auxTailLen {N : ℕ} (R : Fin N → Fin N → Prop) (ℓ : ℕ) (u : Fin N) : ℕ :=
  ((List.range (ℓ + 2)).filter (fun k => (auxIter R u k).isSome)).length - 1

private theorem auxTailLen_spec {N ℓ : ℕ} {R : Fin N → Fin N → Prop}
    (hAux : FrameSat R (phiAuxClauses ℓ)) {u : Fin N} (hu : ¬ R u u) :
    auxTailLen R ℓ u ≤ ℓ + 1 ∧
      (∀ k ≤ auxTailLen R ℓ u, (auxIter R u k).isSome = true) ∧
      (auxIter R u (auxTailLen R ℓ u + 1) = none) := by
  have hnone := auxIter_none_top hAux hu
  have hex : ∃ d ≤ ℓ + 1, (auxIter R u d).isSome = true ∧ auxIter R u (d + 1) = none := by
    have haux_rec : ∀ m ≤ ℓ + 2, auxIter R u m = none →
        ∃ d < m, (auxIter R u d).isSome = true ∧ auxIter R u (d + 1) = none := by
      intro m
      induction m with
      | zero => intro _ h0; simp [auxIter] at h0
      | succ m ih =>
          intro hm hnone_m
          cases hprev : auxIter R u m with
          | some v => exact ⟨m, by omega, by rw [hprev]; rfl, hnone_m⟩
          | none =>
              rcases ih (by omega) hprev with ⟨d, hd, hs, hn⟩
              exact ⟨d, by omega, hs, hn⟩
    rcases haux_rec (ℓ + 2) (Nat.le_refl _) hnone with ⟨d, hd, hs, hn⟩
    exact ⟨d, by omega, hs, hn⟩
  rcases hex with ⟨d, hdle, hds, hdn⟩
  have hnone_gt : ∀ k, d < k → auxIter R u k = none := by
    intro k hk
    cases hv : auxIter R u k with
    | none => rfl
    | some v =>
        have h1 := auxIter_some_le (j := d + 1) (k := k) (by omega) (by rw [hv]; rfl)
        rw [hdn] at h1; cases h1
  have hfilt : (List.range (ℓ + 2)).filter (fun k => (auxIter R u k).isSome) = List.range (d + 1) := by
    have hsplit : List.range (ℓ + 2) = List.range (d + 1) ++
        (List.range (ℓ + 1 - d)).map (fun j => d + 1 + j) := by
      have hlen : ℓ + 2 = (d + 1) + (ℓ + 1 - d) := by omega
      rw [hlen, List.range_add]
    rw [hsplit, List.filter_append]
    have h1 : (List.range (d + 1)).filter (fun k => (auxIter R u k).isSome) = List.range (d + 1) := by
      rw [List.filter_eq_self]
      intro k hk
      rw [List.mem_range] at hk
      exact auxIter_some_le (by omega) hds
    have h2 : ((List.range (ℓ + 1 - d)).map (fun j => d + 1 + j)).filter
        (fun k => (auxIter R u k).isSome) = [] := by
      rw [List.filter_eq_nil_iff]
      intro k hk
      rcases List.mem_map.1 hk with ⟨j, _, rfl⟩
      rw [hnone_gt (d + 1 + j) (by omega)]; simp
    rw [h1, h2, List.append_nil]
  have hdeq : auxTailLen R ℓ u = d := by
    unfold auxTailLen; rw [hfilt, List.length_range]; omega
  rw [hdeq]
  exact ⟨hdle, fun k hk => auxIter_some_le hk hds, hdn⟩

private theorem auxIter_eq_of_own {N ℓ : ℕ} {R : Fin N → Fin N → Prop}
    (hAux : FrameSat R (phiAuxClauses ℓ)) {x : Fin N} {ch : Fin (ℓ + 2) → Fin N}
    (hown : OwnPred R ℓ x ch) :
    ∀ (k : ℕ) (hk : k < ℓ + 2), auxIter R (ch ⟨0, by omega⟩) k = some (ch ⟨k, hk⟩) := by
  intro k
  induction k with
  | zero => intro _; rfl
  | succ k ih =>
      intro hk
      unfold auxIter
      rw [ih (by omega)]
      dsimp only
      unfold auxNext
      have hex : ∃ v, R (ch ⟨k, by omega⟩) v := ⟨ch ⟨k + 1, hk⟩, hown.2.2.2 k (by omega)⟩
      simp only [hex, ↓reduceDIte, Option.some.injEq]
      exact phi_aux_func hAux (hown.2.2.1 ⟨k, by omega⟩) (Classical.choose_spec hex) (hown.2.2.2 k (by omega))

private theorem auxTailLen_eq_top_iff_own {N ℓ : ℕ} {R : Fin N → Fin N → Prop}
    (hAux : FrameSat R (phiAuxClauses ℓ)) {x u : Fin N}
    (hx : R x x) (hu : ¬ R u u) (hxu : R x u) :
    auxTailLen R ℓ u = ℓ + 1 ↔ ∃ ch, OwnPred R ℓ x ch ∧ ch ⟨0, by omega⟩ = u := by
  have hsp := auxTailLen_spec hAux hu
  constructor
  · intro htop
    have hsome : ∀ i : Fin (ℓ + 2), ∃ v, auxIter R u i.1 = some v := by
      intro i
      have hs := hsp.2.1 i.1 (by omega)
      cases hv : auxIter R u i.1 with
      | none => rw [hv] at hs; cases hs
      | some v => exact ⟨v, rfl⟩
    classical
    let ch : Fin (ℓ + 2) → Fin N := fun i => Classical.choose (hsome i)
    have hch : ∀ i, auxIter R u i.1 = some (ch i) := fun i => Classical.choose_spec (hsome i)
    have hc0 : ch ⟨0, by omega⟩ = u := by
      have h0 := hch ⟨0, by omega⟩; simp [auxIter] at h0; exact h0.symm
    refine ⟨ch, ⟨hx, by rwa [hc0], fun i => auxIter_aux_of_aux hAux hu i.1 (ch i) (hch i), ?_⟩, hc0⟩
    intro i hi
    rcases auxIter_some_prev (hch ⟨i + 1, by omega⟩) with ⟨w, hw, hwv⟩
    have hwi : w = ch ⟨i, by omega⟩ := by
      have h1 := hch ⟨i, by omega⟩; rw [hw] at h1; exact Option.some.inj h1
    rwa [← hwi]
  · rintro ⟨ch, hown, hc0⟩
    have h1 := auxIter_eq_of_own hAux hown (ℓ + 1) (by omega)
    rw [hc0] at h1
    have hle : auxTailLen R ℓ u ≤ ℓ + 1 := hsp.1
    by_contra hne
    have hlt : auxTailLen R ℓ u + 1 ≤ ℓ + 1 := by omega
    have hs := auxIter_some_le hlt (by rw [h1]; rfl)
    rw [hsp.2.2] at hs; cases hs

private inductive WNode (N : ℕ) where
  | mainA (a : Fin N)
  | incF (b : Fin N)
  | retCh (a : Fin N) (idx : ℕ)
  | freshAux (src : Fin N) (j : ℕ) (idx : ℕ)
  deriving DecidableEq

def boundFinMeta (K ℓ : ℕ) (φ : List Token) : ℕ :=
  let m := φ.length
  (2 ^ m * (m + 1) ^ K + 2 ^ m) * (1 + (ℓ + 2) + m * (ℓ + 1)) + (ℓ + 2)

private theorem primrec_boundFinMeta (K ℓ : ℕ) : Primrec (boundFinMeta K ℓ) := by
  have hm : Primrec (List.length : List Token → ℕ) := Primrec.list_length
  have h2m : Primrec fun φ : List Token => 2 ^ φ.length :=
    primrec_nat_pow.comp (Primrec.const 2) hm
  have hm1K : Primrec fun φ : List Token => (φ.length + 1) ^ K :=
    primrec_nat_pow.comp (Primrec.succ.comp hm) (Primrec.const K)
  have hA : Primrec fun φ : List Token => 2 ^ φ.length * (φ.length + 1) ^ K + 2 ^ φ.length :=
    Primrec.nat_add.comp (Primrec.nat_mul.comp h2m hm1K) h2m
  have hB : Primrec fun φ : List Token => 1 + (ℓ + 2) + φ.length * (ℓ + 1) :=
    Primrec.nat_add.comp (Primrec.const (1 + (ℓ + 2)))
      (Primrec.nat_mul.comp hm (Primrec.const (ℓ + 1)))
  exact Primrec.nat_add.comp (Primrec.nat_mul.comp hA hB) (Primrec.const (ℓ + 2))

private theorem list_nodup_flatten_disjoint {α β : Type*} {L : List α} {f : α → List β}
    (hL : L.Nodup) (hf : ∀ a ∈ L, (f a).Nodup)
    (hdisj : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → ∀ x ∈ f a, x ∉ f b) :
    (L.map f).flatten.Nodup := by
  induction L with
  | nil => simp
  | cons a tl ih =>
      rw [List.nodup_cons] at hL
      simp only [List.map_cons, List.flatten_cons, List.nodup_append]
      refine ⟨hf a (List.mem_cons_self ..),
        ih hL.2 (fun b hb => hf b (List.mem_cons_of_mem _ hb))
          (fun x hx y hy hxy => hdisj x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy) hxy),
        fun x hxa y hytl heq => ?_⟩
      subst heq
      rw [List.mem_flatten] at hytl
      rcases hytl with ⟨l, hl, hxl⟩
      rcases List.mem_map.1 hl with ⟨b, hbtl, rfl⟩
      have hab : a ≠ b := fun h => hL.1 (h ▸ hbtl)
      exact hdisj a (List.mem_cons_self ..) b (List.mem_cons_of_mem _ hbtl) hab x hxa hxl

private theorem list_flatten_map_length_le {α β : Type*} (L : List α) (f : α → List β) (B : ℕ)
    (hB : ∀ a ∈ L, (f a).length ≤ B) :
    (L.map f).flatten.length ≤ L.length * B := by
  induction L with
  | nil => simp
  | cons a tl ih =>
      simp only [List.map_cons, List.flatten_cons, List.length_append, List.length_cons]
      have h1 := hB a (List.mem_cons_self ..)
      have h2 := ih (fun x hx => hB x (List.mem_cons_of_mem _ hx))
      rw [Nat.add_mul, Nat.one_mul]; omega

private theorem list_length_dedup_le {α : Type*} [DecidableEq α] (l : List α) :
    l.dedup.length ≤ l.length :=
  List.Sublist.length_le (List.dedup_sublist l)

private theorem litHolds_of_embed {N N' : ℕ} {R : Fin N → Fin N → Prop} {R' : Fin N' → Fin N' → Prop}
    {a' : ℕ → Fin N'} {proj : Fin N' → Fin N} {S : Fin N' → Prop}
    (hInj : ∀ u v, S u → S v → (u = v ↔ proj u = proj v))
    (hRel : ∀ u v, S u → S v → (R' u v ↔ R (proj u) (proj v)))
    {l : Literal} (h1 : S (a' l.2.2.1)) (h2 : S (a' l.2.2.2)) :
    litHolds R' a' l ↔ litHolds R (fun k => proj (a' k)) l := by
  rcases l with ⟨pos, isEq, i, j⟩
  unfold litHolds; dsimp only at h1 h2 ⊢
  have hatom : (if isEq then a' i = a' j else R' (a' i) (a' j)) ↔
      (if isEq then proj (a' i) = proj (a' j) else R (proj (a' i)) (proj (a' j))) := by
    cases isEq
    · exact hRel (a' i) (a' j) h1 h2
    · exact hInj (a' i) (a' j) h1 h2
  cases pos
  · exact not_congr hatom
  · exact hatom

/-! Factored Case 1: auxiliary world filtration. -/

private theorem bounded_finSat_aux_case {D : Domino} {K N : ℕ}
    {R : Fin N → Fin N → Prop} {π : Fin N → ℕ → Prop} {φ : List Token}
    {f : Fin N → Prop} {w : Fin N}
    (hSat : FrameSat R (phiOfDomino D)) (hTs : truthSet R π φ = some f)
    (hfw : f w) (hww : ¬ R w w) :
    ∃ (N' : ℕ), N' ≤ boundFinMeta K D.1 φ ∧
      ∃ (R' : Fin N' → Fin N' → Prop) (π' : Fin N' → ℕ → Prop) (f' : Fin N' → Prop) (w' : Fin N'),
        FrameSat R' (phiOfDomino D) ∧ truthSet R' π' φ = some f' ∧ f' w' := by
  classical
  have hAux := (phi_extract_groups hSat).1
  have hsp := auxTailLen_spec hAux hww
  set d := auxTailLen R D.1 w
  have hd_le : d ≤ D.1 + 1 := hsp.1
  have hsome : ∀ i : Fin (d + 1), ∃ v, auxIter R w i.1 = some v := by
    intro i
    have hs := hsp.2.1 i.1 (by omega)
    cases hv : auxIter R w i.1 with
    | none => rw [hv] at hs; cases hs
    | some v => exact ⟨v, rfl⟩
  let proj : Fin (d + 1) → Fin N := fun i => Classical.choose (hsome i)
  have hproj : ∀ i, auxIter R w i.1 = some (proj i) := fun i => Classical.choose_spec (hsome i)
  have hproj0 : proj ⟨0, by omega⟩ = w := by
    have h0 := hproj ⟨0, by omega⟩; simp [auxIter] at h0; exact h0.symm
  let R' : Fin (d + 1) → Fin (d + 1) → Prop := fun i j => i.1 + 1 = j.1
  let π' : Fin (d + 1) → ℕ → Prop := fun i p => π (proj i) p
  have hR'_edge : ∀ (i : Fin (d + 1)) (v : Fin N), R (proj i) v →
      ∃ (hi : i.1 + 1 < d + 1), v = proj ⟨i.1 + 1, hi⟩ := by
    intro i v hrv
    have hnext : auxNext R (proj i) = some v := by
      unfold auxNext
      have hex : ∃ v', R (proj i) v' := ⟨v, hrv⟩
      simp only [hex, ↓reduceDIte, Option.some.injEq]
      exact phi_aux_func hAux (auxIter_aux_of_aux hAux hww i.1 (proj i) (hproj i))
        (Classical.choose_spec hex) hrv
    have hiter : auxIter R w (i.1 + 1) = some v := by
      unfold auxIter; rw [hproj i]; dsimp only; exact hnext
    have hlt : i.1 + 1 < d + 1 := by
      by_contra hge
      have heq : i.1 + 1 = d + 1 := by omega
      rw [heq, hsp.2.2] at hiter; cases hiter
    refine ⟨hlt, ?_⟩
    have h2 := hproj ⟨i.1 + 1, hlt⟩; rw [hiter] at h2; exact Option.some.inj h2
  have hR'_fwd : ∀ i j : Fin (d + 1), R' i j → R (proj i) (proj j) := by
    intro i j hij
    rcases auxIter_some_prev (k := i.1) (by rw [hij]; exact hproj j) with ⟨u, hu, huv⟩
    have h1 := hproj i; rw [hu] at h1
    have heq := Option.some.inj h1
    rwa [heq] at huv
  have hFS' : FrameSat R' (phiOfDomino D) := by
    have hNoOwn : ∀ a k, ∃ l ∈ ownGuard D.1 k, litHolds R' a l := by
      intro a k
      refine ⟨litR false (blk D.1 k) (blk D.1 k), by unfold ownGuard; simp, ?_⟩
      rw [litHolds_litR_false]; dsimp only [R']; omega
    have hGuard : ∀ (cl : List Literal) (k : ℕ), ownGuard D.1 k ⊆ cl → ∀ a, ∃ l ∈ cl, litHolds R' a l := by
      intro cl k hsub a
      rcases hNoOwn a k with ⟨l, hl, hok⟩
      exact ⟨l, hsub hl, hok⟩
    have hAux' : FrameSat R' (phiAuxClauses D.1) := by
      intro a cl hcl
      unfold phiAuxClauses at hcl
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hcl
      rcases hcl with rfl | rfl | rfl | rfl
      · exact ⟨litR false 1 1, by simp, by rw [litHolds_litR_false]; dsimp only [R']; omega⟩
      · by_cases h1 : R' (a 0) (a 1)
        · by_cases h2 : R' (a 0) (a 2)
          · exact ⟨litEq true 1 2, by simp, by rw [litHolds_litEq_true]; exact Fin.ext (by dsimp only [R'] at h1 h2; omega)⟩
          · exact ⟨litR false 0 2, by simp, by rwa [litHolds_litR_false]⟩
        · exact ⟨litR false 0 1, by simp, by rwa [litHolds_litR_false]⟩
      · by_cases h1 : R' (a 0) (a 2)
        · by_cases h2 : R' (a 1) (a 2)
          · exact ⟨litEq true 0 1, by simp, by rw [litHolds_litEq_true]; exact Fin.ext (by dsimp only [R'] at h1 h2; omega)⟩
          · exact ⟨litR false 1 2, by simp, by rwa [litHolds_litR_false]⟩
        · exact ⟨litR false 0 2, by simp, by rwa [litHolds_litR_false]⟩
      · by_contra hno
        push Not at hno
        have hstep : ∀ i < D.1 + 2, (a i).1 + 1 = (a (i + 1)).1 := by
          intro i hi
          have hm := hno (litR false i (i + 1))
            (List.mem_append_right _ (List.mem_map.2 ⟨i, List.mem_range.2 hi, rfl⟩))
          rw [litHolds_litR_false, not_not] at hm; exact hm
        have hgrow : ∀ k ≤ D.1 + 2, (a 0).1 + k = (a k).1 := by
          intro k
          induction k with
          | zero => intro _; omega
          | succ k ih => intro hk; have := ih (by omega); have := hstep k (by omega); omega
        have htop := hgrow (D.1 + 2) (Nat.le_refl _)
        have hlt := (a (D.1 + 2)).2
        omega
    have hSub0 : ∀ (g rest : List Literal), ownGuard D.1 0 ⊆ g → ownGuard D.1 0 ⊆ g ++ rest :=
      fun _ _ h x hx => List.mem_append_left _ (h hx)
    have hG0 : ownGuard D.1 0 ⊆ ownGuard D.1 0 := fun _ h => h
    have hG01 := hSub0 _ (ownGuard D.1 1) hG0
    have hG012 := hSub0 _ (ownGuard D.1 2) hG01
    have hG03 := hSub0 _ (ownGuard D.1 3) hG012
    have hG06 := hSub0 _ (ownGuard D.1 6) (hSub0 _ (ownGuard D.1 5) (hSub0 _ (ownGuard D.1 4) hG03))
    intro a cl hcl
    unfold phiOfDomino at hcl
    simp only [List.mem_append] at hcl
    rcases hcl with ((((((((h | h) | h) | h) | h) | h) | h) | h) | h)
    · exact hAux' a cl h
    · unfold phiOwnerClauses at h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl <;> exact hGuard _ 0 (hSub0 _ _ hG01) a
    · unfold phiColorExClauses at h; rw [List.mem_flatten] at h
      rcases h with ⟨_, hl1, hl2⟩; rcases List.mem_map.1 hl1 with ⟨_, _, rfl⟩
      rcases List.mem_map.1 hl2 with ⟨_, _, rfl⟩
      exact hGuard _ 0 (hSub0 _ _ (hSub0 _ _ hG01)) a
    · unfold phiColorUniqClauses at h; rw [List.mem_flatten] at h
      rcases h with ⟨_, hl1, hl2⟩; rcases List.mem_map.1 hl1 with ⟨_, _, rfl⟩
      rcases List.mem_map.1 hl2 with ⟨_, _, rfl⟩
      exact hGuard _ 0 (hSub0 _ _ hG01) a
    · unfold phiEdgeRootClauses at h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl
      · exact hGuard _ 0 (hSub0 _ _ (hSub0 _ _ hG01)) a
      · exact hGuard _ 0 (hSub0 _ _ (hSub0 _ _ hG012)) a
    · unfold phiHorizClauses at h; rw [List.mem_flatten] at h
      rcases h with ⟨_, hl1, hl2⟩; rcases List.mem_map.1 hl1 with ⟨_, _, rfl⟩
      rcases List.mem_map.1 hl2 with ⟨_, _, rfl⟩
      exact hGuard _ 0 (hSub0 _ _ hG012) a
    · unfold phiVertClauses at h; rw [List.mem_flatten] at h
      rcases h with ⟨_, hl1, hl2⟩; rcases List.mem_map.1 hl1 with ⟨_, _, rfl⟩
      rcases List.mem_map.1 hl2 with ⟨_, _, rfl⟩
      exact hGuard _ 0 (hSub0 _ _ hG012) a
    · unfold phiDegInterClauses at h; rcases List.mem_append.1 h with h1 | h2
      · rcases List.mem_map.1 h1 with ⟨_, _, rfl⟩; exact hGuard _ 0 (hSub0 _ _ hG03) a
      · rcases List.mem_map.1 h2 with ⟨_, _, rfl⟩; exact hGuard _ 0 (hSub0 _ _ hG06) a
    · unfold phiLtClauses at h; rcases List.mem_append.1 h with h1 | h2
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
        rcases h1 with rfl | rfl
        · exact hGuard _ 0 (hSub0 _ _ hG0) a
        · exact hGuard _ 0 (hSub0 _ _ hG012) a
      · rcases List.mem_map.1 h2 with ⟨_, _, rfl⟩; exact hGuard _ 0 (hSub0 _ _ hG01) a
  have hCorr := truthSet_proj_corr hTs proj (fun _ _ _ => Iff.rfl)
    (fun k hk g tl _ _ u' ⟨v, hrv, hgv⟩ => by
      rcases hR'_edge u' v hrv with ⟨hi, rfl⟩
      exact ⟨⟨u'.1 + 1, hi⟩, rfl, hgv⟩)
    (fun k hk g tl _ _ u' v' hrv' hgv' => ⟨proj v', hR'_fwd u' v' hrv', hgv'⟩)
  rcases hCorr with ⟨f', hTs', hf'⟩
  have hNle : d + 1 ≤ boundFinMeta K D.1 φ := by
    dsimp only [boundFinMeta]; omega
  exact ⟨d + 1, hNle, R', π', f', ⟨0, by omega⟩, hFS', hTs', (hf' ⟨0, by omega⟩).2 (by rwa [hproj0])⟩

/-! Factored Case 2 helpers: top-level `wNodeRel`, `wNodeProj`, and `FrameSat` transfer. -/

private def wNodeRel {N ℓ m : ℕ} (R : Fin N → Fin N → Prop)
    (chOf : Fin N → Fin (ℓ + 2) → Fin N)
    (wit : Fin N → Fin m → Option (Fin N)) (tp : Fin N → ℕ) :
    WNode N → WNode N → Prop
  | .mainA a₁, .mainA a₂ => R a₁ a₂
  | .mainA a, .retCh a₂ i => ∃ (hi : i < ℓ + 2), R a (chOf a₂ ⟨i, hi⟩)
  | .mainA a, .incF b =>
      ∃ (j : Fin m) (v : Fin N), wit a j = some v ∧ R v v ∧ ¬ Complete R ℓ v ∧ tp v = tp b
  | .mainA a, .freshAux s _ i => s = a ∧ i = 0
  | .incF b, .mainA a =>
      ∃ (j : Fin m) (v : Fin N), wit b j = some v ∧ Complete R ℓ v ∧ tp v = tp a
  | .incF b, .incF b₂ =>
      b = b₂ ∨ ∃ (j : Fin m) (v : Fin N), wit b j = some v ∧ R v v ∧ ¬ Complete R ℓ v ∧ tp v = tp b₂
  | .incF b, .freshAux s _ i => s = b ∧ i = 0
  | .retCh a₁ i₁, .retCh a₂ i₂ => a₁ = a₂ ∧ i₁ + 1 = i₂
  | .freshAux s₁ j₁ i₁, .freshAux s₂ j₂ i₂ => s₁ = s₂ ∧ j₁ = j₂ ∧ i₁ + 1 = i₂
  | _, _ => False

private noncomputable def wNodeProj {N ℓ m : ℕ} (R : Fin N → Fin N → Prop) (w : Fin N)
    (chOf : Fin N → Fin (ℓ + 2) → Fin N) (wit : Fin N → Fin m → Option (Fin N)) :
    WNode N → Fin N
  | .mainA a => a
  | .incF b => b
  | .retCh a i => if hi : i < ℓ + 2 then chOf a ⟨i, hi⟩ else w
  | .freshAux s j i =>
      if hj : j < m then
        match wit s ⟨j, hj⟩ with
        | some u => match auxIter R u i with | some v => v | none => w
        | none => w
      else w

private theorem wNode_frameSat_transfer {D : Domino} {N m : ℕ}
    {R : Fin N → Fin N → Prop} {A F : List (Fin N)}
    {chOf : Fin N → Fin (D.1 + 2) → Fin N}
    {wit : Fin N → Fin m → Option (Fin N)} {tp : Fin N → ℕ}
    {w : Fin N} {nodes : List (WNode N)}
    (hSat : FrameSat R (phiOfDomino D))
    (hA_comp : ∀ a ∈ A, Complete R D.1 a)
    (hchOf : ∀ a, Complete R D.1 a → OwnPred R D.1 a (chOf a))
    (hNodes_nodup : nodes.Nodup)
    (hMem_mainA : ∀ a, WNode.mainA a ∈ nodes ↔ a ∈ A)
    (hMem_retCh : ∀ a i, WNode.retCh a i ∈ nodes ↔ a ∈ A ∧ i < D.1 + 2)
    (hMem_fresh : ∀ s j i, WNode.freshAux s j i ∈ nodes ↔
      s ∈ A ++ F ∧ ∃ (hj : j < m) (u : Fin N), wit s ⟨j, hj⟩ = some u ∧
        ¬ R u u ∧ auxTailLen R D.1 u ≤ D.1 ∧ i < auxTailLen R D.1 u + 1) :
    FrameSat (fun x y : Fin nodes.length => wNodeRel R chOf wit tp nodes[x.1] nodes[y.1])
      (phiOfDomino D) := by
  let ℓ := D.1
  let N' := nodes.length
  let R' : Fin N' → Fin N' → Prop := fun x y => wNodeRel R chOf wit tp nodes[x.1] nodes[y.1]
  let proj : Fin N' → Fin N := fun x => wNodeProj R w chOf wit nodes[x.1]
  have hGroups := phi_extract_groups hSat
  have hAux := hGroups.1
  have hOwner := hGroups.2.1
  have hGet_inj : ∀ i j : Fin N', nodes[i.1] = nodes[j.1] → i = j := fun i j heq =>
    Fin.ext ((List.Nodup.getElem_inj_iff hNodes_nodup).1 heq)
  have hSelfLoop : ∀ x : Fin N', R' x x ↔
      (∃ a, nodes[x.1] = WNode.mainA a) ∨ (∃ b, nodes[x.1] = WNode.incF b) := by
    intro x
    have hmem : nodes[x.1] ∈ nodes := List.getElem_mem x.2
    cases hx : nodes[x.1] with
    | mainA a =>
        rw [hx] at hmem
        have ha := (hMem_mainA a).1 hmem
        simp only [R', wNodeRel, hx]
        exact ⟨fun _ => Or.inl ⟨a, rfl⟩, fun _ => (hchOf a (hA_comp a ha)).1⟩
    | incF b =>
        simp only [R', wNodeRel, hx]
        exact ⟨fun _ => Or.inr ⟨b, rfl⟩, fun _ => Or.inl trivial⟩
    | retCh a i =>
        simp only [R', wNodeRel, hx]
        exact ⟨fun h => by omega, fun h => by rcases h with ⟨_, h⟩ | ⟨_, h⟩ <;> cases h⟩
    | freshAux s j i =>
        simp only [R', wNodeRel, hx]
        exact ⟨fun h => by omega, fun h => by rcases h with ⟨_, h⟩ | ⟨_, h⟩ <;> cases h⟩
  have hAux' : FrameSat R' (phiAuxClauses ℓ) := by
    intro asn cl hcl
    unfold phiAuxClauses at hcl
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hcl
    rcases hcl with rfl | rfl | rfl | rfl
    · by_cases h0 : R' (asn 0) (asn 0)
      · exact ⟨litR true 0 0, by simp, (litHolds_litR_true ..).2 h0⟩
      · by_cases h01 : R' (asn 0) (asn 1)
        · refine ⟨litR false 1 1, by simp, (litHolds_litR_false ..).2 ?_⟩
          intro h11
          rw [hSelfLoop (asn 0)] at h0; rw [hSelfLoop (asn 1)] at h11
          cases hx0 : nodes[(asn 0).1] with
          | mainA a => exact h0 (Or.inl ⟨a, hx0⟩)
          | incF b => exact h0 (Or.inr ⟨b, hx0⟩)
          | retCh a i =>
              rcases h11 with ⟨a1, hx1⟩ | ⟨b1, hx1⟩ <;> simp [R', wNodeRel, hx0, hx1] at h01
          | freshAux s j i =>
              rcases h11 with ⟨a1, hx1⟩ | ⟨b1, hx1⟩ <;> simp [R', wNodeRel, hx0, hx1] at h01
        · exact ⟨litR false 0 1, by simp, (litHolds_litR_false ..).2 h01⟩
    · by_cases h0 : R' (asn 0) (asn 0)
      · exact ⟨litR true 0 0, by simp, (litHolds_litR_true ..).2 h0⟩
      · by_cases h01 : R' (asn 0) (asn 1)
        · by_cases h02 : R' (asn 0) (asn 2)
          · refine ⟨litEq true 1 2, by simp, (litHolds_litEq_true ..).2 ?_⟩
            apply hGet_inj
            rw [hSelfLoop (asn 0)] at h0
            cases hx0 : nodes[(asn 0).1] with
            | mainA a => exact False.elim (h0 (Or.inl ⟨a, hx0⟩))
            | incF b => exact False.elim (h0 (Or.inr ⟨b, hx0⟩))
            | retCh a i =>
                cases hx1 : nodes[(asn 1).1] <;> simp [R', wNodeRel, hx0, hx1] at h01
                cases hx2 : nodes[(asn 2).1] <;> simp [R', wNodeRel, hx0, hx2] at h02
                rcases h01 with ⟨rfl, rfl⟩; rcases h02 with ⟨rfl, rfl⟩; rfl
            | freshAux s j i =>
                cases hx1 : nodes[(asn 1).1] <;> simp [R', wNodeRel, hx0, hx1] at h01
                cases hx2 : nodes[(asn 2).1] <;> simp [R', wNodeRel, hx0, hx2] at h02
                rcases h01 with ⟨rfl, rfl, rfl⟩; rcases h02 with ⟨rfl, rfl, rfl⟩; rfl
          · exact ⟨litR false 0 2, by simp, (litHolds_litR_false ..).2 h02⟩
        · exact ⟨litR false 0 1, by simp, (litHolds_litR_false ..).2 h01⟩
    · by_cases h0 : R' (asn 0) (asn 0)
      · exact ⟨litR true 0 0, by simp, (litHolds_litR_true ..).2 h0⟩
      · by_cases h1 : R' (asn 1) (asn 1)
        · exact ⟨litR true 1 1, by simp, (litHolds_litR_true ..).2 h1⟩
        · by_cases h02 : R' (asn 0) (asn 2)
          · by_cases h12 : R' (asn 1) (asn 2)
            · refine ⟨litEq true 0 1, by simp, (litHolds_litEq_true ..).2 ?_⟩
              apply hGet_inj
              rw [hSelfLoop (asn 0)] at h0; rw [hSelfLoop (asn 1)] at h1
              cases hx0 : nodes[(asn 0).1] with
              | mainA a => exact False.elim (h0 (Or.inl ⟨a, hx0⟩))
              | incF b => exact False.elim (h0 (Or.inr ⟨b, hx0⟩))
              | retCh a0 i0 =>
                  cases hx2 : nodes[(asn 2).1] <;> simp [R', wNodeRel, hx0, hx2] at h02
                  cases hx1 : nodes[(asn 1).1] with
                  | mainA a => exact False.elim (h1 (Or.inl ⟨a, hx1⟩))
                  | incF b => exact False.elim (h1 (Or.inr ⟨b, hx1⟩))
                  | retCh a1 i1 =>
                      simp [R', wNodeRel, hx1, hx2] at h12
                      rcases h02 with ⟨rfl, hi0⟩; rcases h12 with ⟨rfl, hi1⟩
                      have : i0 = i1 := by omega
                      subst this; rfl
                  | freshAux _ _ _ => simp [R', wNodeRel, hx1, hx2] at h12
              | freshAux s0 j0 i0 =>
                  cases hx2 : nodes[(asn 2).1] <;> simp [R', wNodeRel, hx0, hx2] at h02
                  cases hx1 : nodes[(asn 1).1] with
                  | mainA a => exact False.elim (h1 (Or.inl ⟨a, hx1⟩))
                  | incF b => exact False.elim (h1 (Or.inr ⟨b, hx1⟩))
                  | retCh _ _ => simp [R', wNodeRel, hx1, hx2] at h12
                  | freshAux s1 j1 i1 =>
                      simp [R', wNodeRel, hx1, hx2] at h12
                      rcases h02 with ⟨rfl, rfl, hi0⟩; rcases h12 with ⟨rfl, rfl, hi1⟩
                      have : i0 = i1 := by omega
                      subst this; rfl
            · exact ⟨litR false 1 2, by simp, (litHolds_litR_false ..).2 h12⟩
          · exact ⟨litR false 0 2, by simp, (litHolds_litR_false ..).2 h02⟩
    · by_contra hno
      push Not at hno
      have haux_i : ∀ i < ℓ + 3, ¬ R' (asn i) (asn i) := by
        intro i hi
        have hm := hno (litR true i i) (List.mem_append_left _ (List.mem_map.2 ⟨i, List.mem_range.2 hi, rfl⟩))
        rwa [litHolds_litR_true] at hm
      have hedge_i : ∀ i < ℓ + 2, R' (asn i) (asn (i + 1)) := by
        intro i hi
        have hm := hno (litR false i (i + 1)) (List.mem_append_right _ (List.mem_map.2 ⟨i, List.mem_range.2 hi, rfl⟩))
        rwa [litHolds_litR_false, not_not] at hm
      have h0 := haux_i 0 (by omega); rw [hSelfLoop (asn 0)] at h0
      cases hx0 : nodes[(asn 0).1] with
      | mainA a => exact h0 (Or.inl ⟨a, hx0⟩)
      | incF b => exact h0 (Or.inr ⟨b, hx0⟩)
      | retCh a i0 =>
          have hwalk : ∀ k ≤ ℓ + 2, nodes[(asn k).1] = WNode.retCh a (i0 + k) := by
            intro k
            induction k with
            | zero => intro _; simpa using hx0
            | succ k ih =>
                intro hk
                have hp := ih (by omega)
                have he := hedge_i k (by omega)
                cases hxk : nodes[(asn (k + 1)).1] <;> simp [R', wNodeRel, hp, hxk] at he
                rcases he with ⟨rfl, hi⟩; congr 1; omega
          have htop := hwalk (ℓ + 2) (Nat.le_refl _)
          have hmem : WNode.retCh a (i0 + (ℓ + 2)) ∈ nodes := htop ▸ List.getElem_mem (asn (ℓ + 2)).2
          have hlt := ((hMem_retCh a (i0 + (ℓ + 2))).1 hmem).2
          omega
      | freshAux s j i0 =>
          have hwalk : ∀ k ≤ ℓ + 2, nodes[(asn k).1] = WNode.freshAux s j (i0 + k) := by
            intro k
            induction k with
            | zero => intro _; simpa using hx0
            | succ k ih =>
                intro hk
                have hp := ih (by omega)
                have he := hedge_i k (by omega)
                cases hxk : nodes[(asn (k + 1)).1] <;> simp [R', wNodeRel, hp, hxk] at he
                rcases he with ⟨rfl, rfl, hi⟩; congr 1; omega
          have htop := hwalk (ℓ + 2) (Nat.le_refl _)
          have hmem : WNode.freshAux s j (i0 + (ℓ + 2)) ∈ nodes := htop ▸ List.getElem_mem (asn (ℓ + 2)).2
          rcases (hMem_fresh s j (i0 + (ℓ + 2))).1 hmem with ⟨_, _, u, _, _, hle, hlt⟩
          omega
  have hOwn'_char : ∀ x ch, OwnPred R' ℓ x ch →
      ∃ a ∈ A, nodes[x.1] = WNode.mainA a ∧ ∀ i : Fin (ℓ + 2), nodes[(ch i).1] = WNode.retCh a i.1 := by
    intro x ch hown
    have h0aux := hown.2.2.1 ⟨0, by omega⟩
    rw [hSelfLoop (ch ⟨0, by omega⟩)] at h0aux
    cases hc0 : nodes[(ch ⟨0, by omega⟩).1] with
    | mainA a => exact False.elim (h0aux (Or.inl ⟨a, hc0⟩))
    | incF b => exact False.elim (h0aux (Or.inr ⟨b, hc0⟩))
    | freshAux s j i0 =>
        have hwalk : ∀ (k : ℕ) (hk : k < ℓ + 2), nodes[(ch ⟨k, hk⟩).1] = WNode.freshAux s j (i0 + k) := by
          intro k
          induction k with
          | zero => intro _; simpa using hc0
          | succ k ih =>
              intro hk
              have hp := ih (by omega)
              have he := hown.2.2.2 k (by omega)
              cases hck : nodes[(ch ⟨k + 1, hk⟩).1] <;> simp [R', wNodeRel, hp, hck] at he
              rcases he with ⟨rfl, rfl, hi⟩; congr 1; omega
        have htop := hwalk (ℓ + 1) (by omega)
        have hmem : WNode.freshAux s j (i0 + (ℓ + 1)) ∈ nodes := htop ▸ List.getElem_mem (ch ⟨ℓ + 1, by omega⟩).2
        rcases (hMem_fresh s j (i0 + (ℓ + 1))).1 hmem with ⟨_, _, u, _, _, hle, hlt⟩
        omega
    | retCh a2 i0 =>
        have hwalk : ∀ (k : ℕ) (hk : k < ℓ + 2), nodes[(ch ⟨k, hk⟩).1] = WNode.retCh a2 (i0 + k) := by
          intro k
          induction k with
          | zero => intro _; simpa using hc0
          | succ k ih =>
              intro hk
              have hp := ih (by omega)
              have he := hown.2.2.2 k (by omega)
              cases hck : nodes[(ch ⟨k + 1, hk⟩).1] <;> simp [R', wNodeRel, hp, hck] at he
              rcases he with ⟨rfl, hi⟩; congr 1; omega
        have htop := hwalk (ℓ + 1) (by omega)
        have hmemTop : WNode.retCh a2 (i0 + (ℓ + 1)) ∈ nodes := htop ▸ List.getElem_mem (ch ⟨ℓ + 1, by omega⟩).2
        rcases (hMem_retCh a2 (i0 + (ℓ + 1))).1 hmemTop with ⟨ha2, hlt⟩
        have hi0 : i0 = 0 := by omega
        subst hi0
        have hrx0 : wNodeRel R chOf wit tp nodes[x.1] (WNode.retCh a2 0) := by
          have h1 := hown.2.1
          change wNodeRel R chOf wit tp nodes[x.1] nodes[(ch ⟨0, by omega⟩).1] at h1
          rwa [hc0] at h1
        cases hx : nodes[x.1] with
        | incF b => rw [hx] at hrx0; exact False.elim hrx0
        | retCh _ _ => rw [hx] at hrx0; dsimp only [wNodeRel] at hrx0; omega
        | freshAux _ _ _ => rw [hx] at hrx0; exact False.elim hrx0
        | mainA a1 =>
            have ha1 : a1 ∈ A := (hMem_mainA a1).1 (hx ▸ List.getElem_mem x.2)
            rw [hx] at hrx0
            rcases hrx0 with ⟨_, hra1z0⟩
            have hown1 := hchOf a1 (hA_comp a1 ha1)
            have hown2 := hchOf a2 (hA_comp a2 ha2)
            have hown1_ch2 : OwnPred R ℓ a1 (chOf a2) := ⟨hown1.1, hra1z0, hown2.2.2.1, hown2.2.2.2⟩
            have haeq : a1 = a2 := phi_owner_inj_z0 hOwner hown1_ch2 hown2 rfl
            subst haeq
            refine ⟨a1, ha1, rfl, fun ⟨i, hi⟩ => ?_⟩
            simpa using hwalk i hi
  let IsCore : Fin N' → Prop := fun x =>
    (∃ a, nodes[x.1] = WNode.mainA a) ∨ (∃ a i, nodes[x.1] = WNode.retCh a i)
  have hCore_inj : ∀ x y, IsCore x → IsCore y → (x = y ↔ proj x = proj y) := by
    intro x y hx hy
    constructor
    · intro h; subst h; rfl
    · intro hpeq
      apply hGet_inj
      rcases hx with ⟨a1, hx1⟩ | ⟨a1, i1, hx1⟩
      · have ha1 : a1 ∈ A := (hMem_mainA a1).1 (hx1 ▸ List.getElem_mem x.2)
        rcases hy with ⟨a2, hy2⟩ | ⟨a2, i2, hy2⟩
        · simp only [proj, wNodeProj, hx1, hy2] at hpeq; subst hpeq; rw [hx1, hy2]
        · rcases (hMem_retCh a2 i2).1 (hy2 ▸ List.getElem_mem y.2) with ⟨ha2, hi2⟩
          simp only [proj, wNodeProj, hx1, hy2, hi2, ↓reduceDIte] at hpeq
          have h1 := (hchOf a1 (hA_comp a1 ha1)).1
          have h2 := (hchOf a2 (hA_comp a2 ha2)).2.2.1 ⟨i2, hi2⟩
          rw [hpeq] at h1; exact False.elim (h2 h1)
      · rcases (hMem_retCh a1 i1).1 (hx1 ▸ List.getElem_mem x.2) with ⟨ha1, hi1⟩
        rcases hy with ⟨a2, hy2⟩ | ⟨a2, i2, hy2⟩
        · have ha2 : a2 ∈ A := (hMem_mainA a2).1 (hy2 ▸ List.getElem_mem y.2)
          simp only [proj, wNodeProj, hx1, hy2, hi1, ↓reduceDIte] at hpeq
          have h1 := (hchOf a1 (hA_comp a1 ha1)).2.2.1 ⟨i1, hi1⟩
          have h2 := (hchOf a2 (hA_comp a2 ha2)).1
          rw [hpeq] at h1; exact False.elim (h1 h2)
        · rcases (hMem_retCh a2 i2).1 (hy2 ▸ List.getElem_mem y.2) with ⟨ha2, hi2⟩
          simp only [proj, wNodeProj, hx1, hy2, hi1, hi2, ↓reduceDIte] at hpeq
          have hd := phi_owner_chains_disjoint hAux hOwner
            (hchOf a1 (hA_comp a1 ha1)) (hchOf a2 (hA_comp a2 ha2)) hpeq
          rcases hd with ⟨rfl, hieq⟩
          have : i1 = i2 := congrArg Fin.val hieq
          subst this; rw [hx1, hy2]
  have hCore_rel : ∀ x y, IsCore x → IsCore y → (R' x y ↔ R (proj x) (proj y)) := by
    intro x y hx hy
    rcases hx with ⟨a1, hx1⟩ | ⟨a1, i1, hx1⟩
    · rcases hy with ⟨a2, hy2⟩ | ⟨a2, i2, hy2⟩
      · simp only [R', wNodeRel, proj, wNodeProj, hx1, hy2]
      · rcases (hMem_retCh a2 i2).1 (hy2 ▸ List.getElem_mem y.2) with ⟨_, hi2⟩
        simp only [R', wNodeRel, proj, wNodeProj, hx1, hy2, hi2, ↓reduceDIte]
        exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨trivial, h⟩⟩
    · rcases (hMem_retCh a1 i1).1 (hx1 ▸ List.getElem_mem x.2) with ⟨ha1, hi1⟩
      rcases hy with ⟨a2, hy2⟩ | ⟨a2, i2, hy2⟩
      · have ha2 : a2 ∈ A := (hMem_mainA a2).1 (hy2 ▸ List.getElem_mem y.2)
        simp only [R', wNodeRel, proj, wNodeProj, hx1, hy2, hi1, ↓reduceDIte, false_iff]
        intro hr
        exact phi_aux_closed hAux ((hchOf a1 (hA_comp a1 ha1)).2.2.1 ⟨i1, hi1⟩) hr
          (hchOf a2 (hA_comp a2 ha2)).1
      · rcases (hMem_retCh a2 i2).1 (hy2 ▸ List.getElem_mem y.2) with ⟨ha2, hi2⟩
        simp only [R', wNodeRel, proj, wNodeProj, hx1, hy2, hi1, hi2, ↓reduceDIte]
        constructor
        · rintro ⟨rfl, rfl⟩
          exact (hchOf a1 (hA_comp a1 ha1)).2.2.2 i1 (by omega)
        · intro hr
          by_cases hlt : i1 < ℓ + 1
          · have hr1 := (hchOf a1 (hA_comp a1 ha1)).2.2.2 i1 hlt
            have heq := phi_aux_func hAux ((hchOf a1 (hA_comp a1 ha1)).2.2.1 ⟨i1, hi1⟩) hr1 hr
            have hd := phi_owner_chains_disjoint hAux hOwner
              (hchOf a1 (hA_comp a1 ha1)) (hchOf a2 (hA_comp a2 ha2)) heq
            exact ⟨hd.1, congrArg Fin.val hd.2⟩
          · exfalso
            have hi1eq : i1 = ℓ + 1 := by omega
            let p : Fin (ℓ + 3) → Fin N := fun k =>
              if h : k.1 < ℓ + 2 then chOf a1 ⟨k.1, h⟩ else chOf a2 ⟨i2, hi2⟩
            refine phi_aux_no_long_path hAux p ?_ ?_
            · intro k; dsimp only [p]; split_ifs
              · exact (hchOf a1 (hA_comp a1 ha1)).2.2.1 _
              · exact (hchOf a2 (hA_comp a2 ha2)).2.2.1 _
            · intro k hk; dsimp only [p]
              by_cases hk1 : k + 1 < ℓ + 2
              · have hk0 : k < ℓ + 2 := by omega
                simp only [hk0, hk1, ↓reduceDIte]
                exact (hchOf a1 (hA_comp a1 ha1)).2.2.2 k (by omega)
              · have hk0 : k < ℓ + 2 := by omega
                have hkeq : k = ℓ + 1 := by omega
                simp only [hk0, hk1, ↓reduceDIte]
                have h1 : (⟨k, hk0⟩ : Fin (ℓ + 2)) = ⟨i1, hi1⟩ := Fin.ext (by dsimp only; omega)
                rw [h1]; exact hr
  have hTransfer : ∀ (cl : List Literal) (B : ℕ), cl ∈ phiOfDomino D →
      (∀ k < B, ownGuard ℓ k ⊆ cl) →
      (∀ l ∈ cl, l.2.2.1 < B * (ℓ + 3) ∧ l.2.2.2 < B * (ℓ + 3)) →
      ∀ a' : ℕ → Fin N', ∃ l ∈ cl, litHolds R' a' l := by
    intro cl B hcl hguards hvars a'
    by_cases hall : ∀ k < B, ∀ l ∈ ownGuard ℓ k, ¬ litHolds R' a' l
    · have hInCore : ∀ v < B * (ℓ + 3), IsCore (a' v) := by
        intro v hv
        set k := v / (ℓ + 3)
        set r := v % (ℓ + 3)
        have hpos : 0 < ℓ + 3 := by omega
        have hklt : k < B := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hv)
        have hrlt : r < ℓ + 3 := Nat.mod_lt v hpos
        have hveq : v = blk ℓ k + r := by
          unfold blk; rw [Nat.mul_comm k (ℓ + 3)]; exact (Nat.div_add_mod v (ℓ + 3)).symm
        have hown := ownGuard_of_all_false (hall k hklt)
        rcases hOwn'_char _ _ hown with ⟨a, _, hwa, hcha⟩
        by_cases hr0 : r = 0
        · left; refine ⟨a, ?_⟩; rw [hveq, hr0, Nat.add_zero]; exact hwa
        · right; refine ⟨a, r - 1, ?_⟩
          have hr1 : r - 1 < ℓ + 2 := by omega
          have hveq2 : v = blk ℓ k + 1 + (r - 1) := by omega
          rw [hveq2]; exact hcha ⟨r - 1, hr1⟩
      rcases hSat (fun v => proj (a' v)) cl hcl with ⟨l, hl, hok⟩
      have hlv := hvars l hl
      exact ⟨l, hl, (litHolds_of_embed hCore_inj hCore_rel (hInCore _ hlv.1) (hInCore _ hlv.2)).2 hok⟩
    · push Not at hall
      rcases hall with ⟨k, hk, l, hl, hok⟩
      exact ⟨l, hguards k hk hl, hok⟩
  have hOwnGuard_vars : ∀ k B, k < B → ∀ l ∈ ownGuard ℓ k,
      l.2.2.1 < B * (ℓ + 3) ∧ l.2.2.2 < B * (ℓ + 3) := by
    intro k B hk l hl
    have hkb : blk ℓ k + (ℓ + 3) ≤ B * (ℓ + 3) := by
      unfold blk
      have h1 : (k + 1) * (ℓ + 3) ≤ B * (ℓ + 3) := Nat.mul_le_mul_right _ hk
      rw [Nat.add_mul, Nat.one_mul] at h1; exact h1
    unfold ownGuard at hl
    rcases List.mem_append.1 hl with h01 | h2
    · rcases List.mem_append.1 h01 with h0 | h1
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h0
        rcases h0 with rfl | rfl <;> simp only [litR] <;> omega
      · rcases List.mem_map.1 h1 with ⟨i, hi, rfl⟩
        rw [List.mem_range] at hi; simp only [litR]; omega
    · rcases List.mem_map.1 h2 with ⟨i, hi, rfl⟩
      rw [List.mem_range] at hi; simp only [litR]; omega
  have hW_lt : ∀ k B, k < B → wVar ℓ k < B * (ℓ + 3) := fun k B hk => by
    unfold wVar blk
    have h1 : (k + 1) * (ℓ + 3) ≤ B * (ℓ + 3) := Nat.mul_le_mul_right _ hk
    rw [Nat.add_mul, Nat.one_mul] at h1; omega
  have hZ_lt : ∀ k B, k < B → z0Var ℓ k < B * (ℓ + 3) := fun k B hk => by
    unfold z0Var blk
    have h1 : (k + 1) * (ℓ + 3) ≤ B * (ℓ + 3) := Nat.mul_le_mul_right _ hk
    rw [Nat.add_mul, Nat.one_mul] at h1; omega
  have hC_lt : ∀ k B c, k < B → c < ℓ → colVar ℓ k c < B * (ℓ + 3) := fun k B c hk hc => by
    unfold colVar blk
    have h1 : (k + 1) * (ℓ + 3) ≤ B * (ℓ + 3) := Nat.mul_le_mul_right _ hk
    rw [Nat.add_mul, Nat.one_mul] at h1; omega
  have hLt_lt : ∀ k B, k < B → ltVar ℓ k < B * (ℓ + 3) := fun k B hk => by
    unfold ltVar blk
    have h1 : (k + 1) * (ℓ + 3) ≤ B * (ℓ + 3) := Nat.mul_le_mul_right _ hk
    rw [Nat.add_mul, Nat.one_mul] at h1; omega
  intro a' cl hcl
  have hcl0 := hcl
  unfold phiOfDomino at hcl
  simp only [List.mem_append] at hcl
  rcases hcl with ((((((((h | h) | h) | h) | h) | h) | h) | h) | h)
  · exact hAux' a' cl h
  · unfold phiOwnerClauses at h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · refine hTransfer _ 2 hcl0 (fun k hk l hl => ?_) (fun l hl => ?_) a'
      · rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl
        · exact List.mem_append_left _ (List.mem_append_left _ hl)
        · exact List.mem_append_left _ (List.mem_append_right _ hl)
      · rcases List.mem_append.1 hl with hg | hr
        · rcases List.mem_append.1 hg with h0 | h1
          · exact hOwnGuard_vars 0 2 (by omega) l h0
          · exact hOwnGuard_vars 1 2 (by omega) l h1
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl
          · exact ⟨hZ_lt 0 2 (by omega), hZ_lt 1 2 (by omega)⟩
          · exact ⟨hW_lt 0 2 (by omega), hW_lt 1 2 (by omega)⟩
    · refine hTransfer _ 2 hcl0 (fun k hk l hl => ?_) (fun l hl => ?_) a'
      · rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl
        · exact List.mem_append_left _ (List.mem_append_left _ hl)
        · exact List.mem_append_left _ (List.mem_append_right _ hl)
      · rcases List.mem_append.1 hl with hg | hr
        · rcases List.mem_append.1 hg with h0 | h1
          · exact hOwnGuard_vars 0 2 (by omega) l h0
          · exact hOwnGuard_vars 1 2 (by omega) l h1
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl
          · exact ⟨hW_lt 0 2 (by omega), hW_lt 1 2 (by omega)⟩
          · exact ⟨hZ_lt 0 2 (by omega), hZ_lt 1 2 (by omega)⟩
  · unfold phiColorExClauses at h; rw [List.mem_flatten] at h
    rcases h with ⟨_, h1, h2⟩
    rcases List.mem_map.1 h1 with ⟨ca, hca, rfl⟩
    rcases List.mem_map.1 h2 with ⟨cb, hcb, rfl⟩
    rw [List.mem_range] at hca hcb
    refine hTransfer _ 2 hcl0 (fun k hk l hl => ?_) (fun l hl => ?_) a'
    · rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl
      · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hl))
      · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hl))
    · rcases List.mem_append.1 hl with h12 | h3
      · rcases List.mem_append.1 h12 with hg | hr
        · rcases List.mem_append.1 hg with h0 | h1'
          · exact hOwnGuard_vars 0 2 (by omega) l h0
          · exact hOwnGuard_vars 1 2 (by omega) l h1'
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl
          · exact ⟨hW_lt 0 2 (by omega), hC_lt 0 2 ca (by omega) hca⟩
          · exact ⟨hW_lt 1 2 (by omega), hC_lt 1 2 cb (by omega) hcb⟩
      · rcases List.mem_map.1 h3 with ⟨c, hc, rfl⟩; rw [List.mem_range] at hc
        exact ⟨hW_lt 0 2 (by omega), hC_lt 1 2 c (by omega) hc⟩
  · unfold phiColorUniqClauses at h; rw [List.mem_flatten] at h
    rcases h with ⟨_, h1, h2⟩
    rcases List.mem_map.1 h1 with ⟨c1, hc1, rfl⟩
    rcases List.mem_map.1 h2 with ⟨c2, hc2, rfl⟩
    rw [List.mem_range] at hc1; rw [List.mem_filter, List.mem_range] at hc2
    refine hTransfer _ 2 hcl0 (fun k hk l hl => ?_) (fun l hl => ?_) a'
    · rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl
      · exact List.mem_append_left _ (List.mem_append_left _ hl)
      · exact List.mem_append_left _ (List.mem_append_right _ hl)
    · rcases List.mem_append.1 hl with hg | hr
      · rcases List.mem_append.1 hg with h0 | h1'
        · exact hOwnGuard_vars 0 2 (by omega) l h0
        · exact hOwnGuard_vars 1 2 (by omega) l h1'
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl
        · exact ⟨hW_lt 0 2 (by omega), hC_lt 1 2 c1 (by omega) hc1⟩
        · exact ⟨hW_lt 0 2 (by omega), hC_lt 1 2 c2 (by omega) hc2.1⟩
  · unfold phiEdgeRootClauses at h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · refine hTransfer _ 2 hcl0 (fun k hk l hl => ?_) (fun l hl => ?_) a'
      · rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl
        · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hl))
        · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hl))
      · rcases List.mem_append.1 hl with h12 | h3
        · rcases List.mem_append.1 h12 with hg | hr
          · rcases List.mem_append.1 hg with h0 | h1'
            · exact hOwnGuard_vars 0 2 (by omega) l h0
            · exact hOwnGuard_vars 1 2 (by omega) l h1'
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
            rcases hr with rfl | rfl <;> exact ⟨hW_lt 0 2 (by omega), hW_lt 1 2 (by omega)⟩
        · rcases List.mem_map.1 h3 with ⟨c, hc, rfl⟩; rw [List.mem_range] at hc
          exact ⟨hW_lt 1 2 (by omega), hC_lt 1 2 c (by omega) hc⟩
    · refine hTransfer _ 3 hcl0 (fun k hk l hl => ?_) (fun l hl => ?_) a'
      · rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl | rfl | rfl
        · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hl)))
        · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hl)))
        · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hl))
      · rcases List.mem_append.1 hl with h12 | h3
        · rcases List.mem_append.1 h12 with hg | hmap
          · rcases List.mem_append.1 hg with h01 | h2
            · rcases List.mem_append.1 h01 with h0 | h1'
              · exact hOwnGuard_vars 0 3 (by omega) l h0
              · exact hOwnGuard_vars 1 3 (by omega) l h1'
            · exact hOwnGuard_vars 2 3 (by omega) l h2
          · rcases List.mem_map.1 hmap with ⟨c, hc, rfl⟩; rw [List.mem_range] at hc
            exact ⟨hW_lt 0 3 (by omega), hC_lt 0 3 c (by omega) hc⟩
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at h3
          rcases h3 with rfl | rfl | rfl
          · exact ⟨hW_lt 0 3 (by omega), hW_lt 1 3 (by omega)⟩
          · exact ⟨hW_lt 1 3 (by omega), hW_lt 2 3 (by omega)⟩
          · exact ⟨hW_lt 0 3 (by omega), hW_lt 2 3 (by omega)⟩
  · unfold phiHorizClauses at h; rw [List.mem_flatten] at h
    rcases h with ⟨_, h1, h2⟩
    rcases List.mem_map.1 h1 with ⟨c1, hc1, rfl⟩
    rcases List.mem_map.1 h2 with ⟨c2, hc2, rfl⟩
    rw [List.mem_range] at hc1; rw [List.mem_filter, List.mem_range] at hc2
    refine hTransfer _ 3 hcl0 (fun k hk l hl => ?_) (fun l hl => ?_) a'
    · rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl | rfl | rfl
      · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hl))
      · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hl))
      · exact List.mem_append_left _ (List.mem_append_right _ hl)
    · rcases List.mem_append.1 hl with hg | hr
      · rcases List.mem_append.1 hg with h01 | h2'
        · rcases List.mem_append.1 h01 with h0 | h1'
          · exact hOwnGuard_vars 0 3 (by omega) l h0
          · exact hOwnGuard_vars 1 3 (by omega) l h1'
        · exact hOwnGuard_vars 2 3 (by omega) l h2'
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl
        · exact ⟨hW_lt 0 3 (by omega), hW_lt 1 3 (by omega)⟩
        · exact ⟨hW_lt 0 3 (by omega), hW_lt 1 3 (by omega)⟩
        · exact ⟨hW_lt 0 3 (by omega), hC_lt 2 3 c1 (by omega) hc1⟩
        · exact ⟨hW_lt 1 3 (by omega), hC_lt 2 3 c2 (by omega) hc2.1⟩
  · unfold phiVertClauses at h; rw [List.mem_flatten] at h
    rcases h with ⟨_, h1, h2⟩
    rcases List.mem_map.1 h1 with ⟨c1, hc1, rfl⟩
    rcases List.mem_map.1 h2 with ⟨c2, hc2, rfl⟩
    rw [List.mem_range] at hc1; rw [List.mem_filter, List.mem_range] at hc2
    refine hTransfer _ 3 hcl0 (fun k hk l hl => ?_) (fun l hl => ?_) a'
    · rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl | rfl | rfl
      · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hl))
      · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hl))
      · exact List.mem_append_left _ (List.mem_append_right _ hl)
    · rcases List.mem_append.1 hl with hg | hr
      · rcases List.mem_append.1 hg with h01 | h2'
        · rcases List.mem_append.1 h01 with h0 | h1'
          · exact hOwnGuard_vars 0 3 (by omega) l h0
          · exact hOwnGuard_vars 1 3 (by omega) l h1'
        · exact hOwnGuard_vars 2 3 (by omega) l h2'
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl
        · exact ⟨hW_lt 1 3 (by omega), hW_lt 2 3 (by omega)⟩
        · exact ⟨hW_lt 1 3 (by omega), hW_lt 2 3 (by omega)⟩
        · exact ⟨hW_lt 0 3 (by omega), hC_lt 1 3 c1 (by omega) hc1⟩
        · exact ⟨hW_lt 0 3 (by omega), hC_lt 2 3 c2 (by omega) hc2.1⟩
  · unfold phiDegInterClauses at h; rcases List.mem_append.1 h with h1 | h2
    · rcases List.mem_map.1 h1 with ⟨ca, hca, rfl⟩; rw [List.mem_range] at hca
      refine hTransfer _ 4 hcl0 (fun k hk l hl => ?_) (fun l hl => ?_) a'
      · rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 by omega) with rfl | rfl | rfl | rfl
        · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hl)))
        · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hl)))
        · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hl))
        · exact List.mem_append_left _ (List.mem_append_right _ hl)
      · rcases List.mem_append.1 hl with hg | hr
        · simp only [List.mem_append] at hg
          rcases hg with (((h0 | h1') | h2') | h3')
          · exact hOwnGuard_vars 0 4 (by omega) l h0
          · exact hOwnGuard_vars 1 4 (by omega) l h1'
          · exact hOwnGuard_vars 2 4 (by omega) l h2'
          · exact hOwnGuard_vars 3 4 (by omega) l h3'
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact ⟨hW_lt 0 4 (by omega), hC_lt 0 4 ca (by omega) hca⟩
          · exact ⟨hW_lt 0 4 (by omega), hW_lt 1 4 (by omega)⟩
          · exact ⟨hW_lt 0 4 (by omega), hW_lt 1 4 (by omega)⟩
          · exact ⟨hW_lt 0 4 (by omega), hW_lt 2 4 (by omega)⟩
          · exact ⟨hW_lt 0 4 (by omega), hW_lt 2 4 (by omega)⟩
          · exact ⟨hW_lt 0 4 (by omega), hW_lt 3 4 (by omega)⟩
          · exact ⟨hW_lt 0 4 (by omega), hW_lt 3 4 (by omega)⟩
          · exact ⟨hW_lt 1 4 (by omega), hW_lt 2 4 (by omega)⟩
          · exact ⟨hW_lt 1 4 (by omega), hW_lt 3 4 (by omega)⟩
          · exact ⟨hW_lt 2 4 (by omega), hW_lt 3 4 (by omega)⟩
    · rcases List.mem_map.1 h2 with ⟨ca, hca, rfl⟩; rw [List.mem_range] at hca
      refine hTransfer _ 7 hcl0 (fun k hk l hl => ?_) (fun l hl => ?_) a'
      · rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 by omega) with
            rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hl))))))
        · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hl))))))
        · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hl)))))
        · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hl))))
        · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hl)))
        · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hl))
        · exact List.mem_append_left _ (List.mem_append_right _ hl)
      · rcases List.mem_append.1 hl with hg | hr
        · simp only [List.mem_append] at hg
          rcases hg with ((((((h0 | h1') | h2') | h3') | h4') | h5') | h6')
          · exact hOwnGuard_vars 0 7 (by omega) l h0
          · exact hOwnGuard_vars 1 7 (by omega) l h1'
          · exact hOwnGuard_vars 2 7 (by omega) l h2'
          · exact hOwnGuard_vars 3 7 (by omega) l h3'
          · exact hOwnGuard_vars 4 7 (by omega) l h4'
          · exact hOwnGuard_vars 5 7 (by omega) l h5'
          · exact hOwnGuard_vars 6 7 (by omega) l h6'
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
              rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact ⟨hW_lt 0 7 (by omega), hC_lt 0 7 ca (by omega) hca⟩
          · exact ⟨hW_lt 0 7 (by omega), hW_lt 1 7 (by omega)⟩
          · exact ⟨hW_lt 0 7 (by omega), hW_lt 1 7 (by omega)⟩
          · exact ⟨hW_lt 0 7 (by omega), hW_lt 2 7 (by omega)⟩
          · exact ⟨hW_lt 0 7 (by omega), hW_lt 2 7 (by omega)⟩
          · exact ⟨hW_lt 1 7 (by omega), hW_lt 2 7 (by omega)⟩
          · exact ⟨hW_lt 1 7 (by omega), hW_lt 3 7 (by omega)⟩
          · exact ⟨hW_lt 1 7 (by omega), hW_lt 3 7 (by omega)⟩
          · exact ⟨hW_lt 1 7 (by omega), hW_lt 4 7 (by omega)⟩
          · exact ⟨hW_lt 1 7 (by omega), hW_lt 4 7 (by omega)⟩
          · exact ⟨hW_lt 3 7 (by omega), hW_lt 4 7 (by omega)⟩
          · exact ⟨hW_lt 2 7 (by omega), hW_lt 5 7 (by omega)⟩
          · exact ⟨hW_lt 2 7 (by omega), hW_lt 5 7 (by omega)⟩
          · exact ⟨hW_lt 2 7 (by omega), hW_lt 6 7 (by omega)⟩
          · exact ⟨hW_lt 2 7 (by omega), hW_lt 6 7 (by omega)⟩
          · exact ⟨hW_lt 5 7 (by omega), hW_lt 6 7 (by omega)⟩
          · exact ⟨hW_lt 3 7 (by omega), hW_lt 5 7 (by omega)⟩
          · exact ⟨hW_lt 3 7 (by omega), hW_lt 6 7 (by omega)⟩
          · exact ⟨hW_lt 4 7 (by omega), hW_lt 5 7 (by omega)⟩
          · exact ⟨hW_lt 4 7 (by omega), hW_lt 6 7 (by omega)⟩
  · unfold phiLtClauses at h; rcases List.mem_append.1 h with h1 | h2
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
      rcases h1 with rfl | rfl
      · refine hTransfer _ 1 hcl0 (fun k hk l hl => ?_) (fun l hl => ?_) a'
        · have hk0 : k = 0 := by omega
          subst hk0; exact List.mem_append_left _ hl
        · rcases List.mem_append.1 hl with hg | hr
          · exact hOwnGuard_vars 0 1 (by omega) l hg
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; subst hr
            exact ⟨hW_lt 0 1 (by omega), hLt_lt 0 1 (by omega)⟩
      · refine hTransfer _ 3 hcl0 (fun k hk l hl => ?_) (fun l hl => ?_) a'
        · rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl | rfl | rfl
          · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hl))
          · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hl))
          · exact List.mem_append_left _ (List.mem_append_right _ hl)
        · rcases List.mem_append.1 hl with hg | hr
          · rcases List.mem_append.1 hg with h01 | h2'
            · rcases List.mem_append.1 h01 with h0 | h1'
              · exact hOwnGuard_vars 0 3 (by omega) l h0
              · exact hOwnGuard_vars 1 3 (by omega) l h1'
            · exact hOwnGuard_vars 2 3 (by omega) l h2'
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
            rcases hr with rfl | rfl | rfl
            · exact ⟨hW_lt 0 3 (by omega), hLt_lt 1 3 (by omega)⟩
            · exact ⟨hW_lt 1 3 (by omega), hLt_lt 2 3 (by omega)⟩
            · exact ⟨hW_lt 0 3 (by omega), hLt_lt 2 3 (by omega)⟩
    · rcases List.mem_map.1 h2 with ⟨ca, hca, rfl⟩; rw [List.mem_range] at hca
      refine hTransfer _ 2 hcl0 (fun k hk l hl => ?_) (fun l hl => ?_) a'
      · rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl
        · exact List.mem_append_left _ (List.mem_append_left _ hl)
        · exact List.mem_append_left _ (List.mem_append_right _ hl)
      · rcases List.mem_append.1 hl with hg | hr
        · rcases List.mem_append.1 hg with h0 | h1'
          · exact hOwnGuard_vars 0 2 (by omega) l h0
          · exact hOwnGuard_vars 1 2 (by omega) l h1'
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl | rfl | rfl
          · exact ⟨hW_lt 0 2 (by omega), hC_lt 0 2 ca (by omega) hca⟩
          · exact ⟨hW_lt 0 2 (by omega), hW_lt 1 2 (by omega)⟩
          · exact ⟨hW_lt 0 2 (by omega), hW_lt 1 2 (by omega)⟩
          · exact ⟨hW_lt 0 2 (by omega), hLt_lt 1 2 (by omega)⟩

private theorem wNode_truthSet_corr {N ℓ : ℕ}
    {R : Fin N → Fin N → Prop} {π : Fin N → ℕ → Prop} {φ : List Token} {f : Fin N → Prop}
    {A F : List (Fin N)} {chOf : Fin N → Fin (ℓ + 2) → Fin N}
    {stkAt : ℕ → List (Fin N → Prop)}
    {wit : Fin N → Fin φ.length → Option (Fin N)} {tp : Fin N → ℕ}
    {w : Fin N} {nodes : List (WNode N)}
    (hAux : FrameSat R (phiAuxClauses ℓ)) (hOwner : FrameSat R (phiOwnerClauses ℓ))
    (hTs : truthSet R π φ = some f)
    (hstkAt : ∀ k, (φ.take k).foldl (stepTok R π) (some []) = some (stkAt k))
    (htp_stk : ∀ u v, tp u = tp v → ∀ (k : ℕ) (_ : k ≤ φ.length) (g : Fin N → Prop),
      g ∈ stkAt k → (g u ↔ g v))
    (hwit_spec : ∀ u (j : Fin φ.length) v, wit u j = some v →
      φ[j.1] = Sum.inr 2 ∧ R u v ∧ ∃ g tl, stkAt j.1 = g :: tl ∧ g v)
    (hwit_of_dia : ∀ u (j : Fin φ.length) g tl,
      φ[j.1] = Sum.inr 2 → stkAt j.1 = g :: tl →
      (∃ v, R u v ∧ g v) → ∃ v, wit u j = some v ∧ R u v ∧ g v)
    (hA_comp : ∀ a ∈ A, Complete R ℓ a)
    (hA_closed : ∀ a ∈ A, ∀ (j : Fin φ.length) v, wit a j = some v → Complete R ℓ v → v ∈ A)
    (hA_rep : ∀ u : Fin N, Complete R ℓ u → ∃ a ∈ A, tp a = tp u)
    (hF_inc : ∀ b ∈ F, R b b ∧ ¬ Complete R ℓ b)
    (hF_rep : ∀ u : Fin N, R u u → ¬ Complete R ℓ u → ∃ b ∈ F, tp b = tp u)
    (hchOf : ∀ a, Complete R ℓ a → OwnPred R ℓ a (chOf a))
    (hMem_mainA : ∀ a, WNode.mainA a ∈ nodes ↔ a ∈ A)
    (hMem_incF : ∀ b, WNode.incF b ∈ nodes ↔ b ∈ F)
    (hMem_retCh : ∀ a i, WNode.retCh a i ∈ nodes ↔ a ∈ A ∧ i < ℓ + 2)
    (hMem_fresh : ∀ s j i, WNode.freshAux s j i ∈ nodes ↔
      s ∈ A ++ F ∧ ∃ (hj : j < φ.length) (u : Fin N), wit s ⟨j, hj⟩ = some u ∧
        ¬ R u u ∧ auxTailLen R ℓ u ≤ ℓ ∧ i < auxTailLen R ℓ u + 1) :
    ∃ f' : Fin nodes.length → Prop,
      truthSet (fun x y : Fin nodes.length => wNodeRel R chOf wit tp nodes[x.1] nodes[y.1])
        (fun x p => π (wNodeProj R w chOf wit nodes[x.1]) p) φ = some f' ∧
      ∀ u', f' u' ↔ f (wNodeProj R w chOf wit nodes[u'.1]) := by
  let N' := nodes.length
  let R' : Fin N' → Fin N' → Prop := fun x y => wNodeRel R chOf wit tp nodes[x.1] nodes[y.1]
  let proj : Fin N' → Fin N := fun x => wNodeProj R w chOf wit nodes[x.1]
  have hIdxOf : ∀ x ∈ nodes, ∃ i : Fin N', nodes[i.1] = x := by
    intro x hx
    rcases List.getElem_of_mem hx with ⟨k, hk, rfl⟩
    exact ⟨⟨k, hk⟩, rfl⟩
  refine truthSet_proj_corr hTs proj (fun _ _ _ => Iff.rfl) ?_ ?_
  · intro k hk g tl htok hsk u' ⟨v, hrv, hgv⟩
    have hsk_eq : stkAt k = g :: tl := Option.some.inj (by rw [← hstkAt k, hsk])
    have hu'_mem : nodes[u'.1] ∈ nodes := List.getElem_mem u'.2
    cases hxu : nodes[u'.1] with
    | mainA a =>
        rw [hxu] at hu'_mem
        have ha : a ∈ A := (hMem_mainA a).1 hu'_mem
        simp only [proj, wNodeProj, hxu] at hrv
        rcases hwit_of_dia a ⟨k, hk⟩ g tl htok hsk_eq ⟨v, hrv, hgv⟩ with ⟨u, hwu, hrau, hgu⟩
        by_cases huu : R u u
        · by_cases hcu : Complete R ℓ u
          · have huA : u ∈ A := hA_closed a ha ⟨k, hk⟩ u hwu hcu
            rcases hIdxOf (WNode.mainA u) ((hMem_mainA u).2 huA) with ⟨v', hv'⟩
            exact ⟨v', by simp [wNodeRel, hv', hrau], by simpa [proj, wNodeProj, hv'] using hgu⟩
          · rcases hF_rep u huu hcu with ⟨b, hbF, htpb⟩
            rcases hIdxOf (WNode.incF b) ((hMem_incF b).2 hbF) with ⟨v', hv'⟩
            refine ⟨v', by simp only [wNodeRel, hv']; exact ⟨⟨k, hk⟩, u, hwu, huu, hcu, htpb.symm⟩, ?_⟩
            simp only [proj, wNodeProj, hv']
            exact (htp_stk u b htpb.symm k (by omega) g (by rw [hsk_eq]; exact List.mem_cons_self ..)).1 hgu
        · have hsp := auxTailLen_spec hAux huu
          by_cases htop : auxTailLen R ℓ u = ℓ + 1
          · rcases (auxTailLen_eq_top_iff_own hAux (hchOf a (hA_comp a ha)).1 huu hrau).1 htop with ⟨ch, hown, hc0⟩
            have hcheq : ch = chOf a := phi_owner_chain_eq hAux hOwner hown (hchOf a (hA_comp a ha))
            have huz0 : u = chOf a ⟨0, by omega⟩ := hc0.symm.trans (congrFun hcheq _)
            rcases hIdxOf (WNode.retCh a 0) ((hMem_retCh a 0).2 ⟨ha, by omega⟩) with ⟨v', hv'⟩
            refine ⟨v', ?_, ?_⟩
            · simp only [wNodeRel, hv']; exact ⟨by omega, (hchOf a (hA_comp a ha)).2.1⟩
            · simp only [proj, wNodeProj, hv', show 0 < ℓ + 2 by omega, ↓reduceDIte]
              rwa [← huz0]
          · have hle : auxTailLen R ℓ u ≤ ℓ := by omega
            have hmemF : WNode.freshAux a k 0 ∈ nodes := (hMem_fresh a k 0).2
              ⟨List.mem_append_left _ ha, hk, u, hwu, huu, hle, by omega⟩
            rcases hIdxOf (WNode.freshAux a k 0) hmemF with ⟨v', hv'⟩
            refine ⟨v', by simp [wNodeRel, hv'], ?_⟩
            simp only [proj, wNodeProj, hv', hk, ↓reduceDIte, hwu, auxIter]
            exact hgu
    | incF b =>
        rw [hxu] at hu'_mem
        have hb : b ∈ F := (hMem_incF b).1 hu'_mem
        simp only [proj, wNodeProj, hxu] at hrv
        rcases hwit_of_dia b ⟨k, hk⟩ g tl htok hsk_eq ⟨v, hrv, hgv⟩ with ⟨u, hwu, hrbu, hgu⟩
        by_cases huu : R u u
        · by_cases hcu : Complete R ℓ u
          · rcases hA_rep u hcu with ⟨a, haA, htpa⟩
            rcases hIdxOf (WNode.mainA a) ((hMem_mainA a).2 haA) with ⟨v', hv'⟩
            refine ⟨v', by simp only [wNodeRel, hv']; exact ⟨⟨k, hk⟩, u, hwu, hcu, htpa.symm⟩, ?_⟩
            simp only [proj, wNodeProj, hv']
            exact (htp_stk u a htpa.symm k (by omega) g (by rw [hsk_eq]; exact List.mem_cons_self ..)).1 hgu
          · rcases hF_rep u huu hcu with ⟨b2, hb2F, htpb2⟩
            rcases hIdxOf (WNode.incF b2) ((hMem_incF b2).2 hb2F) with ⟨v', hv'⟩
            refine ⟨v', by simp only [wNodeRel, hv']; exact Or.inr ⟨⟨k, hk⟩, u, hwu, huu, hcu, htpb2.symm⟩, ?_⟩
            simp only [proj, wNodeProj, hv']
            exact (htp_stk u b2 htpb2.symm k (by omega) g (by rw [hsk_eq]; exact List.mem_cons_self ..)).1 hgu
        · have hsp := auxTailLen_spec hAux huu
          have hle : auxTailLen R ℓ u ≤ ℓ := by
            by_contra hgt
            have htop : auxTailLen R ℓ u = ℓ + 1 := by omega
            rcases (auxTailLen_eq_top_iff_own hAux (hF_inc b hb).1 huu hrbu).1 htop with ⟨ch, hown, _⟩
            exact (hF_inc b hb).2 ⟨ch, hown⟩
          have hmemF : WNode.freshAux b k 0 ∈ nodes := (hMem_fresh b k 0).2
            ⟨List.mem_append_right _ hb, hk, u, hwu, huu, hle, by omega⟩
          rcases hIdxOf (WNode.freshAux b k 0) hmemF with ⟨v', hv'⟩
          refine ⟨v', by simp [wNodeRel, hv'], ?_⟩
          simp only [proj, wNodeProj, hv', hk, ↓reduceDIte, hwu, auxIter]
          exact hgu
    | retCh a i =>
        rw [hxu] at hu'_mem
        rcases (hMem_retCh a i).1 hu'_mem with ⟨ha, hi⟩
        simp only [proj, wNodeProj, hxu, hi, ↓reduceDIte] at hrv
        have hilt : i < ℓ + 1 := by
          by_contra hge
          have hieq : i = ℓ + 1 := by omega
          let p : Fin (ℓ + 3) → Fin N := fun r =>
            if h : r.1 < ℓ + 2 then chOf a ⟨r.1, h⟩ else v
          refine phi_aux_no_long_path hAux p ?_ ?_
          · intro r; dsimp only [p]; split_ifs
            · exact (hchOf a (hA_comp a ha)).2.2.1 _
            · exact phi_aux_closed hAux ((hchOf a (hA_comp a ha)).2.2.1 ⟨i, hi⟩) hrv
          · intro r hr; dsimp only [p]
            by_cases hr1 : r + 1 < ℓ + 2
            · have hr0 : r < ℓ + 2 := by omega
              simp only [hr0, hr1, ↓reduceDIte]
              exact (hchOf a (hA_comp a ha)).2.2.2 r (by omega)
            · have hr0 : r < ℓ + 2 := by omega
              have hreq : r = ℓ + 1 := by omega
              simp only [hr0, hr1, ↓reduceDIte]
              have h1 : (⟨r, hr0⟩ : Fin (ℓ + 2)) = ⟨i, hi⟩ := Fin.ext (by dsimp only; omega)
              rw [h1]; exact hrv
        have hv_eq : v = chOf a ⟨i + 1, by omega⟩ :=
          phi_aux_func hAux ((hchOf a (hA_comp a ha)).2.2.1 ⟨i, hi⟩) hrv
            ((hchOf a (hA_comp a ha)).2.2.2 i hilt)
        rcases hIdxOf (WNode.retCh a (i + 1)) ((hMem_retCh a (i + 1)).2 ⟨ha, by omega⟩) with ⟨v', hv'⟩
        refine ⟨v', by simp [wNodeRel, hv'], ?_⟩
        simp only [proj, wNodeProj, hv', show i + 1 < ℓ + 2 by omega, ↓reduceDIte]
        rwa [← hv_eq]
    | freshAux s j i =>
        rw [hxu] at hu'_mem
        rcases (hMem_fresh s j i).1 hu'_mem with ⟨hs, hj, u, hwu, huu, hule, hilt⟩
        have hsp := auxTailLen_spec hAux huu
        have hsi := hsp.2.1 i (by omega)
        cases hiter_i : auxIter R u i with
        | none => rw [hiter_i] at hsi; cases hsi
        | some ui =>
            simp only [proj, wNodeProj, hxu, hj, ↓reduceDIte, hwu, hiter_i] at hrv
            have huiaux : ¬ R ui ui := auxIter_aux_of_aux hAux huu i ui hiter_i
            have hnext : auxNext R ui = some v := by
              unfold auxNext
              have hex : ∃ v', R ui v' := ⟨v, hrv⟩
              simp only [hex, ↓reduceDIte, Option.some.injEq]
              exact phi_aux_func hAux huiaux (Classical.choose_spec hex) hrv
            have hiter_s : auxIter R u (i + 1) = some v := by
              unfold auxIter; rw [hiter_i]; dsimp only; exact hnext
            have hi_lt2 : i + 1 < auxTailLen R ℓ u + 1 := by
              by_contra hge
              have hieq : i + 1 = auxTailLen R ℓ u + 1 := by omega
              rw [hieq, hsp.2.2] at hiter_s; cases hiter_s
            have hmem2 : WNode.freshAux s j (i + 1) ∈ nodes := (hMem_fresh s j (i + 1)).2
              ⟨hs, hj, u, hwu, huu, hule, hi_lt2⟩
            rcases hIdxOf (WNode.freshAux s j (i + 1)) hmem2 with ⟨v', hv'⟩
            refine ⟨v', by simp [wNodeRel, hv'], ?_⟩
            simp only [proj, wNodeProj, hv', hj, ↓reduceDIte, hwu, hiter_s]
            exact hgv
  · intro k hk g tl _ hsk u' v' hrv' hgv'
    have hsk_eq : stkAt k = g :: tl := Option.some.inj (by rw [← hstkAt k, hsk])
    have hg_mem : g ∈ stkAt k := by rw [hsk_eq]; exact List.mem_cons_self ..
    have hv'_mem : nodes[v'.1] ∈ nodes := List.getElem_mem v'.2
    cases hxu : nodes[u'.1] with
    | mainA a =>
        cases hxv : nodes[v'.1] with
        | mainA a2 =>
            simp only [wNodeRel, hxu, hxv] at hrv'
            exact ⟨a2, by simpa [proj, wNodeProj, hxu] using hrv', by simpa [proj, wNodeProj, hxv] using hgv'⟩
        | retCh a2 i =>
            simp only [wNodeRel, hxu, hxv] at hrv'
            rcases hrv' with ⟨hi, hr⟩
            exact ⟨chOf a2 ⟨i, hi⟩, by simpa [proj, wNodeProj, hxu] using hr,
              by simpa [proj, wNodeProj, hxv, hi] using hgv'⟩
        | incF b =>
            simp only [wNodeRel, hxu, hxv] at hrv'
            rcases hrv' with ⟨j, v, hwv, _, _, htpv⟩
            have hrav : R a v := (hwit_spec a j v hwv).2.1
            have hgv : g v := (htp_stk v b htpv k (by omega) g hg_mem).2 (by simpa [proj, wNodeProj, hxv] using hgv')
            exact ⟨v, by simpa [proj, wNodeProj, hxu] using hrav, hgv⟩
        | freshAux s j i =>
            simp only [wNodeRel, hxu, hxv] at hrv'
            rcases hrv' with ⟨hs_eq, rfl⟩
            subst hs_eq
            rw [hxv] at hv'_mem
            rcases (hMem_fresh s j 0).1 hv'_mem with ⟨_, hj, u, hwu, _, _, _⟩
            have hrau : R s u := (hwit_spec s ⟨j, hj⟩ u hwu).2.1
            simp only [proj, wNodeProj, hxv, hj, ↓reduceDIte, hwu, auxIter] at hgv'
            exact ⟨u, by simpa [proj, wNodeProj, hxu] using hrau, hgv'⟩
    | incF b =>
        cases hxv : nodes[v'.1] with
        | mainA a =>
            simp only [wNodeRel, hxu, hxv] at hrv'
            rcases hrv' with ⟨j, v, hwv, _, htpv⟩
            have hrbv : R b v := (hwit_spec b j v hwv).2.1
            have hgv : g v := (htp_stk v a htpv k (by omega) g hg_mem).2 (by simpa [proj, wNodeProj, hxv] using hgv')
            exact ⟨v, by simpa [proj, wNodeProj, hxu] using hrbv, hgv⟩
        | incF b2 =>
            simp only [wNodeRel, hxu, hxv] at hrv'
            rcases hrv' with rfl | ⟨j, v, hwv, _, _, htpv⟩
            · have hb : b ∈ F := (hMem_incF b).1 (hxu ▸ List.getElem_mem u'.2)
              exact ⟨b, by simpa [proj, wNodeProj, hxu] using (hF_inc b hb).1,
                by simpa [proj, wNodeProj, hxv] using hgv'⟩
            · have hrbv : R b v := (hwit_spec b j v hwv).2.1
              have hgv : g v := (htp_stk v b2 htpv k (by omega) g hg_mem).2 (by simpa [proj, wNodeProj, hxv] using hgv')
              exact ⟨v, by simpa [proj, wNodeProj, hxu] using hrbv, hgv⟩
        | retCh _ _ => simp [wNodeRel, hxu, hxv] at hrv'
        | freshAux s j i =>
            simp only [wNodeRel, hxu, hxv] at hrv'
            rcases hrv' with ⟨hs_eq, rfl⟩
            subst hs_eq
            rw [hxv] at hv'_mem
            rcases (hMem_fresh s j 0).1 hv'_mem with ⟨_, hj, u, hwu, _, _, _⟩
            have hrbu : R s u := (hwit_spec s ⟨j, hj⟩ u hwu).2.1
            simp only [proj, wNodeProj, hxv, hj, ↓reduceDIte, hwu, auxIter] at hgv'
            exact ⟨u, by simpa [proj, wNodeProj, hxu] using hrbu, hgv'⟩
    | retCh a1 i1 =>
        cases hxv : nodes[v'.1] with
        | mainA _ => simp [wNodeRel, hxu, hxv] at hrv'
        | incF _ => simp [wNodeRel, hxu, hxv] at hrv'
        | freshAux _ _ _ => simp [wNodeRel, hxu, hxv] at hrv'
        | retCh a2 i2 =>
            simp only [wNodeRel, hxu, hxv] at hrv'
            rcases hrv' with ⟨rfl, rfl⟩
            rcases (hMem_retCh a1 (i1 + 1)).1 (hxv ▸ hv'_mem) with ⟨ha1, hi2⟩
            have hi1 : i1 < ℓ + 2 := by omega
            simp only [proj, wNodeProj, hxv, hi2, ↓reduceDIte] at hgv'
            refine ⟨chOf a1 ⟨i1 + 1, hi2⟩, ?_, hgv'⟩
            simp only [proj, wNodeProj, hxu, hi1, ↓reduceDIte]
            exact (hchOf a1 (hA_comp a1 ha1)).2.2.2 i1 (by omega)
    | freshAux s1 j1 i1 =>
        cases hxv : nodes[v'.1] with
        | mainA _ => simp [wNodeRel, hxu, hxv] at hrv'
        | incF _ => simp [wNodeRel, hxu, hxv] at hrv'
        | retCh _ _ => simp [wNodeRel, hxu, hxv] at hrv'
        | freshAux s2 j2 i2 =>
            simp only [wNodeRel, hxu, hxv] at hrv'
            rcases hrv' with ⟨rfl, rfl, rfl⟩
            rcases (hMem_fresh s1 j1 (i1 + 1)).1 (hxv ▸ hv'_mem) with ⟨_, hj, u, hwu, huu, _, hi2⟩
            have hsp := auxTailLen_spec hAux huu
            have hs2 := hsp.2.1 (i1 + 1) (by omega)
            cases hiter2 : auxIter R u (i1 + 1) with
            | none => rw [hiter2] at hs2; cases hs2
            | some v2 =>
                rcases auxIter_some_prev hiter2 with ⟨v1, hiter1, hv12⟩
                simp only [proj, wNodeProj, hxv, hj, ↓reduceDIte, hwu, hiter2] at hgv'
                refine ⟨v2, ?_, hgv'⟩
                simp only [proj, wNodeProj, hxu, hj, ↓reduceDIte, hwu, hiter1]
                exact hv12

private theorem bounded_finSat_of_not_tilesSquare {D : Domino} {K : ℕ}
    (hℓ : 1 ≤ D.1) (hNo : ¬ TilesSquare D K) (φ : List Token)
    (hSatFin : FinSat (phiOfDomino D) φ) :
    ∃ (N' : ℕ), N' ≤ boundFinMeta K D.1 φ ∧
      ∃ (R' : Fin N' → Fin N' → Prop) (π' : Fin N' → ℕ → Prop) (f' : Fin N' → Prop) (w' : Fin N'),
        FrameSat R' (phiOfDomino D) ∧ truthSet R' π' φ = some f' ∧ f' w' := by
  classical
  rcases hSatFin with ⟨N, R, π, f, w, hSat, hTs, hfw⟩
  by_cases hww : R w w
  swap
  · exact bounded_finSat_aux_case hSat hTs hfw hww
  set ℓ := D.1
  have hK2 : 2 ≤ K := two_le_of_not_tilesSquare hℓ hNo
  have hGroups := phi_extract_groups hSat
  have hAux := hGroups.1
  have hOwner := hGroups.2.1
  have hMainFold : φ.foldl (stepTok R π) (some []) = some [f] := by
    unfold truthSet at hTs
    cases h : φ.foldl (stepTok R π) (some []) with
    | none => rw [h] at hTs; cases hTs
    | some ls =>
        rw [h] at hTs
        cases ls with
        | nil => cases hTs
        | cons g tl =>
            cases tl with
            | nil => simp at hTs; subst hTs; rfl
            | cons _ _ => cases hTs
  set m := φ.length
  let stkAt : (k : ℕ) → List (Fin N → Prop) := fun k =>
    Classical.choose (foldl_stepTok_take_some hMainFold k)
  have hstkAt : ∀ k, (φ.take k).foldl (stepTok R π) (some []) = some (stkAt k) :=
    fun k => Classical.choose_spec (foldl_stepTok_take_some hMainFold k)
  have hstk_ne : ∀ j : Fin m, stkAt (j.1 + 1) ≠ [] := by
    intro j
    have h1 := hstkAt (j.1 + 1)
    rw [foldl_take_succ_eq _ _ _ j.1 j.2, hstkAt j.1] at h1
    exact stepTok_some_nonempty h1
  let headAt : Fin m → Fin N → Prop := fun j =>
    match h : stkAt (j.1 + 1) with
    | [] => False.elim (hstk_ne j h)
    | g :: _ => g
  have hheadAt_eq : ∀ j : Fin m, ∃ tl, stkAt (j.1 + 1) = headAt j :: tl := by
    intro j; dsimp only [headAt]
    split
    · rename_i heq; exact False.elim (hstk_ne j heq)
    · rename_i g tl heq; exact ⟨tl, heq⟩
  have hstk_mem_head : ∀ (k : ℕ) (hk : k ≤ m) (g : Fin N → Prop), g ∈ stkAt k →
      ∃ j : Fin m, j.1 < k ∧ g = headAt j := by
    intro k
    induction k with
    | zero =>
        intro _ g hg
        have h0 := hstkAt 0
        simp only [List.take_zero, List.foldl_nil, Option.some.injEq] at h0
        rw [← h0] at hg; cases hg
    | succ k ih =>
        intro hk g hg
        have hklt : k < m := by omega
        rcases hheadAt_eq ⟨k, hklt⟩ with ⟨tl1, htl1⟩
        have hstep := hstkAt (k + 1)
        rw [foldl_take_succ_eq _ _ _ k hklt, hstkAt k, htl1] at hstep
        rw [htl1, List.mem_cons] at hg
        rcases hg with rfl | hgtl
        · exact ⟨⟨k, hklt⟩, by dsimp only; omega, rfl⟩
        · have hsub : g ∈ stkAt k := by
            cases htok : φ[k] with
            | inl p =>
                rw [htok] at hstep; simp only [stepTok, Option.some.injEq, List.cons.injEq] at hstep
                rw [hstep.2]; exact hgtl
            | inr c =>
                rw [htok] at hstep
                rcases fin3_cases c with rfl | rfl | rfl
                · cases hsk : stkAt k with
                  | nil => rw [hsk] at hstep; simp [stepTok] at hstep
                  | cons _ tl0 =>
                      rw [hsk] at hstep; simp only [stepTok, Option.some.injEq, List.cons.injEq] at hstep
                      rw [hstep.2]; exact List.mem_cons_of_mem _ hgtl
                · cases hsk : stkAt k with
                  | nil => rw [hsk] at hstep; simp [stepTok] at hstep
                  | cons _ tl0 =>
                      cases tl0 with
                      | nil => rw [hsk] at hstep; simp [stepTok] at hstep
                      | cons _ tl00 =>
                          rw [hsk] at hstep; simp only [stepTok, Option.some.injEq, List.cons.injEq] at hstep
                          rw [hstep.2]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hgtl)
                · cases hsk : stkAt k with
                  | nil => rw [hsk] at hstep; simp [stepTok] at hstep
                  | cons _ tl0 =>
                      rw [hsk] at hstep; simp only [stepTok, Option.some.injEq, List.cons.injEq] at hstep
                      rw [hstep.2]; exact List.mem_cons_of_mem _ hgtl
          rcases ih (by omega) g hsub with ⟨j, hj, rfl⟩
          exact ⟨j, by omega, rfl⟩
  let tp : Fin N → ℕ := fun u =>
    encodeBitsBool (fun k => if h : k < m then decide (headAt ⟨k, h⟩ u) else false) m
  have htp_lt : ∀ u, tp u < 2 ^ m := fun u => encodeBitsBool_lt _ m
  have htp_iff : ∀ u v, tp u = tp v → ∀ j : Fin m, headAt j u ↔ headAt j v := by
    intro u v heq j
    have hb : bitAt (tp u) j.1 = bitAt (tp v) j.1 := congrArg (fun x => bitAt x j.1) heq
    dsimp only [tp] at hb
    rw [bitAt_encodeBitsBool _ m j.1 j.2, bitAt_encodeBitsBool _ m j.1 j.2] at hb
    simp only [j.2, ↓reduceDIte] at hb
    simpa [decide_eq_decide] using hb
  have htp_stk : ∀ u v, tp u = tp v → ∀ (k : ℕ) (hk : k ≤ m) (g : Fin N → Prop),
      g ∈ stkAt k → (g u ↔ g v) := by
    intro u v heq k hk g hg
    rcases hstk_mem_head k hk g hg with ⟨j, _, rfl⟩
    exact htp_iff u v heq j
  let wit : Fin N → Fin m → Option (Fin N) := fun u j =>
    if φ[j.1] = Sum.inr 2 then
      match stkAt j.1 with
      | g :: _ => if h : ∃ v, R u v ∧ g v then some (Classical.choose h) else none
      | [] => none
    else none
  have hwit_spec : ∀ u (j : Fin m) v, wit u j = some v →
      φ[j.1] = Sum.inr 2 ∧ R u v ∧ ∃ g tl, stkAt j.1 = g :: tl ∧ g v := by
    intro u j v hv
    dsimp only [wit] at hv
    split_ifs at hv with htok
    cases hsk : stkAt j.1 with
    | nil => rw [hsk] at hv; cases hv
    | cons g tl =>
        rw [hsk] at hv; dsimp only at hv
        split_ifs at hv with hex
        simp only [Option.some.injEq] at hv
        subst hv
        exact ⟨htok, (Classical.choose_spec hex).1, g, tl, rfl, (Classical.choose_spec hex).2⟩
  have hwit_of_dia : ∀ u (j : Fin m) g tl,
      φ[j.1] = Sum.inr 2 → stkAt j.1 = g :: tl →
      (∃ v, R u v ∧ g v) → ∃ v, wit u j = some v ∧ R u v ∧ g v := by
    intro u j g tl htok hsk hex
    dsimp only [wit]
    simp only [htok, ↓reduceIte, hsk, hex, ↓reduceDIte]
    exact ⟨Classical.choose hex, rfl, (Classical.choose_spec hex).1, (Classical.choose_spec hex).2⟩
  let pickA0 : ℕ → List (Fin N) := fun t =>
    if Complete R ℓ w ∧ tp w = t then [w]
    else if h : ∃ u : Fin N, Complete R ℓ u ∧ tp u = t then [Classical.choose h]
    else []
  let A0 : List (Fin N) := ((List.range (2 ^ m)).map pickA0).flatten.dedup
  have hA0_comp : ∀ a ∈ A0, Complete R ℓ a := by
    intro a ha
    rw [List.mem_dedup, List.mem_flatten] at ha
    rcases ha with ⟨l, hl, hal⟩
    rcases List.mem_map.1 hl with ⟨t, _, rfl⟩
    dsimp only [pickA0] at hal
    split_ifs at hal with h1 h2
    · simp at hal; subst hal; exact h1.1
    · simp at hal; subst hal; exact (Classical.choose_spec h2).1
    · cases hal
  have hA0_len : A0.length ≤ 2 ^ m := by
    calc A0.length ≤ ((List.range (2 ^ m)).map pickA0).flatten.length := list_length_dedup_le _
      _ ≤ (List.range (2 ^ m)).length * 1 := list_flatten_map_length_le _ _ 1 (fun t _ => by
          dsimp only [pickA0]; split_ifs <;> simp)
      _ = 2 ^ m := by rw [List.length_range, Nat.mul_one]
  have hA0_rep : ∀ u : Fin N, Complete R ℓ u → ∃ a ∈ A0, tp a = tp u := by
    intro u hu
    have ht : tp u ∈ List.range (2 ^ m) := List.mem_range.2 (htp_lt u)
    by_cases hw1 : Complete R ℓ w ∧ tp w = tp u
    · refine ⟨w, ?_, hw1.2⟩
      rw [List.mem_dedup, List.mem_flatten]
      exact ⟨[w], List.mem_map.2 ⟨tp u, ht, by dsimp only [pickA0]; simp [hw1]⟩, List.mem_cons_self ..⟩
    · have hex : ∃ v : Fin N, Complete R ℓ v ∧ tp v = tp u := ⟨u, hu, rfl⟩
      refine ⟨Classical.choose hex, ?_, (Classical.choose_spec hex).2⟩
      rw [List.mem_dedup, List.mem_flatten]
      exact ⟨[Classical.choose hex],
        List.mem_map.2 ⟨tp u, ht, by dsimp only [pickA0]; simp [hw1, hex]⟩, List.mem_cons_self ..⟩
  have hA0_w : Complete R ℓ w → w ∈ A0 := by
    intro hcw
    rw [List.mem_dedup, List.mem_flatten]
    exact ⟨[w], List.mem_map.2 ⟨tp w, List.mem_range.2 (htp_lt w),
      by dsimp only [pickA0]; simp [hcw]⟩, List.mem_cons_self ..⟩
  let stepA : List (Fin N) → List (Fin N) := fun L =>
    (L ++ (L.map (fun a => (List.finRange m).filterMap (fun j =>
      match wit a j with
      | some v => if Complete R ℓ v then some v else none
      | none => none))).flatten).dedup
  let iterA : ℕ → List (Fin N) := fun d => Nat.rec A0 (fun _ acc => stepA acc) d
  have hiterA_sub : ∀ d a, a ∈ iterA d → a ∈ iterA (d + 1) := by
    intro d a ha
    change a ∈ stepA (iterA d)
    dsimp only [stepA]; rw [List.mem_dedup]; exact List.mem_append_left _ ha
  have hiterA_mono : ∀ d₁ d₂, d₁ ≤ d₂ → ∀ a, a ∈ iterA d₁ → a ∈ iterA d₂ := by
    intro d₁ d₂ hle a ha
    induction d₂ with
    | zero =>
        have h0 : d₁ = 0 := by omega
        subst h0; exact ha
    | succ d₂ ih =>
        by_cases h1 : d₁ ≤ d₂
        · exact hiterA_sub d₂ a (ih h1)
        · have heq : d₁ = d₂ + 1 := by omega
          subst heq; exact ha
  have hiterA_comp : ∀ d a, a ∈ iterA d → Complete R ℓ a := by
    intro d
    induction d with
    | zero => exact hA0_comp
    | succ d ih =>
        intro a ha
        change a ∈ stepA (iterA d) at ha
        dsimp only [stepA] at ha; rw [List.mem_dedup, List.mem_append] at ha
        rcases ha with h1 | h2
        · exact ih a h1
        · rw [List.mem_flatten] at h2
          rcases h2 with ⟨l, hl, hal⟩
          rcases List.mem_map.1 hl with ⟨b, _, rfl⟩
          rw [List.mem_filterMap] at hal
          rcases hal with ⟨j, _, hj⟩
          cases hw : wit b j with
          | none => rw [hw] at hj; cases hj
          | some v =>
              rw [hw] at hj; dsimp only at hj
              split_ifs at hj with hcv
              simp only [Option.some.injEq] at hj; subst hj; exact hcv
  have hiterA_wit_mem : ∀ d a (j : Fin m) v, a ∈ iterA d → wit a j = some v →
      Complete R ℓ v → v ∈ iterA (d + 1) := by
    intro d a j v ha hwv hcv
    change v ∈ stepA (iterA d)
    dsimp only [stepA]; rw [List.mem_dedup]
    refine List.mem_append_right _ (List.mem_flatten.2 ⟨_, List.mem_map.2 ⟨a, ha, rfl⟩,
      List.mem_filterMap.2 ⟨j, List.mem_finRange j, by rw [hwv]; simp [hcv]⟩⟩)
  have hiterA_len : ∀ d, (iterA d).length ≤ 2 ^ m * (m + 1) ^ d := by
    intro d
    induction d with
    | zero => simpa [iterA] using hA0_len
    | succ d ih =>
        change (stepA (iterA d)).length ≤ 2 ^ m * (m + 1) ^ (d + 1)
        dsimp only [stepA]
        have h1 := list_length_dedup_le (iterA d ++ ((iterA d).map (fun a => (List.finRange m).filterMap
          (fun j => match wit a j with | some v => if Complete R ℓ v then some v else none | none => none))).flatten)
        rw [List.length_append] at h1
        have h2 : (((iterA d).map (fun a => (List.finRange m).filterMap (fun j =>
            match wit a j with | some v => if Complete R ℓ v then some v else none | none => none))).flatten).length ≤
            (iterA d).length * m :=
          list_flatten_map_length_le _ _ m (fun a _ => by
            calc ((List.finRange m).filterMap _).length ≤ (List.finRange m).length := List.length_filterMap_le _ _
              _ = m := List.length_finRange)
        have h3 : (iterA d).length + (iterA d).length * m = (iterA d).length * (m + 1) := by
          rw [Nat.mul_add, Nat.mul_one]; omega
        rw [Nat.pow_succ, ← Nat.mul_assoc]
        have h4 : (iterA d).length * (m + 1) ≤ (2 ^ m * (m + 1) ^ d) * (m + 1) :=
          Nat.mul_le_mul_right (m + 1) ih
        omega
  have hiterA_chain : ∀ d, 1 ≤ d → ∀ x ∈ iterA d, x ∉ iterA (d - 1) →
      ∃ s : Fin (d + 1) → Fin N, s ⟨d, by omega⟩ = x ∧ (∀ i, Complete R ℓ (s i)) ∧
        ∀ (i : ℕ) (hi : i < d), R (s ⟨i, by omega⟩) (s ⟨i + 1, by omega⟩) ∧
          s ⟨i, by omega⟩ ≠ s ⟨i + 1, by omega⟩ := by
    intro d
    induction d with
    | zero => intro h0; omega
    | succ d ih =>
        intro _ x hx hxnot
        change x ∈ stepA (iterA d) at hx
        dsimp only [stepA] at hx; rw [List.mem_dedup, List.mem_append] at hx
        have hxnot' : x ∉ iterA d := by simpa using hxnot
        rcases hx with h1 | h2
        · exact False.elim (hxnot' h1)
        · rw [List.mem_flatten] at h2
          rcases h2 with ⟨l, hl, hxl⟩
          rcases List.mem_map.1 hl with ⟨a, ha, rfl⟩
          rw [List.mem_filterMap] at hxl
          rcases hxl with ⟨j, _, hj⟩
          cases hwv : wit a j with
          | none => rw [hwv] at hj; cases hj
          | some v =>
              rw [hwv] at hj; dsimp only at hj
              split_ifs at hj with hcv
              simp only [Option.some.injEq] at hj; subst hj
              have hax : R a v := (hwit_spec a j v hwv).2.1
              have hne : a ≠ v := fun h => hxnot' (h ▸ ha)
              cases d with
              | zero =>
                  refine ⟨fun i => if i.1 = 0 then a else v, by simp, fun i => ?_, fun i hi => ?_⟩
                  · dsimp only; split_ifs
                    · exact hiterA_comp 0 a ha
                    · exact hcv
                  · have hi0 : i = 0 := by omega
                    subst hi0; simpa using ⟨hax, hne⟩
              | succ d' =>
                  have hanot : a ∉ iterA d' := fun had =>
                    hxnot' (hiterA_wit_mem d' a j v had hwv hcv)
                  rcases ih (by omega) a ha (by simpa using hanot) with ⟨s0, hs0end, hs0c, hs0step⟩
                  let s : Fin (d' + 2 + 1) → Fin N := fun i =>
                    if h : i.1 ≤ d' + 1 then s0 ⟨i.1, by omega⟩ else v
                  refine ⟨s, by simp [s], fun i => ?_, fun i hi => ?_⟩
                  · dsimp only [s]; split_ifs
                    · exact hs0c _
                    · exact hcv
                  · dsimp only [s]
                    by_cases h1 : i + 1 ≤ d' + 1
                    · have h0 : i ≤ d' + 1 := by omega
                      simp only [h0, h1, ↓reduceDIte]
                      exact hs0step i (by omega)
                    · have hi_eq : i = d' + 1 := by omega
                      have h0 : i ≤ d' + 1 := by omega
                      simp only [h0, h1, ↓reduceDIte]
                      have hseq : s0 ⟨i, by omega⟩ = a := by
                        rw [← hs0end]; congr 1; exact Fin.ext hi_eq
                      rw [hseq]; exact ⟨hax, hne⟩
  let A : List (Fin N) := (iterA (K - 1)).dedup
  have hA_nodup : A.Nodup := List.nodup_dedup _
  have hA_comp : ∀ a ∈ A, Complete R ℓ a := fun a ha => hiterA_comp (K - 1) a (List.mem_dedup.1 ha)
  have hA_closed : ∀ a ∈ A, ∀ (j : Fin m) v, wit a j = some v → Complete R ℓ v → v ∈ A := by
    intro a ha j v hwv hcv
    rw [List.mem_dedup]
    refine Classical.byContradiction fun hvnot => ?_
    have hvK : v ∈ iterA K := by
      have h1 := hiterA_wit_mem (K - 1) a j v (List.mem_dedup.1 ha) hwv hcv
      have hKeq : K - 1 + 1 = K := by omega
      rwa [hKeq] at h1
    rcases hiterA_chain K (by omega) v hvK hvnot with ⟨s, _, hscomp, hsstep⟩
    exact phi_no_strict_walk hSat hNo s hscomp hsstep
  have hA_len : A.length ≤ 2 ^ m * (m + 1) ^ K := by
    calc A.length ≤ (iterA (K - 1)).length := list_length_dedup_le _
      _ ≤ 2 ^ m * (m + 1) ^ (K - 1) := hiterA_len (K - 1)
      _ ≤ 2 ^ m * (m + 1) ^ K := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega))
  have hA_of_A0 : ∀ a ∈ A0, a ∈ A := fun a ha =>
    List.mem_dedup.2 (hiterA_mono 0 (K - 1) (Nat.zero_le _) a ha)
  let pickF : ℕ → List (Fin N) := fun t =>
    if ¬ Complete R ℓ w ∧ tp w = t then [w]
    else if h : ∃ u : Fin N, R u u ∧ ¬ Complete R ℓ u ∧ tp u = t then [Classical.choose h]
    else []
  let F : List (Fin N) := ((List.range (2 ^ m)).map pickF).flatten.dedup
  have hF_nodup : F.Nodup := List.nodup_dedup _
  have hF_inc : ∀ b ∈ F, R b b ∧ ¬ Complete R ℓ b := by
    intro b hb
    rw [List.mem_dedup, List.mem_flatten] at hb
    rcases hb with ⟨l, hl, hbl⟩
    rcases List.mem_map.1 hl with ⟨t, _, rfl⟩
    dsimp only [pickF] at hbl
    split_ifs at hbl with h1 h2
    · simp at hbl; subst hbl; exact ⟨hww, h1.1⟩
    · simp at hbl; subst hbl; exact ⟨(Classical.choose_spec h2).1, (Classical.choose_spec h2).2.1⟩
    · cases hbl
  have hF_len : F.length ≤ 2 ^ m := by
    calc F.length ≤ ((List.range (2 ^ m)).map pickF).flatten.length := list_length_dedup_le _
      _ ≤ (List.range (2 ^ m)).length * 1 := list_flatten_map_length_le _ _ 1 (fun t _ => by
          dsimp only [pickF]; split_ifs <;> simp)
      _ = 2 ^ m := by rw [List.length_range, Nat.mul_one]
  have hF_rep : ∀ u : Fin N, R u u → ¬ Complete R ℓ u → ∃ b ∈ F, tp b = tp u := by
    intro u hu hinc
    have ht : tp u ∈ List.range (2 ^ m) := List.mem_range.2 (htp_lt u)
    by_cases hw1 : ¬ Complete R ℓ w ∧ tp w = tp u
    · refine ⟨w, ?_, hw1.2⟩
      rw [List.mem_dedup, List.mem_flatten]
      exact ⟨[w], List.mem_map.2 ⟨tp u, ht, by dsimp only [pickF]; simp [hw1]⟩, List.mem_cons_self ..⟩
    · have hex : ∃ v : Fin N, R v v ∧ ¬ Complete R ℓ v ∧ tp v = tp u := ⟨u, hu, hinc, rfl⟩
      refine ⟨Classical.choose hex, ?_, (Classical.choose_spec hex).2.2⟩
      rw [List.mem_dedup, List.mem_flatten]
      exact ⟨[Classical.choose hex],
        List.mem_map.2 ⟨tp u, ht, by dsimp only [pickF]; simp [hw1, hex]⟩, List.mem_cons_self ..⟩
  have hF_w : ¬ Complete R ℓ w → w ∈ F := by
    intro hinc
    rw [List.mem_dedup, List.mem_flatten]
    exact ⟨[w], List.mem_map.2 ⟨tp w, List.mem_range.2 (htp_lt w),
      by dsimp only [pickF]; simp [hinc]⟩, List.mem_cons_self ..⟩
  let chOf : Fin N → Fin (ℓ + 2) → Fin N := fun a =>
    if h : Complete R ℓ a then Classical.choose h else fun _ => w
  have hchOf : ∀ a, Complete R ℓ a → OwnPred R ℓ a (chOf a) := by
    intro a ha; dsimp only [chOf]; simp only [ha, ↓reduceDIte]; exact Classical.choose_spec ha
  let nodesMainA : List (WNode N) := A.map WNode.mainA
  let nodesIncF : List (WNode N) := F.map WNode.incF
  let nodesRetCh : List (WNode N) :=
    (A.map (fun a => (List.range (ℓ + 2)).map (fun i => WNode.retCh a i))).flatten
  let freshFor : Fin N → Fin m → List (WNode N) := fun s j =>
    match wit s j with
    | some u =>
        if ¬ R u u ∧ auxTailLen R ℓ u ≤ ℓ then
          (List.range (auxTailLen R ℓ u + 1)).map (fun i => WNode.freshAux s j.1 i)
        else []
    | none => []
  let nodesFresh : List (WNode N) :=
    ((A ++ F).map (fun s => ((List.finRange m).map (fun j => freshFor s j)).flatten)).flatten
  let nodes : List (WNode N) := nodesMainA ++ nodesIncF ++ nodesRetCh ++ nodesFresh
  have hAF_nodup : (A ++ F).Nodup := by
    rw [List.nodup_append]
    exact ⟨hA_nodup, hF_nodup, fun a ha b hb heq => (hF_inc b hb).2 (heq ▸ hA_comp a ha)⟩
  have hNodes_nodup : nodes.Nodup := by
    have h1 : nodesMainA.Nodup := hA_nodup.map (fun _ _ h => by cases h; rfl)
    have h2 : nodesIncF.Nodup := hF_nodup.map (fun _ _ h => by cases h; rfl)
    have h3 : nodesRetCh.Nodup := list_nodup_flatten_disjoint hA_nodup
      (fun a _ => List.nodup_range.map (fun _ _ h => by cases h; rfl))
      (fun a _ b _ hab x hx1 hx2 => by
        rcases List.mem_map.1 hx1 with ⟨i1, _, rfl⟩
        rcases List.mem_map.1 hx2 with ⟨i2, _, heq⟩; cases heq; exact hab rfl)
    have h4 : nodesFresh.Nodup := list_nodup_flatten_disjoint hAF_nodup
      (fun s _ => list_nodup_flatten_disjoint (List.nodup_finRange m)
        (fun j _ => by
          dsimp only [freshFor]; cases wit s j with
          | none => simp
          | some u =>
              dsimp only; split_ifs
              · exact List.nodup_range.map (fun _ _ h => by cases h; rfl)
              · simp)
        (fun j1 _ j2 _ hj12 x hx1 hx2 => by
          dsimp only [freshFor] at hx1 hx2
          cases h1' : wit s j1 with
          | none => rw [h1'] at hx1; cases hx1
          | some u1 =>
              rw [h1'] at hx1; dsimp only at hx1; split_ifs at hx1; swap; · cases hx1
              rcases List.mem_map.1 hx1 with ⟨i1, _, rfl⟩
              cases h2' : wit s j2 with
              | none => rw [h2'] at hx2; cases hx2
              | some u2 =>
                  rw [h2'] at hx2; dsimp only at hx2; split_ifs at hx2; swap; · cases hx2
                  rcases List.mem_map.1 hx2 with ⟨i2, _, heq⟩
                  injection heq with _ hj_eq _
                  exact hj12 (Fin.ext hj_eq.symm)))
      (fun s1 _ s2 _ hs12 x hx1 hx2 => by
        rw [List.mem_flatten] at hx1 hx2
        rcases hx1 with ⟨l1, hl1, hx1⟩; rcases List.mem_map.1 hl1 with ⟨j1, _, rfl⟩
        rcases hx2 with ⟨l2, hl2, hx2⟩; rcases List.mem_map.1 hl2 with ⟨j2, _, rfl⟩
        dsimp only [freshFor] at hx1 hx2
        cases h1' : wit s1 j1 with
        | none => rw [h1'] at hx1; cases hx1
        | some u1 =>
            rw [h1'] at hx1; dsimp only at hx1; split_ifs at hx1; swap; · cases hx1
            rcases List.mem_map.1 hx1 with ⟨i1, _, rfl⟩
            cases h2' : wit s2 j2 with
            | none => rw [h2'] at hx2; cases hx2
            | some u2 =>
                rw [h2'] at hx2; dsimp only at hx2; split_ifs at hx2; swap; · cases hx2
                rcases List.mem_map.1 hx2 with ⟨i2, _, heq⟩
                injection heq with hs_eq _ _
                exact hs12 hs_eq.symm)
    have hdisj_ctor : ∀ (L1 L2 : List (WNode N)),
        L1.Nodup → L2.Nodup → (∀ x ∈ L1, ∀ y ∈ L2, x ≠ y) → (L1 ++ L2).Nodup :=
      fun _ _ hl1 hl2 hd => List.nodup_append.2 ⟨hl1, hl2, hd⟩
    have hM1 : ∀ x ∈ nodesMainA, ∃ a, x = WNode.mainA a := fun x hx => by
      rcases List.mem_map.1 hx with ⟨a, _, rfl⟩; exact ⟨a, rfl⟩
    have hM2 : ∀ x ∈ nodesIncF, ∃ b, x = WNode.incF b := fun x hx => by
      rcases List.mem_map.1 hx with ⟨b, _, rfl⟩; exact ⟨b, rfl⟩
    have hM3 : ∀ x ∈ nodesRetCh, ∃ a i, x = WNode.retCh a i := fun x hx => by
      rw [List.mem_flatten] at hx; rcases hx with ⟨l, hl, hxl⟩
      rcases List.mem_map.1 hl with ⟨a, _, rfl⟩
      rcases List.mem_map.1 hxl with ⟨i, _, rfl⟩; exact ⟨a, i, rfl⟩
    have hM4 : ∀ x ∈ nodesFresh, ∃ s j i, x = WNode.freshAux s j i := fun x hx => by
      rw [List.mem_flatten] at hx; rcases hx with ⟨l, hl, hxl⟩
      rcases List.mem_map.1 hl with ⟨s, _, rfl⟩
      rw [List.mem_flatten] at hxl; rcases hxl with ⟨l2, hl2, hxl2⟩
      rcases List.mem_map.1 hl2 with ⟨j, _, rfl⟩
      dsimp only [freshFor] at hxl2
      cases hw : wit s j with
      | none => rw [hw] at hxl2; cases hxl2
      | some u =>
          rw [hw] at hxl2; dsimp only at hxl2; split_ifs at hxl2; swap; · cases hxl2
          rcases List.mem_map.1 hxl2 with ⟨i, _, rfl⟩; exact ⟨s, j.1, i, rfl⟩
    have h12 := hdisj_ctor _ _ h1 h2 (fun x hx y hy => by
      rcases hM1 x hx with ⟨_, rfl⟩; rcases hM2 y hy with ⟨_, rfl⟩; simp)
    have h123 := hdisj_ctor _ _ h12 h3 (fun x hx y hy => by
      rcases hM3 y hy with ⟨_, _, rfl⟩
      rcases List.mem_append.1 hx with hx1 | hx2
      · rcases hM1 x hx1 with ⟨_, rfl⟩; simp
      · rcases hM2 x hx2 with ⟨_, rfl⟩; simp)
    exact hdisj_ctor _ _ h123 h4 (fun x hx y hy => by
      rcases hM4 y hy with ⟨_, _, _, rfl⟩
      rcases List.mem_append.1 hx with hx12 | hx3
      · rcases List.mem_append.1 hx12 with hx1 | hx2
        · rcases hM1 x hx1 with ⟨_, rfl⟩; simp
        · rcases hM2 x hx2 with ⟨_, rfl⟩; simp
      · rcases hM3 x hx3 with ⟨_, _, rfl⟩; simp)
  have hMem_mainA : ∀ a, WNode.mainA a ∈ nodes ↔ a ∈ A := by
    intro a; constructor
    · intro h
      simp only [nodes, List.mem_append] at h
      rcases h with (((h | h) | h) | h)
      · rcases List.mem_map.1 h with ⟨a', ha', heq⟩; cases heq; exact ha'
      · rcases List.mem_map.1 h with ⟨_, _, heq⟩; cases heq
      · rw [List.mem_flatten] at h; rcases h with ⟨_, hl, hxl⟩
        rcases List.mem_map.1 hl with ⟨_, _, rfl⟩; rcases List.mem_map.1 hxl with ⟨_, _, heq⟩; cases heq
      · rw [List.mem_flatten] at h; rcases h with ⟨_, hl, hxl⟩
        rcases List.mem_map.1 hl with ⟨s, _, rfl⟩; rw [List.mem_flatten] at hxl
        rcases hxl with ⟨_, hl2, hxl2⟩; rcases List.mem_map.1 hl2 with ⟨j, _, rfl⟩
        dsimp only [freshFor] at hxl2; cases hw : wit s j with
        | none => rw [hw] at hxl2; cases hxl2
        | some u =>
            rw [hw] at hxl2; dsimp only at hxl2; split_ifs at hxl2; swap; · cases hxl2
            rcases List.mem_map.1 hxl2 with ⟨_, _, heq⟩; cases heq
    · intro ha
      exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_map.2 ⟨a, ha, rfl⟩)))
  have hMem_incF : ∀ b, WNode.incF b ∈ nodes ↔ b ∈ F := by
    intro b; constructor
    · intro h
      simp only [nodes, List.mem_append] at h
      rcases h with (((h | h) | h) | h)
      · rcases List.mem_map.1 h with ⟨_, _, heq⟩; cases heq
      · rcases List.mem_map.1 h with ⟨b', hb', heq⟩; cases heq; exact hb'
      · rw [List.mem_flatten] at h; rcases h with ⟨_, hl, hxl⟩
        rcases List.mem_map.1 hl with ⟨_, _, rfl⟩; rcases List.mem_map.1 hxl with ⟨_, _, heq⟩; cases heq
      · rw [List.mem_flatten] at h; rcases h with ⟨_, hl, hxl⟩
        rcases List.mem_map.1 hl with ⟨s, _, rfl⟩; rw [List.mem_flatten] at hxl
        rcases hxl with ⟨_, hl2, hxl2⟩; rcases List.mem_map.1 hl2 with ⟨j, _, rfl⟩
        dsimp only [freshFor] at hxl2; cases hw : wit s j with
        | none => rw [hw] at hxl2; cases hxl2
        | some u =>
            rw [hw] at hxl2; dsimp only at hxl2; split_ifs at hxl2; swap; · cases hxl2
            rcases List.mem_map.1 hxl2 with ⟨_, _, heq⟩; cases heq
    · intro hb
      exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_map.2 ⟨b, hb, rfl⟩)))
  have hMem_retCh : ∀ a i, WNode.retCh a i ∈ nodes ↔ a ∈ A ∧ i < ℓ + 2 := by
    intro a i; constructor
    · intro h
      simp only [nodes, List.mem_append] at h
      rcases h with (((h | h) | h) | h)
      · rcases List.mem_map.1 h with ⟨_, _, heq⟩; cases heq
      · rcases List.mem_map.1 h with ⟨_, _, heq⟩; cases heq
      · rw [List.mem_flatten] at h; rcases h with ⟨_, hl, hxl⟩
        rcases List.mem_map.1 hl with ⟨a', ha', rfl⟩
        rcases List.mem_map.1 hxl with ⟨i', hi', heq⟩; cases heq
        exact ⟨ha', List.mem_range.1 hi'⟩
      · rw [List.mem_flatten] at h; rcases h with ⟨_, hl, hxl⟩
        rcases List.mem_map.1 hl with ⟨s, _, rfl⟩; rw [List.mem_flatten] at hxl
        rcases hxl with ⟨_, hl2, hxl2⟩; rcases List.mem_map.1 hl2 with ⟨j, _, rfl⟩
        dsimp only [freshFor] at hxl2; cases hw : wit s j with
        | none => rw [hw] at hxl2; cases hxl2
        | some u =>
            rw [hw] at hxl2; dsimp only at hxl2; split_ifs at hxl2; swap; · cases hxl2
            rcases List.mem_map.1 hxl2 with ⟨_, _, heq⟩; cases heq
    · rintro ⟨ha, hi⟩
      refine List.mem_append_left _ (List.mem_append_right _ (List.mem_flatten.2
        ⟨_, List.mem_map.2 ⟨a, ha, rfl⟩, List.mem_map.2 ⟨i, List.mem_range.2 hi, rfl⟩⟩))
  have hMem_fresh : ∀ s j i, WNode.freshAux s j i ∈ nodes ↔
      s ∈ A ++ F ∧ ∃ (hj : j < m) (u : Fin N), wit s ⟨j, hj⟩ = some u ∧
        ¬ R u u ∧ auxTailLen R ℓ u ≤ ℓ ∧ i < auxTailLen R ℓ u + 1 := by
    intro s j i; constructor
    · intro h
      simp only [nodes, List.mem_append] at h
      rcases h with (((h | h) | h) | h)
      · rcases List.mem_map.1 h with ⟨_, _, heq⟩; cases heq
      · rcases List.mem_map.1 h with ⟨_, _, heq⟩; cases heq
      · rw [List.mem_flatten] at h; rcases h with ⟨_, hl, hxl⟩
        rcases List.mem_map.1 hl with ⟨_, _, rfl⟩; rcases List.mem_map.1 hxl with ⟨_, _, heq⟩; cases heq
      · rw [List.mem_flatten] at h; rcases h with ⟨_, hl, hxl⟩
        rcases List.mem_map.1 hl with ⟨s', hs', rfl⟩; rw [List.mem_flatten] at hxl
        rcases hxl with ⟨_, hl2, hxl2⟩; rcases List.mem_map.1 hl2 with ⟨j', _, rfl⟩
        dsimp only [freshFor] at hxl2
        cases hw : wit s' j' with
        | none => rw [hw] at hxl2; cases hxl2
        | some u =>
            rw [hw] at hxl2; dsimp only at hxl2
            split_ifs at hxl2 with hu; swap; · cases hxl2
            rcases List.mem_map.1 hxl2 with ⟨i', hi', heq⟩
            injection heq with hs_eq hj_eq hi_eq
            subst hs_eq; subst hi_eq
            have hj_lt : j < m := hj_eq ▸ j'.2
            have hjeq_fin : (⟨j, hj_lt⟩ : Fin m) = j' := Fin.ext hj_eq.symm
            exact ⟨hs', hj_lt, u, by rwa [hjeq_fin], hu.1, hu.2, List.mem_range.1 hi'⟩
    · rintro ⟨hs, hj, u, hw, hu1, hu2, hi⟩
      refine List.mem_append_right _ (List.mem_flatten.2
        ⟨_, List.mem_map.2 ⟨s, hs, rfl⟩, List.mem_flatten.2
          ⟨_, List.mem_map.2 ⟨⟨j, hj⟩, List.mem_finRange _, rfl⟩, ?_⟩⟩)
      dsimp only [freshFor]; rw [hw]; dsimp only
      have hu12 : ¬ R u u ∧ auxTailLen R ℓ u ≤ ℓ := ⟨hu1, hu2⟩
      simp only [hu12]
      exact List.mem_map.2 ⟨i, List.mem_range.2 hi, rfl⟩
  set N' := nodes.length
  have hN'_le : N' ≤ boundFinMeta K ℓ φ := by
    have h1 : nodesMainA.length = A.length := List.length_map _
    have h2 : nodesIncF.length = F.length := List.length_map _
    have h3 : nodesRetCh.length ≤ A.length * (ℓ + 2) :=
      list_flatten_map_length_le A _ (ℓ + 2) (fun _ _ => by simp)
    have h4 : nodesFresh.length ≤ (A.length + F.length) * (m * (ℓ + 1)) := by
      have h4a := list_flatten_map_length_le (A ++ F)
        (fun s => ((List.finRange m).map (fun j => freshFor s j)).flatten) (m * (ℓ + 1))
        (fun s _ => by
          have hb := list_flatten_map_length_le (List.finRange m) (fun j => freshFor s j) (ℓ + 1)
            (fun j _ => by
              dsimp only [freshFor]; cases wit s j with
              | none => simp
              | some u =>
                  dsimp only; split_ifs with hu
                  · rw [List.length_map, List.length_range]; omega
                  · simp)
          rwa [List.length_finRange] at hb)
      rwa [List.length_append] at h4a
    have hlen : N' = nodesMainA.length + nodesIncF.length + nodesRetCh.length + nodesFresh.length := by
      simp [N', nodes, List.length_append, Nat.add_assoc]
    have hmul : (A.length + F.length) * (1 + (ℓ + 2) + m * (ℓ + 1)) =
        A.length + F.length + A.length * (ℓ + 2) + F.length * (ℓ + 2) +
        (A.length + F.length) * (m * (ℓ + 1)) := by
      rw [Nat.mul_add, Nat.mul_add, Nat.mul_one, Nat.add_mul A.length F.length (ℓ + 2)]; omega
    have hAF_le : A.length + F.length ≤ 2 ^ m * (m + 1) ^ K + 2 ^ m := Nat.add_le_add hA_len hF_len
    have hprod := Nat.mul_le_mul_right (1 + (ℓ + 2) + m * (ℓ + 1)) hAF_le
    change N' ≤ (2 ^ m * (m + 1) ^ K + 2 ^ m) * (1 + (ℓ + 2) + m * (ℓ + 1)) + (ℓ + 2)
    omega
  have hIdxOf : ∀ x ∈ nodes, ∃ i : Fin N', nodes[i.1] = x := by
    intro x hx
    rcases List.getElem_of_mem hx with ⟨k, hk, rfl⟩
    exact ⟨⟨k, hk⟩, rfl⟩
  let R' : Fin N' → Fin N' → Prop := fun x y => wNodeRel R chOf wit tp nodes[x.1] nodes[y.1]
  let proj : Fin N' → Fin N := fun x => wNodeProj R w chOf wit nodes[x.1]
  let π' : Fin N' → ℕ → Prop := fun x p => π (proj x) p
  have hFS' : FrameSat R' (phiOfDomino D) :=
    wNode_frameSat_transfer (w := w) hSat hA_comp hchOf hNodes_nodup hMem_mainA hMem_retCh hMem_fresh
  have hA_rep' : ∀ u : Fin N, Complete R ℓ u → ∃ a ∈ A, tp a = tp u := fun u hu => by
    rcases hA0_rep u hu with ⟨a, ha0, htpa⟩
    exact ⟨a, hA_of_A0 a ha0, htpa⟩
  have hCorr : ∃ f' : Fin N' → Prop, truthSet R' π' φ = some f' ∧ ∀ u', f' u' ↔ f (proj u') :=
    wNode_truthSet_corr hAux hOwner hTs hstkAt htp_stk hwit_spec hwit_of_dia
      hA_comp hA_closed hA_rep' hF_inc hF_rep hchOf hMem_mainA hMem_incF hMem_retCh hMem_fresh
  rcases hCorr with ⟨f', hTs', hf'⟩
  have hw' : ∃ w' : Fin N', proj w' = w := by
    by_cases hcw : Complete R ℓ w
    · rcases hIdxOf (WNode.mainA w) ((hMem_mainA w).2 (hA_of_A0 w (hA0_w hcw))) with ⟨w', hw'⟩
      exact ⟨w', by simp [proj, wNodeProj, hw']⟩
    · rcases hIdxOf (WNode.incF w) ((hMem_incF w).2 (hF_w hcw)) with ⟨w', hw'⟩
      exact ⟨w', by simp [proj, wNodeProj, hw']⟩
  rcases hw' with ⟨w', hpw'⟩
  exact ⟨N', hN'_le, R', π', f', w', hFS', hTs', (hf' w').2 (by rwa [hpw'])⟩

private theorem not_tilesSquare_finMeta {D : Domino} {K : ℕ}
    (hℓ : 1 ≤ D.1) (hNo : ¬ TilesSquare D K) : FinMeta (phiOfDomino D) :=
  finMeta_of_bounded (phiOfDomino D) (boundFinMeta K D.1) (primrec_boundFinMeta K D.1)
    (fun φ h => bounded_finSat_of_not_tilesSquare hℓ hNo φ h)

/-!
### Section 5: Plane-tiling undecidability (`tilesPlane_not_finMeta`) and final theorem `BR.solution`

#### 5A. Postfix modal formula DSL (`EvalTo`) and `Primrec` combinators
-/

def EvalTo {N : ℕ} (R : Fin N → Fin N → Prop) (π : Fin N → ℕ → Prop)
    (φ : List Token) (P : Fin N → Prop) : Prop :=
  ∀ st, φ.foldl (stepTok R π) (some st) = some (P :: st)

private theorem truthSet_of_evalTo {N : ℕ} {R : Fin N → Fin N → Prop} {π : Fin N → ℕ → Prop}
    {φ : List Token} {P : Fin N → Prop} (h : EvalTo R π φ P) :
    truthSet R π φ = some P := by
  unfold truthSet; rw [h []]

private theorem evalTo_ext {N : ℕ} {R : Fin N → Fin N → Prop} {π : Fin N → ℕ → Prop}
    {φ : List Token} {P Q : Fin N → Prop} (h : EvalTo R π φ P) (heq : ∀ w, P w ↔ Q w) :
    EvalTo R π φ Q := by
  have hpq : P = Q := funext fun w => propext (heq w)
  rwa [← hpq]

def tokAtom (p : ℕ) : List Token := [Sum.inl p]
def tokNeg (φ : List Token) : List Token := φ ++ [Sum.inr 0]
def tokOr (φ₁ φ₂ : List Token) : List Token := φ₁ ++ φ₂ ++ [Sum.inr 1]
def tokDia (φ : List Token) : List Token := φ ++ [Sum.inr 2]
def tokAnd (φ₁ φ₂ : List Token) : List Token := tokNeg (tokOr (tokNeg φ₁) (tokNeg φ₂))
def tokImp (φ₁ φ₂ : List Token) : List Token := tokOr (tokNeg φ₁) φ₂
def tokIff (φ₁ φ₂ : List Token) : List Token := tokAnd (tokImp φ₁ φ₂) (tokImp φ₂ φ₁)
def tokBox (φ : List Token) : List Token := tokNeg (tokDia (tokNeg φ))
def tokTop : List Token := tokOr (tokAtom 0) (tokNeg (tokAtom 0))
def tokBot : List Token := tokNeg tokTop

def tokDiaPow : ℕ → List Token → List Token
  | 0, φ => φ
  | k + 1, φ => tokDia (tokDiaPow k φ)

def tokBoxPow : ℕ → List Token → List Token
  | 0, φ => φ
  | k + 1, φ => tokBox (tokBoxPow k φ)

def tokBigAnd (fs : List (List Token)) : List Token := fs.foldl tokAnd tokTop
def tokBigOr (fs : List (List Token)) : List Token := fs.foldl tokOr tokBot

def tokOne (ps : List ℕ) : List Token :=
  tokAnd (tokBigOr (ps.map tokAtom))
    (tokBigAnd (ps.map (fun p =>
      tokBigAnd (ps.map (fun q =>
        if p = q then tokTop else tokImp (tokAtom p) (tokNeg (tokAtom q)))))))

private theorem eval_tokAtom {N : ℕ} (R : Fin N → Fin N → Prop) (π : Fin N → ℕ → Prop) (p : ℕ) :
    EvalTo R π (tokAtom p) (fun w => π w p) := fun _ => rfl

private theorem eval_tokNeg {N : ℕ} {R : Fin N → Fin N → Prop} {π : Fin N → ℕ → Prop}
    {φ : List Token} {P : Fin N → Prop} (h : EvalTo R π φ P) :
    EvalTo R π (tokNeg φ) (fun w => ¬ P w) := fun st => by
  unfold tokNeg; rw [List.foldl_append, h st]; rfl

private theorem eval_tokOr {N : ℕ} {R : Fin N → Fin N → Prop} {π : Fin N → ℕ → Prop}
    {φ₁ φ₂ : List Token} {P₁ P₂ : Fin N → Prop}
    (h1 : EvalTo R π φ₁ P₁) (h2 : EvalTo R π φ₂ P₂) :
    EvalTo R π (tokOr φ₁ φ₂) (fun w => P₁ w ∨ P₂ w) := fun st => by
  unfold tokOr; rw [List.foldl_append, List.foldl_append, h1 st, h2 (P₁ :: st)]; rfl

private theorem eval_tokDia {N : ℕ} {R : Fin N → Fin N → Prop} {π : Fin N → ℕ → Prop}
    {φ : List Token} {P : Fin N → Prop} (h : EvalTo R π φ P) :
    EvalTo R π (tokDia φ) (fun w => ∃ v, R w v ∧ P v) := fun st => by
  unfold tokDia; rw [List.foldl_append, h st]; rfl

private theorem eval_tokAnd {N : ℕ} {R : Fin N → Fin N → Prop} {π : Fin N → ℕ → Prop}
    {φ₁ φ₂ : List Token} {P₁ P₂ : Fin N → Prop}
    (h1 : EvalTo R π φ₁ P₁) (h2 : EvalTo R π φ₂ P₂) :
    EvalTo R π (tokAnd φ₁ φ₂) (fun w => P₁ w ∧ P₂ w) :=
  evalTo_ext (eval_tokNeg (eval_tokOr (eval_tokNeg h1) (eval_tokNeg h2))) (fun _ => by
    simp only [not_or, not_not])

private theorem eval_tokImp {N : ℕ} {R : Fin N → Fin N → Prop} {π : Fin N → ℕ → Prop}
    {φ₁ φ₂ : List Token} {P₁ P₂ : Fin N → Prop}
    (h1 : EvalTo R π φ₁ P₁) (h2 : EvalTo R π φ₂ P₂) :
    EvalTo R π (tokImp φ₁ φ₂) (fun w => P₁ w → P₂ w) :=
  evalTo_ext (eval_tokOr (eval_tokNeg h1) h2) (fun _ => by
    classical exact imp_iff_not_or.symm)

private theorem eval_tokIff {N : ℕ} {R : Fin N → Fin N → Prop} {π : Fin N → ℕ → Prop}
    {φ₁ φ₂ : List Token} {P₁ P₂ : Fin N → Prop}
    (h1 : EvalTo R π φ₁ P₁) (h2 : EvalTo R π φ₂ P₂) :
    EvalTo R π (tokIff φ₁ φ₂) (fun w => P₁ w ↔ P₂ w) :=
  evalTo_ext (eval_tokAnd (eval_tokImp h1 h2) (eval_tokImp h2 h1)) (fun _ => iff_def.symm)

private theorem eval_tokBox {N : ℕ} {R : Fin N → Fin N → Prop} {π : Fin N → ℕ → Prop}
    {φ : List Token} {P : Fin N → Prop} (h : EvalTo R π φ P) :
    EvalTo R π (tokBox φ) (fun w => ∀ v, R w v → P v) :=
  evalTo_ext (eval_tokNeg (eval_tokDia (eval_tokNeg h))) (fun _ => by
    classical
    constructor
    · intro h1 v hv; exact Classical.byContradiction fun hnp => h1 ⟨v, hv, hnp⟩
    · rintro h1 ⟨v, hv, hnp⟩; exact hnp (h1 v hv))

private theorem eval_tokTop {N : ℕ} (R : Fin N → Fin N → Prop) (π : Fin N → ℕ → Prop) :
    EvalTo R π tokTop (fun _ => True) :=
  evalTo_ext (eval_tokOr (eval_tokAtom R π 0) (eval_tokNeg (eval_tokAtom R π 0))) (fun w => by
    classical exact ⟨fun _ => trivial, fun _ => Classical.em (π w 0)⟩)

private theorem eval_tokBot {N : ℕ} (R : Fin N → Fin N → Prop) (π : Fin N → ℕ → Prop) :
    EvalTo R π tokBot (fun _ => False) :=
  evalTo_ext (eval_tokNeg (eval_tokTop R π)) (fun _ => by simp)

private theorem eval_tokBigAnd_map {N : ℕ} {α : Type*} {R : Fin N → Fin N → Prop}
    {π : Fin N → ℕ → Prop} (l : List α) (f : α → List Token) (P : α → Fin N → Prop)
    (h : ∀ a ∈ l, EvalTo R π (f a) (P a)) :
    EvalTo R π (tokBigAnd (l.map f)) (fun w => ∀ a ∈ l, P a w) := by
  have hfold : ∀ (xs : List α) (accF : List Token) (accP : Fin N → Prop),
      EvalTo R π accF accP → (∀ a ∈ xs, EvalTo R π (f a) (P a)) →
      EvalTo R π ((xs.map f).foldl tokAnd accF) (fun w => accP w ∧ ∀ a ∈ xs, P a w) := by
    intro xs
    induction xs with
    | nil =>
        intro accF accP hacc _
        exact evalTo_ext hacc (fun _ => by simp)
    | cons a tl ih =>
        intro accF accP hacc hxs
        simp only [List.map_cons, List.foldl_cons]
        have hstep := eval_tokAnd hacc (hxs a (List.mem_cons_self ..))
        have hrec := ih _ _ hstep (fun b hb => hxs b (List.mem_cons_of_mem _ hb))
        refine evalTo_ext hrec (fun w => ?_)
        constructor
        · rintro ⟨⟨ha0, ha1⟩, htl⟩
          exact ⟨ha0, fun b hb => by
            rcases List.mem_cons.1 hb with rfl | hb'
            · exact ha1
            · exact htl b hb'⟩
        · rintro ⟨ha0, hall⟩
          exact ⟨⟨ha0, hall a (List.mem_cons_self ..)⟩,
            fun b hb => hall b (List.mem_cons_of_mem _ hb)⟩
  exact evalTo_ext (hfold l tokTop (fun _ => True) (eval_tokTop R π) h) (fun _ => by simp)

private theorem eval_tokBigOr_map {N : ℕ} {α : Type*} {R : Fin N → Fin N → Prop}
    {π : Fin N → ℕ → Prop} (l : List α) (f : α → List Token) (P : α → Fin N → Prop)
    (h : ∀ a ∈ l, EvalTo R π (f a) (P a)) :
    EvalTo R π (tokBigOr (l.map f)) (fun w => ∃ a ∈ l, P a w) := by
  have hfold : ∀ (xs : List α) (accF : List Token) (accP : Fin N → Prop),
      EvalTo R π accF accP → (∀ a ∈ xs, EvalTo R π (f a) (P a)) →
      EvalTo R π ((xs.map f).foldl tokOr accF) (fun w => accP w ∨ ∃ a ∈ xs, P a w) := by
    intro xs
    induction xs with
    | nil =>
        intro accF accP hacc _
        exact evalTo_ext hacc (fun _ => by simp)
    | cons a tl ih =>
        intro accF accP hacc hxs
        simp only [List.map_cons, List.foldl_cons]
        have hstep := eval_tokOr hacc (hxs a (List.mem_cons_self ..))
        have hrec := ih _ _ hstep (fun b hb => hxs b (List.mem_cons_of_mem _ hb))
        refine evalTo_ext hrec (fun w => ?_)
        constructor
        · rintro ((ha0 | ha1) | ⟨b, hb, hpb⟩)
          · exact Or.inl ha0
          · exact Or.inr ⟨a, List.mem_cons_self .., ha1⟩
          · exact Or.inr ⟨b, List.mem_cons_of_mem _ hb, hpb⟩
        · rintro (ha0 | ⟨b, hb, hpb⟩)
          · exact Or.inl (Or.inl ha0)
          · rcases List.mem_cons.1 hb with rfl | hb'
            · exact Or.inl (Or.inr hpb)
            · exact Or.inr ⟨b, hb', hpb⟩
  exact evalTo_ext (hfold l tokBot (fun _ => False) (eval_tokBot R π) h) (fun _ => by simp)

private theorem eval_tokOne {N : ℕ} (R : Fin N → Fin N → Prop) (π : Fin N → ℕ → Prop) (ps : List ℕ) :
    EvalTo R π (tokOne ps)
      (fun w => (∃ p ∈ ps, π w p) ∧ ∀ p ∈ ps, ∀ q ∈ ps, p ≠ q → π w p → ¬ π w q) := by
  unfold tokOne
  have h1 := eval_tokBigOr_map ps tokAtom (fun p w => π w p) (fun p _ => eval_tokAtom R π p)
  have h2 := eval_tokBigAnd_map ps
    (fun p => tokBigAnd (ps.map (fun q => if p = q then tokTop else tokImp (tokAtom p) (tokNeg (tokAtom q)))))
    (fun p w => ∀ q ∈ ps, if p = q then True else π w p → ¬ π w q)
    (fun p _ => eval_tokBigAnd_map ps _ _ (fun q _ => by
      by_cases hpq : p = q
      · simp only [hpq, ↓reduceIte]; exact eval_tokTop R π
      · simp only [hpq, ↓reduceIte]; exact eval_tokImp (eval_tokAtom R π p) (eval_tokNeg (eval_tokAtom R π q))))
  refine evalTo_ext (eval_tokAnd h1 h2) (fun w => ?_)
  constructor
  · rintro ⟨hex, hall⟩
    refine ⟨hex, fun p hp q hq hpq => ?_⟩
    have h3 := hall p hp q hq
    simp only [hpq, ↓reduceIte] at h3; exact h3
  · rintro ⟨hex, hall⟩
    refine ⟨hex, fun p hp q hq => ?_⟩
    by_cases hpq : p = q
    · simp only [hpq, ↓reduceIte]
    · simp only [hpq, ↓reduceIte]; exact hall p hp q hq hpq

/-! `Primrec` combinators for postfix modal formulas. -/

private theorem primrec_tokAtom : Primrec tokAtom :=
  Primrec.list_cons.comp (Primrec.sumInl.comp Primrec.id) (Primrec.const ([] : List Token))

private theorem primrec_tokNeg : Primrec tokNeg :=
  Primrec.list_append.comp Primrec.id (Primrec.const [Sum.inr 0])

private theorem primrec_tokOr : Primrec₂ tokOr :=
  Primrec.list_append.comp (Primrec.list_append.comp Primrec.fst Primrec.snd) (Primrec.const [Sum.inr 1])

private theorem primrec_tokDia : Primrec tokDia :=
  Primrec.list_append.comp Primrec.id (Primrec.const [Sum.inr 2])

private theorem primrec_tokAnd : Primrec₂ tokAnd :=
  primrec_tokNeg.comp (primrec_tokOr.comp (primrec_tokNeg.comp Primrec.fst) (primrec_tokNeg.comp Primrec.snd))

private theorem primrec_tokImp : Primrec₂ tokImp :=
  primrec_tokOr.comp (primrec_tokNeg.comp Primrec.fst) Primrec.snd

private theorem primrec_tokIff : Primrec₂ tokIff :=
  primrec_tokAnd.comp (primrec_tokImp.comp Primrec.fst Primrec.snd) (primrec_tokImp.comp Primrec.snd Primrec.fst)

private theorem primrec_tokBox : Primrec tokBox :=
  primrec_tokNeg.comp (primrec_tokDia.comp (primrec_tokNeg.comp Primrec.id))

private theorem primrec_tokBigAnd : Primrec tokBigAnd := by
  have hstep : Primrec₂ fun (_ : List (List Token)) (q : List Token × List Token) => tokAnd q.1 q.2 :=
    primrec_tokAnd.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)
  exact Primrec.list_foldl Primrec.id (Primrec.const tokTop) hstep

private theorem primrec_tokBigOr : Primrec tokBigOr := by
  have hstep : Primrec₂ fun (_ : List (List Token)) (q : List Token × List Token) => tokOr q.1 q.2 :=
    primrec_tokOr.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)
  exact Primrec.list_foldl Primrec.id (Primrec.const tokBot) hstep

private theorem primrec_tokOne : Primrec tokOne := by
  have h1 : Primrec fun ps : List ℕ => tokBigOr (ps.map tokAtom) :=
    primrec_tokBigOr.comp (Primrec.list_map Primrec.id (primrec_tokAtom.comp Primrec.snd))
  have hInnerBody : Primrec₂ fun (qp : List ℕ × ℕ) (q : ℕ) =>
      if qp.2 = q then tokTop else tokImp (tokAtom qp.2) (tokNeg (tokAtom q)) :=
    Primrec.ite (PrimrecRel.comp Primrec.eq (Primrec.snd.comp Primrec.fst) Primrec.snd)
      (Primrec.const tokTop)
      (primrec_tokImp.comp
        (primrec_tokAtom.comp (Primrec.snd.comp Primrec.fst))
        (primrec_tokNeg.comp (primrec_tokAtom.comp Primrec.snd)))
  have hOuterBody : Primrec₂ fun (ps : List ℕ) (p : ℕ) =>
      tokBigAnd (ps.map (fun q => if p = q then tokTop else tokImp (tokAtom p) (tokNeg (tokAtom q)))) :=
    primrec_tokBigAnd.comp (Primrec.list_map Primrec.fst hInnerBody)
  have h2 : Primrec fun ps : List ℕ =>
      tokBigAnd (ps.map (fun p =>
        tokBigAnd (ps.map (fun q => if p = q then tokTop else tokImp (tokAtom p) (tokNeg (tokAtom q)))))) :=
    primrec_tokBigAnd.comp (Primrec.list_map Primrec.id hOuterBody)
  exact primrec_tokAnd.comp h1 h2

/-! #### 5B. Canonical finite padded grid frame satisfying `phiOfDomino D` when `TilesPlane D` -/

def gridN (ℓ W H : ℕ) : ℕ := (1 + (W + 1) * (H + 1)) * (ℓ + 3)

def gridCoord (H c : ℕ) : ℕ × ℕ := ((c - 1) / (H + 1), (c - 1) % (H + 1))

def gridRank (H c : ℕ) : ℕ := (gridCoord H c).1 + (gridCoord H c).2

def gridMk (ℓ W H c r : ℕ) (hc : c < 1 + (W + 1) * (H + 1)) (hr : r < ℓ + 3) :
    Fin (gridN ℓ W H) :=
  ⟨c * (ℓ + 3) + r, by
    unfold gridN
    have h1 : (c + 1) * (ℓ + 3) ≤ (1 + (W + 1) * (H + 1)) * (ℓ + 3) := Nat.mul_le_mul_right _ hc
    rw [Nat.add_mul, Nat.one_mul] at h1; omega⟩

def gridCell (ℓ W H i j : ℕ) (hi : i ≤ W) (hj : j ≤ H) : Fin (gridN ℓ W H) :=
  gridMk ℓ W H (1 + i * (H + 1) + j) 0 (by
    have h1 : (i + 1) * (H + 1) ≤ (W + 1) * (H + 1) := Nat.mul_le_mul_right _ (by omega)
    rw [Nat.add_mul, Nat.one_mul] at h1; omega) (by omega)

def gridR (ℓ W H : ℕ) (τ : ℕ → ℕ → ℕ) (u v : Fin (gridN ℓ W H)) : Prop :=
  let c₁ := u.1 / (ℓ + 3)
  let r₁ := u.1 % (ℓ + 3)
  let c₂ := v.1 / (ℓ + 3)
  let r₂ := v.1 % (ℓ + 3)
  if r₁ = 0 then
    if r₂ = 0 then
      c₁ = c₂ ∨ (c₁ = 0 ∧ 1 ≤ c₂) ∨
        (1 ≤ c₁ ∧ 1 ≤ c₂ ∧
          (((gridCoord H c₁).1 + 1 = (gridCoord H c₂).1 ∧ (gridCoord H c₁).2 = (gridCoord H c₂).2) ∨
           ((gridCoord H c₁).1 = (gridCoord H c₂).1 ∧ (gridCoord H c₁).2 + 1 = (gridCoord H c₂).2)))
    else
      (r₂ = 1 ∧ c₁ = c₂) ∨
      (2 ≤ r₂ ∧ r₂ < ℓ + 2 ∧ 1 ≤ c₁ ∧ 1 ≤ c₂ ∧ r₂ - 2 = τ (gridRank H c₁) (gridRank H c₂)) ∨
      (r₂ = ℓ + 2 ∧ 1 ≤ c₁ ∧ 1 ≤ c₂ ∧ gridRank H c₁ < gridRank H c₂)
  else
    1 ≤ r₂ ∧ c₁ = c₂ ∧ r₁ + 1 = r₂

private theorem gridMk_div_mod (ℓ W H c r : ℕ) (hc : c < 1 + (W + 1) * (H + 1)) (hr : r < ℓ + 3) :
    (gridMk ℓ W H c r hc hr).1 / (ℓ + 3) = c ∧ (gridMk ℓ W H c r hc hr).1 % (ℓ + 3) = r := by
  unfold gridMk; dsimp only
  have hpos : 0 < ℓ + 3 := by omega
  constructor
  · rw [Nat.mul_comm c (ℓ + 3), Nat.add_comm, Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt hr, Nat.zero_add]
  · rw [Nat.mul_comm c (ℓ + 3), Nat.mul_add_mod, Nat.mod_eq_of_lt hr]

private theorem gridCoord_of_cell (H i j : ℕ) (hj : j ≤ H) :
    gridCoord H (1 + i * (H + 1) + j) = (i, j) := by
  unfold gridCoord
  have hsub : 1 + i * (H + 1) + j - 1 = j + (H + 1) * i := by rw [Nat.mul_comm]; omega
  rw [hsub]
  have hpos : 0 < H + 1 := by omega
  have hdiv : (j + (H + 1) * i) / (H + 1) = i := by
    rw [Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt (by omega), Nat.zero_add]
  have hmod : (j + (H + 1) * i) % (H + 1) = j := by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  exact Prod.ext hdiv hmod

private theorem gridCoord_inj {H c₁ c₂ : ℕ} (h1 : 1 ≤ c₁) (h2 : 1 ≤ c₂)
    (heq : gridCoord H c₁ = gridCoord H c₂) : c₁ = c₂ := by
  have hd : (c₁ - 1) / (H + 1) = (c₂ - 1) / (H + 1) := congrArg Prod.fst heq
  have hm : (c₁ - 1) % (H + 1) = (c₂ - 1) % (H + 1) := congrArg Prod.snd heq
  have h1' := Nat.div_add_mod (c₁ - 1) (H + 1)
  have h2' := Nat.div_add_mod (c₂ - 1) (H + 1)
  rw [hd, hm] at h1'; omega

private theorem gridR_self_iff (ℓ W H : ℕ) (τ : ℕ → ℕ → ℕ) (u : Fin (gridN ℓ W H)) :
    gridR ℓ W H τ u u ↔ u.1 % (ℓ + 3) = 0 := by
  unfold gridR; dsimp only
  by_cases hr : u.1 % (ℓ + 3) = 0
  · simp [hr]
  · simp only [hr, ↓reduceIte, iff_false]; rintro ⟨_, _, h⟩; omega

private theorem gridR_own_iff {ℓ W H : ℕ} {τ : ℕ → ℕ → ℕ}
    {x : Fin (gridN ℓ W H)} {ch : Fin (ℓ + 2) → Fin (gridN ℓ W H)} :
    OwnPred (gridR ℓ W H τ) ℓ x ch ↔
      x.1 % (ℓ + 3) = 0 ∧
      ∀ i : Fin (ℓ + 2), (ch i).1 / (ℓ + 3) = x.1 / (ℓ + 3) ∧ (ch i).1 % (ℓ + 3) = i.1 + 1 := by
  constructor
  · rintro ⟨hxx, hxz0, haux, hstep⟩
    have hxr : x.1 % (ℓ + 3) = 0 := (gridR_self_iff ℓ W H τ x).1 hxx
    have hwalk : ∀ (k : ℕ) (hk : k < ℓ + 2),
        (ch ⟨k, hk⟩).1 / (ℓ + 3) = (ch ⟨0, by omega⟩).1 / (ℓ + 3) ∧
        (ch ⟨k, hk⟩).1 % (ℓ + 3) = (ch ⟨0, by omega⟩).1 % (ℓ + 3) + k := by
      intro k
      induction k with
      | zero => intro _; exact ⟨rfl, by omega⟩
      | succ k ih =>
          intro hk
          have hp := ih (by omega)
          have ha := haux ⟨k, by omega⟩
          rw [gridR_self_iff] at ha
          have hs := hstep k (by omega)
          unfold gridR at hs; dsimp only at hs
          simp only [ha, ↓reduceIte] at hs
          exact ⟨hs.2.1.symm.trans hp.1, by omega⟩
    have h0aux := haux ⟨0, by omega⟩
    rw [gridR_self_iff] at h0aux
    have htop := (hwalk (ℓ + 1) (by omega)).2
    have hmod_lt : (ch ⟨ℓ + 1, by omega⟩).1 % (ℓ + 3) < ℓ + 3 := Nat.mod_lt _ (by omega)
    have h0r : (ch ⟨0, by omega⟩).1 % (ℓ + 3) = 1 := by omega
    unfold gridR at hxz0; dsimp only at hxz0
    simp only [hxr, h0aux, ↓reduceIte] at hxz0
    have hc_eq : (ch ⟨0, by omega⟩).1 / (ℓ + 3) = x.1 / (ℓ + 3) := by
      rcases hxz0 with ⟨_, hce⟩ | ⟨h2, _, _, _, _⟩ | ⟨h2, _, _, _⟩
      · exact hce.symm
      · omega
      · omega
    refine ⟨hxr, fun ⟨i, hi⟩ => ?_⟩
    have hw := hwalk i hi
    exact ⟨hw.1.trans hc_eq, by dsimp only; omega⟩
  · rintro ⟨hxr, hch⟩
    refine ⟨(gridR_self_iff ℓ W H τ x).2 hxr, ?_, ?_, ?_⟩
    · unfold gridR; dsimp only
      have h0 := hch ⟨0, by omega⟩; dsimp only at h0
      have h0ne : (ch ⟨0, by omega⟩).1 % (ℓ + 3) ≠ 0 := by omega
      simp only [hxr, h0ne, ↓reduceIte]
      exact Or.inl ⟨by omega, h0.1.symm⟩
    · intro i; rw [gridR_self_iff]; have := (hch i).2; omega
    · intro i hi
      unfold gridR; dsimp only
      have h1 := hch ⟨i, by omega⟩; dsimp only at h1
      have h2 := hch ⟨i + 1, by omega⟩; dsimp only at h2
      have h1ne : (ch ⟨i, by omega⟩).1 % (ℓ + 3) ≠ 0 := by omega
      simp only [h1ne, ↓reduceIte]
      exact ⟨by omega, h1.1.trans h2.1.symm, by omega⟩

private theorem gridR_frameSat {D : Domino} {W H : ℕ} {τ : ℕ → ℕ → ℕ}
    (hℓ : 1 ≤ D.1)
    (hTile : (∀ x y, τ x y < D.1) ∧ (∀ x y, (τ x y, τ (x + 1) y) ∈ D.2.1) ∧
             (∀ x y, (τ x y, τ x (y + 1)) ∈ D.2.2)) :
    FrameSat (gridR D.1 W H τ) (phiOfDomino D) := by
  rcases D with ⟨ℓ, Hrel, Vrel⟩
  dsimp only at hℓ hTile ⊢
  let R := gridR ℓ W H τ
  have hSelf : ∀ u, R u u ↔ u.1 % (ℓ + 3) = 0 := gridR_self_iff ℓ W H τ
  have hDivMod_eq : ∀ u v : Fin (gridN ℓ W H),
      u.1 / (ℓ + 3) = v.1 / (ℓ + 3) → u.1 % (ℓ + 3) = v.1 % (ℓ + 3) → u = v := by
    intro u v hd hm
    apply Fin.ext
    have h1 := Nat.div_add_mod u.1 (ℓ + 3)
    have h2 := Nat.div_add_mod v.1 (ℓ + 3)
    rw [hd, hm] at h1; omega
  have hAux : FrameSat R (phiAuxClauses ℓ) := by
    intro a cl hcl
    unfold phiAuxClauses at hcl
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hcl
    rcases hcl with rfl | rfl | rfl | rfl
    · by_cases h0 : R (a 0) (a 0)
      · exact ⟨litR true 0 0, by simp, (litHolds_litR_true ..).2 h0⟩
      · by_cases h01 : R (a 0) (a 1)
        · refine ⟨litR false 1 1, by simp, (litHolds_litR_false ..).2 ?_⟩
          rw [hSelf] at h0 ⊢
          unfold R gridR at h01; dsimp only at h01; simp only [h0, ↓reduceIte] at h01; omega
        · exact ⟨litR false 0 1, by simp, (litHolds_litR_false ..).2 h01⟩
    · by_cases h0 : R (a 0) (a 0)
      · exact ⟨litR true 0 0, by simp, (litHolds_litR_true ..).2 h0⟩
      · by_cases h01 : R (a 0) (a 1)
        · by_cases h02 : R (a 0) (a 2)
          · refine ⟨litEq true 1 2, by simp, (litHolds_litEq_true ..).2 ?_⟩
            rw [hSelf] at h0
            unfold R gridR at h01 h02; dsimp only at h01 h02
            simp only [h0, ↓reduceIte] at h01 h02
            exact hDivMod_eq _ _ (h01.2.1.symm.trans h02.2.1) (by omega)
          · exact ⟨litR false 0 2, by simp, (litHolds_litR_false ..).2 h02⟩
        · exact ⟨litR false 0 1, by simp, (litHolds_litR_false ..).2 h01⟩
    · by_cases h0 : R (a 0) (a 0)
      · exact ⟨litR true 0 0, by simp, (litHolds_litR_true ..).2 h0⟩
      · by_cases h1 : R (a 1) (a 1)
        · exact ⟨litR true 1 1, by simp, (litHolds_litR_true ..).2 h1⟩
        · by_cases h02 : R (a 0) (a 2)
          · by_cases h12 : R (a 1) (a 2)
            · refine ⟨litEq true 0 1, by simp, (litHolds_litEq_true ..).2 ?_⟩
              rw [hSelf] at h0 h1
              unfold R gridR at h02 h12; dsimp only at h02 h12
              simp only [h0, h1, ↓reduceIte] at h02 h12
              exact hDivMod_eq _ _ (h02.2.1.trans h12.2.1.symm) (by omega)
            · exact ⟨litR false 1 2, by simp, (litHolds_litR_false ..).2 h12⟩
          · exact ⟨litR false 0 2, by simp, (litHolds_litR_false ..).2 h02⟩
    · by_contra hno
      push Not at hno
      have haux_i : ∀ i < ℓ + 3, (a i).1 % (ℓ + 3) ≠ 0 := by
        intro i hi
        have hm := hno (litR true i i) (List.mem_append_left _ (List.mem_map.2 ⟨i, List.mem_range.2 hi, rfl⟩))
        rw [litHolds_litR_true, hSelf] at hm; exact hm
      have hedge_i : ∀ i < ℓ + 2, (a i).1 % (ℓ + 3) + 1 = (a (i + 1)).1 % (ℓ + 3) := by
        intro i hi
        have hm := hno (litR false i (i + 1)) (List.mem_append_right _ (List.mem_map.2 ⟨i, List.mem_range.2 hi, rfl⟩))
        rw [litHolds_litR_false, not_not] at hm
        have ha := haux_i i (by omega)
        unfold R gridR at hm; dsimp only at hm; simp only [ha, ↓reduceIte] at hm; exact hm.2.2
      have hgrow : ∀ k ≤ ℓ + 2, (a 0).1 % (ℓ + 3) + k = (a k).1 % (ℓ + 3) := by
        intro k
        induction k with
        | zero => intro _; omega
        | succ k ih => intro hk; have := ih (by omega); have := hedge_i k (by omega); omega
      have h0 := haux_i 0 (by omega)
      have htop := hgrow (ℓ + 2) (Nat.le_refl _)
      have hlt : (a (ℓ + 2)).1 % (ℓ + 3) < ℓ + 3 := Nat.mod_lt _ (by omega)
      omega
  have hCol_iff : ∀ (a : ℕ → Fin (gridN ℓ W H)) (k₁ k₂ c : ℕ),
      c < ℓ →
      OwnPred R ℓ (a (wVar ℓ k₁)) (fun i => a (blk ℓ k₁ + 1 + i.1)) →
      OwnPred R ℓ (a (wVar ℓ k₂)) (fun i => a (blk ℓ k₂ + 1 + i.1)) →
      (R (a (wVar ℓ k₁)) (a (colVar ℓ k₂ c)) ↔
        1 ≤ (a (wVar ℓ k₁)).1 / (ℓ + 3) ∧ 1 ≤ (a (wVar ℓ k₂)).1 / (ℓ + 3) ∧
        c = τ (gridRank H ((a (wVar ℓ k₁)).1 / (ℓ + 3))) (gridRank H ((a (wVar ℓ k₂)).1 / (ℓ + 3)))) := by
    intro a k₁ k₂ c hc ho1 ho2
    have h1 := gridR_own_iff.1 ho1
    have h2 := gridR_own_iff.1 ho2
    have hcol := h2.2 ⟨c + 1, by omega⟩; dsimp only at hcol
    have hceq : blk ℓ k₂ + 1 + (c + 1) = colVar ℓ k₂ c := by unfold colVar; omega
    rw [hceq] at hcol
    unfold R gridR; dsimp only
    have hrne : (a (colVar ℓ k₂ c)).1 % (ℓ + 3) ≠ 0 := by omega
    simp only [h1.1, hrne, ↓reduceIte]
    rw [hcol.1, hcol.2]
    constructor
    · rintro (⟨hbad, _⟩ | ⟨_, _, hc1, hc2, htau⟩ | ⟨hbad, _, _, _⟩)
      · omega
      · exact ⟨hc1, hc2, by omega⟩
      · omega
    · rintro ⟨hc1, hc2, htau⟩
      exact Or.inr (Or.inl ⟨by omega, by omega, hc1, hc2, by omega⟩)
  have hLt_iff : ∀ (a : ℕ → Fin (gridN ℓ W H)) (k₁ k₂ : ℕ),
      OwnPred R ℓ (a (wVar ℓ k₁)) (fun i => a (blk ℓ k₁ + 1 + i.1)) →
      OwnPred R ℓ (a (wVar ℓ k₂)) (fun i => a (blk ℓ k₂ + 1 + i.1)) →
      (R (a (wVar ℓ k₁)) (a (ltVar ℓ k₂)) ↔
        1 ≤ (a (wVar ℓ k₁)).1 / (ℓ + 3) ∧ 1 ≤ (a (wVar ℓ k₂)).1 / (ℓ + 3) ∧
        gridRank H ((a (wVar ℓ k₁)).1 / (ℓ + 3)) < gridRank H ((a (wVar ℓ k₂)).1 / (ℓ + 3))) := by
    intro a k₁ k₂ ho1 ho2
    have h1 := gridR_own_iff.1 ho1
    have h2 := gridR_own_iff.1 ho2
    have hlt := h2.2 ⟨ℓ + 1, by omega⟩; dsimp only at hlt
    have hleq : blk ℓ k₂ + 1 + (ℓ + 1) = ltVar ℓ k₂ := by unfold ltVar; omega
    rw [hleq] at hlt
    unfold R gridR; dsimp only
    have hrne : (a (ltVar ℓ k₂)).1 % (ℓ + 3) ≠ 0 := by omega
    simp only [h1.1, hrne, ↓reduceIte]
    rw [hlt.1, hlt.2]
    constructor
    · rintro (⟨hbad, _⟩ | ⟨_, hbad, _, _, _⟩ | ⟨_, hc1, hc2, hrg⟩)
      · omega
      · omega
      · exact ⟨hc1, hc2, hrg⟩
    · rintro ⟨hc1, hc2, hrg⟩
      exact Or.inr (Or.inr ⟨by omega, hc1, hc2, hrg⟩)
  have hStrictEdge : ∀ (a : ℕ → Fin (gridN ℓ W H)) (k₁ k₂ : ℕ),
      OwnPred R ℓ (a (wVar ℓ k₁)) (fun i => a (blk ℓ k₁ + 1 + i.1)) →
      OwnPred R ℓ (a (wVar ℓ k₂)) (fun i => a (blk ℓ k₂ + 1 + i.1)) →
      R (a (wVar ℓ k₁)) (a (wVar ℓ k₂)) → a (wVar ℓ k₁) ≠ a (wVar ℓ k₂) →
      1 ≤ (a (wVar ℓ k₂)).1 / (ℓ + 3) ∧
      (1 ≤ (a (wVar ℓ k₁)).1 / (ℓ + 3) →
        ((gridCoord H ((a (wVar ℓ k₁)).1 / (ℓ + 3))).1 + 1 = (gridCoord H ((a (wVar ℓ k₂)).1 / (ℓ + 3))).1 ∧
         (gridCoord H ((a (wVar ℓ k₁)).1 / (ℓ + 3))).2 = (gridCoord H ((a (wVar ℓ k₂)).1 / (ℓ + 3))).2) ∨
        ((gridCoord H ((a (wVar ℓ k₁)).1 / (ℓ + 3))).1 = (gridCoord H ((a (wVar ℓ k₂)).1 / (ℓ + 3))).1 ∧
         (gridCoord H ((a (wVar ℓ k₁)).1 / (ℓ + 3))).2 + 1 = (gridCoord H ((a (wVar ℓ k₂)).1 / (ℓ + 3))).2)) := by
    intro a k₁ k₂ ho1 ho2 hr hne
    have h1 := gridR_own_iff.1 ho1
    have h2 := gridR_own_iff.1 ho2
    unfold R gridR at hr; dsimp only at hr
    simp only [h1.1, h2.1, ↓reduceIte] at hr
    have hcne : (a (wVar ℓ k₁)).1 / (ℓ + 3) ≠ (a (wVar ℓ k₂)).1 / (ℓ + 3) := fun he =>
      hne (hDivMod_eq _ _ he (h1.1.trans h2.1.symm))
    rcases hr with he | ⟨hc0, hc2⟩ | ⟨_, hc2, hdir⟩
    · exact False.elim (hcne he)
    · exact ⟨hc2, fun h1' => by omega⟩
    · exact ⟨hc2, fun _ => hdir⟩
  -- Helper: either some guard fails, or we get OwnPred for blocks 0..B-1
  have hGuardOr : ∀ (a : ℕ → Fin (gridN ℓ W H)) (cl : List Literal) (B : ℕ),
      (∀ k < B, ownGuard ℓ k ⊆ cl) →
      ((∀ k < B, OwnPred R ℓ (a (wVar ℓ k)) (fun i => a (blk ℓ k + 1 + i.1))) → ∃ l ∈ cl, litHolds R a l) →
      ∃ l ∈ cl, litHolds R a l := by
    intro a cl B hsub hbody
    by_cases hall : ∀ k < B, ∀ l ∈ ownGuard ℓ k, ¬ litHolds R a l
    · exact hbody (fun k hk => ownGuard_of_all_false (hall k hk))
    · push Not at hall
      rcases hall with ⟨k, hk, l, hl, hok⟩
      exact ⟨l, hsub k hk hl, hok⟩
  intro a cl hcl
  unfold phiOfDomino at hcl
  simp only [List.mem_append] at hcl
  rcases hcl with ((((((((h | h) | h) | h) | h) | h) | h) | h) | h)
  · exact hAux a cl h
  · -- phiOwnerClauses
    unfold phiOwnerClauses at h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · refine hGuardOr a _ 2 (fun k hk l hl => by
        rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl
        · exact List.mem_append_left _ (List.mem_append_left _ hl)
        · exact List.mem_append_left _ (List.mem_append_right _ hl)) (fun ho => ?_)
      have h0 := gridR_own_iff.1 (ho 0 (by omega))
      have h1 := gridR_own_iff.1 (ho 1 (by omega))
      by_cases hz : a (z0Var ℓ 0) = a (z0Var ℓ 1)
      · refine ⟨litEq true (wVar ℓ 0) (wVar ℓ 1), by simp, (litHolds_litEq_true ..).2 ?_⟩
        have hz0 := h0.2 ⟨0, by omega⟩; have hz1 := h1.2 ⟨0, by omega⟩
        simp only [Nat.add_zero] at hz0 hz1
        have hdiv : (a (wVar ℓ 0)).1 / (ℓ + 3) = (a (wVar ℓ 1)).1 / (ℓ + 3) := by
          have : (a (z0Var ℓ 0)).1 / (ℓ + 3) = (a (z0Var ℓ 1)).1 / (ℓ + 3) := congrArg (fun x => x.1 / (ℓ + 3)) hz
          unfold z0Var at this; rw [hz0.1, hz1.1] at this; exact this
        exact hDivMod_eq _ _ hdiv (h0.1.trans h1.1.symm)
      · exact ⟨litEq false (z0Var ℓ 0) (z0Var ℓ 1), by simp, (litHolds_litEq_false ..).2 hz⟩
    · refine hGuardOr a _ 2 (fun k hk l hl => by
        rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl
        · exact List.mem_append_left _ (List.mem_append_left _ hl)
        · exact List.mem_append_left _ (List.mem_append_right _ hl)) (fun ho => ?_)
      have h0 := gridR_own_iff.1 (ho 0 (by omega))
      have h1 := gridR_own_iff.1 (ho 1 (by omega))
      by_cases hw : a (wVar ℓ 0) = a (wVar ℓ 1)
      · refine ⟨litEq true (z0Var ℓ 0) (z0Var ℓ 1), by simp, (litHolds_litEq_true ..).2 ?_⟩
        have hz0 := h0.2 ⟨0, by omega⟩; have hz1 := h1.2 ⟨0, by omega⟩
        simp only [Nat.add_zero] at hz0 hz1
        exact hDivMod_eq _ _ (by unfold z0Var; rw [hz0.1, hz1.1, hw]) (by unfold z0Var; rw [hz0.2, hz1.2])
      · exact ⟨litEq false (wVar ℓ 0) (wVar ℓ 1), by simp, (litHolds_litEq_false ..).2 hw⟩
  · -- phiColorExClauses
    unfold phiColorExClauses at h; rw [List.mem_flatten] at h
    rcases h with ⟨_, h1, h2⟩
    rcases List.mem_map.1 h1 with ⟨ca, hca, rfl⟩
    rcases List.mem_map.1 h2 with ⟨cb, hcb, rfl⟩
    rw [List.mem_range] at hca hcb
    refine hGuardOr a _ 2 (fun k hk l hl => by
      rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl
      · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hl))
      · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hl))) (fun ho => ?_)
    by_cases ha0 : R (a (wVar ℓ 0)) (a (colVar ℓ 0 ca))
    · by_cases hb1 : R (a (wVar ℓ 1)) (a (colVar ℓ 1 cb))
      · have hc0 := ((hCol_iff a 0 0 ca hca (ho 0 (by omega)) (ho 0 (by omega))).1 ha0).1
        have hc1 := ((hCol_iff a 1 1 cb hcb (ho 1 (by omega)) (ho 1 (by omega))).1 hb1).1
        set c := τ (gridRank H ((a (wVar ℓ 0)).1 / (ℓ + 3))) (gridRank H ((a (wVar ℓ 1)).1 / (ℓ + 3)))
        have hclt : c < ℓ := hTile.1 _ _
        refine ⟨litR true (wVar ℓ 0) (colVar ℓ 1 c),
          List.mem_append_right _ (List.mem_map.2 ⟨c, List.mem_range.2 hclt, rfl⟩),
          (litHolds_litR_true ..).2 ?_⟩
        exact (hCol_iff a 0 1 c hclt (ho 0 (by omega)) (ho 1 (by omega))).2 ⟨hc0, hc1, rfl⟩
      · exact ⟨litR false (wVar ℓ 1) (colVar ℓ 1 cb), by simp, (litHolds_litR_false ..).2 hb1⟩
    · exact ⟨litR false (wVar ℓ 0) (colVar ℓ 0 ca), by simp, (litHolds_litR_false ..).2 ha0⟩
  · -- phiColorUniqClauses
    unfold phiColorUniqClauses at h; rw [List.mem_flatten] at h
    rcases h with ⟨_, h1, h2⟩
    rcases List.mem_map.1 h1 with ⟨c1, hc1, rfl⟩
    rcases List.mem_map.1 h2 with ⟨c2, hc2, rfl⟩
    rw [List.mem_range] at hc1; rw [List.mem_filter, List.mem_range, decide_eq_true_eq] at hc2
    refine hGuardOr a _ 2 (fun k hk l hl => by
      rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl
      · exact List.mem_append_left _ (List.mem_append_left _ hl)
      · exact List.mem_append_left _ (List.mem_append_right _ hl)) (fun ho => ?_)
    by_cases hr1 : R (a (wVar ℓ 0)) (a (colVar ℓ 1 c1))
    · refine ⟨litR false (wVar ℓ 0) (colVar ℓ 1 c2), by simp, (litHolds_litR_false ..).2 fun hr2 => ?_⟩
      have he1 := ((hCol_iff a 0 1 c1 hc1 (ho 0 (by omega)) (ho 1 (by omega))).1 hr1).2.2
      have he2 := ((hCol_iff a 0 1 c2 hc2.1 (ho 0 (by omega)) (ho 1 (by omega))).1 hr2).2.2
      omega
    · exact ⟨litR false (wVar ℓ 0) (colVar ℓ 1 c1), by simp, (litHolds_litR_false ..).2 hr1⟩
  · -- phiEdgeRootClauses
    unfold phiEdgeRootClauses at h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · refine hGuardOr a _ 2 (fun k hk l hl => by
        rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl
        · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hl))
        · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hl))) (fun ho => ?_)
      by_cases hr : R (a (wVar ℓ 0)) (a (wVar ℓ 1))
      · by_cases heq : a (wVar ℓ 0) = a (wVar ℓ 1)
        · exact ⟨litEq true (wVar ℓ 0) (wVar ℓ 1), by simp, (litHolds_litEq_true ..).2 heq⟩
        · have hc1 := (hStrictEdge a 0 1 (ho 0 (by omega)) (ho 1 (by omega)) hr heq).1
          set c := τ (gridRank H ((a (wVar ℓ 1)).1 / (ℓ + 3))) (gridRank H ((a (wVar ℓ 1)).1 / (ℓ + 3)))
          have hclt : c < ℓ := hTile.1 _ _
          refine ⟨litR true (wVar ℓ 1) (colVar ℓ 1 c),
            List.mem_append_right _ (List.mem_map.2 ⟨c, List.mem_range.2 hclt, rfl⟩),
            (litHolds_litR_true ..).2 ?_⟩
          exact (hCol_iff a 1 1 c hclt (ho 1 (by omega)) (ho 1 (by omega))).2 ⟨hc1, hc1, rfl⟩
      · exact ⟨litR false (wVar ℓ 0) (wVar ℓ 1), by simp, (litHolds_litR_false ..).2 hr⟩
    · refine hGuardOr a _ 3 (fun k hk l hl => by
        rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl | rfl | rfl
        · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hl)))
        · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hl)))
        · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hl))) (fun ho => ?_)
      by_cases hc0 : (a (wVar ℓ 0)).1 / (ℓ + 3) = 0
      · refine ⟨litR true (wVar ℓ 0) (wVar ℓ 2), by simp, (litHolds_litR_true ..).2 ?_⟩
        have h0 := gridR_own_iff.1 (ho 0 (by omega))
        have h2 := gridR_own_iff.1 (ho 2 (by omega))
        unfold R gridR; dsimp only; simp only [h0.1, h2.1, ↓reduceIte]
        by_cases hc2 : (a (wVar ℓ 2)).1 / (ℓ + 3) = 0
        · exact Or.inl (hc0.trans hc2.symm)
        · exact Or.inr (Or.inl ⟨hc0, Nat.pos_of_ne_zero hc2⟩)
      · have hc0ge : 1 ≤ (a (wVar ℓ 0)).1 / (ℓ + 3) := Nat.pos_of_ne_zero hc0
        set c := τ (gridRank H ((a (wVar ℓ 0)).1 / (ℓ + 3))) (gridRank H ((a (wVar ℓ 0)).1 / (ℓ + 3)))
        have hclt : c < ℓ := hTile.1 _ _
        refine ⟨litR true (wVar ℓ 0) (colVar ℓ 0 c),
          List.mem_append_left _ (List.mem_append_right _ (List.mem_map.2 ⟨c, List.mem_range.2 hclt, rfl⟩)),
          (litHolds_litR_true ..).2 ?_⟩
        exact (hCol_iff a 0 0 c hclt (ho 0 (by omega)) (ho 0 (by omega))).2 ⟨hc0ge, hc0ge, rfl⟩
  · -- phiHorizClauses
    unfold phiHorizClauses at h; rw [List.mem_flatten] at h
    rcases h with ⟨_, h1, h2⟩
    rcases List.mem_map.1 h1 with ⟨c1, hc1, rfl⟩
    rcases List.mem_map.1 h2 with ⟨c2, hc2, rfl⟩
    rw [List.mem_range] at hc1; rw [List.mem_filter, List.mem_range] at hc2
    have hnotH : (c1, c2) ∉ Hrel := by simpa using hc2.2
    refine hGuardOr a _ 3 (fun k hk l hl => by
      rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl | rfl | rfl
      · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hl))
      · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hl))
      · exact List.mem_append_left _ (List.mem_append_right _ hl)) (fun ho => ?_)
    by_cases hr01 : R (a (wVar ℓ 0)) (a (wVar ℓ 1))
    · by_cases heq01 : a (wVar ℓ 0) = a (wVar ℓ 1)
      · exact ⟨litEq true (wVar ℓ 0) (wVar ℓ 1), by simp, (litHolds_litEq_true ..).2 heq01⟩
      · by_cases hcol1 : R (a (wVar ℓ 0)) (a (colVar ℓ 2 c1))
        · refine ⟨litR false (wVar ℓ 1) (colVar ℓ 2 c2), by simp, (litHolds_litR_false ..).2 fun hcol2 => ?_⟩
          have hp1 := (hCol_iff a 0 2 c1 hc1 (ho 0 (by omega)) (ho 2 (by omega))).1 hcol1
          have hp2 := (hCol_iff a 1 2 c2 hc2.1 (ho 1 (by omega)) (ho 2 (by omega))).1 hcol2
          have hdir := (hStrictEdge a 0 1 (ho 0 (by omega)) (ho 1 (by omega)) hr01 heq01).2 hp1.1
          have hrank : gridRank H ((a (wVar ℓ 1)).1 / (ℓ + 3)) = gridRank H ((a (wVar ℓ 0)).1 / (ℓ + 3)) + 1 := by
            unfold gridRank; rcases hdir with ⟨hdx, hdy⟩ | ⟨hdx, hdy⟩ <;> omega
          rw [hrank] at hp2
          exact hnotH (hp1.2.2 ▸ hp2.2.2 ▸ hTile.2.1 _ _)
        · exact ⟨litR false (wVar ℓ 0) (colVar ℓ 2 c1), by simp, (litHolds_litR_false ..).2 hcol1⟩
    · exact ⟨litR false (wVar ℓ 0) (wVar ℓ 1), by simp, (litHolds_litR_false ..).2 hr01⟩
  · -- phiVertClauses
    unfold phiVertClauses at h; rw [List.mem_flatten] at h
    rcases h with ⟨_, h1, h2⟩
    rcases List.mem_map.1 h1 with ⟨c1, hc1, rfl⟩
    rcases List.mem_map.1 h2 with ⟨c2, hc2, rfl⟩
    rw [List.mem_range] at hc1; rw [List.mem_filter, List.mem_range] at hc2
    have hnotV : (c1, c2) ∉ Vrel := by simpa using hc2.2
    refine hGuardOr a _ 3 (fun k hk l hl => by
      rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl | rfl | rfl
      · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hl))
      · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hl))
      · exact List.mem_append_left _ (List.mem_append_right _ hl)) (fun ho => ?_)
    by_cases hr12 : R (a (wVar ℓ 1)) (a (wVar ℓ 2))
    · by_cases heq12 : a (wVar ℓ 1) = a (wVar ℓ 2)
      · exact ⟨litEq true (wVar ℓ 1) (wVar ℓ 2), by simp, (litHolds_litEq_true ..).2 heq12⟩
      · by_cases hcol1 : R (a (wVar ℓ 0)) (a (colVar ℓ 1 c1))
        · refine ⟨litR false (wVar ℓ 0) (colVar ℓ 2 c2), by simp, (litHolds_litR_false ..).2 fun hcol2 => ?_⟩
          have hp1 := (hCol_iff a 0 1 c1 hc1 (ho 0 (by omega)) (ho 1 (by omega))).1 hcol1
          have hp2 := (hCol_iff a 0 2 c2 hc2.1 (ho 0 (by omega)) (ho 2 (by omega))).1 hcol2
          have hdir := (hStrictEdge a 1 2 (ho 1 (by omega)) (ho 2 (by omega)) hr12 heq12).2 hp1.2.1
          have hrank : gridRank H ((a (wVar ℓ 2)).1 / (ℓ + 3)) = gridRank H ((a (wVar ℓ 1)).1 / (ℓ + 3)) + 1 := by
            unfold gridRank; rcases hdir with ⟨hdx, hdy⟩ | ⟨hdx, hdy⟩ <;> omega
          rw [hrank] at hp2
          exact hnotV (hp1.2.2 ▸ hp2.2.2 ▸ hTile.2.2 _ _)
        · exact ⟨litR false (wVar ℓ 0) (colVar ℓ 1 c1), by simp, (litHolds_litR_false ..).2 hcol1⟩
    · exact ⟨litR false (wVar ℓ 1) (wVar ℓ 2), by simp, (litHolds_litR_false ..).2 hr12⟩
  · -- phiDegInterClauses
    unfold phiDegInterClauses at h; rcases List.mem_append.1 h with hdeg | hinter
    · rcases List.mem_map.1 hdeg with ⟨ca, hca, rfl⟩; rw [List.mem_range] at hca
      refine hGuardOr a _ 4 (fun k hk l hl => by
        rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 by omega) with rfl | rfl | rfl | rfl
        · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hl)))
        · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hl)))
        · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hl))
        · exact List.mem_append_left _ (List.mem_append_right _ hl)) (fun ho => ?_)
      by_cases hca0 : R (a (wVar ℓ 0)) (a (colVar ℓ 0 ca))
      swap; · exact ⟨litR false (wVar ℓ 0) (colVar ℓ 0 ca), by simp, (litHolds_litR_false ..).2 hca0⟩
      by_cases e1 : R (a (wVar ℓ 0)) (a (wVar ℓ 1))
      swap; · exact ⟨litR false (wVar ℓ 0) (wVar ℓ 1), by simp, (litHolds_litR_false ..).2 e1⟩
      by_cases n1 : a (wVar ℓ 0) = a (wVar ℓ 1)
      · exact ⟨litEq true (wVar ℓ 0) (wVar ℓ 1), by simp, (litHolds_litEq_true ..).2 n1⟩
      by_cases e2 : R (a (wVar ℓ 0)) (a (wVar ℓ 2))
      swap; · exact ⟨litR false (wVar ℓ 0) (wVar ℓ 2), by simp, (litHolds_litR_false ..).2 e2⟩
      by_cases n2 : a (wVar ℓ 0) = a (wVar ℓ 2)
      · exact ⟨litEq true (wVar ℓ 0) (wVar ℓ 2), by simp, (litHolds_litEq_true ..).2 n2⟩
      by_cases e3 : R (a (wVar ℓ 0)) (a (wVar ℓ 3))
      swap; · exact ⟨litR false (wVar ℓ 0) (wVar ℓ 3), by simp, (litHolds_litR_false ..).2 e3⟩
      by_cases n3 : a (wVar ℓ 0) = a (wVar ℓ 3)
      · exact ⟨litEq true (wVar ℓ 0) (wVar ℓ 3), by simp, (litHolds_litEq_true ..).2 n3⟩
      have hc0 := ((hCol_iff a 0 0 ca hca (ho 0 (by omega)) (ho 0 (by omega))).1 hca0).1
      have hs1 := hStrictEdge a 0 1 (ho 0 (by omega)) (ho 1 (by omega)) e1 n1
      have hs2 := hStrictEdge a 0 2 (ho 0 (by omega)) (ho 2 (by omega)) e2 n2
      have hs3 := hStrictEdge a 0 3 (ho 0 (by omega)) (ho 3 (by omega)) e3 n3
      have hm1 := (gridR_own_iff.1 (ho 1 (by omega))).1
      have hm2 := (gridR_own_iff.1 (ho 2 (by omega))).1
      have hm3 := (gridR_own_iff.1 (ho 3 (by omega))).1
      rcases hs1.2 hc0 with d1 | d1 <;> rcases hs2.2 hc0 with d2 | d2 <;> rcases hs3.2 hc0 with d3 | d3
      · exact ⟨litEq true (wVar ℓ 1) (wVar ℓ 2), by simp, (litHolds_litEq_true ..).2
          (hDivMod_eq _ _ (gridCoord_inj (H := H) hs1.1 hs2.1 (Prod.ext (by omega) (by omega))) (hm1.trans hm2.symm))⟩
      · exact ⟨litEq true (wVar ℓ 1) (wVar ℓ 2), by simp, (litHolds_litEq_true ..).2
          (hDivMod_eq _ _ (gridCoord_inj (H := H) hs1.1 hs2.1 (Prod.ext (by omega) (by omega))) (hm1.trans hm2.symm))⟩
      · exact ⟨litEq true (wVar ℓ 1) (wVar ℓ 3), by simp, (litHolds_litEq_true ..).2
          (hDivMod_eq _ _ (gridCoord_inj (H := H) hs1.1 hs3.1 (Prod.ext (by omega) (by omega))) (hm1.trans hm3.symm))⟩
      · exact ⟨litEq true (wVar ℓ 2) (wVar ℓ 3), by simp, (litHolds_litEq_true ..).2
          (hDivMod_eq _ _ (gridCoord_inj (H := H) hs2.1 hs3.1 (Prod.ext (by omega) (by omega))) (hm2.trans hm3.symm))⟩
      · exact ⟨litEq true (wVar ℓ 2) (wVar ℓ 3), by simp, (litHolds_litEq_true ..).2
          (hDivMod_eq _ _ (gridCoord_inj (H := H) hs2.1 hs3.1 (Prod.ext (by omega) (by omega))) (hm2.trans hm3.symm))⟩
      · exact ⟨litEq true (wVar ℓ 1) (wVar ℓ 3), by simp, (litHolds_litEq_true ..).2
          (hDivMod_eq _ _ (gridCoord_inj (H := H) hs1.1 hs3.1 (Prod.ext (by omega) (by omega))) (hm1.trans hm3.symm))⟩
      · exact ⟨litEq true (wVar ℓ 1) (wVar ℓ 2), by simp, (litHolds_litEq_true ..).2
          (hDivMod_eq _ _ (gridCoord_inj (H := H) hs1.1 hs2.1 (Prod.ext (by omega) (by omega))) (hm1.trans hm2.symm))⟩
      · exact ⟨litEq true (wVar ℓ 1) (wVar ℓ 2), by simp, (litHolds_litEq_true ..).2
          (hDivMod_eq _ _ (gridCoord_inj (H := H) hs1.1 hs2.1 (Prod.ext (by omega) (by omega))) (hm1.trans hm2.symm))⟩
    · rcases List.mem_map.1 hinter with ⟨ca, hca, rfl⟩; rw [List.mem_range] at hca
      refine hGuardOr a _ 7 (fun k hk l hl => by
        rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 by omega) with
            rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hl))))))
        · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hl))))))
        · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hl)))))
        · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hl))))
        · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hl)))
        · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hl))
        · exact List.mem_append_left _ (List.mem_append_right _ hl)) (fun ho => ?_)
      by_cases hca0 : R (a (wVar ℓ 0)) (a (colVar ℓ 0 ca))
      swap; · exact ⟨litR false (wVar ℓ 0) (colVar ℓ 0 ca), by simp, (litHolds_litR_false ..).2 hca0⟩
      by_cases e01 : R (a (wVar ℓ 0)) (a (wVar ℓ 1))
      swap; · exact ⟨litR false (wVar ℓ 0) (wVar ℓ 1), by simp, (litHolds_litR_false ..).2 e01⟩
      by_cases n01 : a (wVar ℓ 0) = a (wVar ℓ 1)
      · exact ⟨litEq true (wVar ℓ 0) (wVar ℓ 1), by simp, (litHolds_litEq_true ..).2 n01⟩
      by_cases e02 : R (a (wVar ℓ 0)) (a (wVar ℓ 2))
      swap; · exact ⟨litR false (wVar ℓ 0) (wVar ℓ 2), by simp, (litHolds_litR_false ..).2 e02⟩
      by_cases n02 : a (wVar ℓ 0) = a (wVar ℓ 2)
      · exact ⟨litEq true (wVar ℓ 0) (wVar ℓ 2), by simp, (litHolds_litEq_true ..).2 n02⟩
      by_cases n12 : a (wVar ℓ 1) = a (wVar ℓ 2)
      · exact ⟨litEq true (wVar ℓ 1) (wVar ℓ 2), by simp, (litHolds_litEq_true ..).2 n12⟩
      by_cases e13 : R (a (wVar ℓ 1)) (a (wVar ℓ 3))
      swap; · exact ⟨litR false (wVar ℓ 1) (wVar ℓ 3), by simp, (litHolds_litR_false ..).2 e13⟩
      by_cases n13 : a (wVar ℓ 1) = a (wVar ℓ 3)
      · exact ⟨litEq true (wVar ℓ 1) (wVar ℓ 3), by simp, (litHolds_litEq_true ..).2 n13⟩
      by_cases e14 : R (a (wVar ℓ 1)) (a (wVar ℓ 4))
      swap; · exact ⟨litR false (wVar ℓ 1) (wVar ℓ 4), by simp, (litHolds_litR_false ..).2 e14⟩
      by_cases n14 : a (wVar ℓ 1) = a (wVar ℓ 4)
      · exact ⟨litEq true (wVar ℓ 1) (wVar ℓ 4), by simp, (litHolds_litEq_true ..).2 n14⟩
      by_cases n34 : a (wVar ℓ 3) = a (wVar ℓ 4)
      · exact ⟨litEq true (wVar ℓ 3) (wVar ℓ 4), by simp, (litHolds_litEq_true ..).2 n34⟩
      by_cases e25 : R (a (wVar ℓ 2)) (a (wVar ℓ 5))
      swap; · exact ⟨litR false (wVar ℓ 2) (wVar ℓ 5), by simp, (litHolds_litR_false ..).2 e25⟩
      by_cases n25 : a (wVar ℓ 2) = a (wVar ℓ 5)
      · exact ⟨litEq true (wVar ℓ 2) (wVar ℓ 5), by simp, (litHolds_litEq_true ..).2 n25⟩
      by_cases e26 : R (a (wVar ℓ 2)) (a (wVar ℓ 6))
      swap; · exact ⟨litR false (wVar ℓ 2) (wVar ℓ 6), by simp, (litHolds_litR_false ..).2 e26⟩
      by_cases n26 : a (wVar ℓ 2) = a (wVar ℓ 6)
      · exact ⟨litEq true (wVar ℓ 2) (wVar ℓ 6), by simp, (litHolds_litEq_true ..).2 n26⟩
      by_cases n56 : a (wVar ℓ 5) = a (wVar ℓ 6)
      · exact ⟨litEq true (wVar ℓ 5) (wVar ℓ 6), by simp, (litHolds_litEq_true ..).2 n56⟩
      have hc0 := ((hCol_iff a 0 0 ca hca (ho 0 (by omega)) (ho 0 (by omega))).1 hca0).1
      have hs01 := hStrictEdge a 0 1 (ho 0 (by omega)) (ho 1 (by omega)) e01 n01
      have hs02 := hStrictEdge a 0 2 (ho 0 (by omega)) (ho 2 (by omega)) e02 n02
      have hs13 := hStrictEdge a 1 3 (ho 1 (by omega)) (ho 3 (by omega)) e13 n13
      have hs14 := hStrictEdge a 1 4 (ho 1 (by omega)) (ho 4 (by omega)) e14 n14
      have hs25 := hStrictEdge a 2 5 (ho 2 (by omega)) (ho 5 (by omega)) e25 n25
      have hs26 := hStrictEdge a 2 6 (ho 2 (by omega)) (ho 6 (by omega)) e26 n26
      have hm : ∀ k < 7, (a (wVar ℓ k)).1 % (ℓ + 3) = 0 := fun k hk => (gridR_own_iff.1 (ho k hk)).1
      have hsame : ∀ k₁ k₂, k₁ < 7 → k₂ < 7 → 1 ≤ (a (wVar ℓ k₁)).1 / (ℓ + 3) →
          1 ≤ (a (wVar ℓ k₂)).1 / (ℓ + 3) →
          gridCoord H ((a (wVar ℓ k₁)).1 / (ℓ + 3)) = gridCoord H ((a (wVar ℓ k₂)).1 / (ℓ + 3)) →
          a (wVar ℓ k₁) = a (wVar ℓ k₂) :=
        fun k₁ k₂ hk₁ hk₂ h1 h2 hc =>
          hDivMod_eq _ _ (gridCoord_inj h1 h2 hc) ((hm k₁ hk₁).trans (hm k₂ hk₂).symm)
      rcases hs01.2 hc0 with d01 | d01 <;> rcases hs02.2 hc0 with d02 | d02
      · exact False.elim (n12 (hsame 1 2 (by omega) (by omega) hs01.1 hs02.1 (Prod.ext (by omega) (by omega))))
      · rcases hs13.2 hs01.1 with d13 | d13 <;> rcases hs14.2 hs01.1 with d14 | d14
        · exact False.elim (n34 (hsame 3 4 (by omega) (by omega) hs13.1 hs14.1 (Prod.ext (by omega) (by omega))))
        · rcases hs25.2 hs02.1 with d25 | d25 <;> rcases hs26.2 hs02.1 with d26 | d26
          · exact False.elim (n56 (hsame 5 6 (by omega) (by omega) hs25.1 hs26.1 (Prod.ext (by omega) (by omega))))
          · exact ⟨litEq true (wVar ℓ 4) (wVar ℓ 5), by simp, (litHolds_litEq_true ..).2
              (hsame 4 5 (by omega) (by omega) hs14.1 hs25.1 (Prod.ext (by omega) (by omega)))⟩
          · exact ⟨litEq true (wVar ℓ 4) (wVar ℓ 6), by simp, (litHolds_litEq_true ..).2
              (hsame 4 6 (by omega) (by omega) hs14.1 hs26.1 (Prod.ext (by omega) (by omega)))⟩
          · exact False.elim (n56 (hsame 5 6 (by omega) (by omega) hs25.1 hs26.1 (Prod.ext (by omega) (by omega))))
        · rcases hs25.2 hs02.1 with d25 | d25 <;> rcases hs26.2 hs02.1 with d26 | d26
          · exact False.elim (n56 (hsame 5 6 (by omega) (by omega) hs25.1 hs26.1 (Prod.ext (by omega) (by omega))))
          · exact ⟨litEq true (wVar ℓ 3) (wVar ℓ 5), by simp, (litHolds_litEq_true ..).2
              (hsame 3 5 (by omega) (by omega) hs13.1 hs25.1 (Prod.ext (by omega) (by omega)))⟩
          · exact ⟨litEq true (wVar ℓ 3) (wVar ℓ 6), by simp, (litHolds_litEq_true ..).2
              (hsame 3 6 (by omega) (by omega) hs13.1 hs26.1 (Prod.ext (by omega) (by omega)))⟩
          · exact False.elim (n56 (hsame 5 6 (by omega) (by omega) hs25.1 hs26.1 (Prod.ext (by omega) (by omega))))
        · exact False.elim (n34 (hsame 3 4 (by omega) (by omega) hs13.1 hs14.1 (Prod.ext (by omega) (by omega))))
      · rcases hs13.2 hs01.1 with d13 | d13 <;> rcases hs14.2 hs01.1 with d14 | d14
        · exact False.elim (n34 (hsame 3 4 (by omega) (by omega) hs13.1 hs14.1 (Prod.ext (by omega) (by omega))))
        · rcases hs25.2 hs02.1 with d25 | d25 <;> rcases hs26.2 hs02.1 with d26 | d26
          · exact False.elim (n56 (hsame 5 6 (by omega) (by omega) hs25.1 hs26.1 (Prod.ext (by omega) (by omega))))
          · exact ⟨litEq true (wVar ℓ 3) (wVar ℓ 6), by simp, (litHolds_litEq_true ..).2
              (hsame 3 6 (by omega) (by omega) hs13.1 hs26.1 (Prod.ext (by omega) (by omega)))⟩
          · exact ⟨litEq true (wVar ℓ 3) (wVar ℓ 5), by simp, (litHolds_litEq_true ..).2
              (hsame 3 5 (by omega) (by omega) hs13.1 hs25.1 (Prod.ext (by omega) (by omega)))⟩
          · exact False.elim (n56 (hsame 5 6 (by omega) (by omega) hs25.1 hs26.1 (Prod.ext (by omega) (by omega))))
        · rcases hs25.2 hs02.1 with d25 | d25 <;> rcases hs26.2 hs02.1 with d26 | d26
          · exact False.elim (n56 (hsame 5 6 (by omega) (by omega) hs25.1 hs26.1 (Prod.ext (by omega) (by omega))))
          · exact ⟨litEq true (wVar ℓ 4) (wVar ℓ 6), by simp, (litHolds_litEq_true ..).2
              (hsame 4 6 (by omega) (by omega) hs14.1 hs26.1 (Prod.ext (by omega) (by omega)))⟩
          · exact ⟨litEq true (wVar ℓ 4) (wVar ℓ 5), by simp, (litHolds_litEq_true ..).2
              (hsame 4 5 (by omega) (by omega) hs14.1 hs25.1 (Prod.ext (by omega) (by omega)))⟩
          · exact False.elim (n56 (hsame 5 6 (by omega) (by omega) hs25.1 hs26.1 (Prod.ext (by omega) (by omega))))
        · exact False.elim (n34 (hsame 3 4 (by omega) (by omega) hs13.1 hs14.1 (Prod.ext (by omega) (by omega))))
      · exact False.elim (n12 (hsame 1 2 (by omega) (by omega) hs01.1 hs02.1 (Prod.ext (by omega) (by omega))))
  · -- phiLtClauses
    unfold phiLtClauses at h; rcases List.mem_append.1 h with h1 | h2
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
      rcases h1 with rfl | rfl
      · refine hGuardOr a _ 1 (fun k hk l hl => by
          have hk0 : k = 0 := by omega
          subst hk0; exact List.mem_append_left _ hl) (fun ho => ?_)
        refine ⟨litR false (wVar ℓ 0) (ltVar ℓ 0), by simp, (litHolds_litR_false ..).2 fun hlt => ?_⟩
        have hp := (hLt_iff a 0 0 (ho 0 (by omega)) (ho 0 (by omega))).1 hlt
        omega
      · refine hGuardOr a _ 3 (fun k hk l hl => by
          rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl | rfl | rfl
          · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hl))
          · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hl))
          · exact List.mem_append_left _ (List.mem_append_right _ hl)) (fun ho => ?_)
        by_cases h01 : R (a (wVar ℓ 0)) (a (ltVar ℓ 1))
        swap; · exact ⟨litR false (wVar ℓ 0) (ltVar ℓ 1), by simp, (litHolds_litR_false ..).2 h01⟩
        by_cases h12 : R (a (wVar ℓ 1)) (a (ltVar ℓ 2))
        swap; · exact ⟨litR false (wVar ℓ 1) (ltVar ℓ 2), by simp, (litHolds_litR_false ..).2 h12⟩
        have hp01 := (hLt_iff a 0 1 (ho 0 (by omega)) (ho 1 (by omega))).1 h01
        have hp12 := (hLt_iff a 1 2 (ho 1 (by omega)) (ho 2 (by omega))).1 h12
        refine ⟨litR true (wVar ℓ 0) (ltVar ℓ 2), by simp, (litHolds_litR_true ..).2 ?_⟩
        exact (hLt_iff a 0 2 (ho 0 (by omega)) (ho 2 (by omega))).2 ⟨hp01.1, hp12.2.1, by omega⟩
    · rcases List.mem_map.1 h2 with ⟨ca, hca, rfl⟩; rw [List.mem_range] at hca
      refine hGuardOr a _ 2 (fun k hk l hl => by
        rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl
        · exact List.mem_append_left _ (List.mem_append_left _ hl)
        · exact List.mem_append_left _ (List.mem_append_right _ hl)) (fun ho => ?_)
      by_cases hca0 : R (a (wVar ℓ 0)) (a (colVar ℓ 0 ca))
      swap; · exact ⟨litR false (wVar ℓ 0) (colVar ℓ 0 ca), by simp, (litHolds_litR_false ..).2 hca0⟩
      by_cases hr01 : R (a (wVar ℓ 0)) (a (wVar ℓ 1))
      swap; · exact ⟨litR false (wVar ℓ 0) (wVar ℓ 1), by simp, (litHolds_litR_false ..).2 hr01⟩
      by_cases heq01 : a (wVar ℓ 0) = a (wVar ℓ 1)
      · exact ⟨litEq true (wVar ℓ 0) (wVar ℓ 1), by simp, (litHolds_litEq_true ..).2 heq01⟩
      have hc0 := ((hCol_iff a 0 0 ca hca (ho 0 (by omega)) (ho 0 (by omega))).1 hca0).1
      have hs := hStrictEdge a 0 1 (ho 0 (by omega)) (ho 1 (by omega)) hr01 heq01
      have hdir := hs.2 hc0
      have hrg : gridRank H ((a (wVar ℓ 0)).1 / (ℓ + 3)) < gridRank H ((a (wVar ℓ 1)).1 / (ℓ + 3)) := by
        unfold gridRank; rcases hdir with ⟨hdx, hdy⟩ | ⟨hdx, hdy⟩ <;> omega
      refine ⟨litR true (wVar ℓ 0) (ltVar ℓ 1), by simp, (litHolds_litR_true ..).2 ?_⟩
      exact (hLt_iff a 0 1 (ho 0 (by omega)) (ho 1 (by omega))).2 ⟨hc0, hs.1, hrg⟩

/-! #### 5C. Modal TM simulation `modalOfTM`, `tilesPlane_not_finMeta`, and `BR.solution` -/

def pRoot : ℕ := 0
def pAct : ℕ := 1
def pBot : ℕ := 2
def pTop : ℕ := 3
def pLeft : ℕ := 4
def pRight : ℕ := 5
def pSeenH : ℕ := 6
def pX (a : ℕ) : ℕ := 7 + a
def pY (b : ℕ) : ℕ := 10 + b
def pSym (s : ℕ) : ℕ := 13 + s
def pB0 : ℕ := 18
def pB1 : ℕ := 19
def pB2 : ℕ := 20
def pHd (_Q q : ℕ) : ℕ := 21 + q
def pGoR (Q q : ℕ) : ℕ := 21 + (Q + 2) + q
def pGoL (Q q : ℕ) : ℕ := 21 + 2 * (Q + 2) + q
def pInit (Q k : ℕ) : ℕ := 21 + 3 * (Q + 2) + k

def next3 (a : ℕ) : ℕ := (a + 1) % 3

def modalBeta (ℓ : ℕ) : List Token := tokBoxPow (ℓ + 2) tokBot
def modalGamma (ℓ : ℕ) : List Token :=
  tokAnd (tokNeg (modalBeta ℓ)) (tokDia (tokAnd (modalBeta ℓ) (tokDiaPow (ℓ + 1) tokTop)))

def tokXY (a b : ℕ) : List Token := tokAnd (tokAtom (pX a)) (tokAtom (pY b))
def tokIsZ (ℓ : ℕ) : List Token := tokAnd (modalGamma ℓ) (tokNeg (tokAtom pRoot))

def tokStepH (ℓ a b : ℕ) (φ : List Token) : List Token :=
  tokBox (tokImp (tokAnd (tokIsZ ℓ) (tokXY (next3 a) b)) φ)

def tokStepV (ℓ a b : ℕ) (φ : List Token) : List Token :=
  tokBox (tokImp (tokAnd (tokIsZ ℓ) (tokXY a (next3 b))) φ)

def tokHasH (ℓ a b : ℕ) : List Token :=
  tokDia (tokAnd (tokIsZ ℓ) (tokXY (next3 a) b))

def tokHasV (ℓ a b : ℕ) : List Token :=
  tokDia (tokAnd (tokIsZ ℓ) (tokXY a (next3 b)))

def tokDiaH (ℓ a b : ℕ) (φ : List Token) : List Token :=
  tokDia (tokAnd (tokIsZ ℓ) (tokAnd (tokXY (next3 a) b) φ))

def tokFor5 (F : ℕ → List Token) : List Token :=
  tokAnd (F 0) (tokAnd (F 1) (tokAnd (F 2) (tokAnd (F 3) (F 4))))

def tokFor3x3 (F : ℕ → ℕ → List Token) : List Token :=
  tokAnd (tokAnd (F 0 0) (tokAnd (F 0 1) (F 0 2)))
    (tokAnd (tokAnd (F 1 0) (tokAnd (F 1 1) (F 1 2)))
            (tokAnd (F 2 0) (tokAnd (F 2 1) (F 2 2))))

def tokB3 (ℓ : ℕ) : List Token :=
  tokAnd
    (tokDia (tokAnd (tokIsZ ℓ) (tokAnd (tokAtom pB0) (tokAnd (tokNeg (tokAtom pB1)) (tokNeg (tokAtom pB2))))))
    (tokAnd
      (tokDia (tokAnd (tokIsZ ℓ) (tokAnd (tokNeg (tokAtom pB0)) (tokAnd (tokAtom pB1) (tokNeg (tokAtom pB2))))))
      (tokDia (tokAnd (tokIsZ ℓ) (tokAnd (tokNeg (tokAtom pB0)) (tokAnd (tokNeg (tokAtom pB1)) (tokAtom pB2))))))

def chiCoords : List Token :=
  tokAnd (tokOne [pX 0, pX 1, pX 2]) (tokOne [pY 0, pY 1, pY 2])

def chiGrid (ℓ : ℕ) : List Token :=
  tokFor3x3 fun a b =>
    tokImp (tokAnd (tokAtom pAct) (tokXY a b))
      (tokAnd (tokHasH ℓ a b)
        (tokAnd (tokHasV ℓ a b)
          (tokAnd (tokImp (tokAtom pRight) (tokStepH ℓ a b (tokNeg (tokAtom pAct))))
            (tokAnd (tokImp (tokNeg (tokAtom pRight)) (tokStepH ℓ a b (tokAtom pAct)))
              (tokAnd (tokImp (tokAtom pTop) (tokStepV ℓ a b (tokNeg (tokAtom pAct))))
                (tokAnd (tokImp (tokNeg (tokAtom pTop)) (tokStepV ℓ a b (tokAtom pAct)))
                  (tokAnd (tokImp (tokNeg (tokAtom pTop))
                            (tokAnd (tokImp (tokAtom pRight) (tokStepV ℓ a b (tokAtom pRight)))
                                    (tokImp (tokNeg (tokAtom pRight)) (tokStepV ℓ a b (tokNeg (tokAtom pRight))))))
                    (tokAnd (tokImp (tokNeg (tokAtom pRight))
                              (tokAnd (tokImp (tokAtom pTop) (tokStepH ℓ a b (tokAtom pTop)))
                                      (tokImp (tokNeg (tokAtom pTop)) (tokStepH ℓ a b (tokNeg (tokAtom pTop))))))
                      (tokAnd (tokImp (tokAnd (tokAtom pBot) (tokNeg (tokAtom pRight))) (tokStepH ℓ a b (tokAtom pBot)))
                        (tokAnd (tokImp (tokNeg (tokAtom pRight)) (tokStepH ℓ a b (tokNeg (tokAtom pLeft))))
                                (tokImp (tokAnd (tokAtom pLeft) (tokNeg (tokAtom pTop))) (tokStepV ℓ a b (tokAtom pLeft)))))))))))))

def chiDomains (M : OneWayTM) : List Token :=
  let R := M.1
  let Q := M.2.1
  tokImp (tokAtom pAct)
    (tokAnd (tokOne ((List.range 5).map pSym))
      (tokAnd (tokOne ((List.range (Q + 2)).map (pHd Q)))
        (tokAnd (tokOne ((List.range (Q + 2)).map (pGoR Q)))
          (tokAnd (tokOne ((List.range (Q + 2)).map (pGoL Q)))
            (tokImp (tokAtom pBot) (tokOne ((List.range (R + 2)).map (pInit Q))))))))

def chiInit (ℓ : ℕ) (M : OneWayTM) : List Token :=
  let R := M.1
  let Q := M.2.1
  tokImp (tokAnd (tokAtom pAct) (tokAtom pBot))
    (tokAnd (tokImp (tokAtom pLeft) (tokAnd (tokAtom (pInit Q 0)) (tokAtom (pHd Q 0))))
      (tokAnd (tokImp (tokNeg (tokAtom pLeft)) (tokAtom (pHd Q (Q + 1))))
        (tokAnd (tokImp (tokAtom (pInit Q 0)) (tokAtom (pSym 1)))
          (tokAnd (tokBigAnd ((List.range R).map (fun k => tokImp (tokAtom (pInit Q (k + 1))) (tokAtom (pSym 2)))))
            (tokAnd (tokImp (tokAtom (pInit Q (R + 1))) (tokAtom (pSym 0)))
              (tokFor3x3 fun a b =>
                tokImp (tokAnd (tokNeg (tokAtom pRight)) (tokXY a b))
                  (tokAnd
                    (tokBigAnd ((List.range (R + 1)).map (fun k =>
                      tokImp (tokAtom (pInit Q k)) (tokStepH ℓ a b (tokAtom (pInit Q (k + 1)))))))
                    (tokImp (tokAtom (pInit Q (R + 1))) (tokStepH ℓ a b (tokAtom (pInit Q (R + 1))))))))))))

def chiHorizTM (ℓ : ℕ) (M : OneWayTM) : List Token :=
  let Q := M.2.1
  tokImp (tokAtom pAct)
    (tokAnd (tokImp (tokAtom pLeft) (tokAtom (pGoR Q (Q + 1))))
      (tokAnd (tokImp (tokAtom pRight) (tokAtom (pGoL Q (Q + 1))))
        (tokAnd (tokImp (tokNeg (tokAtom pTop)) (tokNeg (tokAtom (pHd Q Q))))
          (tokAnd
            (tokBigAnd ((List.range Q).map (fun q => tokFor5 fun s =>
              let e := tmLookup M q s
              if e.2.2 then tokImp (tokAtom pRight) (tokNeg (tokAnd (tokAtom (pHd Q q)) (tokAtom (pSym s))))
              else tokImp (tokAtom pLeft) (tokNeg (tokAnd (tokAtom (pHd Q q)) (tokAtom (pSym s)))))))
            (tokFor3x3 fun a b =>
              tokImp (tokAnd (tokNeg (tokAtom pRight)) (tokXY a b))
                (tokAnd (tokImp (tokOr (tokAtom (pHd Q Q)) (tokAtom (pHd Q (Q + 1))))
                          (tokStepH ℓ a b (tokAtom (pGoR Q (Q + 1)))))
                  (tokAnd (tokImp (tokDiaH ℓ a b (tokOr (tokAtom (pHd Q Q)) (tokAtom (pHd Q (Q + 1)))))
                            (tokAtom (pGoL Q (Q + 1))))
                    (tokBigAnd ((List.range Q).map (fun q => tokFor5 fun s =>
                      let e := tmLookup M q s
                      let hs := tokAnd (tokAtom (pHd Q q)) (tokAtom (pSym s))
                      if e.2.2 then
                        tokAnd (tokImp hs (tokStepH ℓ a b (tokAtom (pGoR Q e.1))))
                               (tokImp (tokDiaH ℓ a b hs) (tokAtom (pGoL Q (Q + 1))))
                      else
                        tokAnd (tokImp hs (tokStepH ℓ a b (tokAtom (pGoR Q (Q + 1)))))
                               (tokImp (tokDiaH ℓ a b hs) (tokAtom (pGoL Q e.1)))))))))))))

def chiVertHalt (ℓ : ℕ) (M : OneWayTM) : List Token :=
  let Q := M.2.1
  tokImp (tokAtom pAct)
    (tokAnd
      (tokFor3x3 fun a b =>
        tokImp (tokAnd (tokNeg (tokAtom pTop)) (tokXY a b))
          (tokAnd
            (tokFor5 fun s =>
              tokImp (tokAnd (tokAtom (pHd Q (Q + 1))) (tokAtom (pSym s))) (tokStepV ℓ a b (tokAtom (pSym s))))
            (tokAnd
              (tokBigAnd ((List.range Q).map (fun q => tokFor5 fun s =>
                let e := tmLookup M q s
                tokImp (tokAnd (tokAtom (pHd Q q)) (tokAtom (pSym s))) (tokStepV ℓ a b (tokAtom (pSym e.2.1))))))
              (tokAnd
                (tokBigAnd ((List.range (Q + 1)).map (fun q' =>
                  tokAnd
                    (tokImp (tokAnd (tokAtom (pGoR Q q')) (tokAtom (pGoL Q (Q + 1)))) (tokStepV ℓ a b (tokAtom (pHd Q q'))))
                    (tokImp (tokAnd (tokAtom (pGoL Q q')) (tokAtom (pGoR Q (Q + 1)))) (tokStepV ℓ a b (tokAtom (pHd Q q')))))))
                (tokImp (tokAnd (tokAtom (pGoR Q (Q + 1))) (tokAtom (pGoL Q (Q + 1))))
                  (tokStepV ℓ a b (tokAtom (pHd Q (Q + 1)))))))))
      (tokImp (tokAtom pTop)
        (tokAnd (tokImp (tokAtom pLeft) (tokIff (tokAtom pSeenH) (tokAtom (pHd Q Q))))
          (tokAnd (tokImp (tokAtom pRight) (tokAtom pSeenH))
            (tokFor3x3 fun a b =>
              tokImp (tokAnd (tokNeg (tokAtom pRight)) (tokXY a b))
                (tokAnd (tokImp (tokAtom pSeenH) (tokStepH ℓ a b (tokAtom pSeenH)))
                        (tokImp (tokNeg (tokAtom pSeenH)) (tokStepH ℓ a b (tokIff (tokAtom pSeenH) (tokAtom (pHd Q Q)))))))))))

def modalChi (ℓ : ℕ) (M : OneWayTM) : List Token :=
  tokAnd chiCoords
    (tokAnd (chiGrid ℓ)
      (tokAnd (chiDomains M)
        (tokAnd (chiInit ℓ M)
          (tokAnd (chiHorizTM ℓ M) (chiVertHalt ℓ M)))))

def modalOfTM (ℓ : ℕ) (M : OneWayTM) : List Token :=
  tokAnd (tokAtom pRoot)
    (tokAnd (modalGamma ℓ)
      (tokAnd (tokB3 ℓ)
        (tokAnd (tokDia (tokAnd (tokIsZ ℓ)
                  (tokAnd (tokAtom pAct)
                    (tokAnd (tokAtom pBot)
                      (tokAnd (tokAtom pLeft) (tokXY 0 0))))))
                (tokBox (tokImp (tokIsZ ℓ) (modalChi ℓ M))))))

/-! Primitivity of `modalOfTM ℓ`. -/

private theorem primrec_tokFor5 {α : Type*} [Primcodable α] {F : α → ℕ → List Token}
    (h : ∀ s, Primrec fun a => F a s) : Primrec fun a => tokFor5 (F a) :=
  primrec_tokAnd.comp (h 0)
    (primrec_tokAnd.comp (h 1)
      (primrec_tokAnd.comp (h 2)
        (primrec_tokAnd.comp (h 3) (h 4))))

private theorem primrec_tokFor3x3 {α : Type*} [Primcodable α] {F : α → ℕ → ℕ → List Token}
    (h : ∀ a b, Primrec fun x => F x a b) : Primrec fun x => tokFor3x3 (F x) :=
  primrec_tokAnd.comp
    (primrec_tokAnd.comp (h 0 0) (primrec_tokAnd.comp (h 0 1) (h 0 2)))
    (primrec_tokAnd.comp
      (primrec_tokAnd.comp (h 1 0) (primrec_tokAnd.comp (h 1 1) (h 1 2)))
      (primrec_tokAnd.comp (h 2 0) (primrec_tokAnd.comp (h 2 1) (h 2 2))))

private theorem primrec_tokStepH (ℓ a b : ℕ) {α : Type*} [Primcodable α] {f : α → List Token}
    (hf : Primrec f) : Primrec fun x => tokStepH ℓ a b (f x) :=
  primrec_tokBox.comp (primrec_tokImp.comp (Primrec.const _) hf)

private theorem primrec_tokStepV (ℓ a b : ℕ) {α : Type*} [Primcodable α] {f : α → List Token}
    (hf : Primrec f) : Primrec fun x => tokStepV ℓ a b (f x) :=
  primrec_tokBox.comp (primrec_tokImp.comp (Primrec.const _) hf)

private theorem primrec_tokDiaH (ℓ a b : ℕ) {α : Type*} [Primcodable α] {f : α → List Token}
    (hf : Primrec f) : Primrec fun x => tokDiaH ℓ a b (f x) :=
  primrec_tokDia.comp (primrec_tokAnd.comp (Primrec.const _) (primrec_tokAnd.comp (Primrec.const _) hf))

private theorem primrec_modalOfTM (ℓ : ℕ) : Primrec (modalOfTM ℓ) := by
  have hR : Primrec fun M : OneWayTM => M.1 := Primrec.fst
  have hQ : Primrec fun M : OneWayTM => M.2.1 := Primrec.fst.comp Primrec.snd
  have hQ1 : Primrec fun M : OneWayTM => M.2.1 + 1 := Primrec.succ.comp hQ
  have hQ2 : Primrec fun M : OneWayTM => M.2.1 + 2 := Primrec.nat_add.comp hQ (Primrec.const 2)
  have hR1 : Primrec fun M : OneWayTM => M.1 + 1 := Primrec.succ.comp hR
  have hR2 : Primrec fun M : OneWayTM => M.1 + 2 := Primrec.nat_add.comp hR (Primrec.const 2)
  have hpHd : Primrec₂ pHd := Primrec.nat_add.comp (Primrec.const 21) Primrec.snd
  have hpGoR : Primrec₂ pGoR :=
    Primrec.nat_add.comp (Primrec.nat_add.comp (Primrec.const 21) (Primrec.nat_add.comp Primrec.fst (Primrec.const 2))) Primrec.snd
  have hpGoL : Primrec₂ pGoL :=
    Primrec.nat_add.comp
      (Primrec.nat_add.comp (Primrec.const 21)
        (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.nat_add.comp Primrec.fst (Primrec.const 2))))
      Primrec.snd
  have hpInit : Primrec₂ pInit :=
    Primrec.nat_add.comp
      (Primrec.nat_add.comp (Primrec.const 21)
        (Primrec.nat_mul.comp (Primrec.const 3) (Primrec.nat_add.comp Primrec.fst (Primrec.const 2))))
      Primrec.snd
  have hDom : Primrec chiDomains := by
    have hHdLst : Primrec fun M : OneWayTM => (List.range (M.2.1 + 2)).map (pHd M.2.1) :=
      Primrec.list_map (Primrec.list_range.comp hQ2) (hpHd.comp (hQ.comp Primrec.fst) Primrec.snd)
    have hGoRLst : Primrec fun M : OneWayTM => (List.range (M.2.1 + 2)).map (pGoR M.2.1) :=
      Primrec.list_map (Primrec.list_range.comp hQ2) (hpGoR.comp (hQ.comp Primrec.fst) Primrec.snd)
    have hGoLLst : Primrec fun M : OneWayTM => (List.range (M.2.1 + 2)).map (pGoL M.2.1) :=
      Primrec.list_map (Primrec.list_range.comp hQ2) (hpGoL.comp (hQ.comp Primrec.fst) Primrec.snd)
    have hInitLst : Primrec fun M : OneWayTM => (List.range (M.1 + 2)).map (pInit M.2.1) :=
      Primrec.list_map (Primrec.list_range.comp hR2) (hpInit.comp (hQ.comp Primrec.fst) Primrec.snd)
    exact primrec_tokImp.comp (Primrec.const _)
      (primrec_tokAnd.comp (Primrec.const _)
        (primrec_tokAnd.comp (primrec_tokOne.comp hHdLst)
          (primrec_tokAnd.comp (primrec_tokOne.comp hGoRLst)
            (primrec_tokAnd.comp (primrec_tokOne.comp hGoLLst)
              (primrec_tokImp.comp (Primrec.const _) (primrec_tokOne.comp hInitLst))))))
  have hInit : Primrec (chiInit ℓ) := by
    have hInit0 : Primrec fun M : OneWayTM => tokAtom (pInit M.2.1 0) :=
      primrec_tokAtom.comp (hpInit.comp hQ (Primrec.const 0))
    have hInitR1 : Primrec fun M : OneWayTM => tokAtom (pInit M.2.1 (M.1 + 1)) :=
      primrec_tokAtom.comp (hpInit.comp hQ hR1)
    have hHd0 : Primrec fun M : OneWayTM => tokAtom (pHd M.2.1 0) :=
      primrec_tokAtom.comp (hpHd.comp hQ (Primrec.const 0))
    have hHdQ1 : Primrec fun M : OneWayTM => tokAtom (pHd M.2.1 (M.2.1 + 1)) :=
      primrec_tokAtom.comp (hpHd.comp hQ hQ1)
    have hSym2Body : Primrec₂ fun (M : OneWayTM) (k : ℕ) =>
        tokImp (tokAtom (pInit M.2.1 (k + 1))) (tokAtom (pSym 2)) :=
      primrec_tokImp.comp
        (primrec_tokAtom.comp (hpInit.comp (hQ.comp Primrec.fst) (Primrec.succ.comp Primrec.snd)))
        (Primrec.const _)
    have hSym2 : Primrec fun M : OneWayTM =>
        tokBigAnd ((List.range M.1).map (fun k => tokImp (tokAtom (pInit M.2.1 (k + 1))) (tokAtom (pSym 2)))) :=
      primrec_tokBigAnd.comp (Primrec.list_map (Primrec.list_range.comp hR) hSym2Body)
    have hGrid33 : Primrec fun M : OneWayTM =>
        tokFor3x3 fun a b =>
          tokImp (tokAnd (tokNeg (tokAtom pRight)) (tokXY a b))
            (tokAnd
              (tokBigAnd ((List.range (M.1 + 1)).map (fun k =>
                tokImp (tokAtom (pInit M.2.1 k)) (tokStepH ℓ a b (tokAtom (pInit M.2.1 (k + 1)))))))
              (tokImp (tokAtom (pInit M.2.1 (M.1 + 1))) (tokStepH ℓ a b (tokAtom (pInit M.2.1 (M.1 + 1)))))) := by
      refine primrec_tokFor3x3 fun a b => ?_
      have hStepBody : Primrec₂ fun (M : OneWayTM) (k : ℕ) =>
          tokImp (tokAtom (pInit M.2.1 k)) (tokStepH ℓ a b (tokAtom (pInit M.2.1 (k + 1)))) :=
        primrec_tokImp.comp
          (primrec_tokAtom.comp (hpInit.comp (hQ.comp Primrec.fst) Primrec.snd))
          (primrec_tokStepH ℓ a b (primrec_tokAtom.comp
            (hpInit.comp (hQ.comp Primrec.fst) (Primrec.succ.comp Primrec.snd))))
      exact primrec_tokImp.comp (Primrec.const _)
        (primrec_tokAnd.comp
          (primrec_tokBigAnd.comp (Primrec.list_map (Primrec.list_range.comp hR1) hStepBody))
          (primrec_tokImp.comp hInitR1 (primrec_tokStepH ℓ a b hInitR1)))
    exact primrec_tokImp.comp (Primrec.const _)
      (primrec_tokAnd.comp (primrec_tokImp.comp (Primrec.const _) (primrec_tokAnd.comp hInit0 hHd0))
        (primrec_tokAnd.comp (primrec_tokImp.comp (Primrec.const _) hHdQ1)
          (primrec_tokAnd.comp (primrec_tokImp.comp hInit0 (Primrec.const _))
            (primrec_tokAnd.comp hSym2
              (primrec_tokAnd.comp (primrec_tokImp.comp hInitR1 (Primrec.const _)) hGrid33)))))
  have hHoriz : Primrec (chiHorizTM ℓ) := by
    have hGoRQ1 : Primrec fun M : OneWayTM => tokAtom (pGoR M.2.1 (M.2.1 + 1)) :=
      primrec_tokAtom.comp (hpGoR.comp hQ hQ1)
    have hGoLQ1 : Primrec fun M : OneWayTM => tokAtom (pGoL M.2.1 (M.2.1 + 1)) :=
      primrec_tokAtom.comp (hpGoL.comp hQ hQ1)
    have hHdQ : Primrec fun M : OneWayTM => tokAtom (pHd M.2.1 M.2.1) :=
      primrec_tokAtom.comp (hpHd.comp hQ hQ)
    have hHdQ1 : Primrec fun M : OneWayTM => tokAtom (pHd M.2.1 (M.2.1 + 1)) :=
      primrec_tokAtom.comp (hpHd.comp hQ hQ1)
    have hEdgeBody : Primrec₂ fun (M : OneWayTM) (q : ℕ) =>
        tokFor5 fun s =>
          let e := tmLookup M q s
          if e.2.2 then tokImp (tokAtom pRight) (tokNeg (tokAnd (tokAtom (pHd M.2.1 q)) (tokAtom (pSym s))))
          else tokImp (tokAtom pLeft) (tokNeg (tokAnd (tokAtom (pHd M.2.1 q)) (tokAtom (pSym s)))) := by
      refine primrec_tokFor5 fun s => ?_
      have hLook : Primrec fun p : OneWayTM × ℕ => tmLookup p.1 p.2 s :=
        primrec_tmLookup.comp (Primrec.fst.pair (Primrec.snd.pair (Primrec.const s)))
      have hHS : Primrec fun p : OneWayTM × ℕ => tokAnd (tokAtom (pHd p.1.2.1 p.2)) (tokAtom (pSym s)) :=
        primrec_tokAnd.comp (primrec_tokAtom.comp (hpHd.comp (hQ.comp Primrec.fst) Primrec.snd)) (Primrec.const _)
      exact primrec_cond (Primrec.snd.comp (Primrec.snd.comp hLook))
        (primrec_tokImp.comp (Primrec.const _) (primrec_tokNeg.comp hHS))
        (primrec_tokImp.comp (Primrec.const _) (primrec_tokNeg.comp hHS))
    have hEdgeForbid : Primrec fun M : OneWayTM =>
        tokBigAnd ((List.range M.2.1).map (fun q => tokFor5 fun s =>
          let e := tmLookup M q s
          if e.2.2 then tokImp (tokAtom pRight) (tokNeg (tokAnd (tokAtom (pHd M.2.1 q)) (tokAtom (pSym s))))
          else tokImp (tokAtom pLeft) (tokNeg (tokAnd (tokAtom (pHd M.2.1 q)) (tokAtom (pSym s)))))) :=
      primrec_tokBigAnd.comp (Primrec.list_map (Primrec.list_range.comp hQ) hEdgeBody)
    have hGrid33 : Primrec fun M : OneWayTM =>
        tokFor3x3 fun a b =>
          tokImp (tokAnd (tokNeg (tokAtom pRight)) (tokXY a b))
            (tokAnd (tokImp (tokOr (tokAtom (pHd M.2.1 M.2.1)) (tokAtom (pHd M.2.1 (M.2.1 + 1))))
                      (tokStepH ℓ a b (tokAtom (pGoR M.2.1 (M.2.1 + 1)))))
              (tokAnd (tokImp (tokDiaH ℓ a b (tokOr (tokAtom (pHd M.2.1 M.2.1)) (tokAtom (pHd M.2.1 (M.2.1 + 1)))))
                        (tokAtom (pGoL M.2.1 (M.2.1 + 1))))
                (tokBigAnd ((List.range M.2.1).map (fun q => tokFor5 fun s =>
                  let e := tmLookup M q s
                  let hs := tokAnd (tokAtom (pHd M.2.1 q)) (tokAtom (pSym s))
                  if e.2.2 then
                    tokAnd (tokImp hs (tokStepH ℓ a b (tokAtom (pGoR M.2.1 e.1))))
                           (tokImp (tokDiaH ℓ a b hs) (tokAtom (pGoL M.2.1 (M.2.1 + 1))))
                  else
                    tokAnd (tokImp hs (tokStepH ℓ a b (tokAtom (pGoR M.2.1 (M.2.1 + 1)))))
                           (tokImp (tokDiaH ℓ a b hs) (tokAtom (pGoL M.2.1 e.1)))))))) := by
      refine primrec_tokFor3x3 fun a b => ?_
      have hQOr := primrec_tokOr.comp hHdQ hHdQ1
      have hStepBody : Primrec₂ fun (M : OneWayTM) (q : ℕ) =>
          tokFor5 fun s =>
            let e := tmLookup M q s
            let hs := tokAnd (tokAtom (pHd M.2.1 q)) (tokAtom (pSym s))
            if e.2.2 then
              tokAnd (tokImp hs (tokStepH ℓ a b (tokAtom (pGoR M.2.1 e.1))))
                     (tokImp (tokDiaH ℓ a b hs) (tokAtom (pGoL M.2.1 (M.2.1 + 1))))
            else
              tokAnd (tokImp hs (tokStepH ℓ a b (tokAtom (pGoR M.2.1 (M.2.1 + 1)))))
                     (tokImp (tokDiaH ℓ a b hs) (tokAtom (pGoL M.2.1 e.1))) := by
        refine primrec_tokFor5 fun s => ?_
        have hLook : Primrec fun p : OneWayTM × ℕ => tmLookup p.1 p.2 s :=
          primrec_tmLookup.comp (Primrec.fst.pair (Primrec.snd.pair (Primrec.const s)))
        have hHS : Primrec fun p : OneWayTM × ℕ => tokAnd (tokAtom (pHd p.1.2.1 p.2)) (tokAtom (pSym s)) :=
          primrec_tokAnd.comp (primrec_tokAtom.comp (hpHd.comp (hQ.comp Primrec.fst) Primrec.snd)) (Primrec.const _)
        have hGoRe1 : Primrec fun p : OneWayTM × ℕ => tokAtom (pGoR p.1.2.1 (tmLookup p.1 p.2 s).1) :=
          primrec_tokAtom.comp (hpGoR.comp (hQ.comp Primrec.fst) (Primrec.fst.comp hLook))
        have hGoLe1 : Primrec fun p : OneWayTM × ℕ => tokAtom (pGoL p.1.2.1 (tmLookup p.1 p.2 s).1) :=
          primrec_tokAtom.comp (hpGoL.comp (hQ.comp Primrec.fst) (Primrec.fst.comp hLook))
        exact primrec_cond (Primrec.snd.comp (Primrec.snd.comp hLook))
          (primrec_tokAnd.comp
            (primrec_tokImp.comp hHS (primrec_tokStepH ℓ a b hGoRe1))
            (primrec_tokImp.comp (primrec_tokDiaH ℓ a b hHS) (hGoLQ1.comp Primrec.fst)))
          (primrec_tokAnd.comp
            (primrec_tokImp.comp hHS (primrec_tokStepH ℓ a b (hGoRQ1.comp Primrec.fst)))
            (primrec_tokImp.comp (primrec_tokDiaH ℓ a b hHS) hGoLe1))
      exact primrec_tokImp.comp (Primrec.const _)
        (primrec_tokAnd.comp (primrec_tokImp.comp hQOr (primrec_tokStepH ℓ a b hGoRQ1))
          (primrec_tokAnd.comp (primrec_tokImp.comp (primrec_tokDiaH ℓ a b hQOr) hGoLQ1)
            (primrec_tokBigAnd.comp (Primrec.list_map (Primrec.list_range.comp hQ) hStepBody))))
    exact primrec_tokImp.comp (Primrec.const _)
      (primrec_tokAnd.comp (primrec_tokImp.comp (Primrec.const _) hGoRQ1)
        (primrec_tokAnd.comp (primrec_tokImp.comp (Primrec.const _) hGoLQ1)
          (primrec_tokAnd.comp (primrec_tokImp.comp (Primrec.const _) (primrec_tokNeg.comp hHdQ))
            (primrec_tokAnd.comp hEdgeForbid hGrid33))))
  have hVert : Primrec (chiVertHalt ℓ) := by
    have hHdQ : Primrec fun M : OneWayTM => tokAtom (pHd M.2.1 M.2.1) :=
      primrec_tokAtom.comp (hpHd.comp hQ hQ)
    have hHdQ1 : Primrec fun M : OneWayTM => tokAtom (pHd M.2.1 (M.2.1 + 1)) :=
      primrec_tokAtom.comp (hpHd.comp hQ hQ1)
    have hGoRQ1 : Primrec fun M : OneWayTM => tokAtom (pGoR M.2.1 (M.2.1 + 1)) :=
      primrec_tokAtom.comp (hpGoR.comp hQ hQ1)
    have hGoLQ1 : Primrec fun M : OneWayTM => tokAtom (pGoL M.2.1 (M.2.1 + 1)) :=
      primrec_tokAtom.comp (hpGoL.comp hQ hQ1)
    have hPart1 : Primrec fun M : OneWayTM =>
        tokFor3x3 fun a b =>
          tokImp (tokAnd (tokNeg (tokAtom pTop)) (tokXY a b))
            (tokAnd
              (tokFor5 fun s =>
                tokImp (tokAnd (tokAtom (pHd M.2.1 (M.2.1 + 1))) (tokAtom (pSym s))) (tokStepV ℓ a b (tokAtom (pSym s))))
              (tokAnd
                (tokBigAnd ((List.range M.2.1).map (fun q => tokFor5 fun s =>
                  let e := tmLookup M q s
                  tokImp (tokAnd (tokAtom (pHd M.2.1 q)) (tokAtom (pSym s))) (tokStepV ℓ a b (tokAtom (pSym e.2.1))))))
                (tokAnd
                  (tokBigAnd ((List.range (M.2.1 + 1)).map (fun q' =>
                    tokAnd
                      (tokImp (tokAnd (tokAtom (pGoR M.2.1 q')) (tokAtom (pGoL M.2.1 (M.2.1 + 1)))) (tokStepV ℓ a b (tokAtom (pHd M.2.1 q'))))
                      (tokImp (tokAnd (tokAtom (pGoL M.2.1 q')) (tokAtom (pGoR M.2.1 (M.2.1 + 1)))) (tokStepV ℓ a b (tokAtom (pHd M.2.1 q')))))))
                  (tokImp (tokAnd (tokAtom (pGoR M.2.1 (M.2.1 + 1))) (tokAtom (pGoL M.2.1 (M.2.1 + 1))))
                    (tokStepV ℓ a b (tokAtom (pHd M.2.1 (M.2.1 + 1)))))))) := by
      refine primrec_tokFor3x3 fun a b => ?_
      have hCopy : Primrec fun M : OneWayTM =>
          tokFor5 fun s =>
            tokImp (tokAnd (tokAtom (pHd M.2.1 (M.2.1 + 1))) (tokAtom (pSym s))) (tokStepV ℓ a b (tokAtom (pSym s))) :=
        primrec_tokFor5 fun s =>
          primrec_tokImp.comp (primrec_tokAnd.comp hHdQ1 (Primrec.const _)) (Primrec.const _)
      have hWriteBody : Primrec₂ fun (M : OneWayTM) (q : ℕ) =>
          tokFor5 fun s =>
            let e := tmLookup M q s
            tokImp (tokAnd (tokAtom (pHd M.2.1 q)) (tokAtom (pSym s))) (tokStepV ℓ a b (tokAtom (pSym e.2.1))) := by
        refine primrec_tokFor5 fun s => ?_
        have hLook : Primrec fun p : OneWayTM × ℕ => tmLookup p.1 p.2 s :=
          primrec_tmLookup.comp (Primrec.fst.pair (Primrec.snd.pair (Primrec.const s)))
        have hSymW : Primrec fun p : OneWayTM × ℕ => tokAtom (pSym (tmLookup p.1 p.2 s).2.1) :=
          primrec_tokAtom.comp (Primrec.nat_add.comp (Primrec.const 13) (Primrec.fst.comp (Primrec.snd.comp hLook)))
        exact primrec_tokImp.comp
          (primrec_tokAnd.comp (primrec_tokAtom.comp (hpHd.comp (hQ.comp Primrec.fst) Primrec.snd)) (Primrec.const _))
          (primrec_tokStepV ℓ a b hSymW)
      have hHdBody : Primrec₂ fun (M : OneWayTM) (q' : ℕ) =>
          tokAnd
            (tokImp (tokAnd (tokAtom (pGoR M.2.1 q')) (tokAtom (pGoL M.2.1 (M.2.1 + 1)))) (tokStepV ℓ a b (tokAtom (pHd M.2.1 q'))))
            (tokImp (tokAnd (tokAtom (pGoL M.2.1 q')) (tokAtom (pGoR M.2.1 (M.2.1 + 1)))) (tokStepV ℓ a b (tokAtom (pHd M.2.1 q')))) := by
        have hHd' := primrec_tokAtom.comp (hpHd.comp (hQ.comp Primrec.fst) Primrec.snd)
        have hGoR' := primrec_tokAtom.comp (hpGoR.comp (hQ.comp Primrec.fst) Primrec.snd)
        have hGoL' := primrec_tokAtom.comp (hpGoL.comp (hQ.comp Primrec.fst) Primrec.snd)
        exact primrec_tokAnd.comp
          (primrec_tokImp.comp (primrec_tokAnd.comp hGoR' (hGoLQ1.comp Primrec.fst)) (primrec_tokStepV ℓ a b hHd'))
          (primrec_tokImp.comp (primrec_tokAnd.comp hGoL' (hGoRQ1.comp Primrec.fst)) (primrec_tokStepV ℓ a b hHd'))
      exact primrec_tokImp.comp (Primrec.const _)
        (primrec_tokAnd.comp hCopy
          (primrec_tokAnd.comp (primrec_tokBigAnd.comp (Primrec.list_map (Primrec.list_range.comp hQ) hWriteBody))
            (primrec_tokAnd.comp (primrec_tokBigAnd.comp (Primrec.list_map (Primrec.list_range.comp hQ1) hHdBody))
              (primrec_tokImp.comp (primrec_tokAnd.comp hGoRQ1 hGoLQ1) (primrec_tokStepV ℓ a b hHdQ1)))))
    have hPart2 : Primrec fun M : OneWayTM =>
        tokImp (tokAtom pTop)
          (tokAnd (tokImp (tokAtom pLeft) (tokIff (tokAtom pSeenH) (tokAtom (pHd M.2.1 M.2.1))))
            (tokAnd (tokImp (tokAtom pRight) (tokAtom pSeenH))
              (tokFor3x3 fun a b =>
                tokImp (tokAnd (tokNeg (tokAtom pRight)) (tokXY a b))
                  (tokAnd (tokImp (tokAtom pSeenH) (tokStepH ℓ a b (tokAtom pSeenH)))
                          (tokImp (tokNeg (tokAtom pSeenH)) (tokStepH ℓ a b (tokIff (tokAtom pSeenH) (tokAtom (pHd M.2.1 M.2.1))))))))) :=
      primrec_tokImp.comp (Primrec.const _)
        (primrec_tokAnd.comp (primrec_tokImp.comp (Primrec.const _) (primrec_tokIff.comp (Primrec.const _) hHdQ))
          (primrec_tokAnd.comp (Primrec.const _)
            (primrec_tokFor3x3 fun a b =>
              primrec_tokImp.comp (Primrec.const _)
                (primrec_tokAnd.comp (Primrec.const _)
                  (primrec_tokImp.comp (Primrec.const _)
                    (primrec_tokStepH ℓ a b (primrec_tokIff.comp (Primrec.const _) hHdQ)))))))
    exact primrec_tokImp.comp (Primrec.const _) (primrec_tokAnd.comp hPart1 hPart2)
  have hChi : Primrec (modalChi ℓ) :=
    primrec_tokAnd.comp (Primrec.const _)
      (primrec_tokAnd.comp (Primrec.const _)
        (primrec_tokAnd.comp hDom
          (primrec_tokAnd.comp hInit
            (primrec_tokAnd.comp hHoriz hVert))))
  exact primrec_tokAnd.comp (Primrec.const _)
    (primrec_tokAnd.comp (Primrec.const _)
      (primrec_tokAnd.comp (Primrec.const _)
        (primrec_tokAnd.comp (Primrec.const _)
          (primrec_tokBox.comp (primrec_tokImp.comp (Primrec.const _) hChi)))))

/-! Exact semantic evaluation of `modalBeta`, `modalGamma`, and `modalOfTM`. -/

private theorem eval_tokDiaPow_top {N : ℕ} (R : Fin N → Fin N → Prop) (π : Fin N → ℕ → Prop) (k : ℕ) :
    EvalTo R π (tokDiaPow k tokTop)
      (fun u => ∃ p : Fin (k + 1) → Fin N, p ⟨0, by omega⟩ = u ∧
        ∀ (i : ℕ) (hi : i < k), R (p ⟨i, by omega⟩) (p ⟨i + 1, by omega⟩)) := by
  induction k with
  | zero =>
      refine evalTo_ext (eval_tokTop R π) (fun u => ?_)
      constructor
      · intro _; exact ⟨fun _ => u, rfl, fun _ hi => by omega⟩
      · intro _; trivial
  | succ k ih =>
      refine evalTo_ext (eval_tokDia ih) (fun u => ?_)
      constructor
      · rintro ⟨v, huv, p, hp0, hstep⟩
        let q : Fin (k + 2) → Fin N := fun i => if h : i.1 = 0 then u else p ⟨i.1 - 1, by omega⟩
        refine ⟨q, by simp [q], fun i hi => ?_⟩
        cases i with
        | zero =>
            simp only [q, ↓reduceDIte, Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false,
              Nat.add_sub_cancel]
            rwa [hp0]
        | succ i =>
            simp only [q, Nat.succ_ne_zero, ↓reduceDIte, Nat.add_sub_cancel]
            exact hstep i (by omega)
      · rintro ⟨q, hq0, hstep⟩
        refine ⟨q ⟨1, by omega⟩, by rw [← hq0]; exact hstep 0 (by omega),
          fun i => q ⟨i.1 + 1, by omega⟩, rfl, fun i hi => hstep (i + 1) (by omega)⟩

private theorem eval_tokBoxPow_bot {N : ℕ} (R : Fin N → Fin N → Prop) (π : Fin N → ℕ → Prop) (k : ℕ) :
    EvalTo R π (tokBoxPow k tokBot)
      (fun u => ¬ ∃ p : Fin (k + 1) → Fin N, p ⟨0, by omega⟩ = u ∧
        ∀ (i : ℕ) (hi : i < k), R (p ⟨i, by omega⟩) (p ⟨i + 1, by omega⟩)) := by
  induction k with
  | zero =>
      refine evalTo_ext (eval_tokBot R π) (fun u => ?_)
      constructor
      · intro h; exact False.elim h
      · intro hno; exact hno ⟨fun _ => u, rfl, fun _ hi => by omega⟩
  | succ k ih =>
      refine evalTo_ext (eval_tokBox ih) (fun u => ?_)
      constructor
      · rintro hall ⟨q, hq0, hstep⟩
        have h1 := hall (q ⟨1, by omega⟩) (by rw [← hq0]; exact hstep 0 (by omega))
        exact h1 ⟨fun i => q ⟨i.1 + 1, by omega⟩, rfl, fun i hi => hstep (i + 1) (by omega)⟩
      · rintro hno v huv ⟨p, hp0, hstep⟩
        let q : Fin (k + 2) → Fin N := fun i => if h : i.1 = 0 then u else p ⟨i.1 - 1, by omega⟩
        refine hno ⟨q, by simp [q], fun i hi => ?_⟩
        cases i with
        | zero =>
            simp only [q, ↓reduceDIte, Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false,
              Nat.add_sub_cancel]
            rwa [hp0]
        | succ i =>
            simp only [q, Nat.succ_ne_zero, ↓reduceDIte, Nat.add_sub_cancel]
            exact hstep i (by omega)

private theorem eval_modalBeta {N ℓ : ℕ} {R : Fin N → Fin N → Prop} (π : Fin N → ℕ → Prop)
    (hAux : FrameSat R (phiAuxClauses ℓ)) :
    EvalTo R π (modalBeta ℓ) (fun u => ¬ R u u) := by
  refine evalTo_ext (eval_tokBoxPow_bot R π (ℓ + 2)) (fun u => ?_)
  constructor
  · intro hno huu
    exact hno ⟨fun _ => u, rfl, fun _ _ => huu⟩
  · rintro huaux ⟨p, hp0, hstep⟩
    have haux_p : ∀ i : Fin (ℓ + 3), ¬ R (p i) (p i) := by
      rintro ⟨i, hi⟩
      induction i with
      | zero => rwa [hp0]
      | succ i ih => exact phi_aux_closed hAux (ih (by omega)) (hstep i (by omega))
    exact phi_aux_no_long_path hAux p haux_p hstep

private theorem eval_modalGamma {N ℓ : ℕ} {R : Fin N → Fin N → Prop} (π : Fin N → ℕ → Prop)
    (hAux : FrameSat R (phiAuxClauses ℓ)) :
    EvalTo R π (modalGamma ℓ) (fun u => Complete R ℓ u) := by
  have hB := eval_modalBeta π hAux
  have hD := eval_tokDiaPow_top R π (ℓ + 1)
  refine evalTo_ext (eval_tokAnd (eval_tokNeg hB) (eval_tokDia (eval_tokAnd hB hD))) (fun u => ?_)
  constructor
  · rintro ⟨huu, v, huv, hvaux, p, hp0, hstep⟩
    have haux_p : ∀ i : Fin (ℓ + 2), ¬ R (p i) (p i) := by
      rintro ⟨i, hi⟩
      induction i with
      | zero => rwa [hp0]
      | succ i ih => exact phi_aux_closed hAux (ih (by omega)) (hstep i (by omega))
    exact ⟨p, not_not.1 huu, by rwa [hp0], haux_p, hstep⟩
  · rintro ⟨ch, huu, huz0, haux, hstep⟩
    exact ⟨not_not.2 huu, ch ⟨0, by omega⟩, huz0, haux ⟨0, by omega⟩, ch, rfl, hstep⟩

private theorem eval_tokFor5 {N : ℕ} {R : Fin N → Fin N → Prop} {π : Fin N → ℕ → Prop}
    {F : ℕ → List Token} {P : ℕ → Fin N → Prop}
    (h : ∀ s < 5, EvalTo R π (F s) (P s)) :
    EvalTo R π (tokFor5 F) (fun w => ∀ s < 5, P s w) := by
  refine evalTo_ext
    (eval_tokAnd (h 0 (by omega))
      (eval_tokAnd (h 1 (by omega))
        (eval_tokAnd (h 2 (by omega))
          (eval_tokAnd (h 3 (by omega)) (h 4 (by omega)))))) (fun w => ?_)
  constructor
  · rintro ⟨h0, h1, h2, h3, h4⟩ s hs
    rcases (show s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 by omega) with rfl | rfl | rfl | rfl | rfl
    · exact h0
    · exact h1
    · exact h2
    · exact h3
    · exact h4
  · intro hall
    exact ⟨hall 0 (by omega), hall 1 (by omega), hall 2 (by omega), hall 3 (by omega), hall 4 (by omega)⟩

private theorem eval_tokFor3x3 {N : ℕ} {R : Fin N → Fin N → Prop} {π : Fin N → ℕ → Prop}
    {F : ℕ → ℕ → List Token} {P : ℕ → ℕ → Fin N → Prop}
    (h : ∀ a < 3, ∀ b < 3, EvalTo R π (F a b) (P a b)) :
    EvalTo R π (tokFor3x3 F) (fun w => ∀ a < 3, ∀ b < 3, P a b w) := by
  refine evalTo_ext
    (eval_tokAnd
      (eval_tokAnd (h 0 (by omega) 0 (by omega))
        (eval_tokAnd (h 0 (by omega) 1 (by omega)) (h 0 (by omega) 2 (by omega))))
      (eval_tokAnd
        (eval_tokAnd (h 1 (by omega) 0 (by omega))
          (eval_tokAnd (h 1 (by omega) 1 (by omega)) (h 1 (by omega) 2 (by omega))))
        (eval_tokAnd (h 2 (by omega) 0 (by omega))
          (eval_tokAnd (h 2 (by omega) 1 (by omega)) (h 2 (by omega) 2 (by omega)))))) (fun w => ?_)
  constructor
  · rintro ⟨⟨h00, h01, h02⟩, ⟨h10, h11, h12⟩, ⟨h20, h21, h22⟩⟩ a ha b hb
    rcases (show a = 0 ∨ a = 1 ∨ a = 2 by omega) with rfl | rfl | rfl <;>
    rcases (show b = 0 ∨ b = 1 ∨ b = 2 by omega) with rfl | rfl | rfl
    · exact h00
    · exact h01
    · exact h02
    · exact h10
    · exact h11
    · exact h12
    · exact h20
    · exact h21
    · exact h22
  · intro hall
    exact ⟨⟨hall 0 (by omega) 0 (by omega), hall 0 (by omega) 1 (by omega), hall 0 (by omega) 2 (by omega)⟩,
      ⟨hall 1 (by omega) 0 (by omega), hall 1 (by omega) 1 (by omega), hall 1 (by omega) 2 (by omega)⟩,
      ⟨hall 2 (by omega) 0 (by omega), hall 2 (by omega) 1 (by omega), hall 2 (by omega) 2 (by omega)⟩⟩

private theorem eval_tokOne_range {N : ℕ} (R : Fin N → Fin N → Prop) (π : Fin N → ℕ → Prop)
    (n : ℕ) (f : ℕ → ℕ) (hf : Function.Injective f) :
    EvalTo R π (tokOne ((List.range n).map f))
      (fun w => (∃ i < n, π w (f i)) ∧ ∀ i < n, ∀ j < n, i ≠ j → π w (f i) → ¬ π w (f j)) := by
  refine evalTo_ext (eval_tokOne R π ((List.range n).map f)) (fun w => ?_)
  constructor
  · rintro ⟨⟨p, hp, hwp⟩, huniq⟩
    rcases List.mem_map.1 hp with ⟨i, hi, rfl⟩
    refine ⟨⟨i, List.mem_range.1 hi, hwp⟩, fun a ha b hb hab => ?_⟩
    exact huniq (f a) (List.mem_map.2 ⟨a, List.mem_range.2 ha, rfl⟩)
      (f b) (List.mem_map.2 ⟨b, List.mem_range.2 hb, rfl⟩) (fun h => hab (hf h))
  · rintro ⟨⟨i, hi, hwi⟩, huniq⟩
    refine ⟨⟨f i, List.mem_map.2 ⟨i, List.mem_range.2 hi, rfl⟩, hwi⟩, fun p hp q hq hpq => ?_⟩
    rcases List.mem_map.1 hp with ⟨a, ha, rfl⟩
    rcases List.mem_map.1 hq with ⟨b, hb, rfl⟩
    exact huniq a (List.mem_range.1 ha) b (List.mem_range.1 hb) (fun h => hpq (congrArg f h))

private def IsZPred {N : ℕ} (R : Fin N → Fin N → Prop) (π : Fin N → ℕ → Prop) (ℓ : ℕ) (v : Fin N) : Prop :=
  Complete R ℓ v ∧ ¬ π v pRoot

private def StepHPred {N : ℕ} (R : Fin N → Fin N → Prop) (π : Fin N → ℕ → Prop) (ℓ a b : ℕ)
    (P : Fin N → Prop) (u : Fin N) : Prop :=
  ∀ v, R u v → IsZPred R π ℓ v ∧ (π v (pX (next3 a)) ∧ π v (pY b)) → P v

private def StepVPred {N : ℕ} (R : Fin N → Fin N → Prop) (π : Fin N → ℕ → Prop) (ℓ a b : ℕ)
    (P : Fin N → Prop) (u : Fin N) : Prop :=
  ∀ v, R u v → IsZPred R π ℓ v ∧ (π v (pX a) ∧ π v (pY (next3 b))) → P v

private def DiaHPred {N : ℕ} (R : Fin N → Fin N → Prop) (π : Fin N → ℕ → Prop) (ℓ a b : ℕ)
    (P : Fin N → Prop) (u : Fin N) : Prop :=
  ∃ v, R u v ∧ IsZPred R π ℓ v ∧ (π v (pX (next3 a)) ∧ π v (pY b)) ∧ P v

private def ChiPred {N : ℕ} (R : Fin N → Fin N → Prop) (π : Fin N → ℕ → Prop)
    (ℓ : ℕ) (M : OneWayTM) (u : Fin N) : Prop :=
  let Rreg := M.1
  let Q := M.2.1
  -- 1. Coords
  (((∃ a < 3, π u (pX a)) ∧ ∀ a < 3, ∀ b < 3, a ≠ b → π u (pX a) → ¬ π u (pX b)) ∧
   ((∃ a < 3, π u (pY a)) ∧ ∀ a < 3, ∀ b < 3, a ≠ b → π u (pY a) → ¬ π u (pY b))) ∧
  -- 2. Grid
  (∀ a < 3, ∀ b < 3, π u pAct ∧ (π u (pX a) ∧ π u (pY b)) →
    (∃ v, R u v ∧ IsZPred R π ℓ v ∧ (π v (pX (next3 a)) ∧ π v (pY b))) ∧
    (∃ v, R u v ∧ IsZPred R π ℓ v ∧ (π v (pX a) ∧ π v (pY (next3 b)))) ∧
    (π u pRight → StepHPred R π ℓ a b (fun v => ¬ π v pAct) u) ∧
    (¬ π u pRight → StepHPred R π ℓ a b (fun v => π v pAct) u) ∧
    (π u pTop → StepVPred R π ℓ a b (fun v => ¬ π v pAct) u) ∧
    (¬ π u pTop → StepVPred R π ℓ a b (fun v => π v pAct) u) ∧
    (¬ π u pTop →
      (π u pRight → StepVPred R π ℓ a b (fun v => π v pRight) u) ∧
      (¬ π u pRight → StepVPred R π ℓ a b (fun v => ¬ π v pRight) u)) ∧
    (¬ π u pRight →
      (π u pTop → StepHPred R π ℓ a b (fun v => π v pTop) u) ∧
      (¬ π u pTop → StepHPred R π ℓ a b (fun v => ¬ π v pTop) u)) ∧
    (π u pBot ∧ ¬ π u pRight → StepHPred R π ℓ a b (fun v => π v pBot) u) ∧
    (¬ π u pRight → StepHPred R π ℓ a b (fun v => ¬ π v pLeft) u) ∧
    (π u pLeft ∧ ¬ π u pTop → StepVPred R π ℓ a b (fun v => π v pLeft) u)) ∧
  -- 3. Domains
  (π u pAct →
    ((∃ s < 5, π u (pSym s)) ∧ ∀ s1 < 5, ∀ s2 < 5, s1 ≠ s2 → π u (pSym s1) → ¬ π u (pSym s2)) ∧
    ((∃ q < Q + 2, π u (pHd Q q)) ∧ ∀ q1 < Q + 2, ∀ q2 < Q + 2, q1 ≠ q2 → π u (pHd Q q1) → ¬ π u (pHd Q q2)) ∧
    ((∃ q < Q + 2, π u (pGoR Q q)) ∧ ∀ q1 < Q + 2, ∀ q2 < Q + 2, q1 ≠ q2 → π u (pGoR Q q1) → ¬ π u (pGoR Q q2)) ∧
    ((∃ q < Q + 2, π u (pGoL Q q)) ∧ ∀ q1 < Q + 2, ∀ q2 < Q + 2, q1 ≠ q2 → π u (pGoL Q q1) → ¬ π u (pGoL Q q2)) ∧
    (π u pBot → (∃ k < Rreg + 2, π u (pInit Q k)) ∧
      ∀ k1 < Rreg + 2, ∀ k2 < Rreg + 2, k1 ≠ k2 → π u (pInit Q k1) → ¬ π u (pInit Q k2))) ∧
  -- 4. Init
  (π u pAct ∧ π u pBot →
    (π u pLeft → π u (pInit Q 0) ∧ π u (pHd Q 0)) ∧
    (¬ π u pLeft → π u (pHd Q (Q + 1))) ∧
    (π u (pInit Q 0) → π u (pSym 1)) ∧
    (∀ k < Rreg, π u (pInit Q (k + 1)) → π u (pSym 2)) ∧
    (π u (pInit Q (Rreg + 1)) → π u (pSym 0)) ∧
    (∀ a < 3, ∀ b < 3, ¬ π u pRight ∧ (π u (pX a) ∧ π u (pY b)) →
      (∀ k < Rreg + 1, π u (pInit Q k) → StepHPred R π ℓ a b (fun v => π v (pInit Q (k + 1))) u) ∧
      (π u (pInit Q (Rreg + 1)) → StepHPred R π ℓ a b (fun v => π v (pInit Q (Rreg + 1))) u))) ∧
  -- 5. HorizTM
  (π u pAct →
    (π u pLeft → π u (pGoR Q (Q + 1))) ∧
    (π u pRight → π u (pGoL Q (Q + 1))) ∧
    (¬ π u pTop → ¬ π u (pHd Q Q)) ∧
    (∀ q < Q, ∀ s < 5,
      let e := tmLookup M q s
      if e.2.2 then π u pRight → ¬ (π u (pHd Q q) ∧ π u (pSym s))
      else π u pLeft → ¬ (π u (pHd Q q) ∧ π u (pSym s))) ∧
    (∀ a < 3, ∀ b < 3, ¬ π u pRight ∧ (π u (pX a) ∧ π u (pY b)) →
      ((π u (pHd Q Q) ∨ π u (pHd Q (Q + 1))) → StepHPred R π ℓ a b (fun v => π v (pGoR Q (Q + 1))) u) ∧
      (DiaHPred R π ℓ a b (fun v => π v (pHd Q Q) ∨ π v (pHd Q (Q + 1))) u → π u (pGoL Q (Q + 1))) ∧
      (∀ q < Q, ∀ s < 5,
        let e := tmLookup M q s
        if e.2.2 then
          ((π u (pHd Q q) ∧ π u (pSym s)) → StepHPred R π ℓ a b (fun v => π v (pGoR Q e.1)) u) ∧
          (DiaHPred R π ℓ a b (fun v => π v (pHd Q q) ∧ π v (pSym s)) u → π u (pGoL Q (Q + 1)))
        else
          ((π u (pHd Q q) ∧ π u (pSym s)) → StepHPred R π ℓ a b (fun v => π v (pGoR Q (Q + 1))) u) ∧
          (DiaHPred R π ℓ a b (fun v => π v (pHd Q q) ∧ π v (pSym s)) u → π u (pGoL Q e.1))))) ∧
  -- 6. VertHalt
  (π u pAct →
    (∀ a < 3, ∀ b < 3, ¬ π u pTop ∧ (π u (pX a) ∧ π u (pY b)) →
      (∀ s < 5, π u (pHd Q (Q + 1)) ∧ π u (pSym s) → StepVPred R π ℓ a b (fun v => π v (pSym s)) u) ∧
      (∀ q < Q, ∀ s < 5, π u (pHd Q q) ∧ π u (pSym s) →
        StepVPred R π ℓ a b (fun v => π v (pSym (tmLookup M q s).2.1)) u) ∧
      (∀ q' < Q + 1,
        (π u (pGoR Q q') ∧ π u (pGoL Q (Q + 1)) → StepVPred R π ℓ a b (fun v => π v (pHd Q q')) u) ∧
        (π u (pGoL Q q') ∧ π u (pGoR Q (Q + 1)) → StepVPred R π ℓ a b (fun v => π v (pHd Q q')) u)) ∧
      (π u (pGoR Q (Q + 1)) ∧ π u (pGoL Q (Q + 1)) → StepVPred R π ℓ a b (fun v => π v (pHd Q (Q + 1))) u)) ∧
    (π u pTop →
      (π u pLeft → (π u pSeenH ↔ π u (pHd Q Q))) ∧
      (π u pRight → π u pSeenH) ∧
      (∀ a < 3, ∀ b < 3, ¬ π u pRight ∧ (π u (pX a) ∧ π u (pY b)) →
        (π u pSeenH → StepHPred R π ℓ a b (fun v => π v pSeenH) u) ∧
        (¬ π u pSeenH → StepHPred R π ℓ a b (fun v => π v pSeenH ↔ π v (pHd Q Q)) u))))

private def ModalOfTMPred {N : ℕ} (R : Fin N → Fin N → Prop) (π : Fin N → ℕ → Prop)
    (ℓ : ℕ) (M : OneWayTM) (w : Fin N) : Prop :=
  π w pRoot ∧ Complete R ℓ w ∧
  ((∃ y, R w y ∧ IsZPred R π ℓ y ∧ π y pB0 ∧ ¬ π y pB1 ∧ ¬ π y pB2) ∧
   (∃ y, R w y ∧ IsZPred R π ℓ y ∧ ¬ π y pB0 ∧ π y pB1 ∧ ¬ π y pB2) ∧
   (∃ y, R w y ∧ IsZPred R π ℓ y ∧ ¬ π y pB0 ∧ ¬ π y pB1 ∧ π y pB2)) ∧
  (∃ z0, R w z0 ∧ IsZPred R π ℓ z0 ∧ π z0 pAct ∧ π z0 pBot ∧ π z0 pLeft ∧ π z0 (pX 0) ∧ π z0 (pY 0)) ∧
  (∀ z, R w z → IsZPred R π ℓ z → ChiPred R π ℓ M z)

private theorem eval_if_bool {N : ℕ} {R : Fin N → Fin N → Prop} {π : Fin N → ℕ → Prop}
    (b : Bool) {φ1 φ2 : List Token} {P1 P2 : Fin N → Prop}
    (h1 : EvalTo R π φ1 P1) (h2 : EvalTo R π φ2 P2) :
    EvalTo R π (if b then φ1 else φ2) (fun u => if b then P1 u else P2 u) := by
  cases b <;> assumption

private theorem eval_modalOfTM {N ℓ : ℕ} {R : Fin N → Fin N → Prop} (π : Fin N → ℕ → Prop)
    (hAux : FrameSat R (phiAuxClauses ℓ)) (M : OneWayTM) :
    EvalTo R π (modalOfTM ℓ M) (ModalOfTMPred R π ℓ M) := by
  have hG := eval_modalGamma π hAux
  have hZ : EvalTo R π (tokIsZ ℓ) (IsZPred R π ℓ) := eval_tokAnd hG (eval_tokNeg (eval_tokAtom R π pRoot))
  have hXY : ∀ a b, EvalTo R π (tokXY a b) (fun u => π u (pX a) ∧ π u (pY b)) :=
    fun a b => eval_tokAnd (eval_tokAtom R π (pX a)) (eval_tokAtom R π (pY b))
  have hStepH : ∀ a b φ P, EvalTo R π φ P → EvalTo R π (tokStepH ℓ a b φ) (StepHPred R π ℓ a b P) :=
    fun a b _ _ hP => eval_tokBox (eval_tokImp (eval_tokAnd hZ (hXY (next3 a) b)) hP)
  have hStepV : ∀ a b φ P, EvalTo R π φ P → EvalTo R π (tokStepV ℓ a b φ) (StepVPred R π ℓ a b P) :=
    fun a b _ _ hP => eval_tokBox (eval_tokImp (eval_tokAnd hZ (hXY a (next3 b))) hP)
  have hDiaH : ∀ a b φ P, EvalTo R π φ P → EvalTo R π (tokDiaH ℓ a b φ) (DiaHPred R π ℓ a b P) :=
    fun a b _ _ hP => eval_tokDia (eval_tokAnd hZ (eval_tokAnd (hXY (next3 a) b) hP))
  have hBigAndRange : ∀ (n : ℕ) (f : ℕ → List Token) (P : ℕ → Fin N → Prop),
      (∀ i < n, EvalTo R π (f i) (P i)) →
      EvalTo R π (tokBigAnd ((List.range n).map f)) (fun u => ∀ i < n, P i u) := by
    intro n f P h
    refine evalTo_ext (eval_tokBigAnd_map (List.range n) f P (fun i hi => h i (List.mem_range.1 hi))) (fun u => ?_)
    exact ⟨fun hall i hi => hall i (List.mem_range.2 hi), fun hall i hi => hall i (List.mem_range.1 hi)⟩
  have hCoords : EvalTo R π chiCoords
      (fun u => ((∃ a < 3, π u (pX a)) ∧ ∀ a < 3, ∀ b < 3, a ≠ b → π u (pX a) → ¬ π u (pX b)) ∧
                ((∃ a < 3, π u (pY a)) ∧ ∀ a < 3, ∀ b < 3, a ≠ b → π u (pY a) → ¬ π u (pY b))) := by
    have hX := eval_tokOne_range R π 3 pX (fun _ _ h => by unfold pX at h; omega)
    have hY := eval_tokOne_range R π 3 pY (fun _ _ h => by unfold pY at h; omega)
    have hXeq : ((List.range 3).map pX) = [pX 0, pX 1, pX 2] := rfl
    have hYeq : ((List.range 3).map pY) = [pY 0, pY 1, pY 2] := rfl
    rw [hXeq] at hX; rw [hYeq] at hY
    exact eval_tokAnd hX hY
  have hGrid : EvalTo R π (chiGrid ℓ)
      (fun u => ∀ a < 3, ∀ b < 3, π u pAct ∧ (π u (pX a) ∧ π u (pY b)) →
        (∃ v, R u v ∧ IsZPred R π ℓ v ∧ (π v (pX (next3 a)) ∧ π v (pY b))) ∧
        (∃ v, R u v ∧ IsZPred R π ℓ v ∧ (π v (pX a) ∧ π v (pY (next3 b)))) ∧
        (π u pRight → StepHPred R π ℓ a b (fun v => ¬ π v pAct) u) ∧
        (¬ π u pRight → StepHPred R π ℓ a b (fun v => π v pAct) u) ∧
        (π u pTop → StepVPred R π ℓ a b (fun v => ¬ π v pAct) u) ∧
        (¬ π u pTop → StepVPred R π ℓ a b (fun v => π v pAct) u) ∧
        (¬ π u pTop →
          (π u pRight → StepVPred R π ℓ a b (fun v => π v pRight) u) ∧
          (¬ π u pRight → StepVPred R π ℓ a b (fun v => ¬ π v pRight) u)) ∧
        (¬ π u pRight →
          (π u pTop → StepHPred R π ℓ a b (fun v => π v pTop) u) ∧
          (¬ π u pTop → StepHPred R π ℓ a b (fun v => ¬ π v pTop) u)) ∧
        (π u pBot ∧ ¬ π u pRight → StepHPred R π ℓ a b (fun v => π v pBot) u) ∧
        (¬ π u pRight → StepHPred R π ℓ a b (fun v => ¬ π v pLeft) u) ∧
        (π u pLeft ∧ ¬ π u pTop → StepVPred R π ℓ a b (fun v => π v pLeft) u)) :=
    eval_tokFor3x3 fun a _ b _ =>
      eval_tokImp (eval_tokAnd (eval_tokAtom R π pAct) (hXY a b))
        (eval_tokAnd (eval_tokDia (eval_tokAnd hZ (hXY (next3 a) b)))
          (eval_tokAnd (eval_tokDia (eval_tokAnd hZ (hXY a (next3 b))))
            (eval_tokAnd (eval_tokImp (eval_tokAtom R π pRight) (hStepH a b _ _ (eval_tokNeg (eval_tokAtom R π pAct))))
              (eval_tokAnd (eval_tokImp (eval_tokNeg (eval_tokAtom R π pRight)) (hStepH a b _ _ (eval_tokAtom R π pAct)))
                (eval_tokAnd (eval_tokImp (eval_tokAtom R π pTop) (hStepV a b _ _ (eval_tokNeg (eval_tokAtom R π pAct))))
                  (eval_tokAnd (eval_tokImp (eval_tokNeg (eval_tokAtom R π pTop)) (hStepV a b _ _ (eval_tokAtom R π pAct)))
                    (eval_tokAnd (eval_tokImp (eval_tokNeg (eval_tokAtom R π pTop))
                      (eval_tokAnd (eval_tokImp (eval_tokAtom R π pRight) (hStepV a b _ _ (eval_tokAtom R π pRight)))
                        (eval_tokImp (eval_tokNeg (eval_tokAtom R π pRight)) (hStepV a b _ _ (eval_tokNeg (eval_tokAtom R π pRight))))))
                      (eval_tokAnd (eval_tokImp (eval_tokNeg (eval_tokAtom R π pRight))
                        (eval_tokAnd (eval_tokImp (eval_tokAtom R π pTop) (hStepH a b _ _ (eval_tokAtom R π pTop)))
                          (eval_tokImp (eval_tokNeg (eval_tokAtom R π pTop)) (hStepH a b _ _ (eval_tokNeg (eval_tokAtom R π pTop))))))
                        (eval_tokAnd (eval_tokImp (eval_tokAnd (eval_tokAtom R π pBot) (eval_tokNeg (eval_tokAtom R π pRight)))
                            (hStepH a b _ _ (eval_tokAtom R π pBot)))
                          (eval_tokAnd (eval_tokImp (eval_tokNeg (eval_tokAtom R π pRight))
                              (hStepH a b _ _ (eval_tokNeg (eval_tokAtom R π pLeft))))
                            (eval_tokImp (eval_tokAnd (eval_tokAtom R π pLeft) (eval_tokNeg (eval_tokAtom R π pTop)))
                              (hStepV a b _ _ (eval_tokAtom R π pLeft)))))))))))))
  have hDom := eval_tokImp (eval_tokAtom R π pAct)
    (eval_tokAnd (eval_tokOne_range R π 5 pSym (fun _ _ h => by unfold pSym at h; omega))
      (eval_tokAnd (eval_tokOne_range R π (M.2.1 + 2) (pHd M.2.1) (fun _ _ h => by unfold pHd at h; omega))
        (eval_tokAnd (eval_tokOne_range R π (M.2.1 + 2) (pGoR M.2.1) (fun _ _ h => by unfold pGoR at h; omega))
          (eval_tokAnd (eval_tokOne_range R π (M.2.1 + 2) (pGoL M.2.1) (fun _ _ h => by unfold pGoL at h; omega))
            (eval_tokImp (eval_tokAtom R π pBot)
              (eval_tokOne_range R π (M.1 + 2) (pInit M.2.1) (fun _ _ h => by unfold pInit at h; omega)))))))
  have hInit := eval_tokImp (eval_tokAnd (eval_tokAtom R π pAct) (eval_tokAtom R π pBot))
    (eval_tokAnd (eval_tokImp (eval_tokAtom R π pLeft) (eval_tokAnd (eval_tokAtom R π (pInit M.2.1 0)) (eval_tokAtom R π (pHd M.2.1 0))))
      (eval_tokAnd (eval_tokImp (eval_tokNeg (eval_tokAtom R π pLeft)) (eval_tokAtom R π (pHd M.2.1 (M.2.1 + 1))))
        (eval_tokAnd (eval_tokImp (eval_tokAtom R π (pInit M.2.1 0)) (eval_tokAtom R π (pSym 1)))
          (eval_tokAnd (hBigAndRange M.1 _ _ (fun k _ => eval_tokImp (eval_tokAtom R π (pInit M.2.1 (k + 1))) (eval_tokAtom R π (pSym 2))))
            (eval_tokAnd (eval_tokImp (eval_tokAtom R π (pInit M.2.1 (M.1 + 1))) (eval_tokAtom R π (pSym 0)))
              (eval_tokFor3x3 fun a _ b _ =>
                eval_tokImp (eval_tokAnd (eval_tokNeg (eval_tokAtom R π pRight)) (hXY a b))
                  (eval_tokAnd
                    (hBigAndRange (M.1 + 1) _ _ (fun k _ =>
                      eval_tokImp (eval_tokAtom R π (pInit M.2.1 k)) (hStepH a b _ _ (eval_tokAtom R π (pInit M.2.1 (k + 1))))))
                    (eval_tokImp (eval_tokAtom R π (pInit M.2.1 (M.1 + 1)))
                      (hStepH a b _ _ (eval_tokAtom R π (pInit M.2.1 (M.1 + 1))))))))))))
  have hHoriz := eval_tokImp (eval_tokAtom R π pAct)
    (eval_tokAnd (eval_tokImp (eval_tokAtom R π pLeft) (eval_tokAtom R π (pGoR M.2.1 (M.2.1 + 1))))
      (eval_tokAnd (eval_tokImp (eval_tokAtom R π pRight) (eval_tokAtom R π (pGoL M.2.1 (M.2.1 + 1))))
        (eval_tokAnd (eval_tokImp (eval_tokNeg (eval_tokAtom R π pTop)) (eval_tokNeg (eval_tokAtom R π (pHd M.2.1 M.2.1))))
          (eval_tokAnd
            (hBigAndRange M.2.1 _ _ (fun q _ => eval_tokFor5 fun s _ =>
              eval_if_bool (tmLookup M q s).2.2
                (eval_tokImp (eval_tokAtom R π pRight) (eval_tokNeg (eval_tokAnd (eval_tokAtom R π (pHd M.2.1 q)) (eval_tokAtom R π (pSym s)))))
                (eval_tokImp (eval_tokAtom R π pLeft) (eval_tokNeg (eval_tokAnd (eval_tokAtom R π (pHd M.2.1 q)) (eval_tokAtom R π (pSym s)))))))
            (eval_tokFor3x3 fun a _ b _ =>
              eval_tokImp (eval_tokAnd (eval_tokNeg (eval_tokAtom R π pRight)) (hXY a b))
                (eval_tokAnd (eval_tokImp (eval_tokOr (eval_tokAtom R π (pHd M.2.1 M.2.1)) (eval_tokAtom R π (pHd M.2.1 (M.2.1 + 1))))
                    (hStepH a b _ _ (eval_tokAtom R π (pGoR M.2.1 (M.2.1 + 1)))))
                  (eval_tokAnd (eval_tokImp (hDiaH a b _ _ (eval_tokOr (eval_tokAtom R π (pHd M.2.1 M.2.1)) (eval_tokAtom R π (pHd M.2.1 (M.2.1 + 1)))))
                      (eval_tokAtom R π (pGoL M.2.1 (M.2.1 + 1))))
                    (hBigAndRange M.2.1 _ _ (fun q _ => eval_tokFor5 fun s _ =>
                      eval_if_bool (tmLookup M q s).2.2
                        (eval_tokAnd
                          (eval_tokImp (eval_tokAnd (eval_tokAtom R π (pHd M.2.1 q)) (eval_tokAtom R π (pSym s)))
                            (hStepH a b _ _ (eval_tokAtom R π (pGoR M.2.1 (tmLookup M q s).1))))
                          (eval_tokImp (hDiaH a b _ _ (eval_tokAnd (eval_tokAtom R π (pHd M.2.1 q)) (eval_tokAtom R π (pSym s))))
                            (eval_tokAtom R π (pGoL M.2.1 (M.2.1 + 1)))))
                        (eval_tokAnd
                          (eval_tokImp (eval_tokAnd (eval_tokAtom R π (pHd M.2.1 q)) (eval_tokAtom R π (pSym s)))
                            (hStepH a b _ _ (eval_tokAtom R π (pGoR M.2.1 (M.2.1 + 1)))))
                            (eval_tokImp (hDiaH a b _ _ (eval_tokAnd (eval_tokAtom R π (pHd M.2.1 q)) (eval_tokAtom R π (pSym s))))
                              (eval_tokAtom R π (pGoL M.2.1 (tmLookup M q s).1)))))))))))))
  have hVert := eval_tokImp (eval_tokAtom R π pAct)
    (eval_tokAnd
      (eval_tokFor3x3 fun a _ b _ =>
        eval_tokImp (eval_tokAnd (eval_tokNeg (eval_tokAtom R π pTop)) (hXY a b))
          (eval_tokAnd
            (eval_tokFor5 fun s _ =>
              eval_tokImp (eval_tokAnd (eval_tokAtom R π (pHd M.2.1 (M.2.1 + 1))) (eval_tokAtom R π (pSym s)))
                (hStepV a b _ _ (eval_tokAtom R π (pSym s))))
            (eval_tokAnd
              (hBigAndRange M.2.1 _ _ (fun q _ => eval_tokFor5 fun s _ =>
                eval_tokImp (eval_tokAnd (eval_tokAtom R π (pHd M.2.1 q)) (eval_tokAtom R π (pSym s)))
                  (hStepV a b _ _ (eval_tokAtom R π (pSym (tmLookup M q s).2.1)))))
              (eval_tokAnd
                (hBigAndRange (M.2.1 + 1) _ _ (fun q' _ =>
                  eval_tokAnd
                    (eval_tokImp (eval_tokAnd (eval_tokAtom R π (pGoR M.2.1 q')) (eval_tokAtom R π (pGoL M.2.1 (M.2.1 + 1))))
                      (hStepV a b _ _ (eval_tokAtom R π (pHd M.2.1 q'))))
                    (eval_tokImp (eval_tokAnd (eval_tokAtom R π (pGoL M.2.1 q')) (eval_tokAtom R π (pGoR M.2.1 (M.2.1 + 1))))
                      (hStepV a b _ _ (eval_tokAtom R π (pHd M.2.1 q'))))))
                (eval_tokImp (eval_tokAnd (eval_tokAtom R π (pGoR M.2.1 (M.2.1 + 1))) (eval_tokAtom R π (pGoL M.2.1 (M.2.1 + 1))))
                  (hStepV a b _ _ (eval_tokAtom R π (pHd M.2.1 (M.2.1 + 1)))))))))
      (eval_tokImp (eval_tokAtom R π pTop)
        (eval_tokAnd (eval_tokImp (eval_tokAtom R π pLeft) (eval_tokIff (eval_tokAtom R π pSeenH) (eval_tokAtom R π (pHd M.2.1 M.2.1))))
          (eval_tokAnd (eval_tokImp (eval_tokAtom R π pRight) (eval_tokAtom R π pSeenH))
            (eval_tokFor3x3 fun a _ b _ =>
              eval_tokImp (eval_tokAnd (eval_tokNeg (eval_tokAtom R π pRight)) (hXY a b))
                (eval_tokAnd (eval_tokImp (eval_tokAtom R π pSeenH) (hStepH a b _ _ (eval_tokAtom R π pSeenH)))
                  (eval_tokImp (eval_tokNeg (eval_tokAtom R π pSeenH))
                    (hStepH a b _ _ (eval_tokIff (eval_tokAtom R π pSeenH) (eval_tokAtom R π (pHd M.2.1 M.2.1)))))))))))
  have hChi : EvalTo R π (modalChi ℓ M) (ChiPred R π ℓ M) :=
    eval_tokAnd hCoords (eval_tokAnd hGrid (eval_tokAnd hDom (eval_tokAnd hInit (eval_tokAnd hHoriz hVert))))
  have hB3 := eval_tokAnd
    (eval_tokDia (eval_tokAnd hZ (eval_tokAnd (eval_tokAtom R π pB0) (eval_tokAnd (eval_tokNeg (eval_tokAtom R π pB1)) (eval_tokNeg (eval_tokAtom R π pB2))))))
    (eval_tokAnd
      (eval_tokDia (eval_tokAnd hZ (eval_tokAnd (eval_tokNeg (eval_tokAtom R π pB0)) (eval_tokAnd (eval_tokAtom R π pB1) (eval_tokNeg (eval_tokAtom R π pB2))))))
      (eval_tokDia (eval_tokAnd hZ (eval_tokAnd (eval_tokNeg (eval_tokAtom R π pB0)) (eval_tokAnd (eval_tokNeg (eval_tokAtom R π pB1)) (eval_tokAtom R π pB2))))))
  have hOrig := eval_tokDia (eval_tokAnd hZ
    (eval_tokAnd (eval_tokAtom R π pAct)
      (eval_tokAnd (eval_tokAtom R π pBot)
        (eval_tokAnd (eval_tokAtom R π pLeft) (hXY 0 0)))))
  exact eval_tokAnd (eval_tokAtom R π pRoot)
    (eval_tokAnd hG
      (eval_tokAnd hB3
        (eval_tokAnd hOrig
          (eval_tokBox (eval_tokImp hZ hChi)))))

/-! Soundness: `FinSat (phiOfDomino D) (modalOfTM D.1 M) → TMHalts M`. -/

private theorem fin_inj_le : ∀ {k n : ℕ} (f : Fin k → Fin n), Function.Injective f → k ≤ n
  | 0, _, _, _ => Nat.zero_le _
  | k + 1, 0, f, _ => Fin.elim0 (f ⟨0, by omega⟩)
  | k + 1, n + 1, f, hinj => by
      classical
      by_cases hex : ∃ i : Fin (k + 1), (f i).1 = n
      · rcases hex with ⟨i0, hi0⟩
        let g : Fin k → Fin n := fun j =>
          let idx : Fin (k + 1) := if j.1 < i0.1 then ⟨j.1, by omega⟩ else ⟨j.1 + 1, by omega⟩
          ⟨(f idx).1, by
            have hne : idx ≠ i0 := by
              intro heq; dsimp only [idx] at heq
              split_ifs at heq with hlt
              · have := congrArg Fin.val heq; dsimp only at this; omega
              · have := congrArg Fin.val heq; dsimp only at this; omega
            have hfn : f idx ≠ f i0 := fun h => hne (hinj h)
            have hval : (f idx).1 ≠ n := fun h => hfn (Fin.ext (h.trans hi0.symm))
            have hlt2 := (f idx).2; omega⟩
        have hginj : Function.Injective g := by
          intro j1 j2 heq
          have hveq : (g j1).1 = (g j2).1 := congrArg Fin.val heq
          have hfeq : (f (if j1.1 < i0.1 then ⟨j1.1, by omega⟩ else ⟨j1.1 + 1, by omega⟩)) =
              (f (if j2.1 < i0.1 then ⟨j2.1, by omega⟩ else ⟨j2.1 + 1, by omega⟩)) :=
            Fin.ext hveq
          have hidx := hinj hfeq
          have hval := congrArg Fin.val hidx
          split_ifs at hval <;> dsimp only at hval <;> exact Fin.ext (by omega)
        have hle := fin_inj_le g hginj
        omega
      · push Not at hex
        let g : Fin (k + 1) → Fin n := fun i => ⟨(f i).1, by have := (f i).2; have := hex i; omega⟩
        have hginj : Function.Injective g := fun i1 i2 heq => hinj (Fin.ext (congrArg Fin.val heq : (g i1).1 = (g i2).1))
        have hle := fin_inj_le g hginj
        omega

private theorem finSat_modalOfTM_sound {D : Domino} {M : OneWayTM}
    (hWF : WFOneWayTM M) (hFin : FinSat (phiOfDomino D) (modalOfTM D.1 M)) : TMHalts M := by
  classical
  rcases hFin with ⟨N, R, π, f, w, hSat, hTs, hfw⟩
  have hg := phi_extract_groups hSat
  have hAux := hg.1
  have hER := hg.2.2.2.2.1
  have hDI := hg.2.2.2.2.2.2.2.1
  have hLt := hg.2.2.2.2.2.2.2.2
  have hEval := truthSet_of_evalTo (eval_modalOfTM π hAux M)
  rw [hEval] at hTs
  have hfeq : f = ModalOfTMPred R π D.1 M := Option.some.inj hTs.symm
  rw [hfeq] at hfw
  rcases hfw with ⟨hwRoot, hwComp, ⟨⟨y0, hwy0, hy0Z, hy0B⟩, ⟨y1, hwy1, hy1Z, hy1B⟩, ⟨y2, hwy2, hy2Z, hy2B⟩⟩,
    ⟨z0, hwz0, hz0Z, hz0Act, hz0Bot, hz0Left, hz0X, hz0Y⟩, hAllChi⟩
  set ℓ := D.1
  set Q := M.2.1
  set Rreg := M.1
  let chOf : Fin N → Fin (ℓ + 2) → Fin N := fun u =>
    if h : Complete R ℓ u then Classical.choose h else fun _ => w
  have hchOf : ∀ u, Complete R ℓ u → OwnPred R ℓ u (chOf u) := by
    intro u hu; dsimp only [chOf]; simp only [hu, ↓reduceDIte]; exact Classical.choose_spec hu
  -- 1. Root w is a B-world
  have hwB : ∀ (c : ℕ) (hc : c < ℓ), ¬ R w (chOf w ⟨c + 1, by omega⟩) := by
    intro c hc hwc
    have h01 : y0 ≠ y1 := fun h => hy1B.1 (h ▸ hy0B.1)
    have h02 : y0 ≠ y2 := fun h => hy2B.1 (h ▸ hy0B.1)
    have h12 : y1 ≠ y2 := fun h => hy2B.2.1 (h ▸ hy1B.2.1)
    have nw0 : w ≠ y0 := fun h => hy0Z.2 (h ▸ hwRoot)
    have nw1 : w ≠ y1 := fun h => hy1Z.2 (h ▸ hwRoot)
    have nw2 : w ≠ y2 := fun h => hy2Z.2 (h ▸ hwRoot)
    have hdeg := phi_G_deg2 hDI (hchOf w hwComp) (hchOf y0 hy0Z.1) (hchOf y1 hy1Z.1) (hchOf y2 hy2Z.1)
      hc hwc hwy0 nw0 hwy1 nw1 hwy2 nw2
    rcases hdeg with h | h | h
    · exact h01 h
    · exact h02 h
    · exact h12 h
  -- 2. Every Z-world reachable from w is a G-world and closed under complete successors
  have hZ_G : ∀ z, R w z → IsZPred R π ℓ z →
      ∃ (c : ℕ) (hc : c < ℓ), R z (chOf z ⟨c + 1, by omega⟩) := by
    intro z hwz hzZ
    have hnw : w ≠ z := fun h => hzZ.2 (h ▸ hwRoot)
    exact phi_edge_target_G hER (hchOf w hwComp) (hchOf z hzZ.1) hwz hnw
  have hZ_step_w : ∀ z z', R w z → IsZPred R π ℓ z → R z z' → Complete R ℓ z' → R w z' :=
    fun z z' hwz hzZ hzz' hz'c =>
      phi_B_trans hER (hchOf w hwComp) (hchOf z hzZ.1) (hchOf z' hz'c) hwB hwz hzz'
  -- Helper: coordinates of a Z-world are unique
  have hXY_ne : ∀ z1 z2 a1 b1 a2 b2, R w z1 → IsZPred R π ℓ z1 → R w z2 → IsZPred R π ℓ z2 →
      a1 < 3 → b1 < 3 → a2 < 3 → b2 < 3 →
      π z1 (pX a1) → π z1 (pY b1) → π z2 (pX a2) → π z2 (pY b2) →
      (a1 ≠ a2 ∨ b1 ≠ b2) → z1 ≠ z2 := by
    intro z1 z2 a1 b1 a2 b2 hw1 hZ1 hw2 hZ2 ha1 hb1 ha2 hb2 hx1 hy1 hx2 hy2 hdiff heq
    subst heq
    have hC := (hAllChi z1 hw1 hZ1).1
    rcases hdiff with ha | hb
    · exact hC.1.2 a1 ha1 a2 ha2 ha hx1 hx2
    · exact hC.2.2 b1 hb1 b2 hb2 hb hy1 hy2
  have hNext3_lt : ∀ a, next3 a < 3 := fun a => Nat.mod_lt _ (by omega)
  have hNext3_ne : ∀ a < 3, next3 a ≠ a := fun a ha => by unfold next3; omega
  have hNext3_ne2 : ∀ a < 3, next3 (next3 a) ≠ a ∧ next3 (next3 a) ≠ next3 a :=
    fun a ha => by unfold next3; omega
  -- 3. Unique H and V successors for any active Z-world
  have hExistsHV : ∀ z a b, R w z → IsZPred R π ℓ z → π z pAct → a < 3 → b < 3 →
      π z (pX a) → π z (pY b) →
      (∃ vh, R w vh ∧ IsZPred R π ℓ vh ∧ R z vh ∧ z ≠ vh ∧ π vh (pX (next3 a)) ∧ π vh (pY b)) ∧
      (∃ vv, R w vv ∧ IsZPred R π ℓ vv ∧ R z vv ∧ z ≠ vv ∧ π vv (pX a) ∧ π vv (pY (next3 b))) := by
    intro z a b hwz hzZ hact ha hb hx hy
    have hG := (hAllChi z hwz hzZ).2.1 a ha b hb ⟨hact, hx, hy⟩
    rcases hG.1 with ⟨vh, hzv, hvZ, hvx, hvy⟩
    rcases hG.2.1 with ⟨vv, hzv2, hvZ2, hvx2, hvy2⟩
    have hwvh := hZ_step_w z vh hwz hzZ hzv hvZ.1
    have hwvv := hZ_step_w z vv hwz hzZ hzv2 hvZ2.1
    have hne_h : z ≠ vh := hXY_ne z vh a b (next3 a) b hwz hzZ hwvh hvZ ha hb (hNext3_lt a) hb hx hy hvx hvy
      (Or.inl (hNext3_ne a ha).symm)
    have hne_v : z ≠ vv := hXY_ne z vv a b a (next3 b) hwz hzZ hwvv hvZ2 ha hb ha (hNext3_lt b) hx hy hvx2 hvy2
      (Or.inr (hNext3_ne b hb).symm)
    exact ⟨⟨vh, hwvh, hvZ, hzv, hne_h, hvx, hvy⟩, ⟨vv, hwvv, hvZ2, hzv2, hne_v, hvx2, hvy2⟩⟩
  -- Pick canonical hStep and vStep functions on Fin N
  let hStep : Fin N → Fin N := fun z =>
    if h : ∃ a < 3, ∃ b < 3, R w z ∧ IsZPred R π ℓ z ∧ π z pAct ∧ π z (pX a) ∧ π z (pY b) then
      let a := Classical.choose h
      let h1 := Classical.choose_spec h
      let b := Classical.choose h1.2
      let h2 := Classical.choose_spec h1.2
      Classical.choose (hExistsHV z a b h2.2.1 h2.2.2.1 h2.2.2.2.1 h1.1 h2.1 h2.2.2.2.2.1 h2.2.2.2.2.2).1
    else z
  let vStep : Fin N → Fin N := fun z =>
    if h : ∃ a < 3, ∃ b < 3, R w z ∧ IsZPred R π ℓ z ∧ π z pAct ∧ π z (pX a) ∧ π z (pY b) then
      let a := Classical.choose h
      let h1 := Classical.choose_spec h
      let b := Classical.choose h1.2
      let h2 := Classical.choose_spec h1.2
      Classical.choose (hExistsHV z a b h2.2.1 h2.2.2.1 h2.2.2.2.1 h1.1 h2.1 h2.2.2.2.2.1 h2.2.2.2.2.2).2
    else z
  have hhStep_spec : ∀ z a b, R w z → IsZPred R π ℓ z → π z pAct → a < 3 → b < 3 →
      π z (pX a) → π z (pY b) →
      R w (hStep z) ∧ IsZPred R π ℓ (hStep z) ∧ R z (hStep z) ∧ z ≠ hStep z ∧
        π (hStep z) (pX (next3 a)) ∧ π (hStep z) (pY b) := by
    intro z a b hwz hzZ hact ha hb hx hy
    have hex : ∃ a' < 3, ∃ b' < 3, R w z ∧ IsZPred R π ℓ z ∧ π z pAct ∧ π z (pX a') ∧ π z (pY b') :=
      ⟨a, ha, b, hb, hwz, hzZ, hact, hx, hy⟩
    dsimp only [hStep]; simp only [hex, ↓reduceDIte]
    set a' := Classical.choose hex
    have h1 := Classical.choose_spec hex
    set b' := Classical.choose h1.2
    have h2 := Classical.choose_spec h1.2
    have hC := (hAllChi z hwz hzZ).1
    have haeq : a' = a := Classical.byContradiction fun hne => hC.1.2 a' h1.1 a ha hne h2.2.2.2.2.1 hx
    have hbeq : b' = b := Classical.byContradiction fun hne => hC.2.2 b' h2.1 b hb hne h2.2.2.2.2.2 hy
    have hsp := Classical.choose_spec (hExistsHV z a' b' h2.2.1 h2.2.2.1 h2.2.2.2.1 h1.1 h2.1 h2.2.2.2.2.1 h2.2.2.2.2.2).1
    exact ⟨hsp.1, hsp.2.1, hsp.2.2.1, hsp.2.2.2.1, haeq ▸ hsp.2.2.2.2.1, hbeq ▸ hsp.2.2.2.2.2⟩
  have hvStep_spec : ∀ z a b, R w z → IsZPred R π ℓ z → π z pAct → a < 3 → b < 3 →
      π z (pX a) → π z (pY b) →
      R w (vStep z) ∧ IsZPred R π ℓ (vStep z) ∧ R z (vStep z) ∧ z ≠ vStep z ∧
        π (vStep z) (pX a) ∧ π (vStep z) (pY (next3 b)) := by
    intro z a b hwz hzZ hact ha hb hx hy
    have hex : ∃ a' < 3, ∃ b' < 3, R w z ∧ IsZPred R π ℓ z ∧ π z pAct ∧ π z (pX a') ∧ π z (pY b') :=
      ⟨a, ha, b, hb, hwz, hzZ, hact, hx, hy⟩
    dsimp only [vStep]; simp only [hex, ↓reduceDIte]
    set a' := Classical.choose hex
    have h1 := Classical.choose_spec hex
    set b' := Classical.choose h1.2
    have h2 := Classical.choose_spec h1.2
    have hC := (hAllChi z hwz hzZ).1
    have haeq : a' = a := Classical.byContradiction fun hne => hC.1.2 a' h1.1 a ha hne h2.2.2.2.2.1 hx
    have hbeq : b' = b := Classical.byContradiction fun hne => hC.2.2 b' h2.1 b hb hne h2.2.2.2.2.2 hy
    have hsp := Classical.choose_spec (hExistsHV z a' b' h2.2.1 h2.2.2.1 h2.2.2.2.1 h1.1 h2.1 h2.2.2.2.2.1 h2.2.2.2.2.2).2
    exact ⟨hsp.1, hsp.2.1, hsp.2.2.1, hsp.2.2.2.1, haeq ▸ hsp.2.2.2.2.1, hbeq ▸ hsp.2.2.2.2.2⟩
  -- Uniqueness: any Z-successor of active z with xy (next3 a, b) equals hStep z!
  have hhStep_uniq : ∀ z a b v, R w z → IsZPred R π ℓ z → π z pAct → a < 3 → b < 3 →
      π z (pX a) → π z (pY b) → R z v → IsZPred R π ℓ v → π v (pX (next3 a)) → π v (pY b) →
      v = hStep z := by
    intro z a b v hwz hzZ hact ha hb hx hy hzv hvZ hvx hvy
    have hh := hhStep_spec z a b hwz hzZ hact ha hb hx hy
    have hv := hvStep_spec z a b hwz hzZ hact ha hb hx hy
    have hwv := hZ_step_w z v hwz hzZ hzv hvZ.1
    have hnv : z ≠ v := hXY_ne z v a b (next3 a) b hwz hzZ hwv hvZ ha hb (hNext3_lt a) hb hx hy hvx hvy
      (Or.inl (hNext3_ne a ha).symm)
    have hnhv : hStep z ≠ vStep z := hXY_ne (hStep z) (vStep z) (next3 a) b a (next3 b)
      hh.1 hh.2.1 hv.1 hv.2.1 (hNext3_lt a) hb ha (hNext3_lt b) hh.2.2.2.2.1 hh.2.2.2.2.2 hv.2.2.2.2.1 hv.2.2.2.2.2
      (Or.inl (hNext3_ne a ha))
    have hnv2 : v ≠ vStep z := hXY_ne v (vStep z) (next3 a) b a (next3 b)
      hwv hvZ hv.1 hv.2.1 (hNext3_lt a) hb ha (hNext3_lt b) hvx hvy hv.2.2.2.2.1 hv.2.2.2.2.2
      (Or.inl (hNext3_ne a ha))
    rcases hZ_G z hwz hzZ with ⟨ca, hca, hzca⟩
    have hdeg := phi_G_deg2 hDI (hchOf z hzZ.1) (hchOf (hStep z) hh.2.1.1) (hchOf (vStep z) hv.2.1.1) (hchOf v hvZ.1)
      hca hzca hh.2.2.1 hh.2.2.2.1 hv.2.2.1 hv.2.2.2.1 hzv hnv
    rcases hdeg with h1 | h2 | h3
    · exact False.elim (hnhv h1)
    · exact h2.symm
    · exact False.elim (hnv2 h3.symm)
  -- Commutativity via phi_G_inter
  have hComm : ∀ z a b, R w z → IsZPred R π ℓ z → π z pAct → ¬ π z pRight → ¬ π z pTop →
      a < 3 → b < 3 → π z (pX a) → π z (pY b) →
      vStep (hStep z) = hStep (vStep z) := by
    intro z a b hwz hzZ hact hnr hnt ha hb hx hy
    have hh := hhStep_spec z a b hwz hzZ hact ha hb hx hy
    have hv := hvStep_spec z a b hwz hzZ hact ha hb hx hy
    have hG := (hAllChi z hwz hzZ).2.1 a ha b hb ⟨hact, hx, hy⟩
    have hh_act : π (hStep z) pAct := hG.2.2.2.1 hnr (hStep z) hh.2.2.1 ⟨hh.2.1, hh.2.2.2.2.1, hh.2.2.2.2.2⟩
    have hv_act : π (vStep z) pAct := hG.2.2.2.2.2.1 hnt (vStep z) hv.2.2.1 ⟨hv.2.1, hv.2.2.2.2.1, hv.2.2.2.2.2⟩
    have hhh := hhStep_spec (hStep z) (next3 a) b hh.1 hh.2.1 hh_act (hNext3_lt a) hb hh.2.2.2.2.1 hh.2.2.2.2.2
    have hhv := hvStep_spec (hStep z) (next3 a) b hh.1 hh.2.1 hh_act (hNext3_lt a) hb hh.2.2.2.2.1 hh.2.2.2.2.2
    have hvh := hhStep_spec (vStep z) a (next3 b) hv.1 hv.2.1 hv_act ha (hNext3_lt b) hv.2.2.2.2.1 hv.2.2.2.2.2
    have hvv := hvStep_spec (vStep z) a (next3 b) hv.1 hv.2.1 hv_act ha (hNext3_lt b) hv.2.2.2.2.1 hv.2.2.2.2.2
    have n12 : hStep z ≠ vStep z := hXY_ne _ _ (next3 a) b a (next3 b) hh.1 hh.2.1 hv.1 hv.2.1
      (hNext3_lt a) hb ha (hNext3_lt b) hh.2.2.2.2.1 hh.2.2.2.2.2 hv.2.2.2.2.1 hv.2.2.2.2.2 (Or.inl (hNext3_ne a ha))
    have n34 : hStep (hStep z) ≠ vStep (hStep z) := hXY_ne _ _ (next3 (next3 a)) b (next3 a) (next3 b)
      hhh.1 hhh.2.1 hhv.1 hhv.2.1 (hNext3_lt _) hb (hNext3_lt a) (hNext3_lt b)
      hhh.2.2.2.2.1 hhh.2.2.2.2.2 hhv.2.2.2.2.1 hhv.2.2.2.2.2 (Or.inl (hNext3_ne2 a ha).2)
    have n56 : hStep (vStep z) ≠ vStep (vStep z) := hXY_ne _ _ (next3 a) (next3 b) a (next3 (next3 b))
      hvh.1 hvh.2.1 hvv.1 hvv.2.1 (hNext3_lt a) (hNext3_lt b) ha (hNext3_lt _)
      hvh.2.2.2.2.1 hvh.2.2.2.2.2 hvv.2.2.2.2.1 hvv.2.2.2.2.2 (Or.inl (hNext3_ne a ha))
    rcases hZ_G z hwz hzZ with ⟨ca, hca, hzca⟩
    have hinter := phi_G_inter hDI
      (hchOf z hzZ.1) (hchOf (hStep z) hh.2.1.1) (hchOf (vStep z) hv.2.1.1)
      (hchOf (hStep (hStep z)) hhh.2.1.1) (hchOf (vStep (hStep z)) hhv.2.1.1)
      (hchOf (hStep (vStep z)) hvh.2.1.1) (hchOf (vStep (vStep z)) hvv.2.1.1)
      hca hzca hh.2.2.1 hh.2.2.2.1 hv.2.2.1 hv.2.2.2.1 n12
      hhh.2.2.1 hhh.2.2.2.1 hhv.2.2.1 hhv.2.2.2.1 n34
      hvh.2.2.1 hvh.2.2.2.1 hvv.2.2.1 hvv.2.2.2.1 n56
    rcases hinter with h35 | h36 | h45 | h46
    · exact False.elim (hXY_ne _ _ (next3 (next3 a)) b (next3 a) (next3 b) hhh.1 hhh.2.1 hvh.1 hvh.2.1
        (hNext3_lt _) hb (hNext3_lt a) (hNext3_lt b) hhh.2.2.2.2.1 hhh.2.2.2.2.2 hvh.2.2.2.2.1 hvh.2.2.2.2.2
        (Or.inl (hNext3_ne2 a ha).2) h35)
    · exact False.elim (hXY_ne _ _ (next3 (next3 a)) b a (next3 (next3 b)) hhh.1 hhh.2.1 hvv.1 hvv.2.1
        (hNext3_lt _) hb ha (hNext3_lt _) hhh.2.2.2.2.1 hhh.2.2.2.2.2 hvv.2.2.2.2.1 hvv.2.2.2.2.2
        (Or.inl (hNext3_ne2 a ha).1) h36)
    · exact h45
    · exact False.elim (hXY_ne _ _ (next3 a) (next3 b) a (next3 (next3 b)) hhv.1 hhv.2.1 hvv.1 hvv.2.1
        (hNext3_lt a) (hNext3_lt b) ha (hNext3_lt _) hhv.2.2.2.2.1 hhv.2.2.2.2.2 hvv.2.2.2.2.1 hvv.2.2.2.2.2
        (Or.inl (hNext3_ne a ha)) h46)
  -- 4. Strict Z-walks are injective (via Lt), so walkH and walkV hit rightEdge and topEdge in < N steps
  have hWalk_inj : ∀ (k : ℕ) (s : Fin k → Fin N),
      (∀ i, R w (s i) ∧ IsZPred R π ℓ (s i)) →
      (∀ (i : ℕ) (hi : i + 1 < k), R (s ⟨i, by omega⟩) (s ⟨i + 1, hi⟩) ∧ s ⟨i, by omega⟩ ≠ s ⟨i + 1, hi⟩) →
      Function.Injective s := by
    intro k s hsZ hstep
    have hLt_inc : ∀ (i j : ℕ) (hi : i < k) (hj : j < k), i < j →
        R (s ⟨i, hi⟩) (chOf (s ⟨j, hj⟩) ⟨ℓ + 1, by omega⟩) := by
      intro i j hi hj hlt
      induction j with
      | zero => omega
      | succ j ih =>
          rcases hZ_G (s ⟨j, by omega⟩) (hsZ ⟨j, by omega⟩).1 (hsZ ⟨j, by omega⟩).2 with ⟨ca, hca, hzca⟩
          have hlast := hstep j hj
          have hj_lt : R (s ⟨j, by omega⟩) (chOf (s ⟨j + 1, hj⟩) ⟨ℓ + 1, by omega⟩) :=
            phi_G_edge_lt hLt (hchOf _ (hsZ ⟨j, by omega⟩).2.1) (hchOf _ (hsZ ⟨j + 1, hj⟩).2.1)
              hca hzca hlast.1 hlast.2
          by_cases heq : i = j
          · subst heq; exact hj_lt
          · exact phi_lt_trans hLt (hchOf _ (hsZ ⟨i, hi⟩).2.1) (hchOf _ (hsZ ⟨j, by omega⟩).2.1)
              (hchOf _ (hsZ ⟨j + 1, hj⟩).2.1) (ih (by omega) (by omega)) hj_lt
    intro i j heq
    by_cases hlt : i.1 < j.1
    · have h1 := hLt_inc i.1 j.1 i.2 j.2 hlt
      rw [heq] at h1
      exact False.elim (phi_lt_irrefl hLt (hchOf _ (hsZ j).2.1) h1)
    · by_cases hgt : j.1 < i.1
      · have h1 := hLt_inc j.1 i.1 j.2 i.2 hgt
        rw [← heq] at h1
        exact False.elim (phi_lt_irrefl hLt (hchOf _ (hsZ i).2.1) h1)
      · exact Fin.ext (by omega)
  let walkH : Fin N → ℕ → Fin N := fun z k => Nat.rec z (fun _ acc => hStep acc) k
  let walkV : Fin N → ℕ → Fin N := fun z k => Nat.rec z (fun _ acc => vStep acc) k
  have hMod3_next : ∀ k, next3 (k % 3) = (k + 1) % 3 := fun k => by unfold next3; omega
  have hExW : ∃ k, π (walkH z0 k) pRight := by
    by_contra hno
    push Not at hno
    have hInv : ∀ k, R w (walkH z0 k) ∧ IsZPred R π ℓ (walkH z0 k) ∧ π (walkH z0 k) pAct ∧
        π (walkH z0 k) (pX (k % 3)) ∧ π (walkH z0 k) (pY 0) := by
      intro k
      induction k with
      | zero => exact ⟨hwz0, hz0Z, hz0Act, hz0X, hz0Y⟩
      | succ k ih =>
          rcases ih with ⟨hwk, hkZ, hkAct, hkX, hkY⟩
          have hh := hhStep_spec (walkH z0 k) (k % 3) 0 hwk hkZ hkAct (Nat.mod_lt _ (by omega)) (by omega) hkX hkY
          have hG := (hAllChi _ hwk hkZ).2.1 (k % 3) (Nat.mod_lt _ (by omega)) 0 (by omega) ⟨hkAct, hkX, hkY⟩
          have hAct' := hG.2.2.2.1 (hno k) _ hh.2.2.1 ⟨hh.2.1, hh.2.2.2.2.1, hh.2.2.2.2.2⟩
          rw [hMod3_next] at hh
          exact ⟨hh.1, hh.2.1, hAct', hh.2.2.2.2.1, hh.2.2.2.2.2⟩
    have hinj := hWalk_inj (N + 1) (fun i => walkH z0 i.1) (fun i => ⟨(hInv i.1).1, (hInv i.1).2.1⟩) (fun i hi => by
      have hi' := hInv i
      have hh := hhStep_spec (walkH z0 i) (i % 3) 0 hi'.1 hi'.2.1 hi'.2.2.1 (Nat.mod_lt _ (by omega)) (by omega)
        hi'.2.2.2.1 hi'.2.2.2.2
      exact ⟨hh.2.2.1, hh.2.2.2.1⟩)
    have := fin_inj_le _ hinj; omega
  have hExH : ∃ k, π (walkV z0 k) pTop := by
    by_contra hno
    push Not at hno
    have hInv : ∀ k, R w (walkV z0 k) ∧ IsZPred R π ℓ (walkV z0 k) ∧ π (walkV z0 k) pAct ∧
        π (walkV z0 k) (pX 0) ∧ π (walkV z0 k) (pY (k % 3)) := by
      intro k
      induction k with
      | zero => exact ⟨hwz0, hz0Z, hz0Act, hz0X, hz0Y⟩
      | succ k ih =>
          rcases ih with ⟨hwk, hkZ, hkAct, hkX, hkY⟩
          have hv := hvStep_spec (walkV z0 k) 0 (k % 3) hwk hkZ hkAct (by omega) (Nat.mod_lt _ (by omega)) hkX hkY
          have hG := (hAllChi _ hwk hkZ).2.1 0 (by omega) (k % 3) (Nat.mod_lt _ (by omega)) ⟨hkAct, hkX, hkY⟩
          have hAct' := hG.2.2.2.2.2.1 (hno k) _ hv.2.2.1 ⟨hv.2.1, hv.2.2.2.2.1, hv.2.2.2.2.2⟩
          rw [hMod3_next] at hv
          exact ⟨hv.1, hv.2.1, hAct', hv.2.2.2.2.1, hv.2.2.2.2.2⟩
    have hinj := hWalk_inj (N + 1) (fun i => walkV z0 i.1) (fun i => ⟨(hInv i.1).1, (hInv i.1).2.1⟩) (fun i hi => by
      have hi' := hInv i
      have hv := hvStep_spec (walkV z0 i) 0 (i % 3) hi'.1 hi'.2.1 hi'.2.2.1 (by omega) (Nat.mod_lt _ (by omega))
        hi'.2.2.2.1 hi'.2.2.2.2
      exact ⟨hv.2.2.1, hv.2.2.2.1⟩)
    have := fin_inj_le _ hinj; omega
  set W0 := Nat.find hExW
  set H0 := Nat.find hExH
  set W := W0 + 1
  set H := H0 + 1
  have hW0_R : π (walkH z0 W0) pRight := Nat.find_spec hExW
  have hW0_lt : ∀ i < W0, ¬ π (walkH z0 i) pRight := fun i hi => Nat.find_min hExW hi
  have hH0_T : π (walkV z0 H0) pTop := Nat.find_spec hExH
  have hH0_lt : ∀ j < H0, ¬ π (walkV z0 j) pTop := fun j hj => Nat.find_min hExH hj
  -- 5. Build 2D grid `g i j := walkV (walkH z0 i) j` and prove all grid invariants
  let g : ℕ → ℕ → Fin N := fun i j => walkV (walkH z0 i) j
  have hRow0 : ∀ i < W, R w (g i 0) ∧ IsZPred R π ℓ (g i 0) ∧ π (g i 0) pAct ∧
      π (g i 0) pBot ∧ (π (g i 0) pLeft ↔ i = 0) ∧ (π (g i 0) pRight ↔ i = W0) ∧
      π (g i 0) (pX (i % 3)) ∧ π (g i 0) (pY 0) ∧ (π (g i 0) pTop ↔ π z0 pTop) := by
    intro i
    induction i with
    | zero =>
        intro _
        refine ⟨hwz0, hz0Z, hz0Act, hz0Bot, ⟨fun _ => rfl, fun _ => hz0Left⟩,
          ⟨fun hr => by by_contra hne; exact hW0_lt 0 (by omega) hr, fun h0 => by change π (walkH z0 0) pRight; rwa [h0]⟩,
          hz0X, hz0Y, Iff.rfl⟩
    | succ i ih =>
        intro hi
        rcases ih (by omega) with ⟨hwi, hiZ, hiAct, hiBot, hiLeft, hiRight, hiX, hiY, hiTop⟩
        have hnr : ¬ π (g i 0) pRight := fun h => by have := hiRight.1 h; omega
        have hh := hhStep_spec (g i 0) (i % 3) 0 hwi hiZ hiAct (Nat.mod_lt _ (by omega)) (by omega) hiX hiY
        have hG := (hAllChi _ hwi hiZ).2.1 (i % 3) (Nat.mod_lt _ (by omega)) 0 (by omega) ⟨hiAct, hiX, hiY⟩
        have hAct' := hG.2.2.2.1 hnr _ hh.2.2.1 ⟨hh.2.1, hh.2.2.2.2.1, hh.2.2.2.2.2⟩
        have hBot' := hG.2.2.2.2.2.2.2.2.1 ⟨hiBot, hnr⟩ _ hh.2.2.1 ⟨hh.2.1, hh.2.2.2.2.1, hh.2.2.2.2.2⟩
        have hNLeft' := hG.2.2.2.2.2.2.2.2.2.1 hnr _ hh.2.2.1 ⟨hh.2.1, hh.2.2.2.2.1, hh.2.2.2.2.2⟩
        have hTop' : π (hStep (g i 0)) pTop ↔ π z0 pTop := by
          constructor
          · intro ht; exact hiTop.1 (Classical.byContradiction fun hnt =>
              hG.2.2.2.2.2.2.2.1 hnr |>.2 hnt _ hh.2.2.1 ⟨hh.2.1, hh.2.2.2.2.1, hh.2.2.2.2.2⟩ ht)
          · intro ht; exact (hG.2.2.2.2.2.2.2.1 hnr).1 (hiTop.2 ht) _ hh.2.2.1 ⟨hh.2.1, hh.2.2.2.2.1, hh.2.2.2.2.2⟩
        have hgi1 : g (i + 1) 0 = hStep (g i 0) := rfl
        rw [hMod3_next] at hh
        rw [hgi1]
        refine ⟨hh.1, hh.2.1, hAct', hBot', ⟨fun h => False.elim (hNLeft' h), fun h => by omega⟩,
          ⟨fun hr => by by_contra hne; exact hW0_lt (i + 1) (by omega) hr,
           fun heq => by change π (walkH z0 (i + 1)) pRight; rwa [heq]⟩,
          hh.2.2.2.2.1, hh.2.2.2.2.2, hTop'⟩
  have hGridInv : ∀ j < H, ∀ i < W,
      R w (g i j) ∧ IsZPred R π ℓ (g i j) ∧ π (g i j) pAct ∧
      (π (g i j) pLeft ↔ i = 0) ∧ (π (g i j) pRight ↔ i = W0) ∧
      (π (g i j) pTop ↔ j = H0) ∧
      π (g i j) (pX (i % 3)) ∧ π (g i j) (pY (j % 3)) ∧
      (i + 1 < W → g (i + 1) j = hStep (g i j)) := by
    intro j
    induction j with
    | zero =>
        intro _ i hi
        rcases hRow0 i hi with ⟨hwi, hiZ, hiAct, _, hiL, hiR, hiX, hiY, hiT⟩
        have hT0 : π (g i 0) pTop ↔ 0 = H0 := by
          rw [hiT]
          exact ⟨fun ht => by by_contra hne; exact hH0_lt 0 (by omega) ht,
                 fun h0 => by change π (walkV z0 0) pTop; rwa [h0]⟩
        exact ⟨hwi, hiZ, hiAct, hiL, hiR, hT0, hiX, hiY, fun _ => rfl⟩
    | succ j ih =>
        intro hj i hi
        rcases ih (by omega) i hi with ⟨hwij, hijZ, hijAct, hijL, hijR, hijT, hijX, hijY, hijH⟩
        have hnt : ¬ π (g i j) pTop := fun h => by have := hijT.1 h; omega
        have hv := hvStep_spec (g i j) (i % 3) (j % 3) hwij hijZ hijAct
          (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) hijX hijY
        have hG := (hAllChi _ hwij hijZ).2.1 (i % 3) (Nat.mod_lt _ (by omega)) (j % 3) (Nat.mod_lt _ (by omega))
          ⟨hijAct, hijX, hijY⟩
        have hAct' := hG.2.2.2.2.2.1 hnt _ hv.2.2.1 ⟨hv.2.1, hv.2.2.2.2.1, hv.2.2.2.2.2⟩
        have hR' : π (vStep (g i j)) pRight ↔ i = W0 := by
          rw [← hijR]
          constructor
          · intro hr; exact Classical.byContradiction fun hnr =>
              (hG.2.2.2.2.2.2.1 hnt).2 hnr _ hv.2.2.1 ⟨hv.2.1, hv.2.2.2.2.1, hv.2.2.2.2.2⟩ hr
          · intro hr; exact (hG.2.2.2.2.2.2.1 hnt).1 hr _ hv.2.2.1 ⟨hv.2.1, hv.2.2.2.2.1, hv.2.2.2.2.2⟩
        have hComm_i : ∀ k, k + 1 < W → g (k + 1) (j + 1) = hStep (g k (j + 1)) := by
          intro k hk
          rcases ih (by omega) k (by omega) with ⟨hwkj, hkjZ, hkjAct, _, hkjR, hkjT, hkjX, hkjY, hkjH⟩
          have hnrk : ¬ π (g k j) pRight := fun h => by have := hkjR.1 h; omega
          have hntk : ¬ π (g k j) pTop := fun h => by have := hkjT.1 h; omega
          have hc := hComm (g k j) (k % 3) (j % 3) hwkj hkjZ hkjAct hnrk hntk
            (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) hkjX hkjY
          change vStep (g (k + 1) j) = hStep (vStep (g k j))
          rw [hkjH hk]; exact hc
        have hL' : π (g i (j + 1)) pLeft ↔ i = 0 := by
          cases i with
          | zero =>
              have hL0 := hG.2.2.2.2.2.2.2.2.2.2 ⟨hijL.2 rfl, hnt⟩ _ hv.2.2.1 ⟨hv.2.1, hv.2.2.2.2.1, hv.2.2.2.2.2⟩
              exact ⟨fun _ => rfl, fun _ => hL0⟩
          | succ i' =>
              rcases ih (by omega) i' (by omega) with ⟨hw', hZ', hA', _, hR0, hT0, hX', hY', _⟩
              have hnt' : ¬ π (g i' j) pTop := fun h => by have := hT0.1 h; omega
              have hnr' : ¬ π (g i' j) pRight := fun h => by have := hR0.1 h; omega
              have hv' := hvStep_spec (g i' j) (i' % 3) (j % 3) hw' hZ' hA'
                (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) hX' hY'
              have hG' := (hAllChi _ hw' hZ').2.1 (i' % 3) (Nat.mod_lt _ (by omega)) (j % 3) (Nat.mod_lt _ (by omega))
                ⟨hA', hX', hY'⟩
              have hA1 := hG'.2.2.2.2.2.1 hnt' _ hv'.2.2.1 ⟨hv'.2.1, hv'.2.2.2.2.1, hv'.2.2.2.2.2⟩
              have hnr1 : ¬ π (g i' (j + 1)) pRight :=
                (hG'.2.2.2.2.2.2.1 hnt').2 hnr' _ hv'.2.2.1 ⟨hv'.2.1, hv'.2.2.2.2.1, hv'.2.2.2.2.2⟩
              rw [hMod3_next] at hv'
              have hhh := hhStep_spec (g i' (j + 1)) (i' % 3) ((j + 1) % 3) hv'.1 hv'.2.1 hA1
                (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) hv'.2.2.2.2.1 hv'.2.2.2.2.2
              have hG1 := (hAllChi _ hv'.1 hv'.2.1).2.1 (i' % 3) (Nat.mod_lt _ (by omega)) ((j + 1) % 3) (Nat.mod_lt _ (by omega))
                ⟨hA1, hv'.2.2.2.2.1, hv'.2.2.2.2.2⟩
              have hNL := hG1.2.2.2.2.2.2.2.2.2.1 hnr1 _ hhh.2.2.1 ⟨hhh.2.1, hhh.2.2.2.2.1, hhh.2.2.2.2.2⟩
              rw [← hComm_i i' hi] at hNL
              exact ⟨fun h => False.elim (hNL h), fun h => by omega⟩
        have hTop_all : ∀ k < W, π (g k (j + 1)) pTop ↔ j + 1 = H0 := by
          intro k
          induction k with
          | zero =>
              intro _
              exact ⟨fun ht => by by_contra hne; exact hH0_lt (j + 1) (by omega) ht,
                     fun heq => by change π (walkV z0 (j + 1)) pTop; rwa [heq]⟩
          | succ k ihk =>
              intro hk
              rcases ih (by omega) k (by omega) with ⟨hw', hZ', hA', _, hR0, hT0, hX', hY', _⟩
              have hnt' : ¬ π (g k j) pTop := fun h => by have := hT0.1 h; omega
              have hnr' : ¬ π (g k j) pRight := fun h => by have := hR0.1 h; omega
              have hv' := hvStep_spec (g k j) (k % 3) (j % 3) hw' hZ' hA'
                (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) hX' hY'
              have hG' := (hAllChi _ hw' hZ').2.1 (k % 3) (Nat.mod_lt _ (by omega)) (j % 3) (Nat.mod_lt _ (by omega))
                ⟨hA', hX', hY'⟩
              have hA1 := hG'.2.2.2.2.2.1 hnt' _ hv'.2.2.1 ⟨hv'.2.1, hv'.2.2.2.2.1, hv'.2.2.2.2.2⟩
              have hnr1 : ¬ π (g k (j + 1)) pRight :=
                (hG'.2.2.2.2.2.2.1 hnt').2 hnr' _ hv'.2.2.1 ⟨hv'.2.1, hv'.2.2.2.2.1, hv'.2.2.2.2.2⟩
              rw [hMod3_next] at hv'
              have hhh := hhStep_spec (g k (j + 1)) (k % 3) ((j + 1) % 3) hv'.1 hv'.2.1 hA1
                (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) hv'.2.2.2.2.1 hv'.2.2.2.2.2
              have hG1 := (hAllChi _ hv'.1 hv'.2.1).2.1 (k % 3) (Nat.mod_lt _ (by omega)) ((j + 1) % 3) (Nat.mod_lt _ (by omega))
                ⟨hA1, hv'.2.2.2.2.1, hv'.2.2.2.2.2⟩
              rw [← ihk (by omega), hComm_i k hk]
              constructor
              · intro ht; exact Classical.byContradiction fun hnt1 =>
                  (hG1.2.2.2.2.2.2.2.1 hnr1).2 hnt1 _ hhh.2.2.1 ⟨hhh.2.1, hhh.2.2.2.2.1, hhh.2.2.2.2.2⟩ ht
              · intro ht; exact (hG1.2.2.2.2.2.2.2.1 hnr1).1 ht _ hhh.2.2.1 ⟨hhh.2.1, hhh.2.2.2.2.1, hhh.2.2.2.2.2⟩
        rw [hMod3_next] at hv
        exact ⟨hv.1, hv.2.1, hAct', hL', hR', hTop_all i hi, hv.2.2.2.2.1, hv.2.2.2.2.2, hComm_i i⟩
  -- Helper: extract hStep / vStep edge on grid cells
  have hGrid_H : ∀ j < H, ∀ i, i + 1 < W →
      R (g i j) (g (i + 1) j) ∧ IsZPred R π ℓ (g (i + 1) j) ∧
      π (g (i + 1) j) (pX (next3 (i % 3))) ∧ π (g (i + 1) j) (pY (j % 3)) := by
    intro j hj i hi
    have h1 := hGridInv j hj i (by omega)
    have hh := hhStep_spec (g i j) (i % 3) (j % 3) h1.1 h1.2.1 h1.2.2.1
      (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) h1.2.2.2.2.2.2.1 h1.2.2.2.2.2.2.2.1
    rw [h1.2.2.2.2.2.2.2.2 hi]
    exact ⟨hh.2.2.1, hh.2.1, hh.2.2.2.2.1, hh.2.2.2.2.2⟩
  have hGrid_V : ∀ j, j + 1 < H → ∀ i < W,
      R (g i j) (g i (j + 1)) ∧ IsZPred R π ℓ (g i (j + 1)) ∧
      π (g i (j + 1)) (pX (i % 3)) ∧ π (g i (j + 1)) (pY (next3 (j % 3))) := by
    intro j hj i hi
    have h1 := hGridInv j (by omega) i hi
    have hv := hvStep_spec (g i j) (i % 3) (j % 3) h1.1 h1.2.1 h1.2.2.1
      (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) h1.2.2.2.2.2.2.1 h1.2.2.2.2.2.2.2.1
    exact ⟨hv.2.2.1, hv.2.1, hv.2.2.2.2.1, hv.2.2.2.2.2⟩
  -- 6. TM simulation by induction on row j < H
  have hInit_row0 : ∀ i < W, π (g i 0) (pInit Q (min i (Rreg + 1))) := by
    intro i
    induction i with
    | zero =>
        intro _
        have h0 := hRow0 0 (by omega)
        have hI := (hAllChi _ h0.1 h0.2.1).2.2.2.1 ⟨h0.2.2.1, h0.2.2.2.1⟩
        exact (hI.1 (h0.2.2.2.2.1.2 rfl)).1
    | succ i ih =>
        intro hi
        have h1 := hRow0 i (by omega)
        have hI := (hAllChi _ h1.1 h1.2.1).2.2.2.1 ⟨h1.2.2.1, h1.2.2.2.1⟩
        have hnr : ¬ π (g i 0) pRight := fun h => by have := h1.2.2.2.2.2.1.1 h; omega
        have hH := hGrid_H 0 (by omega) i hi
        have hstep := hI.2.2.2.2.2 (i % 3) (Nat.mod_lt _ (by omega)) 0 (by omega)
          ⟨hnr, h1.2.2.2.2.2.2.1, h1.2.2.2.2.2.2.2.1⟩
        have hprev := ih (by omega)
        by_cases hilt : i < Rreg + 1
        · have hmin1 : min i (Rreg + 1) = i := Nat.min_eq_left (by omega)
          have hmin2 : min (i + 1) (Rreg + 1) = i + 1 := Nat.min_eq_left (by omega)
          rw [hmin1] at hprev; rw [hmin2]
          exact hstep.1 i hilt hprev _ hH.1 ⟨hH.2.1, hH.2.2.1, hH.2.2.2⟩
        · have hmin1 : min i (Rreg + 1) = Rreg + 1 := Nat.min_eq_right (by omega)
          have hmin2 : min (i + 1) (Rreg + 1) = Rreg + 1 := Nat.min_eq_right (by omega)
          rw [hmin1] at hprev; rw [hmin2]
          exact hstep.2 hprev _ hH.1 ⟨hH.2.1, hH.2.2.1, hH.2.2.2⟩
  have hSim : ∀ j < H,
      (runTM M j).2.1 < W ∧
      ∀ i < W,
        π (g i j) (pSym ((runTM M j).2.2 i)) ∧
        π (g i j) (pHd Q (if i = (runTM M j).2.1 then (runTM M j).1 else Q + 1)) := by
    intro j
    induction j with
    | zero =>
        intro _
        refine ⟨by simp [runTM, runTMFrom]; omega, fun i hi => ?_⟩
        have h1 := hRow0 i hi
        have hI := (hAllChi _ h1.1 h1.2.1).2.2.2.1 ⟨h1.2.2.1, h1.2.2.2.1⟩
        have hpi := hInit_row0 i hi
        constructor
        · simp only [runTM, runTMFrom, initTape]
          change π (g i 0) (pSym (if i = 0 then 1 else if i ≤ Rreg then 2 else 0))
          by_cases hi0 : i = 0
          · subst hi0; simp only [↓reduceIte]; exact hI.2.2.1 (by simpa using hpi)
          · by_cases hiR : i ≤ Rreg
            · simp only [hi0, hiR, ↓reduceIte]
              have hmin : min i (Rreg + 1) = (i - 1) + 1 := by omega
              rw [hmin] at hpi
              exact hI.2.2.2.1 (i - 1) (by omega) hpi
            · simp only [hi0, hiR, ↓reduceIte]
              have hmin : min i (Rreg + 1) = Rreg + 1 := Nat.min_eq_right (by omega)
              rw [hmin] at hpi; exact hI.2.2.2.2.1 hpi
        · simp only [runTM, runTMFrom]
          by_cases hi0 : i = 0
          · subst hi0; simp only [↓reduceIte]; exact (hI.1 (h1.2.2.2.2.1.2 rfl)).2
          · simp only [hi0, ↓reduceIte]; exact hI.2.1 (fun h => hi0 (h1.2.2.2.2.1.1 h))
    | succ j ih =>
        intro hj
        rcases ih (by omega) with ⟨hposW, hrow⟩
        obtain ⟨q, pos, tape, hcfg⟩ : ∃ q pos tape, runTM M j = (q, pos, tape) := ⟨_, _, _, rfl⟩
        rw [hcfg] at hposW hrow; dsimp only at hposW hrow
        have hinv : q ≤ Q ∧ (∀ k, tape k < 5) ∧ (∀ k, tape k = 1 ↔ k = 0) := by
          have := runTM_invariants hWF j; rw [hcfg] at this; exact this
        have hpos_g := hGridInv j (by omega) pos hposW
        have hpos_nt : ¬ π (g pos j) pTop := fun h => by have := hpos_g.2.2.2.2.2.1.1 h; omega
        have hpos_hor := (hAllChi _ hpos_g.1 hpos_g.2.1).2.2.2.2.1 hpos_g.2.2.1
        have hpos_hd : π (g pos j) (pHd Q q) := by simpa using (hrow pos hposW).2
        have hq_lt : q < Q := by
          have hle : q ≤ Q := hinv.1
          have hne : q ≠ Q := fun h => hpos_hor.2.2.1 hpos_nt (by change π (g pos j) (pHd Q Q); rwa [← h])
          omega
        have hsym_lt : tape pos < 5 := hinv.2.1 pos
        obtain ⟨e, he⟩ : ∃ e, tmLookup M q (tape pos) = e := ⟨_, rfl⟩
        have hStepEq : runTM M (j + 1) = (e.1, if e.2.2 then pos + 1 else pos - 1, fun i => if i = pos then e.2.1 else tape i) := by
          change stepTM M (runTM M j) = _
          rw [hcfg]; unfold stepTM; dsimp only
          have hnge : ¬ (q ≥ M.2.1) := by omega
          rw [ite_eq_right hnge, he]
        have he_bnd : e.1 ≤ Q ∧ e.2.1 < 5 := by rw [← he]; exact hWF.2.2.2.1 q hq_lt (tape pos) hsym_lt
        have hpos_sym : π (g pos j) (pSym (tape pos)) := (hrow pos hposW).1
        -- Bound next head position
        have hmr_bounds : (e.2.2 = true → pos + 1 < W) ∧ (e.2.2 = false → 0 < pos) := by
          have hef := hpos_hor.2.2.2.1 q hq_lt (tape pos) hsym_lt
          dsimp only at hef; rw [he] at hef
          constructor
          · intro hmr
            simp only [hmr, ↓reduceIte] at hef
            have hnr : ¬ π (g pos j) pRight := fun hr => hef hr ⟨hpos_hd, hpos_sym⟩
            have hne : pos ≠ W0 := fun h => hnr (hpos_g.2.2.2.2.1.2 h)
            omega
          · intro hml
            simp only [hml, Bool.false_eq_true, ↓reduceIte] at hef
            have hnl : ¬ π (g pos j) pLeft := fun hl => hef hl ⟨hpos_hd, hpos_sym⟩
            have hne : pos ≠ 0 := fun h => hnl (hpos_g.2.2.2.1.2 h)
            omega
        have hpos'_lt : (if e.2.2 then pos + 1 else pos - 1) < W := by
          cases hm : e.2.2
          · simp; omega
          · simp; exact hmr_bounds.1 hm
        -- Compute pGoR and pGoL at every cell i < W on row j
        have hGoR_at : ∀ i < W, π (g i j) (pGoR Q (if e.2.2 = true ∧ i = pos + 1 then e.1 else Q + 1)) := by
          intro i hi
          cases i with
          | zero =>
              have hi0 := hGridInv j (by omega) 0 hi
              have hhor0 := (hAllChi _ hi0.1 hi0.2.1).2.2.2.2.1 hi0.2.2.1
              have hne : ¬ (e.2.2 = true ∧ 0 = pos + 1) := by omega
              simp only [hne, ↓reduceIte]
              exact hhor0.1 (hi0.2.2.2.1.2 rfl)
          | succ i' =>
              have hi' := hGridInv j (by omega) i' (by omega)
              have hhor' := (hAllChi _ hi'.1 hi'.2.1).2.2.2.2.1 hi'.2.2.1
              have hnr' : ¬ π (g i' j) pRight := fun h => by have := hi'.2.2.2.2.1.1 h; omega
              have hH' := hGrid_H j (by omega) i' hi
              have hstep' := hhor'.2.2.2.2 (i' % 3) (Nat.mod_lt _ (by omega)) (j % 3) (Nat.mod_lt _ (by omega))
                ⟨hnr', hi'.2.2.2.2.2.2.1, hi'.2.2.2.2.2.2.2.1⟩
              by_cases hipos : i' = pos
              · have hrule := hstep'.2.2 q hq_lt (tape pos) hsym_lt
                dsimp only at hrule; rw [he] at hrule
                rw [hipos] at hrule hH' ⊢
                cases hm : e.2.2 with
                | true =>
                    rw [hm] at hrule; simp only [↓reduceIte] at hrule
                    rw [ite_eq_left ⟨rfl, by omega⟩]
                    exact hrule.1 ⟨hpos_hd, hpos_sym⟩ _ hH'.1 ⟨hH'.2.1, hH'.2.2.1, hH'.2.2.2⟩
                | false =>
                    rw [hm] at hrule; simp only [Bool.false_eq_true, ↓reduceIte] at hrule
                    rw [ite_eq_right (by simp)]
                    exact hrule.1 ⟨hpos_hd, hpos_sym⟩ _ hH'.1 ⟨hH'.2.1, hH'.2.2.1, hH'.2.2.2⟩
              · have hne : ¬ (e.2.2 = true ∧ i' + 1 = pos + 1) := by omega
                simp only [hne, ↓reduceIte]
                have hnohd : π (g i' j) (pHd Q (Q + 1)) := by
                  have := (hrow i' (by omega)).2; simpa [hipos] using this
                exact hstep'.1 (Or.inr hnohd) _ hH'.1 ⟨hH'.2.1, hH'.2.2.1, hH'.2.2.2⟩
        have hGoL_at : ∀ i < W, π (g i j) (pGoL Q (if e.2.2 = false ∧ i + 1 = pos then e.1 else Q + 1)) := by
          intro i hi
          have hgi := hGridInv j (by omega) i hi
          have hhori := (hAllChi _ hgi.1 hgi.2.1).2.2.2.2.1 hgi.2.2.1
          by_cases hir : i = W0
          · have hne : ¬ (e.2.2 = false ∧ i + 1 = pos) := by omega
            simp only [hne, ↓reduceIte]
            exact hhori.2.1 (hgi.2.2.2.2.1.2 hir)
          · have hi1 : i + 1 < W := by omega
            have hnr : ¬ π (g i j) pRight := fun h => hir (hgi.2.2.2.2.1.1 h)
            have hH := hGrid_H j (by omega) i hi1
            have hstep := hhori.2.2.2.2 (i % 3) (Nat.mod_lt _ (by omega)) (j % 3) (Nat.mod_lt _ (by omega))
              ⟨hnr, hgi.2.2.2.2.2.2.1, hgi.2.2.2.2.2.2.2.1⟩
            by_cases hipos : i + 1 = pos
            · have hrule := hstep.2.2 q hq_lt (tape pos) hsym_lt
              dsimp only at hrule; rw [he] at hrule
              have hdia : DiaHPred R π ℓ (i % 3) (j % 3) (fun v => π v (pHd Q q) ∧ π v (pSym (tape pos))) (g i j) :=
                ⟨g (i + 1) j, hH.1, hH.2.1, ⟨hH.2.2.1, hH.2.2.2⟩, by rw [hipos]; exact ⟨hpos_hd, hpos_sym⟩⟩
              cases hm : e.2.2 with
              | true =>
                  rw [hm] at hrule; simp only [↓reduceIte] at hrule
                  rw [ite_eq_right (by simp)]
                  exact hrule.2 hdia
              | false =>
                  rw [hm] at hrule; simp only [Bool.false_eq_true, ↓reduceIte] at hrule
                  rw [ite_eq_left ⟨rfl, hipos⟩]
                  exact hrule.2 hdia
            · have hne : ¬ (e.2.2 = false ∧ i + 1 = pos) := by omega
              simp only [hne, ↓reduceIte]
              have hnohd : π (g (i + 1) j) (pHd Q (Q + 1)) := by
                have := (hrow (i + 1) hi1).2; simpa [hipos] using this
              exact hstep.2.1 ⟨g (i + 1) j, hH.1, hH.2.1, ⟨hH.2.2.1, hH.2.2.2⟩, Or.inr hnohd⟩
        -- Step to row j + 1 via chiVertHalt
        refine ⟨by rw [hStepEq]; exact hpos'_lt, fun i hi => ?_⟩
        rw [hStepEq]; dsimp only
        have hgi := hGridInv j (by omega) i hi
        have hnt : ¬ π (g i j) pTop := fun h => by have := hgi.2.2.2.2.2.1.1 h; omega
        have hV := hGrid_V j hj i hi
        have hvert := ((hAllChi _ hgi.1 hgi.2.1).2.2.2.2.2 hgi.2.2.1).1
          (i % 3) (Nat.mod_lt _ (by omega)) (j % 3) (Nat.mod_lt _ (by omega))
          ⟨hnt, hgi.2.2.2.2.2.2.1, hgi.2.2.2.2.2.2.2.1⟩
        constructor
        · by_cases hipos : i = pos
          · rw [ite_eq_left hipos]
            rw [hipos] at hV hvert ⊢
            rw [← he]
            exact hvert.2.1 q hq_lt (tape pos) hsym_lt ⟨hpos_hd, hpos_sym⟩ _ hV.1 ⟨hV.2.1, hV.2.2.1, hV.2.2.2⟩
          · rw [ite_eq_right hipos]
            have hnohd : π (g i j) (pHd Q (Q + 1)) := by
              have := (hrow i hi).2; simpa [hipos] using this
            exact hvert.1 (tape i) (hinv.2.1 i) ⟨hnohd, (hrow i hi).1⟩ _ hV.1 ⟨hV.2.1, hV.2.2.1, hV.2.2.2⟩
        · have hR_i := hGoR_at i hi
          have hL_i := hGoL_at i hi
          cases hm : e.2.2 with
          | true =>
              rw [hm] at hL_i; simp only [Bool.true_eq_false, false_and, ↓reduceIte] at hL_i
              simp only [↓reduceIte]
              by_cases hipos : i = pos + 1
              · rw [ite_eq_left hipos]; rw [ite_eq_left ⟨hm, hipos⟩] at hR_i
                exact (hvert.2.2.1 e.1 (by omega)).1 ⟨hR_i, hL_i⟩ _ hV.1 ⟨hV.2.1, hV.2.2.1, hV.2.2.2⟩
              · rw [ite_eq_right hipos]; rw [ite_eq_right (fun h => hipos h.2)] at hR_i
                exact hvert.2.2.2 ⟨hR_i, hL_i⟩ _ hV.1 ⟨hV.2.1, hV.2.2.1, hV.2.2.2⟩
          | false =>
              have hpos_pos : 0 < pos := hmr_bounds.2 hm
              rw [hm] at hR_i; simp only [Bool.false_eq_true, false_and, ↓reduceIte] at hR_i
              simp only [Bool.false_eq_true, ↓reduceIte]
              by_cases hipos : i = pos - 1
              · have hip1 : i + 1 = pos := by omega
                rw [ite_eq_left hipos]; rw [ite_eq_left ⟨hm, hip1⟩] at hL_i
                exact (hvert.2.2.1 e.1 (by omega)).2 ⟨hL_i, hR_i⟩ _ hV.1 ⟨hV.2.1, hV.2.2.1, hV.2.2.2⟩
              · have hip1 : ¬ (i + 1 = pos) := by omega
                rw [ite_eq_right hipos]; rw [ite_eq_right (fun h => hip1 h.2)] at hL_i
                exact hvert.2.2.2 ⟨hR_i, hL_i⟩ _ hV.1 ⟨hV.2.1, hV.2.2.1, hV.2.2.2⟩
  -- 7. Top row pSeenH sweep finds halting state Q at time H0
  have hSeen : ∀ i < W, π (g i H0) pSeenH → ∃ k ≤ i, π (g k H0) (pHd Q Q) := by
    intro i
    induction i with
    | zero =>
        intro _ hs
        have h0 := hGridInv H0 (by omega) 0 (by omega)
        have hv := ((hAllChi _ h0.1 h0.2.1).2.2.2.2.2 h0.2.2.1).2 (h0.2.2.2.2.2.1.2 rfl)
        exact ⟨0, Nat.le_refl _, (hv.1 (h0.2.2.2.1.2 rfl)).1 hs⟩
    | succ i ih =>
        intro hi hs
        by_cases hprev : π (g i H0) pSeenH
        · rcases ih (by omega) hprev with ⟨k, hk, hq⟩
          exact ⟨k, by omega, hq⟩
        · have hi' := hGridInv H0 (by omega) i (by omega)
          have hnr : ¬ π (g i H0) pRight := fun h => by have := hi'.2.2.2.2.1.1 h; omega
          have hH := hGrid_H H0 (by omega) i hi
          have hv := ((hAllChi _ hi'.1 hi'.2.1).2.2.2.2.2 hi'.2.2.1).2 (hi'.2.2.2.2.2.1.2 rfl)
          have hiff := (hv.2.2 (i % 3) (Nat.mod_lt _ (by omega)) (H0 % 3) (Nat.mod_lt _ (by omega))
            ⟨hnr, hi'.2.2.2.2.2.2.1, hi'.2.2.2.2.2.2.2.1⟩).2 hprev _ hH.1 ⟨hH.2.1, hH.2.2.1, hH.2.2.2⟩
          exact ⟨i + 1, Nat.le_refl _, hiff.1 hs⟩
  have hTopR := hGridInv H0 (by omega) W0 (by omega)
  have hSeenW0 : π (g W0 H0) pSeenH :=
    (((hAllChi _ hTopR.1 hTopR.2.1).2.2.2.2.2 hTopR.2.2.1).2 (hTopR.2.2.2.2.2.1.2 rfl)).2.1
      (hTopR.2.2.2.2.1.2 rfl)
  rcases hSeen W0 (by omega) hSeenW0 with ⟨k, hk, hkHdQ⟩
  rcases hSim H0 (by omega) with ⟨_, hrowH0⟩
  have hkHd := (hrowH0 k (by omega)).2
  have hkDom := ((hAllChi _ (hGridInv H0 (by omega) k (by omega)).1
    (hGridInv H0 (by omega) k (by omega)).2.1).2.2.1 (hGridInv H0 (by omega) k (by omega)).2.2.1).2.1
  by_cases hkeq : k = (runTM M H0).2.1
  · rw [ite_eq_left hkeq] at hkHd
    have hq_le : (runTM M H0).1 ≤ Q := (runTM_invariants hWF H0).1
    have hq_eq : (runTM M H0).1 = Q := Classical.byContradiction fun hne =>
      hkDom.2 (runTM M H0).1 (by omega) Q (by omega) hne hkHd hkHdQ
    exact ⟨H0, hq_eq⟩
  · rw [ite_eq_right hkeq] at hkHd
    exact False.elim (hkDom.2 (Q + 1) (by omega) Q (by omega) (by omega) hkHd hkHdQ)

/-! Completeness: `TilesPlane D → WFOneWayTM M → TMHalts M → FinSat (phiOfDomino D) (modalOfTM D.1 M)`. -/

private theorem finSat_modalOfTM_complete {D : Domino} {M : OneWayTM}
    (hℓ : 1 ≤ D.1) (hTile : TilesPlane D) (hWF : WFOneWayTM M) (hHalt : TMHalts M) :
    FinSat (phiOfDomino D) (modalOfTM D.1 M) := by
  classical
  rcases hTile with ⟨τ, hτ_lt, hτ_H, hτ_V⟩
  set ℓ := D.1
  set Rreg := M.1
  set Q := M.2.1
  set tStar := Nat.find hHalt
  have htStar_halt : (runTM M tStar).1 = Q := Nat.find_spec hHalt
  have htStar_lt : ∀ j < tStar, (runTM M j).1 < Q := fun j hj => by
    have hle := (runTM_invariants hWF j).1
    have hne := Nat.find_min hHalt hj
    omega
  have htStar_pos : 1 ≤ tStar := by
    by_contra h0
    have hz : tStar = 0 := by omega
    rw [hz] at htStar_halt
    simp only [runTM, runTMFrom] at htStar_halt
    have := hWF.2.1; omega
  set W := Rreg + tStar + 2
  set H := tStar + 1
  set R := gridR ℓ W H τ
  have hFS : FrameSat R (phiOfDomino D) := gridR_frameSat hℓ ⟨hτ_lt, hτ_H, hτ_V⟩
  have hAux : FrameSat R (phiAuxClauses ℓ) := (phi_extract_groups hFS).1
  -- Valuation on gridN ℓ W H
  let π : Fin (gridN ℓ W H) → ℕ → Prop := fun u p =>
    let c := u.1 / (ℓ + 3)
    let r := u.1 % (ℓ + 3)
    if r ≠ 0 then False
    else if c = 0 then p = pRoot
    else
      let i := (gridCoord H c).1
      let j := (gridCoord H c).2
      let cfg := runTM M j
      let e := tmLookup M cfg.1 (cfg.2.2 cfg.2.1)
      if p = pAct then i < W ∧ j < H
      else if p = pBot then j = 0
      else if p = pTop then j = tStar
      else if p = pLeft then i = 0
      else if p = pRight then i = W - 1
      else if p = pSeenH then j = tStar ∧ cfg.2.1 ≤ i
      else if p = pB0 then i = 0 ∧ j = 0
      else if p = pB1 then i = 1 ∧ j = 0
      else if p = pB2 then i = 0 ∧ j = 1
      else if 7 ≤ p ∧ p < 10 then i % 3 = p - 7
      else if 10 ≤ p ∧ p < 13 then j % 3 = p - 10
      else if 13 ≤ p ∧ p < 18 then cfg.2.2 i = p - 13
      else if 21 ≤ p ∧ p < 21 + (Q + 2) then
        (if i = cfg.2.1 then cfg.1 else Q + 1) = p - 21
      else if 21 + (Q + 2) ≤ p ∧ p < 21 + 2 * (Q + 2) then
        (if j < tStar ∧ e.2.2 = true ∧ i = cfg.2.1 + 1 then e.1 else Q + 1) = p - (21 + (Q + 2))
      else if 21 + 2 * (Q + 2) ≤ p ∧ p < 21 + 3 * (Q + 2) then
        (if j < tStar ∧ e.2.2 = false ∧ i + 1 = cfg.2.1 then e.1 else Q + 1) = p - (21 + 2 * (Q + 2))
      else if 21 + 3 * (Q + 2) ≤ p ∧ p < 21 + 3 * (Q + 2) + (Rreg + 2) then
        min i (Rreg + 1) = p - (21 + 3 * (Q + 2))
      else False
  -- Characterization of complete worlds in R
  have hComp_iff : ∀ u : Fin (gridN ℓ W H), Complete R ℓ u ↔ u.1 % (ℓ + 3) = 0 := by
    intro u; constructor
    · rintro ⟨ch, hown⟩; exact (gridR_own_iff.1 hown).1
    · intro hr
      have hc : u.1 / (ℓ + 3) < 1 + (W + 1) * (H + 1) :=
        Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact u.2)
      refine ⟨fun i => gridMk ℓ W H (u.1 / (ℓ + 3)) (i.1 + 1) hc (by omega), gridR_own_iff.2 ⟨hr, fun i => ?_⟩⟩
      exact gridMk_div_mod ℓ W H (u.1 / (ℓ + 3)) (i.1 + 1) hc (by omega)
  have hIsZ_iff : ∀ u : Fin (gridN ℓ W H), IsZPred R π ℓ u ↔ u.1 % (ℓ + 3) = 0 ∧ 1 ≤ u.1 / (ℓ + 3) := by
    intro u; unfold IsZPred; rw [hComp_iff]
    constructor
    · rintro ⟨hr, hnr⟩
      refine ⟨hr, ?_⟩
      by_contra h0
      have hc0 : u.1 / (ℓ + 3) = 0 := Nat.eq_zero_of_not_pos (fun h => h0 h)
      apply hnr; dsimp only [π]; simp [hr, hc0]
    · rintro ⟨hr, hc1⟩
      refine ⟨hr, ?_⟩
      intro hroot; dsimp only [π] at hroot
      have hc0 : u.1 / (ℓ + 3) ≠ 0 := by omega
      simp only [hr, hc0, ne_eq, not_true_eq_false, ↓reduceIte] at hroot
      simp only [pRoot, pAct, pBot, pTop, pLeft, pRight, pSeenH, pB0, pB1, pB2] at hroot
      split_ifs at hroot <;> first | omega | exact hroot
  -- Simplify π on a grid cell `(i, j)` (i ≤ W, j ≤ H)
  have hPi_cell : ∀ (u : Fin (gridN ℓ W H)), u.1 % (ℓ + 3) = 0 → 1 ≤ u.1 / (ℓ + 3) →
      let i := (gridCoord H (u.1 / (ℓ + 3))).1
      let j := (gridCoord H (u.1 / (ℓ + 3))).2
      let cfg := runTM M j
      let e := tmLookup M cfg.1 (cfg.2.2 cfg.2.1)
      (π u pAct ↔ i < W ∧ j < H) ∧
      (π u pBot ↔ j = 0) ∧
      (π u pTop ↔ j = tStar) ∧
      (π u pLeft ↔ i = 0) ∧
      (π u pRight ↔ i = W - 1) ∧
      (π u pSeenH ↔ j = tStar ∧ cfg.2.1 ≤ i) ∧
      (π u pB0 ↔ i = 0 ∧ j = 0) ∧
      (π u pB1 ↔ i = 1 ∧ j = 0) ∧
      (π u pB2 ↔ i = 0 ∧ j = 1) ∧
      (∀ a < 3, π u (pX a) ↔ i % 3 = a) ∧
      (∀ b < 3, π u (pY b) ↔ j % 3 = b) ∧
      (∀ s < 5, π u (pSym s) ↔ cfg.2.2 i = s) ∧
      (∀ q < Q + 2, π u (pHd Q q) ↔ (if i = cfg.2.1 then cfg.1 else Q + 1) = q) ∧
      (∀ q < Q + 2, π u (pGoR Q q) ↔ (if j < tStar ∧ e.2.2 = true ∧ i = cfg.2.1 + 1 then e.1 else Q + 1) = q) ∧
      (∀ q < Q + 2, π u (pGoL Q q) ↔ (if j < tStar ∧ e.2.2 = false ∧ i + 1 = cfg.2.1 then e.1 else Q + 1) = q) ∧
      (∀ k < Rreg + 2, π u (pInit Q k) ↔ min i (Rreg + 1) = k) := by
    intro u hr hc1
    have hc0 : u.1 / (ℓ + 3) ≠ 0 := by omega
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · dsimp only [π]; simp [hr, hc0, pAct]
    · dsimp only [π]; simp [hr, hc0, pBot, pAct]
    · dsimp only [π]; simp [hr, hc0, pTop, pBot, pAct]
    · dsimp only [π]; simp [hr, hc0, pLeft, pTop, pBot, pAct]
    · dsimp only [π]; simp [hr, hc0, pRight, pLeft, pTop, pBot, pAct]
    · dsimp only [π]; simp [hr, hc0, pSeenH, pRight, pLeft, pTop, pBot, pAct]
    · dsimp only [π]; simp [hr, hc0, pB0, pSeenH, pRight, pLeft, pTop, pBot, pAct]
    · dsimp only [π]; simp [hr, hc0, pB1, pB0, pSeenH, pRight, pLeft, pTop, pBot, pAct]
    · dsimp only [π]; simp [hr, hc0, pB2, pB1, pB0, pSeenH, pRight, pLeft, pTop, pBot, pAct]
    · intro a ha; dsimp only [π, pX]; simp only [hr, hc0, ne_eq, not_true_eq_false, ↓reduceIte]
      have hne : 7 + a ≠ pAct ∧ 7 + a ≠ pBot ∧ 7 + a ≠ pTop ∧ 7 + a ≠ pLeft ∧ 7 + a ≠ pRight ∧
          7 + a ≠ pSeenH ∧ 7 + a ≠ pB0 ∧ 7 + a ≠ pB1 ∧ 7 + a ≠ pB2 ∧ (7 ≤ 7 + a ∧ 7 + a < 10) := by
        simp only [pAct, pBot, pTop, pLeft, pRight, pSeenH, pB0, pB1, pB2]; omega
      simp only [hne.1, hne.2.1, hne.2.2.1, hne.2.2.2.1, hne.2.2.2.2.1, hne.2.2.2.2.2.1,
        hne.2.2.2.2.2.2.1, hne.2.2.2.2.2.2.2.1, hne.2.2.2.2.2.2.2.2.1, hne.2.2.2.2.2.2.2.2.2, and_self, ↓reduceIte]
      rw [show 7 + a - 7 = a by omega]
    · intro b hb; dsimp only [π, pY]; simp only [hr, hc0, ne_eq, not_true_eq_false, ↓reduceIte]
      have hne : 10 + b ≠ pAct ∧ 10 + b ≠ pBot ∧ 10 + b ≠ pTop ∧ 10 + b ≠ pLeft ∧ 10 + b ≠ pRight ∧
          10 + b ≠ pSeenH ∧ 10 + b ≠ pB0 ∧ 10 + b ≠ pB1 ∧ 10 + b ≠ pB2 ∧
          ¬(7 ≤ 10 + b ∧ 10 + b < 10) ∧ (10 ≤ 10 + b ∧ 10 + b < 13) := by
        simp only [pAct, pBot, pTop, pLeft, pRight, pSeenH, pB0, pB1, pB2]; omega
      simp only [hne.1, hne.2.1, hne.2.2.1, hne.2.2.2.1, hne.2.2.2.2.1, hne.2.2.2.2.2.1,
        hne.2.2.2.2.2.2.1, hne.2.2.2.2.2.2.2.1, hne.2.2.2.2.2.2.2.2.1, hne.2.2.2.2.2.2.2.2.2.1,
        hne.2.2.2.2.2.2.2.2.2.2, and_self, ↓reduceIte]
      rw [show 10 + b - 10 = b by omega]
    · intro s hs; dsimp only [π, pSym]; simp only [hr, hc0, ne_eq, not_true_eq_false, ↓reduceIte]
      have hne : 13 + s ≠ pAct ∧ 13 + s ≠ pBot ∧ 13 + s ≠ pTop ∧ 13 + s ≠ pLeft ∧ 13 + s ≠ pRight ∧
          13 + s ≠ pSeenH ∧ 13 + s ≠ pB0 ∧ 13 + s ≠ pB1 ∧ 13 + s ≠ pB2 ∧
          ¬(7 ≤ 13 + s ∧ 13 + s < 10) ∧ ¬(10 ≤ 13 + s ∧ 13 + s < 13) ∧ (13 ≤ 13 + s ∧ 13 + s < 18) := by
        simp only [pAct, pBot, pTop, pLeft, pRight, pSeenH, pB0, pB1, pB2]; omega
      simp only [hne.1, hne.2.1, hne.2.2.1, hne.2.2.2.1, hne.2.2.2.2.1, hne.2.2.2.2.2.1,
        hne.2.2.2.2.2.2.1, hne.2.2.2.2.2.2.2.1, hne.2.2.2.2.2.2.2.2.1, hne.2.2.2.2.2.2.2.2.2.1,
        hne.2.2.2.2.2.2.2.2.2.2.1, hne.2.2.2.2.2.2.2.2.2.2.2, and_self, ↓reduceIte]
      rw [show 13 + s - 13 = s by omega]
    · intro q hq; dsimp only [π, pHd]; simp only [hr, hc0, ne_eq, not_true_eq_false, ↓reduceIte]
      have hne : 21 + q ≠ pAct ∧ 21 + q ≠ pBot ∧ 21 + q ≠ pTop ∧ 21 + q ≠ pLeft ∧ 21 + q ≠ pRight ∧
          21 + q ≠ pSeenH ∧ 21 + q ≠ pB0 ∧ 21 + q ≠ pB1 ∧ 21 + q ≠ pB2 ∧
          ¬(7 ≤ 21 + q ∧ 21 + q < 10) ∧ ¬(10 ≤ 21 + q ∧ 21 + q < 13) ∧ ¬(13 ≤ 21 + q ∧ 21 + q < 18) ∧
          (21 ≤ 21 + q ∧ 21 + q < 21 + (Q + 2)) := by
        simp only [pAct, pBot, pTop, pLeft, pRight, pSeenH, pB0, pB1, pB2]; omega
      simp only [hne.1, hne.2.1, hne.2.2.1, hne.2.2.2.1, hne.2.2.2.2.1, hne.2.2.2.2.2.1,
        hne.2.2.2.2.2.2.1, hne.2.2.2.2.2.2.2.1, hne.2.2.2.2.2.2.2.2.1, hne.2.2.2.2.2.2.2.2.2.1,
        hne.2.2.2.2.2.2.2.2.2.2.1, hne.2.2.2.2.2.2.2.2.2.2.2.1, hne.2.2.2.2.2.2.2.2.2.2.2.2, and_self, ↓reduceIte]
      rw [show 21 + q - 21 = q by omega]
    · intro q hq; dsimp only [π, pGoR]; simp only [hr, hc0, ne_eq, not_true_eq_false, ↓reduceIte]
      set p := 21 + (Q + 2) + q
      have hne : p ≠ pAct ∧ p ≠ pBot ∧ p ≠ pTop ∧ p ≠ pLeft ∧ p ≠ pRight ∧
          p ≠ pSeenH ∧ p ≠ pB0 ∧ p ≠ pB1 ∧ p ≠ pB2 ∧
          ¬(7 ≤ p ∧ p < 10) ∧ ¬(10 ≤ p ∧ p < 13) ∧ ¬(13 ≤ p ∧ p < 18) ∧
          ¬(21 ≤ p ∧ p < 21 + (Q + 2)) ∧ (21 + (Q + 2) ≤ p ∧ p < 21 + 2 * (Q + 2)) := by
        simp only [p, pAct, pBot, pTop, pLeft, pRight, pSeenH, pB0, pB1, pB2]; omega
      simp only [hne.1, hne.2.1, hne.2.2.1, hne.2.2.2.1, hne.2.2.2.2.1, hne.2.2.2.2.2.1,
        hne.2.2.2.2.2.2.1, hne.2.2.2.2.2.2.2.1, hne.2.2.2.2.2.2.2.2.1, hne.2.2.2.2.2.2.2.2.2.1,
        hne.2.2.2.2.2.2.2.2.2.2.1, hne.2.2.2.2.2.2.2.2.2.2.2.1, hne.2.2.2.2.2.2.2.2.2.2.2.2.1,
        hne.2.2.2.2.2.2.2.2.2.2.2.2.2, and_self, ↓reduceIte]
      rw [show p - (21 + (Q + 2)) = q by omega]
    · intro q hq; dsimp only [π, pGoL]; simp only [hr, hc0, ne_eq, not_true_eq_false, ↓reduceIte]
      set p := 21 + 2 * (Q + 2) + q
      have hne : p ≠ pAct ∧ p ≠ pBot ∧ p ≠ pTop ∧ p ≠ pLeft ∧ p ≠ pRight ∧
          p ≠ pSeenH ∧ p ≠ pB0 ∧ p ≠ pB1 ∧ p ≠ pB2 ∧
          ¬(7 ≤ p ∧ p < 10) ∧ ¬(10 ≤ p ∧ p < 13) ∧ ¬(13 ≤ p ∧ p < 18) ∧
          ¬(21 ≤ p ∧ p < 21 + (Q + 2)) ∧ ¬(21 + (Q + 2) ≤ p ∧ p < 21 + 2 * (Q + 2)) ∧
          (21 + 2 * (Q + 2) ≤ p ∧ p < 21 + 3 * (Q + 2)) := by
        simp only [p, pAct, pBot, pTop, pLeft, pRight, pSeenH, pB0, pB1, pB2]; omega
      simp only [hne.1, hne.2.1, hne.2.2.1, hne.2.2.2.1, hne.2.2.2.2.1, hne.2.2.2.2.2.1,
        hne.2.2.2.2.2.2.1, hne.2.2.2.2.2.2.2.1, hne.2.2.2.2.2.2.2.2.1, hne.2.2.2.2.2.2.2.2.2.1,
        hne.2.2.2.2.2.2.2.2.2.2.1, hne.2.2.2.2.2.2.2.2.2.2.2.1, hne.2.2.2.2.2.2.2.2.2.2.2.2.1,
        hne.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hne.2.2.2.2.2.2.2.2.2.2.2.2.2.2, and_self, ↓reduceIte]
      rw [show p - (21 + 2 * (Q + 2)) = q by omega]
    · intro k hk; dsimp only [π, pInit]; simp only [hr, hc0, ne_eq, not_true_eq_false, ↓reduceIte]
      set p := 21 + 3 * (Q + 2) + k
      have hne : p ≠ pAct ∧ p ≠ pBot ∧ p ≠ pTop ∧ p ≠ pLeft ∧ p ≠ pRight ∧
          p ≠ pSeenH ∧ p ≠ pB0 ∧ p ≠ pB1 ∧ p ≠ pB2 ∧
          ¬(7 ≤ p ∧ p < 10) ∧ ¬(10 ≤ p ∧ p < 13) ∧ ¬(13 ≤ p ∧ p < 18) ∧
          ¬(21 ≤ p ∧ p < 21 + (Q + 2)) ∧ ¬(21 + (Q + 2) ≤ p ∧ p < 21 + 2 * (Q + 2)) ∧
          ¬(21 + 2 * (Q + 2) ≤ p ∧ p < 21 + 3 * (Q + 2)) ∧
          (21 + 3 * (Q + 2) ≤ p ∧ p < 21 + 3 * (Q + 2) + (Rreg + 2)) := by
        simp only [p, pAct, pBot, pTop, pLeft, pRight, pSeenH, pB0, pB1, pB2]; omega
      simp only [hne.1, hne.2.1, hne.2.2.1, hne.2.2.2.1, hne.2.2.2.2.1, hne.2.2.2.2.2.1,
        hne.2.2.2.2.2.2.1, hne.2.2.2.2.2.2.2.1, hne.2.2.2.2.2.2.2.2.1, hne.2.2.2.2.2.2.2.2.2.1,
        hne.2.2.2.2.2.2.2.2.2.2.1, hne.2.2.2.2.2.2.2.2.2.2.2.1, hne.2.2.2.2.2.2.2.2.2.2.2.2.1,
        hne.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hne.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        hne.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2, and_self, ↓reduceIte]
      rw [show p - (21 + 3 * (Q + 2)) = k by omega]
  -- Exact H and V neighbors of a cell u in Z
  have hZ_H_eq : ∀ u v i j a b, u.1 % (ℓ + 3) = 0 → 1 ≤ u.1 / (ℓ + 3) →
      gridCoord H (u.1 / (ℓ + 3)) = (i, j) → a < 3 → b < 3 → i % 3 = a → j % 3 = b →
      R u v → IsZPred R π ℓ v → π v (pX (next3 a)) → π v (pY b) →
      gridCoord H (v.1 / (ℓ + 3)) = (i + 1, j) := by
    intro u v i j a b hur huc hij ha hb hux _ huv hvZ hvx _
    rcases (hIsZ_iff v).1 hvZ with ⟨hvr, hvc⟩
    have hvp := hPi_cell v hvr hvc
    have hvx' := (hvp.2.2.2.2.2.2.2.2.2.1 (next3 a) (Nat.mod_lt _ (by omega))).1 hvx
    unfold R gridR at huv; dsimp only at huv
    simp only [hur, hvr, ↓reduceIte] at huv
    rcases huv with hce | ⟨h0, _⟩ | ⟨_, _, hdir⟩
    · rw [← hce, hij] at hvx'; dsimp only at hvx'; unfold next3 at hvx'; omega
    · omega
    · rcases hdir with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [hij] at h1 h2; exact Prod.ext h1.symm h2.symm
      · rw [← h1, hij] at hvx'; dsimp only at hvx'; unfold next3 at hvx'; omega
  have hZ_V_eq : ∀ u v i j a b, u.1 % (ℓ + 3) = 0 → 1 ≤ u.1 / (ℓ + 3) →
      gridCoord H (u.1 / (ℓ + 3)) = (i, j) → a < 3 → b < 3 → i % 3 = a → j % 3 = b →
      R u v → IsZPred R π ℓ v → π v (pX a) → π v (pY (next3 b)) →
      gridCoord H (v.1 / (ℓ + 3)) = (i, j + 1) := by
    intro u v i j a b hur huc hij ha hb _ huy huv hvZ _ hvy
    rcases (hIsZ_iff v).1 hvZ with ⟨hvr, hvc⟩
    have hvp := hPi_cell v hvr hvc
    have hvy' := (hvp.2.2.2.2.2.2.2.2.2.2.1 (next3 b) (Nat.mod_lt _ (by omega))).1 hvy
    unfold R gridR at huv; dsimp only at huv
    simp only [hur, hvr, ↓reduceIte] at huv
    rcases huv with hce | ⟨h0, _⟩ | ⟨_, _, hdir⟩
    · rw [← hce, hij] at hvy'; dsimp only at hvy'; unfold next3 at hvy'; omega
    · omega
    · rcases hdir with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [← h2, hij] at hvy'; dsimp only at hvy'; unfold next3 at hvy'; omega
      · rw [hij] at h1 h2; exact Prod.ext h1.symm h2.symm
  -- Root world w0 := gridMk ℓ W H 0 0
  let w0 : Fin (gridN ℓ W H) := gridMk ℓ W H 0 0 (by omega) (by omega)
  have hw0_dm := gridMk_div_mod ℓ W H 0 0 (by omega) (by omega)
  have hCell_dm : ∀ i j (hi : i ≤ W) (hj : j ≤ H),
      (gridCell ℓ W H i j hi hj).1 / (ℓ + 3) = 1 + i * (H + 1) + j ∧
      (gridCell ℓ W H i j hi hj).1 % (ℓ + 3) = 0 ∧
      gridCoord H ((gridCell ℓ W H i j hi hj).1 / (ℓ + 3)) = (i, j) := by
    intro i j hi hj
    have hdm := gridMk_div_mod ℓ W H (1 + i * (H + 1) + j) 0 (by
      have h1 : (i + 1) * (H + 1) ≤ (W + 1) * (H + 1) := Nat.mul_le_mul_right _ (by omega)
      rw [Nat.add_mul, Nat.one_mul] at h1; omega) (by omega)
    refine ⟨hdm.1, hdm.2, ?_⟩
    change gridCoord H ((gridMk ℓ W H (1 + i * (H + 1) + j) 0 _ _).1 / (ℓ + 3)) = (i, j)
    rw [hdm.1]; exact gridCoord_of_cell H i j hj
  have hRoot_edge : ∀ i j (hi : i ≤ W) (hj : j ≤ H),
      R w0 (gridCell ℓ W H i j hi hj) ∧ IsZPred R π ℓ (gridCell ℓ W H i j hi hj) := by
    intro i j hi hj
    have hdm := hCell_dm i j hi hj
    refine ⟨?_, (hIsZ_iff _).2 ⟨hdm.2.1, by omega⟩⟩
    unfold R gridR; dsimp only; rw [hw0_dm.1, hw0_dm.2, hdm.1, hdm.2.1]
    simp only [↓reduceIte]; exact Or.inr (Or.inl ⟨trivial, by omega⟩)
  -- Verify ModalOfTMPred at w0
  have hMod : ModalOfTMPred R π ℓ M w0 := by
    refine ⟨?_, (hComp_iff w0).2 hw0_dm.2, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
    · dsimp only [π]; rw [hw0_dm.1, hw0_dm.2]; simp
    · -- B0 witness (0, 0)
      have hre := hRoot_edge 0 0 (by omega) (by omega)
      have hdm := hCell_dm 0 0 (by omega) (by omega)
      have hp := hPi_cell _ hdm.2.1 (by omega)
      dsimp only at hp; rw [hdm.2.2] at hp; dsimp only at hp
      exact ⟨gridCell ℓ W H 0 0 (by omega) (by omega), hre.1, hre.2,
        hp.2.2.2.2.2.2.1.2 ⟨rfl, rfl⟩,
        fun h => by have := hp.2.2.2.2.2.2.2.1.1 h; omega,
        fun h => by have := hp.2.2.2.2.2.2.2.2.1.1 h; omega⟩
    · -- B1 witness (1, 0)
      have hre := hRoot_edge 1 0 (by omega) (by omega)
      have hdm := hCell_dm 1 0 (by omega) (by omega)
      have hp := hPi_cell _ hdm.2.1 (by omega)
      dsimp only at hp; rw [hdm.2.2] at hp; dsimp only at hp
      exact ⟨gridCell ℓ W H 1 0 (by omega) (by omega), hre.1, hre.2,
        fun h => by have := hp.2.2.2.2.2.2.1.1 h; omega,
        hp.2.2.2.2.2.2.2.1.2 ⟨rfl, rfl⟩,
        fun h => by have := hp.2.2.2.2.2.2.2.2.1.1 h; omega⟩
    · -- B2 witness (0, 1)
      have hre := hRoot_edge 0 1 (by omega) (by omega)
      have hdm := hCell_dm 0 1 (by omega) (by omega)
      have hp := hPi_cell _ hdm.2.1 (by omega)
      dsimp only at hp; rw [hdm.2.2] at hp; dsimp only at hp
      exact ⟨gridCell ℓ W H 0 1 (by omega) (by omega), hre.1, hre.2,
        fun h => by have := hp.2.2.2.2.2.2.1.1 h; omega,
        fun h => by have := hp.2.2.2.2.2.2.2.1.1 h; omega,
        hp.2.2.2.2.2.2.2.2.1.2 ⟨rfl, rfl⟩⟩
    · -- Origin witness (0, 0)
      have hre := hRoot_edge 0 0 (by omega) (by omega)
      have hdm := hCell_dm 0 0 (by omega) (by omega)
      have hp := hPi_cell _ hdm.2.1 (by omega)
      dsimp only at hp; rw [hdm.2.2] at hp; dsimp only at hp
      exact ⟨gridCell ℓ W H 0 0 (by omega) (by omega), hre.1, hre.2,
        hp.1.2 ⟨by omega, by omega⟩, hp.2.1.2 rfl, hp.2.2.2.1.2 rfl,
        (hp.2.2.2.2.2.2.2.2.2.1 0 (by omega)).2 rfl, (hp.2.2.2.2.2.2.2.2.2.2.1 0 (by omega)).2 rfl⟩
    · -- ChiPred on every Z-world u
      intro u _ huZ
      rcases (hIsZ_iff u).1 huZ with ⟨hur, huc⟩
      obtain ⟨i, j, hij⟩ : ∃ i j, gridCoord H (u.1 / (ℓ + 3)) = (i, j) := ⟨_, _, rfl⟩
      obtain ⟨cfg, hcfg⟩ : ∃ cfg, runTM M j = cfg := ⟨_, rfl⟩
      obtain ⟨e, he⟩ : ∃ e, tmLookup M cfg.1 (cfg.2.2 cfg.2.1) = e := ⟨_, rfl⟩
      have hp := hPi_cell u hur huc
      dsimp only at hp; rw [hij] at hp; dsimp only at hp; rw [hcfg, he] at hp
      have hinv : cfg.1 ≤ Q ∧ (∀ k, cfg.2.2 k < 5) ∧ (∀ k, cfg.2.2 k = 1 ↔ k = 0) := by
        rw [← hcfg]; exact runTM_invariants hWF j
      have hpos_le : cfg.2.1 ≤ j := by rw [← hcfg]; exact runTM_pos_le M j
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · -- 1. Coords
        refine ⟨⟨⟨i % 3, Nat.mod_lt _ (by omega), (hp.2.2.2.2.2.2.2.2.2.1 _ (Nat.mod_lt _ (by omega))).2 rfl⟩,
          fun a ha b hb hab h1 h2 => hab (((hp.2.2.2.2.2.2.2.2.2.1 a ha).1 h1).symm.trans ((hp.2.2.2.2.2.2.2.2.2.1 b hb).1 h2))⟩,
          ⟨⟨j % 3, Nat.mod_lt _ (by omega), (hp.2.2.2.2.2.2.2.2.2.2.1 _ (Nat.mod_lt _ (by omega))).2 rfl⟩,
          fun a ha b hb hab h1 h2 => hab (((hp.2.2.2.2.2.2.2.2.2.2.1 a ha).1 h1).symm.trans ((hp.2.2.2.2.2.2.2.2.2.2.1 b hb).1 h2))⟩⟩
      · -- 2. Grid
        intro a ha b hb ⟨hact, hxa, hyb⟩
        rcases hp.1.1 hact with ⟨hiW, hjH⟩
        have hia : i % 3 = a := (hp.2.2.2.2.2.2.2.2.2.1 a ha).1 hxa
        have hjb : j % 3 = b := (hp.2.2.2.2.2.2.2.2.2.2.1 b hb).1 hyb
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · -- hasH: cell (i + 1, j)
          have hdm := hCell_dm (i + 1) j (by omega) (by omega)
          have hvp := hPi_cell _ hdm.2.1 (by omega)
          dsimp only at hvp; rw [hdm.2.2] at hvp; dsimp only at hvp
          refine ⟨gridCell ℓ W H (i + 1) j (by omega) (by omega), ?_, (hIsZ_iff _).2 ⟨hdm.2.1, by omega⟩,
            (hvp.2.2.2.2.2.2.2.2.2.1 (next3 a) (Nat.mod_lt _ (by omega))).2 (by unfold next3; omega),
            (hvp.2.2.2.2.2.2.2.2.2.2.1 b hb).2 hjb⟩
          unfold R gridR; dsimp only; rw [hdm.2.1, hdm.2.2, hij]; simp only [hur, ↓reduceIte]
          exact Or.inr (Or.inr ⟨huc, by omega, Or.inl ⟨trivial, trivial⟩⟩)
        · -- hasV: cell (i, j + 1)
          have hdm := hCell_dm i (j + 1) (by omega) (by omega)
          have hvp := hPi_cell _ hdm.2.1 (by omega)
          dsimp only at hvp; rw [hdm.2.2] at hvp; dsimp only at hvp
          refine ⟨gridCell ℓ W H i (j + 1) (by omega) (by omega), ?_, (hIsZ_iff _).2 ⟨hdm.2.1, by omega⟩,
            (hvp.2.2.2.2.2.2.2.2.2.1 a ha).2 hia,
            (hvp.2.2.2.2.2.2.2.2.2.2.1 (next3 b) (Nat.mod_lt _ (by omega))).2 (by unfold next3; omega)⟩
          unfold R gridR; dsimp only; rw [hdm.2.1, hdm.2.2, hij]; simp only [hur, ↓reduceIte]
          exact Or.inr (Or.inr ⟨huc, by omega, Or.inr ⟨trivial, trivial⟩⟩)
        · intro hr v huv ⟨hvZ, hvx, hvy⟩
          have hc := hZ_H_eq u v i j a b hur huc hij ha hb hia hjb huv hvZ hvx hvy
          rcases (hIsZ_iff v).1 hvZ with ⟨hvr, hvc⟩
          have hvp := hPi_cell v hvr hvc; dsimp only at hvp; rw [hc] at hvp; dsimp only at hvp
          have hr' := hp.2.2.2.2.1.1 hr
          intro hactv; have := (hvp.1.1 hactv).1; omega
        · intro hnr v huv ⟨hvZ, hvx, hvy⟩
          have hc := hZ_H_eq u v i j a b hur huc hij ha hb hia hjb huv hvZ hvx hvy
          rcases (hIsZ_iff v).1 hvZ with ⟨hvr, hvc⟩
          have hvp := hPi_cell v hvr hvc; dsimp only at hvp; rw [hc] at hvp; dsimp only at hvp
          have hnr' : i ≠ W - 1 := fun h => hnr (hp.2.2.2.2.1.2 h)
          exact hvp.1.2 ⟨by omega, by omega⟩
        · intro ht v huv ⟨hvZ, hvx, hvy⟩
          have hc := hZ_V_eq u v i j a b hur huc hij ha hb hia hjb huv hvZ hvx hvy
          rcases (hIsZ_iff v).1 hvZ with ⟨hvr, hvc⟩
          have hvp := hPi_cell v hvr hvc; dsimp only at hvp; rw [hc] at hvp; dsimp only at hvp
          have ht' := hp.2.2.1.1 ht
          intro hactv; have := (hvp.1.1 hactv).2; omega
        · intro hnt v huv ⟨hvZ, hvx, hvy⟩
          have hc := hZ_V_eq u v i j a b hur huc hij ha hb hia hjb huv hvZ hvx hvy
          rcases (hIsZ_iff v).1 hvZ with ⟨hvr, hvc⟩
          have hvp := hPi_cell v hvr hvc; dsimp only at hvp; rw [hc] at hvp; dsimp only at hvp
          have hnt' : j ≠ tStar := fun h => hnt (hp.2.2.1.2 h)
          exact hvp.1.2 ⟨by omega, by omega⟩
        · intro _
          refine ⟨fun hr v huv ⟨hvZ, hvx, hvy⟩ => ?_, fun hnr v huv ⟨hvZ, hvx, hvy⟩ => ?_⟩
          · have hc := hZ_V_eq u v i j a b hur huc hij ha hb hia hjb huv hvZ hvx hvy
            rcases (hIsZ_iff v).1 hvZ with ⟨hvr, hvc⟩
            have hvp := hPi_cell v hvr hvc; dsimp only at hvp; rw [hc] at hvp; dsimp only at hvp
            exact hvp.2.2.2.2.1.2 (hp.2.2.2.2.1.1 hr)
          · have hc := hZ_V_eq u v i j a b hur huc hij ha hb hia hjb huv hvZ hvx hvy
            rcases (hIsZ_iff v).1 hvZ with ⟨hvr, hvc⟩
            have hvp := hPi_cell v hvr hvc; dsimp only at hvp; rw [hc] at hvp; dsimp only at hvp
            intro hrv; exact hnr (hp.2.2.2.2.1.2 (hvp.2.2.2.2.1.1 hrv))
        · intro _
          refine ⟨fun ht v huv ⟨hvZ, hvx, hvy⟩ => ?_, fun hnt v huv ⟨hvZ, hvx, hvy⟩ => ?_⟩
          · have hc := hZ_H_eq u v i j a b hur huc hij ha hb hia hjb huv hvZ hvx hvy
            rcases (hIsZ_iff v).1 hvZ with ⟨hvr, hvc⟩
            have hvp := hPi_cell v hvr hvc; dsimp only at hvp; rw [hc] at hvp; dsimp only at hvp
            exact hvp.2.2.1.2 (hp.2.2.1.1 ht)
          · have hc := hZ_H_eq u v i j a b hur huc hij ha hb hia hjb huv hvZ hvx hvy
            rcases (hIsZ_iff v).1 hvZ with ⟨hvr, hvc⟩
            have hvp := hPi_cell v hvr hvc; dsimp only at hvp; rw [hc] at hvp; dsimp only at hvp
            intro htv; exact hnt (hp.2.2.1.2 (hvp.2.2.1.1 htv))
        · rintro ⟨hbot, _⟩ v huv ⟨hvZ, hvx, hvy⟩
          have hc := hZ_H_eq u v i j a b hur huc hij ha hb hia hjb huv hvZ hvx hvy
          rcases (hIsZ_iff v).1 hvZ with ⟨hvr, hvc⟩
          have hvp := hPi_cell v hvr hvc; dsimp only at hvp; rw [hc] at hvp; dsimp only at hvp
          exact hvp.2.1.2 (hp.2.1.1 hbot)
        · intro _ v huv ⟨hvZ, hvx, hvy⟩
          have hc := hZ_H_eq u v i j a b hur huc hij ha hb hia hjb huv hvZ hvx hvy
          rcases (hIsZ_iff v).1 hvZ with ⟨hvr, hvc⟩
          have hvp := hPi_cell v hvr hvc; dsimp only at hvp; rw [hc] at hvp; dsimp only at hvp
          intro hlv; have := hvp.2.2.2.1.1 hlv; omega
        · rintro ⟨hl, _⟩ v huv ⟨hvZ, hvx, hvy⟩
          have hc := hZ_V_eq u v i j a b hur huc hij ha hb hia hjb huv hvZ hvx hvy
          rcases (hIsZ_iff v).1 hvZ with ⟨hvr, hvc⟩
          have hvp := hPi_cell v hvr hvc; dsimp only at hvp; rw [hc] at hvp; dsimp only at hvp
          exact hvp.2.2.2.1.2 (hp.2.2.2.1.1 hl)
      · -- 3. Domains
        intro hact
        rcases hp.1.1 hact with ⟨_, hjH⟩
        have hhd_lt : (if i = cfg.2.1 then cfg.1 else Q + 1) < Q + 2 := by
          split_ifs; · have := hinv.1; omega
          · omega
        have hgoR_lt : (if j < tStar ∧ e.2.2 = true ∧ i = cfg.2.1 + 1 then e.1 else Q + 1) < Q + 2 := by
          split_ifs with hc
          · have hq : cfg.1 < Q := by rw [← hcfg]; exact htStar_lt j hc.1
            have he1 : e.1 ≤ Q := by rw [← he]; exact (hWF.2.2.2.1 cfg.1 hq _ (hinv.2.1 cfg.2.1)).1
            omega
          · omega
        have hgoL_lt : (if j < tStar ∧ e.2.2 = false ∧ i + 1 = cfg.2.1 then e.1 else Q + 1) < Q + 2 := by
          split_ifs with hc
          · have hq : cfg.1 < Q := by rw [← hcfg]; exact htStar_lt j hc.1
            have he1 : e.1 ≤ Q := by rw [← he]; exact (hWF.2.2.2.1 cfg.1 hq _ (hinv.2.1 cfg.2.1)).1
            omega
          · omega
        refine ⟨⟨⟨cfg.2.2 i, hinv.2.1 i, (hp.2.2.2.2.2.2.2.2.2.2.2.1 _ (hinv.2.1 i)).2 rfl⟩,
            fun s1 hs1 s2 hs2 hne h1 h2 => hne (((hp.2.2.2.2.2.2.2.2.2.2.2.1 s1 hs1).1 h1).symm.trans ((hp.2.2.2.2.2.2.2.2.2.2.2.1 s2 hs2).1 h2))⟩,
          ⟨⟨_, hhd_lt, (hp.2.2.2.2.2.2.2.2.2.2.2.2.1 _ hhd_lt).2 rfl⟩,
            fun q1 hq1 q2 hq2 hne h1 h2 => hne (((hp.2.2.2.2.2.2.2.2.2.2.2.2.1 q1 hq1).1 h1).symm.trans ((hp.2.2.2.2.2.2.2.2.2.2.2.2.1 q2 hq2).1 h2))⟩,
          ⟨⟨_, hgoR_lt, (hp.2.2.2.2.2.2.2.2.2.2.2.2.2.1 _ hgoR_lt).2 rfl⟩,
            fun q1 hq1 q2 hq2 hne h1 h2 => hne (((hp.2.2.2.2.2.2.2.2.2.2.2.2.2.1 q1 hq1).1 h1).symm.trans ((hp.2.2.2.2.2.2.2.2.2.2.2.2.2.1 q2 hq2).1 h2))⟩,
          ⟨⟨_, hgoL_lt, (hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 _ hgoL_lt).2 rfl⟩,
            fun q1 hq1 q2 hq2 hne h1 h2 => hne (((hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 q1 hq1).1 h1).symm.trans ((hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 q2 hq2).1 h2))⟩,
          fun _ => ⟨⟨min i (Rreg + 1), by omega, (hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 _ (by omega)).2 rfl⟩,
            fun k1 hk1 k2 hk2 hne h1 h2 => hne (((hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 k1 hk1).1 h1).symm.trans ((hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 k2 hk2).1 h2))⟩⟩
      · -- 4. Init
        rintro ⟨_, hbot⟩
        have hj0 : j = 0 := hp.2.1.1 hbot
        have hcfg0 : cfg = (0, 0, initTape Rreg) := by rw [← hcfg, hj0]; rfl
        refine ⟨fun hl => ?_, fun hnl => ?_, fun hi0 => ?_, fun k hk hik => ?_, fun hiR => ?_, fun a ha b hb ⟨_, hxa, hyb⟩ => ?_⟩
        · have hi0 : i = 0 := hp.2.2.2.1.1 hl
          exact ⟨(hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 0 (by omega)).2 (by omega),
                 (hp.2.2.2.2.2.2.2.2.2.2.2.2.1 0 (by omega)).2 (by rw [hcfg0]; simp [hi0])⟩
        · have hi0 : i ≠ 0 := fun h => hnl (hp.2.2.2.1.2 h)
          exact (hp.2.2.2.2.2.2.2.2.2.2.2.2.1 (Q + 1) (by omega)).2 (by rw [hcfg0]; simp [hi0])
        · have hi_eq : i = 0 := by have := (hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 0 (by omega)).1 hi0; omega
          exact (hp.2.2.2.2.2.2.2.2.2.2.2.1 1 (by omega)).2 (by rw [hcfg0]; simp [initTape, hi_eq])
        · have hi_eq : i = k + 1 := by have := (hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 (k + 1) (by omega)).1 hik; omega
          exact (hp.2.2.2.2.2.2.2.2.2.2.2.1 2 (by omega)).2 (by rw [hcfg0]; simp only [initTape]; split_ifs <;> omega)
        · have hi_ge : Rreg + 1 ≤ i := by have := (hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 (Rreg + 1) (by omega)).1 hiR; omega
          exact (hp.2.2.2.2.2.2.2.2.2.2.2.1 0 (by omega)).2 (by rw [hcfg0]; simp only [initTape]; split_ifs <;> omega)
        · have hia := (hp.2.2.2.2.2.2.2.2.2.1 a ha).1 hxa
          have hjb := (hp.2.2.2.2.2.2.2.2.2.2.1 b hb).1 hyb
          refine ⟨fun k hk hik v huv ⟨hvZ, hvx, hvy⟩ => ?_, fun hiR v huv ⟨hvZ, hvx, hvy⟩ => ?_⟩
          · have hc := hZ_H_eq u v i j a b hur huc hij ha hb hia hjb huv hvZ hvx hvy
            rcases (hIsZ_iff v).1 hvZ with ⟨hvr, hvc⟩
            have hvp := hPi_cell v hvr hvc; dsimp only at hvp; rw [hc] at hvp; dsimp only at hvp
            have hmin := (hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 k (by omega)).1 hik
            exact (hvp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 (k + 1) (by omega)).2 (by omega)
          · have hc := hZ_H_eq u v i j a b hur huc hij ha hb hia hjb huv hvZ hvx hvy
            rcases (hIsZ_iff v).1 hvZ with ⟨hvr, hvc⟩
            have hvp := hPi_cell v hvr hvc; dsimp only at hvp; rw [hc] at hvp; dsimp only at hvp
            have hmin := (hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 (Rreg + 1) (by omega)).1 hiR
            exact (hvp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 (Rreg + 1) (by omega)).2 (by omega)
      · -- 5. HorizTM
        intro hact
        rcases hp.1.1 hact with ⟨hiW, hjH⟩
        refine ⟨fun hl => ?_, fun hr => ?_, fun hnt => ?_, fun q hq s hs => ?_, fun a ha b hb ⟨_, hxa, hyb⟩ => ?_⟩
        · have hi0 := hp.2.2.2.1.1 hl
          exact (hp.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (Q + 1) (by omega)).2 (by simp [hi0])
        · have hiR := hp.2.2.2.2.1.1 hr
          exact (hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (Q + 1) (by omega)).2 (by
            have : ¬ (j < tStar ∧ e.2.2 = false ∧ i + 1 = cfg.2.1) := by omega
            simp [this])
        · intro hhdQ
          have hnt' : j ≠ tStar := fun h => hnt (hp.2.2.1.2 h)
          have hqlt : cfg.1 < Q := by rw [← hcfg]; exact htStar_lt j (by omega)
          have heq := (hp.2.2.2.2.2.2.2.2.2.2.2.2.1 Q (by omega)).1 hhdQ
          split_ifs at heq <;> omega
        · dsimp only
          split_ifs with hmr
          · intro hr ⟨hhd, _⟩
            have hiR := hp.2.2.2.2.1.1 hr
            have heq := (hp.2.2.2.2.2.2.2.2.2.2.2.2.1 q (by omega)).1 hhd
            split_ifs at heq <;> omega
          · intro hl ⟨hhd, hsym⟩
            have hi0 := hp.2.2.2.1.1 hl
            have hsym_eq := (hp.2.2.2.2.2.2.2.2.2.2.2.1 s hs).1 hsym
            have h1 : cfg.2.2 0 = 1 := (hinv.2.2 0).2 rfl
            rw [hi0] at hsym_eq
            have hs1 : s = 1 := by omega
            subst hs1
            have hsent := (hWF.2.2.2.2.1 q hq).2
            rw [hsent] at hmr; exact hmr rfl
        · have hia := (hp.2.2.2.2.2.2.2.2.2.1 a ha).1 hxa
          have hjb := (hp.2.2.2.2.2.2.2.2.2.2.1 b hb).1 hyb
          refine ⟨fun hQor v huv ⟨hvZ, hvx, hvy⟩ => ?_, fun hdia => ?_, fun q hq s hs => ?_⟩
          · have hc := hZ_H_eq u v i j a b hur huc hij ha hb hia hjb huv hvZ hvx hvy
            rcases (hIsZ_iff v).1 hvZ with ⟨hvr, hvc⟩
            have hvp := hPi_cell v hvr hvc; dsimp only at hvp; rw [hc] at hvp; dsimp only at hvp; rw [hcfg, he] at hvp
            refine (hvp.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (Q + 1) (by omega)).2 ?_
            have hnot : ¬ (j < tStar ∧ e.2.2 = true ∧ i + 1 = cfg.2.1 + 1) := by
              rintro ⟨hjlt, _, hipos⟩
              have hqlt : cfg.1 < Q := by rw [← hcfg]; exact htStar_lt j hjlt
              have hi_eq : i = cfg.2.1 := by omega
              rcases hQor with hQ | hQ1
              · have := (hp.2.2.2.2.2.2.2.2.2.2.2.2.1 Q (by omega)).1 hQ; rw [ite_eq_left hi_eq] at this; omega
              · have := (hp.2.2.2.2.2.2.2.2.2.2.2.2.1 (Q + 1) (by omega)).1 hQ1; rw [ite_eq_left hi_eq] at this; omega
            rw [ite_eq_right hnot]
          · rcases hdia with ⟨v, huv, hvZ, ⟨hvx, hvy⟩, hQor⟩
            have hc := hZ_H_eq u v i j a b hur huc hij ha hb hia hjb huv hvZ hvx hvy
            rcases (hIsZ_iff v).1 hvZ with ⟨hvr, hvc⟩
            have hvp := hPi_cell v hvr hvc; dsimp only at hvp; rw [hc] at hvp; dsimp only at hvp; rw [hcfg, he] at hvp
            refine (hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (Q + 1) (by omega)).2 ?_
            have hnot : ¬ (j < tStar ∧ e.2.2 = false ∧ i + 1 = cfg.2.1) := by
              rintro ⟨hjlt, _, hipos⟩
              have hqlt : cfg.1 < Q := by rw [← hcfg]; exact htStar_lt j hjlt
              rcases hQor with hQ | hQ1
              · have := (hvp.2.2.2.2.2.2.2.2.2.2.2.2.1 Q (by omega)).1 hQ; rw [ite_eq_left hipos] at this; omega
              · have := (hvp.2.2.2.2.2.2.2.2.2.2.2.2.1 (Q + 1) (by omega)).1 hQ1; rw [ite_eq_left hipos] at this; omega
            simp [hnot]
          · dsimp only
            split_ifs with hmr
            · constructor
              · rintro ⟨hhd, hsym⟩ v huv ⟨hvZ, hvx, hvy⟩
                have hc := hZ_H_eq u v i j a b hur huc hij ha hb hia hjb huv hvZ hvx hvy
                rcases (hIsZ_iff v).1 hvZ with ⟨hvr, hvc⟩
                have hvp := hPi_cell v hvr hvc; dsimp only at hvp; rw [hc] at hvp; dsimp only at hvp; rw [hcfg, he] at hvp
                have hhd' := (hp.2.2.2.2.2.2.2.2.2.2.2.2.1 q (by omega)).1 hhd
                have hsym' := (hp.2.2.2.2.2.2.2.2.2.2.2.1 s hs).1 hsym
                have hi_eq : i = cfg.2.1 := by by_contra hne; rw [ite_eq_right hne] at hhd'; omega
                have hq_eq : cfg.1 = q := by rwa [ite_eq_left hi_eq] at hhd'
                have hs_eq : cfg.2.2 cfg.2.1 = s := by rwa [← hi_eq]
                have he_eq : e = tmLookup M q s := by rw [← he, hq_eq, hs_eq]
                have hjlt : j < tStar := by
                  by_contra hge
                  have hjeq : j = tStar := by omega
                  have : cfg.1 = Q := by rw [← hcfg, hjeq]; exact htStar_halt
                  omega
                have he1_lt : (tmLookup M q s).1 < Q + 2 := by have := (hWF.2.2.2.1 q hq s hs).1; omega
                refine (hvp.2.2.2.2.2.2.2.2.2.2.2.2.2.1 _ he1_lt).2 ?_
                have hcond : j < tStar ∧ e.2.2 = true ∧ i + 1 = cfg.2.1 + 1 := ⟨hjlt, by rw [he_eq]; exact hmr, by omega⟩
                rw [ite_eq_left hcond, he_eq]
              · rintro ⟨v, huv, hvZ, ⟨hvx, hvy⟩, hhd, hsym⟩
                have hc := hZ_H_eq u v i j a b hur huc hij ha hb hia hjb huv hvZ hvx hvy
                rcases (hIsZ_iff v).1 hvZ with ⟨hvr, hvc⟩
                have hvp := hPi_cell v hvr hvc; dsimp only at hvp; rw [hc] at hvp; dsimp only at hvp; rw [hcfg, he] at hvp
                have hhd' := (hvp.2.2.2.2.2.2.2.2.2.2.2.2.1 q (by omega)).1 hhd
                have hsym' := (hvp.2.2.2.2.2.2.2.2.2.2.2.1 s hs).1 hsym
                have hi_eq : i + 1 = cfg.2.1 := by by_contra hne; rw [ite_eq_right hne] at hhd'; omega
                have hq_eq : cfg.1 = q := by rwa [ite_eq_left hi_eq] at hhd'
                have hs_eq : cfg.2.2 cfg.2.1 = s := by rwa [← hi_eq]
                have he_eq : e = tmLookup M q s := by rw [← he, hq_eq, hs_eq]
                refine (hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (Q + 1) (by omega)).2 ?_
                have hnot : ¬ (j < tStar ∧ e.2.2 = false ∧ i + 1 = cfg.2.1) := by
                  rintro ⟨_, hmf, _⟩; rw [he_eq, hmr] at hmf; cases hmf
                simp [hnot]
            · have hmf : (tmLookup M q s).2.2 = false := by cases h : (tmLookup M q s).2.2 <;> simp_all
              constructor
              · rintro ⟨hhd, hsym⟩ v huv ⟨hvZ, hvx, hvy⟩
                have hc := hZ_H_eq u v i j a b hur huc hij ha hb hia hjb huv hvZ hvx hvy
                rcases (hIsZ_iff v).1 hvZ with ⟨hvr, hvc⟩
                have hvp := hPi_cell v hvr hvc; dsimp only at hvp; rw [hc] at hvp; dsimp only at hvp; rw [hcfg, he] at hvp
                have hhd' := (hp.2.2.2.2.2.2.2.2.2.2.2.2.1 q (by omega)).1 hhd
                have hsym' := (hp.2.2.2.2.2.2.2.2.2.2.2.1 s hs).1 hsym
                have hi_eq : i = cfg.2.1 := by by_contra hne; rw [ite_eq_right hne] at hhd'; omega
                have hq_eq : cfg.1 = q := by rwa [ite_eq_left hi_eq] at hhd'
                have hs_eq : cfg.2.2 cfg.2.1 = s := by rwa [← hi_eq]
                have he_eq : e = tmLookup M q s := by rw [← he, hq_eq, hs_eq]
                refine (hvp.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (Q + 1) (by omega)).2 ?_
                have hnot : ¬ (j < tStar ∧ e.2.2 = true ∧ i + 1 = cfg.2.1 + 1) := by
                  rintro ⟨_, hmt, _⟩; rw [he_eq, hmf] at hmt; cases hmt
                rw [ite_eq_right hnot]
              · rintro ⟨v, huv, hvZ, ⟨hvx, hvy⟩, hhd, hsym⟩
                have hc := hZ_H_eq u v i j a b hur huc hij ha hb hia hjb huv hvZ hvx hvy
                rcases (hIsZ_iff v).1 hvZ with ⟨hvr, hvc⟩
                have hvp := hPi_cell v hvr hvc; dsimp only at hvp; rw [hc] at hvp; dsimp only at hvp; rw [hcfg, he] at hvp
                have hhd' := (hvp.2.2.2.2.2.2.2.2.2.2.2.2.1 q (by omega)).1 hhd
                have hsym' := (hvp.2.2.2.2.2.2.2.2.2.2.2.1 s hs).1 hsym
                have hi_eq : i + 1 = cfg.2.1 := by by_contra hne; rw [ite_eq_right hne] at hhd'; omega
                have hq_eq : cfg.1 = q := by rwa [ite_eq_left hi_eq] at hhd'
                have hs_eq : cfg.2.2 cfg.2.1 = s := by rwa [← hi_eq]
                have he_eq : e = tmLookup M q s := by rw [← he, hq_eq, hs_eq]
                have hjlt : j < tStar := by
                  by_contra hge
                  have hjeq : j = tStar := by omega
                  have : cfg.1 = Q := by rw [← hcfg, hjeq]; exact htStar_halt
                  omega
                have he1_lt : (tmLookup M q s).1 < Q + 2 := by have := (hWF.2.2.2.1 q hq s hs).1; omega
                refine (hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 _ he1_lt).2 ?_
                have hcond : j < tStar ∧ e.2.2 = false ∧ i + 1 = cfg.2.1 := ⟨hjlt, by rw [he_eq]; exact hmf, hi_eq⟩
                rw [ite_eq_left hcond, he_eq]
      · -- 6. VertHalt
        intro hact
        rcases hp.1.1 hact with ⟨hiW, hjH⟩
        refine ⟨fun a ha b hb ⟨hnt, hxa, hyb⟩ => ?_, fun ht => ?_⟩
        · have hia := (hp.2.2.2.2.2.2.2.2.2.1 a ha).1 hxa
          have hjb := (hp.2.2.2.2.2.2.2.2.2.2.1 b hb).1 hyb
          have hjlt : j < tStar := by have : j ≠ tStar := fun h => hnt (hp.2.2.1.2 h); omega
          have hqlt : cfg.1 < Q := by rw [← hcfg]; exact htStar_lt j hjlt
          have hstep_eq : runTM M (j + 1) = (e.1, if e.2.2 then cfg.2.1 + 1 else cfg.2.1 - 1,
              fun k => if k = cfg.2.1 then e.2.1 else cfg.2.2 k) := by
            change stepTM M (runTM M j) = _
            rw [hcfg]; unfold stepTM; dsimp only
            have hnge : ¬ (cfg.1 ≥ M.2.1) := by omega
            rw [ite_eq_right hnge, he]
          have hpos_of_left : e.2.2 = false → 0 < cfg.2.1 := by
            intro hmf
            by_contra h0
            have hz : cfg.2.1 = 0 := by omega
            have hs1 : cfg.2.2 cfg.2.1 = 1 := (hinv.2.2 _).2 hz
            have hsent := (hWF.2.2.2.2.1 cfg.1 hqlt).2
            rw [← he, hs1, hsent] at hmf; cases hmf
          refine ⟨fun s hs ⟨hnohd, hsym⟩ v huv ⟨hvZ, hvx, hvy⟩ => ?_,
                  fun q hq s hs ⟨hhd, hsym⟩ v huv ⟨hvZ, hvx, hvy⟩ => ?_,
                  fun q' hq' => ⟨fun ⟨hgoR, hgoL⟩ v huv ⟨hvZ, hvx, hvy⟩ => ?_,
                                 fun ⟨hgoL, hgoR⟩ v huv ⟨hvZ, hvx, hvy⟩ => ?_⟩,
                  fun ⟨hgoR, hgoL⟩ v huv ⟨hvZ, hvx, hvy⟩ => ?_⟩
          · have hc := hZ_V_eq u v i j a b hur huc hij ha hb hia hjb huv hvZ hvx hvy
            rcases (hIsZ_iff v).1 hvZ with ⟨hvr, hvc⟩
            have hvp := hPi_cell v hvr hvc; dsimp only at hvp; rw [hc] at hvp; dsimp only at hvp
            have hhd' := (hp.2.2.2.2.2.2.2.2.2.2.2.2.1 (Q + 1) (by omega)).1 hnohd
            have hsym' := (hp.2.2.2.2.2.2.2.2.2.2.2.1 s hs).1 hsym
            have hne : i ≠ cfg.2.1 := by intro heq; rw [ite_eq_left heq] at hhd'; omega
            refine (hvp.2.2.2.2.2.2.2.2.2.2.2.1 s hs).2 ?_
            rw [hstep_eq]; simp [hne, hsym']
          · have hc := hZ_V_eq u v i j a b hur huc hij ha hb hia hjb huv hvZ hvx hvy
            rcases (hIsZ_iff v).1 hvZ with ⟨hvr, hvc⟩
            have hvp := hPi_cell v hvr hvc; dsimp only at hvp; rw [hc] at hvp; dsimp only at hvp
            have hhd' := (hp.2.2.2.2.2.2.2.2.2.2.2.2.1 q (by omega)).1 hhd
            have hsym' := (hp.2.2.2.2.2.2.2.2.2.2.2.1 s hs).1 hsym
            have hi_eq : i = cfg.2.1 := by by_contra hne; rw [ite_eq_right hne] at hhd'; omega
            have hq_eq : cfg.1 = q := by rwa [ite_eq_left hi_eq] at hhd'
            have hs_eq : cfg.2.2 cfg.2.1 = s := by rwa [← hi_eq]
            have he_eq : e = tmLookup M q s := by rw [← he, hq_eq, hs_eq]
            have hw_lt : (tmLookup M q s).2.1 < 5 := (hWF.2.2.2.1 q hq s hs).2
            refine (hvp.2.2.2.2.2.2.2.2.2.2.2.1 _ hw_lt).2 ?_
            rw [hstep_eq]; dsimp only; rw [ite_eq_left hi_eq, he_eq]
          · have hc := hZ_V_eq u v i j a b hur huc hij ha hb hia hjb huv hvZ hvx hvy
            rcases (hIsZ_iff v).1 hvZ with ⟨hvr, hvc⟩
            have hvp := hPi_cell v hvr hvc; dsimp only at hvp; rw [hc] at hvp; dsimp only at hvp
            have hR' := (hp.2.2.2.2.2.2.2.2.2.2.2.2.2.1 q' (by omega)).1 hgoR
            have hcond : j < tStar ∧ e.2.2 = true ∧ i = cfg.2.1 + 1 := by
              by_contra hnot; rw [ite_eq_right hnot] at hR'; omega
            have he1 : e.1 = q' := by rwa [ite_eq_left hcond] at hR'
            refine (hvp.2.2.2.2.2.2.2.2.2.2.2.2.1 q' (by omega)).2 ?_
            rw [hstep_eq]; dsimp only; rw [ite_eq_left hcond.2.1, ite_eq_left hcond.2.2, he1]
          · have hc := hZ_V_eq u v i j a b hur huc hij ha hb hia hjb huv hvZ hvx hvy
            rcases (hIsZ_iff v).1 hvZ with ⟨hvr, hvc⟩
            have hvp := hPi_cell v hvr hvc; dsimp only at hvp; rw [hc] at hvp; dsimp only at hvp
            have hL' := (hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 q' (by omega)).1 hgoL
            have hcond : j < tStar ∧ e.2.2 = false ∧ i + 1 = cfg.2.1 := by
              by_contra hnot; rw [ite_eq_right hnot] at hL'; omega
            have he1 : e.1 = q' := by rwa [ite_eq_left hcond] at hL'
            have hi_eq : i = cfg.2.1 - 1 := by omega
            refine (hvp.2.2.2.2.2.2.2.2.2.2.2.2.1 q' (by omega)).2 ?_
            rw [hstep_eq]; dsimp only; simp only [hcond.2.1, Bool.false_eq_true, ↓reduceIte]; rw [ite_eq_left hi_eq, he1]
          · have hc := hZ_V_eq u v i j a b hur huc hij ha hb hia hjb huv hvZ hvx hvy
            rcases (hIsZ_iff v).1 hvZ with ⟨hvr, hvc⟩
            have hvp := hPi_cell v hvr hvc; dsimp only at hvp; rw [hc] at hvp; dsimp only at hvp
            have hR' := (hp.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (Q + 1) (by omega)).1 hgoR
            have hL' := (hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (Q + 1) (by omega)).1 hgoL
            have he1_le : e.1 ≤ Q := by rw [← he]; exact (hWF.2.2.2.1 cfg.1 hqlt _ (hinv.2.1 cfg.2.1)).1
            have hne : i ≠ (if e.2.2 then cfg.2.1 + 1 else cfg.2.1 - 1) := by
              cases hm : e.2.2 with
              | true =>
                  simp only [↓reduceIte]; intro hi_eq
                  have hcond : j < tStar ∧ e.2.2 = true ∧ i = cfg.2.1 + 1 := ⟨hjlt, hm, hi_eq⟩
                  rw [ite_eq_left hcond] at hR'; omega
              | false =>
                  have hpos0 := hpos_of_left hm
                  simp only [Bool.false_eq_true, ↓reduceIte]; intro hi_eq
                  have hcond : j < tStar ∧ e.2.2 = false ∧ i + 1 = cfg.2.1 := ⟨hjlt, hm, by omega⟩
                  rw [ite_eq_left hcond] at hL'; omega
            refine (hvp.2.2.2.2.2.2.2.2.2.2.2.2.1 (Q + 1) (by omega)).2 ?_
            rw [hstep_eq]; dsimp only; rw [ite_eq_right hne]
        · have hjT : j = tStar := hp.2.2.1.1 ht
          have hqT : cfg.1 = Q := by rw [← hcfg, hjT]; exact htStar_halt
          refine ⟨fun hl => ?_, fun hr => ?_, fun a ha b hb ⟨_, hxa, hyb⟩ => ?_⟩
          · have hi0 := hp.2.2.2.1.1 hl
            rw [hp.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2.2.2.2.1 Q (by omega)]
            simp only [hjT, true_and]
            constructor
            · intro hle; have hz : i = cfg.2.1 := by omega
              rw [ite_eq_left hz, hqT]
            · intro heq; by_cases hz : i = cfg.2.1
              · omega
              · rw [ite_eq_right hz] at heq; omega
          · have hiR := hp.2.2.2.2.1.1 hr
            exact hp.2.2.2.2.2.1.2 ⟨hjT, by omega⟩
          · have hia := (hp.2.2.2.2.2.2.2.2.2.1 a ha).1 hxa
            have hjb := (hp.2.2.2.2.2.2.2.2.2.2.1 b hb).1 hyb
            refine ⟨fun hs v huv ⟨hvZ, hvx, hvy⟩ => ?_, fun hns v huv ⟨hvZ, hvx, hvy⟩ => ?_⟩
            · have hc := hZ_H_eq u v i j a b hur huc hij ha hb hia hjb huv hvZ hvx hvy
              rcases (hIsZ_iff v).1 hvZ with ⟨hvr, hvc⟩
              have hvp := hPi_cell v hvr hvc; dsimp only at hvp; rw [hc] at hvp; dsimp only at hvp; rw [hcfg] at hvp
              have hle := (hp.2.2.2.2.2.1.1 hs).2
              exact hvp.2.2.2.2.2.1.2 ⟨hjT, Nat.le_succ_of_le hle⟩
            · have hc := hZ_H_eq u v i j a b hur huc hij ha hb hia hjb huv hvZ hvx hvy
              rcases (hIsZ_iff v).1 hvZ with ⟨hvr, hvc⟩
              have hlt : i < cfg.2.1 := by
                by_contra hge; exact hns (hp.2.2.2.2.2.1.2 ⟨hjT, by omega⟩)
              have hvp := hPi_cell v hvr hvc; dsimp only at hvp; rw [hc] at hvp; dsimp only at hvp; rw [hcfg] at hvp
              dsimp only
              rw [hvp.2.2.2.2.2.1, hvp.2.2.2.2.2.2.2.2.2.2.2.2.1 Q (by omega)]
              simp only [hjT, true_and]
              constructor
              · intro hle; have heq : i + 1 = cfg.2.1 := by omega
                rw [ite_eq_left heq, hqT]
              · intro heq; by_cases h1 : i + 1 = cfg.2.1
                · omega
                · rw [ite_eq_right h1] at heq; omega
  exact ⟨gridN ℓ W H, R, π, ModalOfTMPred R π ℓ M, w0, hFS,
    truthSet_of_evalTo (eval_modalOfTM π hAux M), hMod⟩

/-! Bridge to `ComputablePred.halting_problem 0` and final theorem `BR.solution`. -/

private theorem computablePred_comp {α β : Type*} [Primcodable α] [Primcodable β]
    {p : β → Prop} {f : α → β} (hp : ComputablePred p) (hf : Primrec f) :
    ComputablePred (fun a => p (f a)) := by
  rcases hp with ⟨inst, hcomp⟩
  let _ : DecidablePred p := inst
  let _ : DecidablePred (fun a => p (f a)) := fun a => inst (f a)
  exact ⟨inferInstance, hcomp.comp hf.to_comp⟩

private theorem code_halts_iff_tmHalts (c : Code) :
    TMHalts (compileRegToTM (compileCode c)) ↔ (c.eval 0).Dom := by
  rw [compileRegToTM_halts_iff (wf_compileCode c)]
  have hcorr := compileCode_correct c 0
  constructor
  · rintro ⟨rOut, hreg⟩
    rcases (hcorr rOut).1 hreg with ⟨y, hy, _⟩
    exact Part.dom_iff_mem.2 ⟨y, hy⟩
  · intro hdom
    rcases Part.dom_iff_mem.1 hdom with ⟨y, hy⟩
    exact ⟨initRegs y, (hcorr (initRegs y)).2 ⟨y, hy, rfl⟩⟩

private theorem tilesPlane_not_finMeta {D : Domino}
    (hℓ : 1 ≤ D.1) (hTile : TilesPlane D) : ¬ FinMeta (phiOfDomino D) := by
  intro hFM
  have hCompRed : Primrec fun c : Code => modalOfTM D.1 (compileRegToTM (compileCode c)) :=
    (primrec_modalOfTM D.1).comp (primrec_compileRegToTM.comp primrec_compileCode)
  have hDecCode : ComputablePred fun c : Code => (c.eval 0).Dom :=
    (computablePred_comp hFM hCompRed).of_eq fun c => by
      have hWF := wf_compileRegToTM (wf_compileCode c)
      rw [← code_halts_iff_tmHalts c]
      exact ⟨finSat_modalOfTM_sound hWF, finSat_modalOfTM_complete hℓ hTile hWF⟩
  exact ComputablePred.halting_problem 0 hDecCode

theorem main_undecidable : Boundless.Problems.Curated.FiniteModalMetaproblemUndecidable.Goal := by
  intro hDec
  have hRed : Primrec fun c : Code => phiOfDomino (tmToDomino (compileRegToTM (compileCode c))) :=
    primrec_phiOfDomino.comp (primrec_tmToDomino.comp (primrec_compileRegToTM.comp primrec_compileCode))
  have hDecCode : ComputablePred fun c : Code => (c.eval 0).Dom :=
    (computablePred_comp hDec hRed).of_eq fun c => by
      set M := compileRegToTM (compileCode c)
      have hWF : WFOneWayTM M := wf_compileRegToTM (wf_compileCode c)
      have hℓ : 1 ≤ (tmToDomino M).1 := numTiles_pos M
      rw [← code_halts_iff_tmHalts c]
      constructor
      · intro hFM
        exact Classical.byContradiction fun hNH =>
          tilesPlane_not_finMeta hℓ (not_halts_tilesPlane hWF hNH) hFM
      · intro hH
        rcases halts_not_tilesSquare hWF hH with ⟨K, hNo⟩
        exact not_tilesSquare_finMeta hℓ hNo
  exact ComputablePred.halting_problem 0 hDecCode

end CSFLOG0123Proof

theorem BR.solution : Boundless.Problems.Curated.FiniteModalMetaproblemUndecidable.Goal :=
  CSFLOG0123Proof.main_undecidable
