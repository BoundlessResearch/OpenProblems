/-
  Open Problem: SE1046 (Batch251)
  Title: Sublinear-Latency Fixed-Size Sliding Window Word-RAM Algorithms for All Deterministic Context-Free Languages
  Source: Moses Ganardi, Louis Jachiet, Markus Lohrey, and Thomas Schwentick,
          "Low-Latency Sliding Window Algorithms for Formal Languages",
          FSTTCS 2022 / arXiv:2209.14835v1, Section 5 (Open Problems).
-/

namespace DriveCurated.Batch251.SE1046

/-! ## Arithmetic helpers -/

def pow2 : Nat → Nat
  | 0 => 1
  | k + 1 => 2 * pow2 k

def powNat (base : Nat) : Nat → Nat
  | 0 => 1
  | k + 1 => base * powNat base k

private def bitLenFuel : Nat → Nat → Nat
  | 0, _ => 0
  | _, 0 => 0
  | fuel + 1, n + 1 => bitLenFuel fuel ((n + 1) / 2) + 1

/-- Binary length ceil(log2(n + 1)) via structural fuel recursion. -/
def bitLen (n : Nat) : Nat :=
  bitLenFuel (n + 1) n

/-! ## Deterministic Pushdown Automata (DPDA) and DCFL -/

/--
Deterministic pushdown automaton over `Fin alphaSize`.
At each step on a non-empty stack `(top :: rest)`, an ε-move takes precedence when defined;
otherwise at most one input-consuming transition is defined per symbol `a : Fin alphaSize`.
-/
structure DPDA (alphaSize : Nat) where
  statesSucc    : Nat
  stackSucc     : Nat
  accept        : Fin (statesSucc + 1) → Bool
  epsMove       : Fin (statesSucc + 1) → Fin (stackSucc + 1) →
                    Option (Fin (statesSucc + 1) × List (Fin (stackSucc + 1)))
  readMove      : Fin (statesSucc + 1) → Fin (stackSucc + 1) → Fin alphaSize →
                    Option (Fin (statesSucc + 1) × List (Fin (stackSucc + 1)))

def dpdaStep {alphaSize : Nat} (P : DPDA alphaSize)
    (cfg : Fin (P.statesSucc + 1) × List (Fin (P.stackSucc + 1)) × List (Fin alphaSize)) :
    Option (Fin (P.statesSucc + 1) × List (Fin (P.stackSucc + 1)) × List (Fin alphaSize)) :=
  let (q, stack, inp) := cfg
  match stack with
  | [] => none
  | top :: rest =>
    match P.epsMove q top with
    | some (q', pushSyms) => some (q', pushSyms ++ rest, inp)
    | none =>
      match inp with
      | [] => none
      | a :: inpRest =>
        match P.readMove q top a with
        | some (q', pushSyms) => some (q', pushSyms ++ rest, inpRest)
        | none => none

def dpdaRun {alphaSize : Nat} (P : DPDA alphaSize) :
    Nat → Fin (P.statesSucc + 1) × List (Fin (P.stackSucc + 1)) × List (Fin alphaSize) →
    Option (Fin (P.statesSucc + 1) × List (Fin (P.stackSucc + 1)) × List (Fin alphaSize))
  | 0, cfg => some cfg
  | steps + 1, cfg =>
    match dpdaStep P cfg with
    | none => none
    | some cfg' => dpdaRun P steps cfg'

def DPDAAccepts {alphaSize : Nat} (P : DPDA alphaSize) (w : List (Fin alphaSize)) : Prop :=
  ∃ steps qf stack,
    dpdaRun P steps (⟨0, Nat.zero_lt_succ P.statesSucc⟩, [⟨0, Nat.zero_lt_succ P.stackSucc⟩], w) =
      some (qf, stack, []) ∧
    P.accept qf = true

/-! ## Unit-Cost Word-RAM Machine Model -/

inductive RAMOp where
  | loadImm  (dst val : Nat)
  | copy     (dst src : Nat)
  | loadInd  (dst ptrReg : Nat)
  | storeInd (ptrReg src : Nat)
  | add      (dst r1 r2 : Nat)
  | sub      (dst r1 r2 : Nat)
  | mul      (dst r1 r2 : Nat)
  | div      (dst r1 r2 : Nat)
  | mod      (dst r1 r2 : Nat)
  | jlt      (r1 r2 target : Nat)
  | jeq      (r1 r2 target : Nat)
  | halt     (retReg : Nat)

abbrev RAMMem := Nat → Nat

def memSet (m : RAMMem) (addr val : Nat) : RAMMem :=
  fun k => if k == addr then val else m k

private def listGetD {α : Type} (xs : List α) (idx : Nat) (dft : α) : α :=
  match xs, idx with
  | [], _ => dft
  | x :: _, 0 => x
  | _ :: xs, n + 1 => listGetD xs n dft

def runRAM (code : List RAMOp) (wordMod : Nat) :
    Nat → Nat → RAMMem → Option (Bool × RAMMem)
  | 0, _, _ => none
  | steps + 1, pc, mem =>
    match listGetD code pc (.halt 0) with
    | .loadImm dst val =>
      runRAM code wordMod steps (pc + 1) (memSet mem dst (val % wordMod))
    | .copy dst src =>
      runRAM code wordMod steps (pc + 1) (memSet mem dst (mem src % wordMod))
    | .loadInd dst ptrReg =>
      runRAM code wordMod steps (pc + 1) (memSet mem dst (mem (mem ptrReg) % wordMod))
    | .storeInd ptrReg src =>
      runRAM code wordMod steps (pc + 1) (memSet mem (mem ptrReg) (mem src % wordMod))
    | .add dst r1 r2 =>
      runRAM code wordMod steps (pc + 1) (memSet mem dst ((mem r1 + mem r2) % wordMod))
    | .sub dst r1 r2 =>
      runRAM code wordMod steps (pc + 1) (memSet mem dst ((mem r1 - mem r2) % wordMod))
    | .mul dst r1 r2 =>
      runRAM code wordMod steps (pc + 1) (memSet mem dst ((mem r1 * mem r2) % wordMod))
    | .div dst r1 r2 =>
      let v := if mem r2 == 0 then 0 else mem r1 / mem r2
      runRAM code wordMod steps (pc + 1) (memSet mem dst (v % wordMod))
    | .mod dst r1 r2 =>
      let v := if mem r2 == 0 then 0 else mem r1 % mem r2
      runRAM code wordMod steps (pc + 1) (memSet mem dst (v % wordMod))
    | .jlt r1 r2 target =>
      let nextPC := if mem r1 < mem r2 then target else pc + 1
      runRAM code wordMod steps nextPC mem
    | .jeq r1 r2 target =>
      let nextPC := if mem r1 == mem r2 then target else pc + 1
      runRAM code wordMod steps nextPC mem
    | .halt retReg =>
      some (!(mem retReg == 0), mem)

/-! ## One-way fixed-size sliding window model (1F) -/

/-- A sliding-window Word-RAM algorithm consists of initialization, one-way shift update, and query routines. -/
structure WindowRAM where
  initCode   : List RAMOp
  updateCode : List RAMOp
  queryCode  : List RAMOp

def slideWindow {alphaSize : Nat} (win : List (Option (Fin alphaSize)))
    (a : Fin alphaSize) : List (Option (Fin alphaSize)) :=
  win.drop 1 ++ [some a]

def WindowInLang {alphaSize : Nat} (P : DPDA alphaSize)
    (win : List (Option (Fin alphaSize))) : Prop :=
  ∃ w : List (Fin alphaSize), win = w.map some ∧ DPDAAccepts P w

/--
Correctness of `A` on window size `n`, word size `b` bits, and worst-case latency bound `T`
across every finite sequence of interleaved `update a` (`some a`) and `query` (`none`) operations
starting from the blank initial window `□^n = List.replicate n none`.
-/
def ValidWindowTrace {alphaSize : Nat} (P : DPDA alphaSize) (A : WindowRAM)
    (b T : Nat) :
    List (Option (Fin alphaSize)) → List (Option (Fin alphaSize)) → RAMMem → Prop
  | [], _, _ => True
  | some a :: ops, win, mem =>
    ∃ steps ign mem',
      steps ≤ T ∧
      runRAM A.updateCode (pow2 b) steps 0 (memSet mem 0 (a.1 % pow2 b)) = some (ign, mem') ∧
      ValidWindowTrace P A b T ops (slideWindow win a) mem'
  | none :: ops, win, mem =>
    ∃ steps ans mem',
      steps ≤ T ∧
      runRAM A.queryCode (pow2 b) steps 0 mem = some (ans, mem') ∧
      (ans = true ↔ WindowInLang P win) ∧
      ValidWindowTrace P A b T ops win mem'

def OneWayFixedWindowValid {alphaSize : Nat} (n b T : Nat) (A : WindowRAM)
    (P : DPDA alphaSize) : Prop :=
  ∃ prepSteps ign m0,
    runRAM A.initCode (pow2 b) prepSteps 0 (memSet (fun _ => 0) 0 (n % pow2 b)) = some (ign, m0) ∧
    ∀ ops : List (Option (Fin alphaSize)),
      ValidWindowTrace P A b T ops (List.replicate n none) m0

/-! ## Open Problem Statement -/

/--
Open Problem of Ganardi, Jachiet, Lohrey, and Schwentick (FSTTCS 2022 / arXiv:2209.14835v1, Sec. 5):
For every deterministic context-free language L = L(P), does there exist a one-way fixed-size
sliding window algorithm in the unit-cost Word-RAM model with O(log n) word size and sublinear
worst-case latency O(n^{1 - ε}) for some ε > 0 (represented as T(n)^k ≤ C * n^{k-1} for k ≥ 2)?
-/
def DCFLSublinearSlidingWindowRAM : Prop :=
  ∀ (alphaSize : Nat) (P : DPDA alphaSize),
    ∃ (A : WindowRAM) (c n0 k C : Nat) (T : Nat → Nat),
      c ≥ 1 ∧ n0 ≥ 1 ∧ k ≥ 2 ∧ C ≥ 1 ∧
      (∀ n, n ≥ n0 →
        let b := c * (bitLen n + 1)
        alphaSize < pow2 b ∧
        OneWayFixedWindowValid n b (T n) A P ∧
        powNat (T n) k ≤ C * powNat n (k - 1))

/-! ## Non-vacuity and sanity theorems -/

private def allStringsDPDA (alphaSize : Nat) : DPDA alphaSize where
  statesSucc := 0
  stackSucc  := 0
  accept     := fun _ => true
  epsMove    := fun _ _ => none
  readMove   := fun q top _ => some (q, [top])

private theorem dpdaRun_allStrings_step {alphaSize : Nat} (a : Fin alphaSize)
    (w : List (Fin alphaSize)) :
    dpdaRun (allStringsDPDA alphaSize) 1
      (⟨0, by omega⟩, [⟨0, by omega⟩], a :: w) =
    some (⟨0, by omega⟩, [⟨0, by omega⟩], w) := by
  rfl

private theorem allStringsDPDA_accepts_all {alphaSize : Nat} (w : List (Fin alphaSize)) :
    DPDAAccepts (allStringsDPDA alphaSize) w := by
  induction w with
  | nil =>
    exact ⟨0, ⟨0, by omega⟩, [⟨0, by omega⟩], rfl, rfl⟩
  | cons a w ih =>
    let ⟨steps, qf, st, hrun, hacc⟩ := ih
    refine ⟨steps + 1, qf, st, ?_, hacc⟩
    dsimp [dpdaRun, dpdaStep, allStringsDPDA]
    exact hrun

private def allStringsRAM : WindowRAM where
  initCode := [
    .copy 2 0,
    .loadImm 1 0,
    .loadImm 3 1,
    .halt 0
  ]
  updateCode := [
    .jlt 1 2 2,
    .halt 0,
    .add 1 1 3,
    .halt 0
  ]
  queryCode := [
    .jlt 1 2 3,
    .loadImm 4 1,
    .halt 4,
    .loadImm 4 0,
    .halt 4
  ]

private theorem n_lt_pow2_bitLenFuel : ∀ fuel n, n < pow2 fuel → n < pow2 (bitLenFuel fuel n) := by
  intro fuel
  induction fuel with
  | zero =>
    intro n hn
    dsimp [bitLenFuel, pow2]
    dsimp [pow2] at hn
    omega
  | succ fuel ih =>
    intro n hn
    cases n with
    | zero =>
      dsimp [bitLenFuel, pow2]
      omega
    | succ n =>
      dsimp [bitLenFuel, pow2]
      have hdiv : (n + 1) / 2 < pow2 fuel := by
        dsimp [pow2] at hn
        omega
      have ih1 := ih ((n + 1) / 2) hdiv
      omega

private theorem n_lt_pow2_succ (n : Nat) : n < pow2 (n + 1) := by
  induction n with
  | zero => decide
  | succ n ih =>
    change n + 1 < 2 * pow2 (n + 1)
    omega

private theorem n_lt_pow2_bitLen (n : Nat) : n < pow2 (bitLen n) :=
  n_lt_pow2_bitLenFuel (n + 1) n (n_lt_pow2_succ n)

private theorem pow2_mono {a b : Nat} (h : a ≤ b) : pow2 a ≤ pow2 b := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih =>
    dsimp [pow2]
    omega

private theorem list_drop_replicate_add {α : Type} (d : Nat) (x : α) (ys : List α) :
    (List.replicate (d + 1) x ++ ys).drop 1 = List.replicate d x ++ ys := by
  rfl

private theorem list_replicate_map_some_no_none {α : Type} (d : Nat) (vals w : List α) :
    List.replicate (d + 1) none ++ vals.map some ≠ w.map some := by
  intro h
  cases w with
  | nil =>
    cases h
  | cons a ws =>
    dsimp [List.replicate, List.map] at h
    cases h

private theorem trace_allStringsRAM {alphaSize : Nat} (n b : Nat) (hn : 1 ≤ n)
    (hn_lt : n < pow2 b) (ops : List (Option (Fin alphaSize))) :
    ∀ (vals : List (Fin alphaSize)) (mem : RAMMem),
      vals.length ≤ n →
      mem 1 = vals.length →
      mem 2 = n →
      mem 3 = 1 →
      ValidWindowTrace (allStringsDPDA alphaSize) allStringsRAM b 4 ops
        (List.replicate (n - vals.length) none ++ vals.map some) mem := by
  induction ops with
  | nil =>
    intro _ _ _ _ _ _
    trivial
  | cons op rest ih =>
    intro vals mem hlen hm1 hm2 hm3
    cases op with
    | some a =>
      by_cases hfull : vals.length < n
      · let mA := memSet mem 0 (a.1 % pow2 b)
        let mB := memSet mA 1 ((vals.length + 1) % pow2 b)
        refine ⟨4, !(mB 0 == 0), mB, by omega, ?_, ?_⟩
        · have hm1_lt : mA 1 < mA 2 := by simp [mA, memSet, hm1, hm2, hfull]
          have hm1' : mA 1 = vals.length := by simp [mA, memSet, hm1]
          have hm3' : mA 3 = 1 := by simp [mA, memSet, hm3]
          change runRAM allStringsRAM.updateCode (pow2 b) 3 (if mA 1 < mA 2 then 2 else 1) mA =
            some (!(mB 0 == 0), mB)
          rw [show (if mA 1 < mA 2 then 2 else 1) = 2 by simp [hm1_lt]]
          change some (!(memSet mA 1 ((mA 1 + mA 3) % pow2 b) 0 == 0),
            memSet mA 1 ((mA 1 + mA 3) % pow2 b)) = some (!(mB 0 == 0), mB)
          rw [hm1', hm3']
        · have hmod1 : (vals.length + 1) % pow2 b = vals.length + 1 :=
            Nat.mod_eq_of_lt (by omega)
          have hsub : n - vals.length = (n - (vals.length + 1)) + 1 := by omega
          have hwin : slideWindow (List.replicate (n - vals.length) none ++ vals.map some) a =
              List.replicate (n - (vals ++ [a]).length) none ++ (vals ++ [a]).map some := by
            dsimp [slideWindow]
            rw [hsub, list_drop_replicate_add]
            simp [List.map_append, List.length_append]
          rw [hwin]
          apply ih (vals ++ [a])
          · simp [List.length_append]; omega
          · simp [mB, mA, memSet, hmod1, List.length_append]
          · simp [mB, mA, memSet, hm2]
          · simp [mB, mA, memSet, hm3]
      · have heq : vals.length = n := by omega
        let mA := memSet mem 0 (a.1 % pow2 b)
        refine ⟨3, !(mA 0 == 0), mA, by omega, ?_, ?_⟩
        · have hnot : ¬ mA 1 < mA 2 := by simp [mA, memSet, hm1, hm2, heq]
          change runRAM allStringsRAM.updateCode (pow2 b) 2 (if mA 1 < mA 2 then 2 else 1) mA =
            some (!(mA 0 == 0), mA)
          rw [show (if mA 1 < mA 2 then 2 else 1) = 1 by simp [hnot]]
          rfl
        · cases vals with
          | nil =>
            dsimp [List.length] at heq
            omega
          | cons x vs =>
            have hvlen : (vs ++ [a]).length = n := by
              simp [List.length_append] at heq ⊢; omega
            have hrep : n - (vs ++ [a]).length = 0 := by omega
            have hrep0 : n - (x :: vs).length = 0 := by
              dsimp [List.length] at heq ⊢; omega
            have hwin : slideWindow (List.replicate (n - (x :: vs).length) none ++ (x :: vs).map some) a =
                List.replicate (n - (vs ++ [a]).length) none ++ (vs ++ [a]).map some := by
              rw [hrep0, hrep]
              dsimp [slideWindow]
              simp [List.map_append]
            rw [hwin]
            apply ih (vs ++ [a])
            · omega
            · simp [mA, memSet, hm1, hvlen, heq]
            · simp [mA, memSet, hm2]
            · simp [mA, memSet, hm3]
    | none =>
      by_cases hfull : vals.length < n
      · refine ⟨4, false, memSet mem 4 0, by omega, ?_, ?_, ?_⟩
        · have hm1_lt : mem 1 < mem 2 := by rw [hm1, hm2]; exact hfull
          change runRAM allStringsRAM.queryCode (pow2 b) 3 (if mem 1 < mem 2 then 3 else 1) mem =
            some (false, memSet mem 4 0)
          rw [show (if mem 1 < mem 2 then 3 else 1) = 3 by simp [hm1_lt]]
          change some (!(memSet mem 4 (0 % pow2 b) 4 == 0), memSet mem 4 (0 % pow2 b)) =
            some (false, memSet mem 4 0)
          simp [memSet]
        · constructor
          · intro h; cases h
          · intro ⟨w, hw, _⟩
            have hsub : n - vals.length = (n - vals.length - 1) + 1 := by omega
            rw [hsub] at hw
            exact absurd hw (list_replicate_map_some_no_none (n - vals.length - 1) vals w)
        · apply ih vals
          · exact hlen
          · simp [memSet, hm1]
          · simp [memSet, hm2]
          · simp [memSet, hm3]
      · have heq : vals.length = n := by omega
        refine ⟨4, true, memSet mem 4 1, by omega, ?_, ?_, ?_⟩
        · have hnot : ¬ mem 1 < mem 2 := by rw [hm1, hm2, heq]; omega
          have hb1 : 1 < pow2 b := by omega
          have h1mod : 1 % pow2 b = 1 := Nat.mod_eq_of_lt hb1
          change runRAM allStringsRAM.queryCode (pow2 b) 3 (if mem 1 < mem 2 then 3 else 1) mem =
            some (true, memSet mem 4 1)
          rw [show (if mem 1 < mem 2 then 3 else 1) = 1 by simp [hnot]]
          change some (!(memSet mem 4 (1 % pow2 b) 4 == 0), memSet mem 4 (1 % pow2 b)) =
            some (true, memSet mem 4 1)
          simp [memSet, h1mod]
        · constructor
          · intro _
            have h0 : n - vals.length = 0 := by omega
            rw [h0]
            exact ⟨vals, rfl, allStringsDPDA_accepts_all vals⟩
          · intro _; rfl
        · apply ih vals
          · exact hlen
          · simp [memSet, hm1]
          · simp [memSet, hm2]
          · simp [memSet, hm3]

theorem sanity_allStrings_constLatency (alphaSize : Nat) :
    ∃ (A : WindowRAM) (c n0 k C : Nat) (T : Nat → Nat),
      c ≥ 1 ∧ n0 ≥ 1 ∧ k ≥ 2 ∧ C ≥ 1 ∧
      (∀ n, n ≥ n0 →
        let b := c * (bitLen n + 1)
        alphaSize < pow2 b ∧
        OneWayFixedWindowValid n b (T n) A (allStringsDPDA alphaSize) ∧
        powNat (T n) k ≤ C * powNat n (k - 1)) := by
  refine ⟨allStringsRAM, 1, alphaSize + 1, 2, 16, fun _ => 4,
    by omega, by omega, by omega, by omega, ?_⟩
  intro n hn
  dsimp
  let b := 1 * (bitLen n + 1)
  have hn_lt : n < pow2 b := by
    have hlt := n_lt_pow2_bitLen n
    have hmon : pow2 (bitLen n) ≤ pow2 b := pow2_mono (by dsimp [b]; omega)
    omega
  have ha_lt : alphaSize < pow2 b := by omega
  have h1pow : 1 < pow2 b := by omega
  let m0 := memSet (memSet (memSet (memSet (fun _ => 0) 0 (n % pow2 b)) 2 ((n % pow2 b) % pow2 b)) 1 (0 % pow2 b)) 3 (1 % pow2 b)
  refine ⟨ha_lt, ?_, ?_⟩
  · refine ⟨5, !(m0 0 == 0), m0, rfl, ?_⟩
    intro ops
    have hm1 : m0 1 = ([] : List (Fin alphaSize)).length := by simp [m0, memSet]
    have hm2 : m0 2 = n := by simp [m0, memSet, Nat.mod_eq_of_lt hn_lt]
    have hm3 : m0 3 = 1 := by simp [m0, memSet, Nat.mod_eq_of_lt h1pow]
    have ht := trace_allStringsRAM (alphaSize := alphaSize) n b
      (by omega) hn_lt ops [] m0 (by simp) hm1 hm2 hm3
    simp [List.length, List.map] at ht
    exact ht
  · dsimp [powNat]
    omega

end DriveCurated.Batch251.SE1046
