/-
Boundless Curated (literature; Curated Formal Open Problems (Drive), B217fm-CG631):
Can the girth of the intersection graph of n line segments in the plane be computed in near-linear
O~(n) time?

Sources:
- Timothy M. Chan, "Finding Triangles and Other Small Subgraphs in Geometric Intersection Graphs",
  SODA 2023 (arXiv:2211.05345), Section 4:
  "We leave open the question of whether the running time above [O~(n^{3/2})] could be further
  improved to near-linear, considering that the girth of a planar graph can be computed in linear
  time [ChangL13]. It is not clear how compute the girth of a line-segment intersection graph in
  near-linear time even if it is sparse."
- Timothy M. Chan and Yuancheng Yu, "Computing the Girth of a Segment Intersection Graph",
  SoCG 2026 (arXiv:2603.21585v1), Abstract and Section 4:
  "We present an algorithm that computes the girth of the intersection graph of n given line
  segments in the plane in O(n^{1.483}) expected time. This is the first such algorithm with
  O(n^{3/2-\varepsilon}) running time for a positive constant \varepsilon, and makes progress
  towards an open question posed by Chan (SODA 2023)." Section 4 notes: "Our results are unlikely
  to be optimal."

What `Goal` states:
There exist a fixed uniform randomized Word-RAM program `prog`, a constant word-width multiplier
`c_w ≥ 1`, a time constant `C ≥ 1`, and a polylogarithmic exponent `k : Nat` such that, on every
nonempty list `segs` of `n ≥ 1` non-degenerate integer-coordinate line segments in the plane:
- the word size is `w = c_w * (⌊log₂(M + L + 2)⌋ + 1)` (where `M` is the maximum input word and
  `L = 1 + 4n` is the input word length, ensuring all coordinates, indices, and cross products fit
  in `O(log(M + n))`-bit words),
- running `prog` for `t = C * n * (⌊log₂(n + 1)⌋ + 1)^k` steps succeeds on at least `3/4` of the
  `2^t` uniformly random bit sequences of length `t`, halting with output equal to the girth of the
  segment intersection graph (`0` if the graph is acyclic, otherwise the length `≥ 3` of a shortest
  simple cycle).

Modelling choices:
* Randomized Word-RAM (`Instr.rand`) with `3/4` success probability over `2^t` random coin-flip
  bits captures deterministic `O~(n)`, Las Vegas `O~(n)` expected-time (via Markov's inequality on
  `4 E[T]`), and bounded-error Monte Carlo `O~(n)` algorithms simultaneously.
* Closed line segments have integer endpoints `(x1, y1), (x2, y2) : Int` with `(x1, y1) ≠ (x2, y2)`.
  Closed-segment intersection is defined via exact integer orientation determinants and axis
  interval checks (handling crossings, T-junctions, shared endpoints, and collinear overlaps without
  floating-point arithmetic).
* Caveat: real-RAM algorithms relying on non-algebraic real primitives outside integer/rational
  segment coordinates are not covered directly, though standard planar segment-intersection and
  bounded-difference min-plus matrix multiplication algorithms use algebraic/rational geometry only.
-/

namespace DriveCurated.Batch217.CG631

/-! ### Randomized Word-RAM Machine Model -/

/-- Word-RAM instructions operating on `w`-bit unsigned words (`mod 2^w`), equipped with an
    unbiased coin-flip instruction `.rand`. -/
inductive Instr where
  | loadConst (dst val : Nat)
  | mov (dst src : Nat)
  | loadInd (dst addrReg : Nat)
  | storeInd (addrReg src : Nat)
  | add (dst a b : Nat)
  | sub (dst a b : Nat)
  | mul (dst a b : Nat)
  | div (dst a b : Nat)
  | bitAnd (dst a b : Nat)
  | bitOr (dst a b : Nat)
  | bitXor (dst a b : Nat)
  | shl (dst a b : Nat)
  | shr (dst a b : Nat)
  | rand (dst : Nat)
  | jz (reg target : Nat)
  | jlt (a b target : Nat)
  | halt (outReg : Nat)
  deriving Repr, DecidableEq

/-- A uniform Word-RAM program is a finite list of instructions fixed before the instance. -/
abbrev Prog := List Instr

/-- Machine execution state of a randomized `w`-bit Word-RAM. -/
structure State where
  pc : Nat
  regs : Nat → Nat
  mem : Nat → Nat
  rngIdx : Nat
  halted : Bool
  output : Nat

/-- Truncate a natural number to a `w`-bit unsigned word. -/
def mask (w x : Nat) : Nat := x % 2 ^ w

/-- Initialize memory with `[input[0], input[1], ...]` masked to `w` bits and length in `regs[0]`. -/
def ramInit (w : Nat) (input : List Nat) : State :=
  { pc := 0
    regs := fun r => if r = 0 then mask w input.length else 0
    mem := fun a => mask w (input.getD a 0)
    rngIdx := 0
    halted := false
    output := 0 }

/-- Functional register update. -/
def setReg (st : State) (d v : Nat) : Nat → Nat :=
  fun r => if r = d then v else st.regs r

/-- Single step of a `w`-bit Word-RAM with coin sequence `seed`; running past `prog` halts with `0`. -/
def ramStep (w : Nat) (prog : Prog) (seed : Nat) (st : State) : State :=
  if st.halted then st
  else match prog[st.pc]? with
  | none => { st with halted := true, output := 0 }
  | some instr =>
    match instr with
    | .loadConst d v =>
        { st with pc := st.pc + 1, regs := setReg st d (mask w v) }
    | .mov d s =>
        { st with pc := st.pc + 1, regs := setReg st d (st.regs s) }
    | .loadInd d a =>
        { st with pc := st.pc + 1, regs := setReg st d (st.mem (st.regs a)) }
    | .storeInd a s =>
        { st with pc := st.pc + 1,
                  mem := fun m => if m = st.regs a then st.regs s else st.mem m }
    | .add d a b =>
        { st with pc := st.pc + 1, regs := setReg st d (mask w (st.regs a + st.regs b)) }
    | .sub d a b =>
        { st with pc := st.pc + 1, regs := setReg st d (mask w (st.regs a - st.regs b)) }
    | .mul d a b =>
        { st with pc := st.pc + 1, regs := setReg st d (mask w (st.regs a * st.regs b)) }
    | .div d a b =>
        let q := if st.regs b = 0 then 0 else st.regs a / st.regs b
        { st with pc := st.pc + 1, regs := setReg st d (mask w q) }
    | .bitAnd d a b =>
        { st with pc := st.pc + 1, regs := setReg st d (mask w (st.regs a &&& st.regs b)) }
    | .bitOr d a b =>
        { st with pc := st.pc + 1, regs := setReg st d (mask w (st.regs a ||| st.regs b)) }
    | .bitXor d a b =>
        { st with pc := st.pc + 1, regs := setReg st d (mask w (st.regs a ^^^ st.regs b)) }
    | .shl d a b =>
        let shift := min w (st.regs b)
        { st with pc := st.pc + 1, regs := setReg st d (mask w (st.regs a <<< shift)) }
    | .shr d a b =>
        let shift := min w (st.regs b)
        { st with pc := st.pc + 1, regs := setReg st d (mask w (st.regs a >>> shift)) }
    | .rand d =>
        let bit := (seed / 2 ^ st.rngIdx) % 2
        { st with pc := st.pc + 1, rngIdx := st.rngIdx + 1, regs := setReg st d (mask w bit) }
    | .jz r tgt =>
        { st with pc := if st.regs r = 0 then tgt else st.pc + 1 }
    | .jlt a b tgt =>
        { st with pc := if st.regs a < st.regs b then tgt else st.pc + 1 }
    | .halt r =>
        { st with halted := true, output := st.regs r }

/-- Iterate `ramStep` for `steps` steps. -/
def runSteps (w : Nat) (prog : Prog) (seed : Nat) : Nat → State → State
  | 0, st => st
  | n + 1, st => runSteps w prog seed n (ramStep w prog seed st)

/-- Execute `prog` for `t` steps from the initial state on `input` and coin sequence `seed`. -/
def ramRun (w : Nat) (prog : Prog) (seed t : Nat) (input : List Nat) : State :=
  runSteps w prog seed t (ramInit w input)

/-! ### Planar Line Segments, Exact Intersection Graph, and Girth -/

/-- A planar line segment with integer endpoints `(x1, y1)` and `(x2, y2)`. -/
structure Segment where
  x1 : Int
  y1 : Int
  x2 : Int
  y2 : Int
  deriving Repr, DecidableEq

/-- A segment is non-degenerate when its endpoints are distinct. -/
def NonDegenerate (s : Segment) : Prop :=
  s.x1 ≠ s.x2 ∨ s.y1 ≠ s.y2

/-- Signed 2D orientation determinant `(q - p) × (r - p)`. -/
def orient (px py qx qy rx ry : Int) : Int :=
  (qx - px) * (ry - py) - (qy - py) * (rx - px)

/-- True iff point `(rx, ry)` lies on closed segment `(px, py)–(qx, qy)`. -/
def onSegment (px py qx qy rx ry : Int) : Bool :=
  decide (orient px py qx qy rx ry = 0) &&
  (decide (px ≤ rx ∧ rx ≤ qx) || decide (qx ≤ rx ∧ rx ≤ px)) &&
  (decide (py ≤ ry ∧ ry ≤ qy) || decide (qy ≤ ry ∧ ry ≤ py))

/-- True iff two integers have strictly opposite signs. -/
def oppositeSign (u v : Int) : Bool :=
  (decide (0 < u) && decide (v < 0)) || (decide (u < 0) && decide (0 < v))

/-- Exact closed-segment intersection test over `Int`. -/
def segIntersect (a b : Segment) : Bool :=
  let o1 := orient a.x1 a.y1 a.x2 a.y2 b.x1 b.y1
  let o2 := orient a.x1 a.y1 a.x2 a.y2 b.x2 b.y2
  let o3 := orient b.x1 b.y1 b.x2 b.y2 a.x1 a.y1
  let o4 := orient b.x1 b.y1 b.x2 b.y2 a.x2 a.y2
  (oppositeSign o1 o2 && oppositeSign o3 o4) ||
  onSegment a.x1 a.y1 a.x2 a.y2 b.x1 b.y1 ||
  onSegment a.x1 a.y1 a.x2 a.y2 b.x2 b.y2 ||
  onSegment b.x1 b.y1 b.x2 b.y2 a.x1 a.y1 ||
  onSegment b.x1 b.y1 b.x2 b.y2 a.x2 a.y2

/-- Simple undirected intersection graph of a list of planar segments. -/
def segGraph (segs : List Segment) : Fin segs.length → Fin segs.length → Bool :=
  fun i j => if i = j then false else segIntersect segs[i] segs[j]

/-- Cyclic successor on `Fin (m + 3)`. -/
def nextIdx (m : Nat) (i : Fin (m + 3)) : Fin (m + 3) :=
  ⟨(i.val + 1) % (m + 3), Nat.mod_lt _ (Nat.zero_lt_succ (m + 2))⟩

/-- `g` contains a simple cycle of length `k ≥ 3`. -/
def HasCycleOfLen {n : Nat} (g : Fin n → Fin n → Bool) (k : Nat) : Prop :=
  ∃ (m : Nat), k = m + 3 ∧ ∃ (v : Fin (m + 3) → Fin n),
    (∀ a b : Fin (m + 3), v a = v b → a = b) ∧
    (∀ i : Fin (m + 3), g (v i) (v (nextIdx m i)) = true)

/-- `ans` is the girth of `g`: `0` when acyclic, otherwise the minimum cycle length `≥ 3`. -/
def IsGirth {n : Nat} (g : Fin n → Fin n → Bool) (ans : Nat) : Prop :=
  (ans = 0 ∧ ∀ k : Nat, ¬ HasCycleOfLen g k) ∨
  (3 ≤ ans ∧ HasCycleOfLen g ans ∧ ∀ k : Nat, k < ans → ¬ HasCycleOfLen g k)

/-! ### Input Encoding, Near-Linear Time Bound, and Formal Question -/

/-- Zig-zag encoding of a signed integer into `Nat`. -/
def encodeInt (z : Int) : Nat :=
  if 0 ≤ z then 2 * z.toNat else 2 * (-z).toNat - 1

/-- Encode `n` segments as `[n, x1_0, y1_0, x2_0, y2_0, ...]`. -/
def encodeSegments (segs : List Segment) : List Nat :=
  segs.length :: segs.flatMap (fun s => [encodeInt s.x1, encodeInt s.y1, encodeInt s.x2, encodeInt s.y2])

/-- Trans-dichotomous `O(log(M + L))`-bit word size with multiplier `c_w ≥ 1`. -/
def wordWidth (c_w : Nat) (input : List Nat) : Nat :=
  c_w * (Nat.log2 (input.foldl max 0 + input.length + 2) + 1)

/-- Near-linear step bound `C * n * (⌊log₂(n + 1)⌋ + 1)^k`. -/
def NearLinearBound (C k n : Nat) : Nat :=
  C * n * (Nat.log2 (n + 1) + 1) ^ k

/-- Count how many `s < m` satisfy `p s = true`. -/
def countTrue : (Nat → Bool) → Nat → Nat
  | _, 0 => 0
  | p, m + 1 => countTrue p m + if p m then 1 else 0

/-- `prog` computes the girth of every nonempty segment intersection graph in near-linear
    `O~(n)` time with success probability at least `3/4`. -/
def RandomizedSolves (prog : Prog) (c_w C k : Nat) : Prop :=
  ∀ (segs : List Segment),
    1 ≤ segs.length →
    (∀ s ∈ segs, NonDegenerate s) →
    let input := encodeSegments segs
    let w := wordWidth c_w input
    let t := NearLinearBound C k segs.length
    ∃ (ans : Nat), IsGirth (segGraph segs) ans ∧
      4 * countTrue (fun seed =>
        let st := ramRun w prog seed t input
        st.halted && decide (st.output = ans)) (2 ^ t) ≥ 3 * 2 ^ t

/-- **CG631 (Chan, SODA 2023; Chan–Yu, SoCG 2026):**
    Does there exist a uniform randomized Word-RAM algorithm computing the girth of the
    intersection graph of `n` planar line segments in near-linear `O~(n)` time with success
    probability at least `3/4`? -/
def Goal : Prop :=
  ∃ (prog : Prog) (c_w C k : Nat),
    1 ≤ c_w ∧ 1 ≤ C ∧ RandomizedSolves prog c_w C k

/-! ### Non-Vacuity and Sanity Witnesses -/

theorem isGirth_unique {n : Nat} (g : Fin n → Fin n → Bool) (a b : Nat)
    (ha : IsGirth g a) (hb : IsGirth g b) : a = b := by
  rcases ha with ⟨rfl, hnoA⟩ | ⟨_, hca, hminA⟩
  · rcases hb with ⟨rfl, _⟩ | ⟨_, hcb, _⟩
    · rfl
    · exact False.elim (hnoA b hcb)
  · rcases hb with ⟨rfl, hnoB⟩ | ⟨_, hcb, hminB⟩
    · exact False.elim (hnoB a hca)
    · by_cases hab : a < b
      · exact False.elim (hminB a hab hca)
      · by_cases hba : b < a
        · exact False.elim (hminA b hba hcb)
        · omega

theorem countTrue_all_true (p : Nat → Bool) (m : Nat) (h : ∀ s, p s = true) :
    countTrue p m = m := by
  induction m with
  | zero => rfl
  | succ k ih => simp [countTrue, h k, ih]

theorem countTrue_all_false (p : Nat → Bool) (m : Nat) (h : ∀ s, p s = false) :
    countTrue p m = 0 := by
  induction m with
  | zero => rfl
  | succ k ih => simp [countTrue, h k, ih]

def f0 : Fin 3 := ⟨0, by decide⟩
def f1 : Fin 3 := ⟨1, by decide⟩
def f2 : Fin 3 := ⟨2, by decide⟩

theorem fin3_cases (x : Fin 3) : x = f0 ∨ x = f1 ∨ x = f2 := by
  rcases x with ⟨i, hi⟩
  match i with
  | 0 => exact Or.inl rfl
  | 1 => exact Or.inr (Or.inl rfl)
  | 2 => exact Or.inr (Or.inr rfl)
  | _ + 3 => omega

/-- Three planar segments forming a triangle (girth `3`). -/
def triSegs : List Segment :=
  [⟨0, 0, 2, 0⟩, ⟨2, 0, 1, 2⟩, ⟨1, 2, 0, 0⟩]

theorem triSegs_nondeg : ∀ s ∈ triSegs, NonDegenerate s := by
  intro s hs
  simp only [triSegs, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl <;> exact Or.inl (by decide)

theorem triSegs_edge_01 : segGraph triSegs f0 f1 = true := by decide
theorem triSegs_edge_12 : segGraph triSegs f1 f2 = true := by decide
theorem triSegs_edge_20 : segGraph triSegs f2 f0 = true := by decide

theorem triSegs_isGirth : IsGirth (segGraph triSegs) 3 := by
  refine Or.inr ⟨by omega, ?_, ?_⟩
  · refine ⟨0, rfl, fun i => i, ?_, ?_⟩
    · intro a b h; exact h
    · intro i
      rcases fin3_cases i with rfl | rfl | rfl
      · exact triSegs_edge_01
      · exact triSegs_edge_12
      · exact triSegs_edge_20
  · intro k hk hcyc
    rcases hcyc with ⟨m, rfl, _⟩
    omega

/-- Three planar segments forming a `P_3` path (acyclic, girth `0`). -/
def pathSegs : List Segment :=
  [⟨0, 0, 2, 0⟩, ⟨2, 0, 4, 0⟩, ⟨4, 0, 6, 0⟩]

theorem pathSegs_nondeg : ∀ s ∈ pathSegs, NonDegenerate s := by
  intro s hs
  simp only [pathSegs, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl <;> exact Or.inl (by decide)

theorem pathSegs_no_00 : segGraph pathSegs f0 f0 = false := by decide
theorem pathSegs_no_02 : segGraph pathSegs f0 f2 = false := by decide
theorem pathSegs_no_11 : segGraph pathSegs f1 f1 = false := by decide
theorem pathSegs_no_20 : segGraph pathSegs f2 f0 = false := by decide
theorem pathSegs_no_22 : segGraph pathSegs f2 f2 = false := by decide

def prevIdx (m : Nat) (j : Fin (m + 3)) : Fin (m + 3) :=
  if j.val = 0 then ⟨m + 2, Nat.lt_succ_self (m + 2)⟩
  else ⟨j.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le j.val 1) j.isLt⟩

theorem nextIdx_prevIdx (m : Nat) (j : Fin (m + 3)) : nextIdx m (prevIdx m j) = j := by
  apply Fin.ext
  by_cases hj : j.val = 0
  · dsimp only [nextIdx, prevIdx]
    split
    · dsimp only
      rw [show (m + 2 + 1) % (m + 3) = 0 by rw [show m + 2 + 1 = m + 3 by omega, Nat.mod_self], hj]
    · contradiction
  · dsimp only [nextIdx, prevIdx]
    split
    · contradiction
    · dsimp only
      rw [show j.val - 1 + 1 = j.val by omega, Nat.mod_eq_of_lt j.isLt]

theorem prevIdx_ne_nextIdx (m : Nat) (j : Fin (m + 3)) : prevIdx m j ≠ nextIdx m j := by
  intro heq
  have hv := congrArg Fin.val heq
  by_cases hj : j.val = 0
  · dsimp only [prevIdx, nextIdx] at hv
    split at hv
    · dsimp only at hv
      rw [hj, Nat.mod_eq_of_lt (by omega : 0 + 1 < m + 3)] at hv
      omega
    · contradiction
  · dsimp only [prevIdx, nextIdx] at hv
    split at hv
    · contradiction
    · dsimp only at hv
      by_cases hlt : j.val + 1 < m + 3
      · rw [Nat.mod_eq_of_lt hlt] at hv
        omega
      · have heq2 : j.val + 1 = m + 3 := by
          have := j.isLt
          omega
        rw [heq2, Nat.mod_self] at hv
        have := j.isLt
        omega

theorem pathSegs_isGirth : IsGirth (segGraph pathSegs) 0 := by
  refine Or.inl ⟨rfl, ?_⟩
  rintro k ⟨m, _, v, hinj, hadj⟩
  by_cases h0 : ∃ j : Fin (m + 3), v j = f0
  · rcases h0 with ⟨j, hj⟩
    have hnext := hadj j
    rw [hj] at hnext
    have hnext_eq : v (nextIdx m j) = f1 := by
      rcases fin3_cases (v (nextIdx m j)) with hn | hn | hn
      · rw [hn, pathSegs_no_00] at hnext; contradiction
      · exact hn
      · rw [hn, pathSegs_no_02] at hnext; contradiction
    have hprev := hadj (prevIdx m j)
    rw [nextIdx_prevIdx, hj] at hprev
    have hprev_eq : v (prevIdx m j) = f1 := by
      rcases fin3_cases (v (prevIdx m j)) with hp | hp | hp
      · rw [hp, pathSegs_no_00] at hprev; contradiction
      · exact hp
      · rw [hp, pathSegs_no_20] at hprev; contradiction
    exact prevIdx_ne_nextIdx m j (hinj _ _ (hprev_eq.trans hnext_eq.symm))
  · by_cases h2 : ∃ j : Fin (m + 3), v j = f2
    · rcases h2 with ⟨j, hj⟩
      have hnext := hadj j
      rw [hj] at hnext
      have hnext_eq : v (nextIdx m j) = f1 := by
        rcases fin3_cases (v (nextIdx m j)) with hn | hn | hn
        · rw [hn, pathSegs_no_20] at hnext; contradiction
        · exact hn
        · rw [hn, pathSegs_no_22] at hnext; contradiction
      have hprev := hadj (prevIdx m j)
      rw [nextIdx_prevIdx, hj] at hprev
      have hprev_eq : v (prevIdx m j) = f1 := by
        rcases fin3_cases (v (prevIdx m j)) with hp | hp | hp
        · rw [hp, pathSegs_no_02] at hprev; contradiction
        · exact hp
        · rw [hp, pathSegs_no_22] at hprev; contradiction
      exact prevIdx_ne_nextIdx m j (hinj _ _ (hprev_eq.trans hnext_eq.symm))
    · have hv0 : v ⟨0, Nat.zero_lt_succ (m + 2)⟩ = f1 := by
        rcases fin3_cases (v ⟨0, Nat.zero_lt_succ (m + 2)⟩) with h | h | h
        · exact False.elim (h0 ⟨_, h⟩)
        · exact h
        · exact False.elim (h2 ⟨_, h⟩)
      have hv1 : v ⟨1, by omega⟩ = f1 := by
        rcases fin3_cases (v ⟨1, by omega⟩) with h | h | h
        · exact False.elim (h0 ⟨_, h⟩)
        · exact h
        · exact False.elim (h2 ⟨_, h⟩)
      have hidx := hinj ⟨0, Nat.zero_lt_succ (m + 2)⟩ ⟨1, by omega⟩ (hv0.trans hv1.symm)
      have hval := congrArg Fin.val hidx
      dsimp only at hval
      omega

theorem runSteps_halted (w : Nat) (prog : Prog) (seed k : Nat) (st : State)
    (h : st.halted = true) : runSteps w prog seed k st = st := by
  induction k with
  | zero => rfl
  | succ k ih =>
    dsimp only [runSteps]
    have hs : ramStep w prog seed st = st := by simp [ramStep, h]
    rw [hs]
    exact ih

theorem halt1_run_ge_one (w seed t : Nat) (ht : 1 ≤ t) (input : List Nat) :
    ramRun w [Instr.halt 1] seed t input = { ramInit w input with halted := true, output := 0 } := by
  obtain ⟨k, rfl⟩ : ∃ k, t = k + 1 := ⟨t - 1, by omega⟩
  dsimp only [ramRun, runSteps]
  have h1 : ramStep w [Instr.halt 1] seed (ramInit w input) =
      { ramInit w input with halted := true, output := 0 } := by
    dsimp only [ramStep, ramInit]
    simp
  rw [h1]
  exact runSteps_halted w [Instr.halt 1] seed k _ rfl

/-- The trivial `[halt 1]` program (`output = 0`) succeeds on `pathSegs` (girth `0`) and fails on
    `triSegs` (girth `3`), confirming non-vacuity of `RandomizedSolves`. -/
theorem sanity_halt1_distinguishes_path_and_triangle :
    (let input := encodeSegments pathSegs
     let w := wordWidth 1 input
     let t := NearLinearBound 1 0 pathSegs.length
     4 * countTrue (fun seed =>
       let st := ramRun w [Instr.halt 1] seed t input
       st.halted && decide (st.output = 0)) (2 ^ t) ≥ 3 * 2 ^ t) ∧
    ¬ RandomizedSolves [Instr.halt 1] 1 1 0 := by
  constructor
  · have ht : 1 ≤ NearLinearBound 1 0 pathSegs.length := by
      simp [NearLinearBound, pathSegs]
    have hall : ∀ s : Nat,
        (let st := ramRun (wordWidth 1 (encodeSegments pathSegs)) [Instr.halt 1] s
            (NearLinearBound 1 0 pathSegs.length) (encodeSegments pathSegs)
         st.halted && decide (st.output = 0)) = true := by
      intro s
      rw [halt1_run_ge_one _ _ _ ht]
      simp
    dsimp only
    rw [countTrue_all_true _ _ hall]
    omega
  · intro hsolve
    rcases hsolve triSegs (by simp [triSegs]) triSegs_nondeg with ⟨ans, hans, hcnt⟩
    have hans3 : ans = 3 := isGirth_unique _ ans 3 hans triSegs_isGirth
    subst hans3
    have ht : 1 ≤ NearLinearBound 1 0 triSegs.length := by
      simp [NearLinearBound, triSegs]
    have hnone : ∀ s : Nat,
        (let st := ramRun (wordWidth 1 (encodeSegments triSegs)) [Instr.halt 1] s
            (NearLinearBound 1 0 triSegs.length) (encodeSegments triSegs)
         st.halted && decide (st.output = 3)) = false := by
      intro s
      rw [halt1_run_ge_one _ _ _ ht]
      simp
    dsimp only at hcnt
    rw [countTrue_all_false _ _ hnone] at hcnt
    have hpow : 0 < 2 ^ NearLinearBound 1 0 triSegs.length := Nat.pow_pos (by omega)
    omega

end DriveCurated.Batch217.CG631
