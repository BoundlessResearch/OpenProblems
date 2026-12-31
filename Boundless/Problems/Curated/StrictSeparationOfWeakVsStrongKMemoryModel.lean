/-!
Open Problem TC1334 (`LIPIcs.APPROX-RANDOM.2024.45` / `arXiv:2306.16129v2`, Section 3):
In the Huge Object model of distribution property testing, is the weak `k`-memory
adaptive model strictly weaker than the strong `k`-memory adaptive model (for the
same memory size `k`, with `k >= 2`)?

For `k = 1`, Adar and Fischer note that both weak and strong `1`-memory models
coincide with the forward-only adaptive model, whereas for `k >= 2`, the weak
`k`-memory model restricts queries to a sliding window of the `k` most recent
samples (`i' - k < i`) while the strong `k`-memory model maintains an adaptive
memory set `M(u)` of at most `k` samples with monotonic forgetting (a dropped
sample can never be recalled).

Primary Source:
- Tomer Adar and Eldar Fischer,
  "Refining the Adaptivity Notion in the Huge Object Model",
  APPROX/RANDOM 2024, LIPIcs Vol. 317, Article 45, pp. 45:1-45:16
  (`10.4230/LIPIcs.APPROX/RANDOM.2024.45` / `arXiv:2306.16129v2`),
  Section 2 (Definitions 2.1-2.15) and Section 3 ("Remaining open problems").
-/

namespace DriveCurated.Batch269.TC1334

-- =========================================================================
-- Core Helpers, Finite Sums, and Distinctness Predicates
-- =========================================================================

def boolToNat : Bool → Nat
  | true => 1
  | false => 0

def boolDiff : Bool → Bool → Nat
  | true, false => 1
  | false, true => 1
  | _, _ => 0

def InList {α : Type} (x : α) : List α → Prop
  | [] => False
  | y :: ys => x = y ∨ InList x ys

inductive AllDistinct {α : Type} : List α → Prop where
  | nil : AllDistinct []
  | cons {x : α} {xs : List α} : ¬ InList x xs → AllDistinct xs → AllDistinct (x :: xs)

def finMemBool {s : Nat} (x : Fin s) : List (Fin s) → Bool
  | [] => false
  | y :: ys => (x.val == y.val) || finMemBool x ys

def filterOutMem {s : Nat} (mem : List (Fin s)) : List (Fin s) → List (Fin s)
  | [] => []
  | x :: xs =>
    if finMemBool x mem then filterOutMem mem xs else x :: filterOutMem mem xs

def sumFinAux : (m i : Nat) → i ≤ m → (Fin m → Nat) → Nat
  | _, 0, _, _ => 0
  | m, i + 1, h, f => sumFinAux m i (Nat.le_of_succ_le h) f + f ⟨i, h⟩

def sumFin (m : Nat) (f : Fin m → Nat) : Nat :=
  sumFinAux m m (Nat.le_refl m) f

def maxNat (a b : Nat) : Nat :=
  if a ≤ b then b else a

def powNat : Nat → Nat → Nat
  | _, 0 => 1
  | a, b + 1 => a * powNat a b

-- =========================================================================
-- Binary Strings, Distributions, and Earth Mover's Distance (Defs 2.2-2.8)
-- =========================================================================

def bitAtVal (v j : Nat) : Bool :=
  (v / 2 ^ j) % 2 == 1

def hammingCountLoop (vx vy : Nat) : Nat → Nat
  | 0 => 0
  | j + 1 => boolDiff (bitAtVal vx j) (bitAtVal vy j) + hammingCountLoop vx vy j

/-- Unnormalized Hamming distance on `{0, 1}^n` indexed by `Fin (2 ^ n)`. -/
def hammingCount (n : Nat) (x y : Fin (2 ^ n)) : Nat :=
  hammingCountLoop x.val y.val n

/-- Finite rational probability distribution over `{0, 1}^n`. -/
structure Dist (n : Nat) : Type where
  num : Fin (2 ^ n) → Nat
  den : Nat
  hDen : 0 < den
  hSum : sumFin (2 ^ n) num = den

/-- Transfer distribution (coupling) between `P` and `Q` (Definition 2.6). -/
structure Coupling (n : Nat) (P Q : Dist n) : Type where
  tNum : Fin (2 ^ n) → Fin (2 ^ n) → Nat
  tDen : Nat
  htDen : 0 < tDen
  hLeft : ∀ x : Fin (2 ^ n), sumFin (2 ^ n) (fun y => tNum x y) * P.den = P.num x * tDen
  hRight : ∀ y : Fin (2 ^ n), sumFin (2 ^ n) (fun x => tNum x y) * Q.den = Q.num y * tDen

/-- Numerator of `n * T.tDen * E_{(x,y)~T}[d_H(x, y)]`. -/
def emdCostNum {n : Nat} {P Q : Dist n} (T : Coupling n P Q) : Nat :=
  sumFin (2 ^ n) fun x =>
    sumFin (2 ^ n) fun y =>
      T.tNum x y * hammingCount n x y

/-- `P` is `eps`-far (`eps = epsNum / epsDen`) from property `Pn` in Earth Mover's
    distance (`d_EMD(P, Pn) > eps`), i.e., bounded away from `Pn` by some `delta > 0`
    for every distribution `Q` in `Pn` and every coupling `T` (Defs 2.7-2.8). -/
def IsFarFromProp (n : Nat) (Pn : Dist n → Prop) (epsNum epsDen : Nat) (P : Dist n) : Prop :=
  ∃ dNum dDen : Nat,
    0 < dNum ∧ 0 < dDen ∧
    ∀ Q : Dist n, Pn Q →
      ∀ T : Coupling n P Q,
        (epsNum * dDen + dNum * epsDen) * n * T.tDen ≤ emdCostNum T * epsDen * dDen

-- =========================================================================
-- Decision Trees, Weak k-Memory, Strong k-Memory, and Yao Mixtures (Defs 2.10-2.15)
-- =========================================================================

inductive DTree (s n : Nat) : Type where
  | leaf (accept : Bool)
  | branch (sampleIdx : Fin s) (bitIdx : Fin n) (onFalse onTrue : DTree s n)

def DTree.depth {s n : Nat} : DTree s n → Nat
  | .leaf _ => 0
  | .branch _ _ onF onT => 1 + maxNat onF.depth onT.depth

def evalDTree (s n : Nat) (samples : Fin s → Fin (2 ^ n)) : DTree s n → Bool
  | .leaf accept => accept
  | .branch i j onF onT =>
    if bitAtVal (samples i).val j.val then
      evalDTree s n samples onT
    else
      evalDTree s n samples onF

@[reducible] def prependFin {s m : Nat} (x : Fin m) (rest : Fin s → Fin m) :
    Fin (s + 1) → Fin m :=
  fun j =>
    match j.val, j.isLt with
    | 0, _ => x
    | idx + 1, h => rest ⟨idx, Nat.lt_of_succ_lt_succ h⟩

def sumDistTuples {n : Nat} (P : Dist n) :
    (m : Nat) → ((Fin m → Fin (2 ^ n)) → Nat) → Nat
  | 0, f => f (fun j => False.elim (Nat.not_lt_zero j.val j.isLt))
  | m + 1, f =>
    sumFin (2 ^ n) fun x =>
      sumDistTuples P m fun rest =>
        P.num x * f (prependFin x rest)

def treeAcceptWeight {s n : Nat} (t : DTree s n) (P : Dist n) : Nat :=
  sumDistTuples P s fun samples => boolToNat (evalDTree s n samples t)

/-- Weak `k`-memory condition (Definition 2.14): every non-root query `(i, j)`
    satisfies `i' - k < i` (equivalently `i'.val < i.val + k` in 0-based indices)
    for every ancestor query `(i', j')`. -/
def IsWeakKMemoryAux (k s n : Nat) (ancSamples : List (Fin s)) : DTree s n → Prop
  | .leaf _ => True
  | .branch i _ onF onT =>
    (∀ a : Fin s, InList a ancSamples → a.val < i.val + k) ∧
    IsWeakKMemoryAux k s n (i :: ancSamples) onF ∧
    IsWeakKMemoryAux k s n (i :: ancSamples) onT

def IsWeakKMemory (k s n : Nat) (t : DTree s n) : Prop :=
  IsWeakKMemoryAux k s n [] t

/-- Decision tree annotated with strong-memory sets `M(u) ⊆ {0, ..., s - 1}`. -/
inductive STree (s n : Nat) : Type where
  | leaf (accept : Bool)
  | branch (mem : List (Fin s)) (sampleIdx : Fin s) (bitIdx : Fin n)
      (onFalse onTrue : STree s n)

def STree.toDTree {s n : Nat} : STree s n → DTree s n
  | .leaf accept => .leaf accept
  | .branch _ i j onF onT => .branch i j onF.toDTree onT.toDTree

/-- Strong `k`-memory condition (Definition 2.15):
    `|M(u)| <= k`, `i in M(u)` when querying `(i, j)`, and any sample dropped
    from `M(u)` at a child `v` cannot appear in any descendant `w` of `v`. -/
def IsStrongKMemoryAux (k s n : Nat) (parentMem forgotten : List (Fin s)) : STree s n → Prop
  | .leaf _ => True
  | .branch mem i _ onF onT =>
    AllDistinct mem ∧
    mem.length ≤ k ∧
    InList i mem ∧
    (∀ x : Fin s, InList x mem → ¬ InList x forgotten) ∧
    let nextForgotten := forgotten ++ filterOutMem mem parentMem
    IsStrongKMemoryAux k s n mem nextForgotten onF ∧
    IsStrongKMemoryAux k s n mem nextForgotten onT

def IsStrongKMemory (k s n : Nat) (st : STree s n) : Prop :=
  IsStrongKMemoryAux k s n [] [] st

def totalWeightWeak {s n : Nat} : List (DTree s n × Nat) → Nat
  | [] => 0
  | p :: ps => p.2 + totalWeightWeak ps

def totalWeightStrong {s n : Nat} : List (STree s n × Nat) → Nat
  | [] => 0
  | p :: ps => p.2 + totalWeightStrong ps

def sumAcceptWeak {s n : Nat} (P : Dist n) : List (DTree s n × Nat) → Nat
  | [] => 0
  | p :: ps => p.2 * treeAcceptWeight p.1 P + sumAcceptWeak P ps

def sumAcceptStrong {s n : Nat} (P : Dist n) : List (STree s n × Nat) → Nat
  | [] => 0
  | p :: ps => p.2 * treeAcceptWeight p.1.toDTree P + sumAcceptStrong P ps

structure WeakRandAlg (k s n q : Nat) : Type where
  support : List (DTree s n × Nat)
  hPosWeight : 0 < totalWeightWeak support
  hWeak : ∀ p : DTree s n × Nat, InList p support → IsWeakKMemory k s n p.1
  hDepth : ∀ p : DTree s n × Nat, InList p support → p.1.depth ≤ q

structure StrongRandAlg (k s n q : Nat) : Type where
  support : List (STree s n × Nat)
  hPosWeight : 0 < totalWeightStrong support
  hStrong : ∀ p : STree s n × Nat, InList p support → IsStrongKMemory k s n p.1
  hDepth : ∀ p : STree s n × Nat, InList p support → p.1.toDTree.depth ≤ q

def IsEpsTestWeak {k s n q : Nat} (Pn : Dist n → Prop) (epsNum epsDen : Nat)
    (R : WeakRandAlg k s n q) : Prop :=
  (∀ P : Dist n, Pn P →
    2 * totalWeightWeak R.support * powNat P.den s < 3 * sumAcceptWeak P R.support) ∧
  (∀ P : Dist n, IsFarFromProp n Pn epsNum epsDen P →
    3 * sumAcceptWeak P R.support < totalWeightWeak R.support * powNat P.den s)

def IsEpsTestStrong {k s n q : Nat} (Pn : Dist n → Prop) (epsNum epsDen : Nat)
    (R : StrongRandAlg k s n q) : Prop :=
  (∀ P : Dist n, Pn P →
    2 * totalWeightStrong R.support * powNat P.den s < 3 * sumAcceptStrong P R.support) ∧
  (∀ P : Dist n, IsFarFromProp n Pn epsNum epsDen P →
    3 * sumAcceptStrong P R.support < totalWeightStrong R.support * powNat P.den s)

/-- Weak `k`-memory is strictly weaker than strong `k`-memory if there exist a
    nonempty property sequence `P`, proximity parameter `eps > 0`, and strong
    query bound `q(n)` such that strong `k`-memory `eps`-tests `P` within `q(n)`
    queries, while no weak `k`-memory `eps`-tester succeeds in `O(q(n))` queries. -/
def WeakStrictlyWeakerAt (k : Nat) : Prop :=
  ∃ (P : (n : Nat) → Dist n → Prop) (epsNum epsDen : Nat) (q : Nat → Nat),
    0 < epsNum ∧ 0 < epsDen ∧ epsNum < epsDen ∧
    (∀ n : Nat, 1 ≤ n → ∃ Q : Dist n, P n Q) ∧
    (∀ n : Nat, 1 ≤ n →
      ∃ (s : Nat) (R : StrongRandAlg k s n (q n)),
        1 ≤ s ∧ IsEpsTestStrong (P n) epsNum epsDen R) ∧
    (∀ c n0 : Nat, 1 ≤ c →
      ∃ n : Nat, n0 ≤ n ∧ 1 ≤ n ∧
        ¬ ∃ (s : Nat) (R : WeakRandAlg k s n (c * q n)),
          1 ≤ s ∧ IsEpsTestWeak (P n) epsNum epsDen R)

/-- Open Problem TC1334 (`LIPIcs.APPROX-RANDOM.2024.45` / `arXiv:2306.16129v2`, Sec. 3):
    For `k >= 2`, is the weak `k`-memory model strictly weaker than the strong
    `k`-memory model in the Huge Object model? -/
def WeakVsStrongKMemorySeparation : Prop :=
  ∀ k : Nat, 2 ≤ k → WeakStrictlyWeakerAt k

-- =========================================================================
-- Arithmetic & Finite Helpers for Non-Vacuity Sanity Witnesses
-- =========================================================================

@[reducible] private def f2_0 : Fin (2 ^ 1) := ⟨0, Nat.zero_lt_succ 1⟩
@[reducible] private def f2_1 : Fin (2 ^ 1) := ⟨1, Nat.lt_succ_self 1⟩
@[reducible] private def f1_0 : Fin 1 := ⟨0, Nat.zero_lt_one⟩

private theorem fin2_cases (x : Fin (2 ^ 1)) : x = f2_0 ∨ x = f2_1 := by
  rcases x with ⟨xv, hx⟩
  cases xv with
  | zero => exact Or.inl (Fin.ext rfl)
  | succ xv' =>
    cases xv' with
    | zero => exact Or.inr (Fin.ext rfl)
    | succ k =>
      exact False.elim (Nat.not_lt_zero k (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hx)))

private theorem sumFin_pow2_1 (f : Fin (2 ^ 1) → Nat) :
    sumFin (2 ^ 1) f = f f2_0 + f f2_1 := by
  change (0 + f f2_0) + f f2_1 = f f2_0 + f f2_1
  rw [Nat.zero_add]

private theorem add_eq_zero_left {a b : Nat} (h : a + b = 0) : a = 0 := by
  omega

private theorem add_eq_zero_right {a b : Nat} (h : a + b = 0) : b = 0 := by
  omega

private theorem add_left_eq_zero {a b : Nat} (h : a + b = a) : b = 0 := by
  omega

private theorem lt_add_pos {a b : Nat} (hb : 0 < b) : a < a + b := by
  omega

private theorem eq_zero_of_mul_pos {a b : Nat} (hb : 0 < b) (h : a * b = 0) : a = 0 := by
  cases b with
  | zero => cases hb
  | succ b' =>
    cases a with
    | zero => rfl
    | succ a' =>
      rw [Nat.mul_succ, Nat.add_succ] at h
      cases h

private theorem mul_pos {a b : Nat} (ha : 0 < a) (hb : 0 < b) : 0 < a * b := by
  cases a with
  | zero => cases ha
  | succ a' =>
    cases b with
    | zero => cases hb
    | succ b' =>
      rw [Nat.mul_succ, Nat.add_succ]
      exact Nat.zero_lt_succ _

private theorem lt_of_mul_lt_left {c a b : Nat} (h : c * a < c * b) : a < b := by
  induction a generalizing b with
  | zero =>
    cases b with
    | zero =>
      rw [Nat.mul_zero] at h
      exact False.elim (Nat.not_lt_zero _ h)
    | succ b' => exact Nat.zero_lt_succ b'
  | succ a' ih =>
    cases b with
    | zero =>
      rw [Nat.mul_zero] at h
      exact False.elim (Nat.not_lt_zero _ h)
    | succ b' =>
      rw [Nat.mul_succ, Nat.mul_succ] at h
      have hmul : c * a' < c * b' := by omega
      have hlt : a' < b' := ih hmul
      omega

private theorem accept_bound_of_eq (p0 pd : Nat) (hEq : p0 = pd) (hPos : 0 < pd) :
    2 * pd < 3 * p0 := by
  omega

private theorem reject_bound_of_far (p0 p1 pd : Nat) (hSum : p0 + p1 = pd)
    (hFar : 3 * pd < 4 * p1) : 3 * p0 < pd := by
  omega

-- =========================================================================
-- Sanity Witnesses: 1-Bit Point-Mass Property Under Weak & Strong 2-Memory
-- =========================================================================

@[reducible] def pointMass0 : Dist 1 where
  num x := if x.val = 0 then 1 else 0
  den := 1
  hDen := Nat.zero_lt_one
  hSum := rfl

@[reducible] def pointMass1 : Dist 1 where
  num x := if x.val = 0 then 0 else 1
  den := 1
  hDen := Nat.zero_lt_one
  hSum := rfl

def isPointMass0 (P : Dist 1) : Prop :=
  P.num f2_0 = P.den

@[reducible] def singleBitDTree : DTree 1 1 :=
  .branch f1_0 f1_0 (.leaf true) (.leaf false)

@[reducible] def singleBitSTree : STree 1 1 :=
  .branch [f1_0] f1_0 f1_0 (.leaf true) (.leaf false)

@[reducible] def singleBitWeakAlg : WeakRandAlg 2 1 1 1 where
  support := [(singleBitDTree, 1)]
  hPosWeight := Nat.zero_lt_one
  hWeak := by
    intro p hp
    cases hp with
    | inl h =>
      subst h
      refine ⟨?_, trivial, trivial⟩
      intro a ha
      cases ha
    | inr h => cases h
  hDepth := by
    intro p hp
    cases hp with
    | inl h =>
      subst h
      exact Nat.le_refl 1
    | inr h => cases h

@[reducible] def singleBitStrongAlg : StrongRandAlg 2 1 1 1 where
  support := [(singleBitSTree, 1)]
  hPosWeight := Nat.zero_lt_one
  hStrong := by
    intro p hp
    cases hp with
    | inl h =>
      subst h
      refine ⟨AllDistinct.cons (fun hf => hf) AllDistinct.nil,
        Nat.succ_le_succ (Nat.zero_le 1), Or.inl rfl, ?_, trivial, trivial⟩
      intro x hx hf
      cases hf
    | inr h => cases h
  hDepth := by
    intro p hp
    cases hp with
    | inl h =>
      subst h
      exact Nat.le_refl 1
    | inr h => cases h

private theorem singleBitDTree_accept_eq (P : Dist 1) :
    treeAcceptWeight singleBitDTree P = P.num f2_0 := by
  change sumFin (2 ^ 1) (fun x =>
    P.num x * boolToNat (evalDTree 1 1
      (prependFin x (fun j => False.elim (Nat.not_lt_zero j.val j.isLt)))
      singleBitDTree)) = P.num f2_0
  rw [sumFin_pow2_1]
  change P.num f2_0 * 1 + P.num f2_1 * 0 = P.num f2_0
  rw [Nat.mul_one, Nat.mul_zero, Nat.add_zero]

private theorem coupling_pointMass1_cost {Q : Dist 1} (hQ : isPointMass0 Q)
    (T : Coupling 1 pointMass1 Q) :
    emdCostNum T = T.tDen := by
  have hQSum : Q.num f2_0 + Q.num f2_1 = Q.den := by
    rw [← sumFin_pow2_1]
    exact Q.hSum
  have hQ1 : Q.num f2_1 = 0 := by
    have h0 : Q.num f2_0 = Q.den := hQ
    rw [h0] at hQSum
    exact add_left_eq_zero hQSum
  have hL0 := T.hLeft f2_0
  rw [sumFin_pow2_1] at hL0
  change (T.tNum f2_0 f2_0 + T.tNum f2_0 f2_1) * 1 = 0 * T.tDen at hL0
  rw [Nat.mul_one, Nat.zero_mul] at hL0
  have ht00 : T.tNum f2_0 f2_0 = 0 := add_eq_zero_left hL0
  have ht01 : T.tNum f2_0 f2_1 = 0 := add_eq_zero_right hL0
  have hR1 := T.hRight f2_1
  rw [sumFin_pow2_1, hQ1, ht01, Nat.zero_add, Nat.zero_mul] at hR1
  have ht11 : T.tNum f2_1 f2_1 = 0 := eq_zero_of_mul_pos Q.hDen hR1
  have hL1 := T.hLeft f2_1
  rw [sumFin_pow2_1] at hL1
  change (T.tNum f2_1 f2_0 + T.tNum f2_1 f2_1) * 1 = 1 * T.tDen at hL1
  rw [ht11, Nat.add_zero, Nat.mul_one, Nat.one_mul] at hL1
  unfold emdCostNum
  rw [sumFin_pow2_1, sumFin_pow2_1, sumFin_pow2_1]
  rw [ht00, ht01, hL1, ht11]
  have hh10 : hammingCount 1 f2_1 f2_0 = 1 := rfl
  rw [hh10]
  simp only [Nat.zero_mul, Nat.mul_one, Nat.zero_add, Nat.add_zero]

theorem tc1334_sanity_pointMass1_far :
    IsFarFromProp 1 isPointMass0 3 4 pointMass1 := by
  refine ⟨1, 8, Nat.zero_lt_one, Nat.zero_lt_succ 7, ?_⟩
  intro Q hQ T
  rw [coupling_pointMass1_cost hQ T]
  have hstep1 : (3 * 8 + 1 * 4) * 1 * T.tDen = 28 * T.tDen := rfl
  have hstep2 : 28 * T.tDen ≤ 32 * T.tDen :=
    Nat.mul_le_mul_right T.tDen (Nat.le_add_right 28 4)
  have hstep3 : 32 * T.tDen = T.tDen * 4 * 8 := by
    rw [Nat.mul_comm 32 T.tDen]
    exact (Nat.mul_assoc T.tDen 4 8).symm
  rw [hstep1, ← hstep3]
  exact hstep2

private theorem eps_far_bound_one {P : Dist 1} (hFar : IsFarFromProp 1 isPointMass0 3 4 P) :
    3 * P.num f2_0 < P.den := by
  rcases hFar with ⟨dNum, dDen, hdNum, _, hBound⟩
  have hSumP : P.num f2_0 + P.num f2_1 = P.den := by
    rw [← sumFin_pow2_1]
    exact P.hSum
  let T : Coupling 1 P pointMass0 := {
    tNum := fun x y => if y.val = 0 then P.num x else 0
    tDen := P.den
    htDen := P.hDen
    hLeft := by
      intro x
      rw [sumFin_pow2_1]
      change (P.num x + 0) * P.den = P.num x * P.den
      rw [Nat.add_zero]
    hRight := by
      intro y
      rw [sumFin_pow2_1]
      rcases fin2_cases y with rfl | rfl
      · change (P.num f2_0 + P.num f2_1) * 1 = 1 * P.den
        rw [Nat.mul_one, Nat.one_mul]
        exact hSumP
      · change (0 + 0) * 1 = 0 * P.den
        rw [Nat.add_zero, Nat.zero_mul, Nat.zero_mul]
  }
  have hCostB := hBound pointMass0 rfl T
  have hCostVal : emdCostNum T = P.num f2_1 := by
    unfold emdCostNum
    rw [sumFin_pow2_1, sumFin_pow2_1, sumFin_pow2_1]
    change (P.num f2_0 * hammingCount 1 f2_0 f2_0 + 0 * hammingCount 1 f2_0 f2_1) +
      (P.num f2_1 * hammingCount 1 f2_1 f2_0 + 0 * hammingCount 1 f2_1 f2_1) = P.num f2_1
    have hh00 : hammingCount 1 f2_0 f2_0 = 0 := rfl
    have hh10 : hammingCount 1 f2_1 f2_0 = 1 := rfl
    rw [hh00, hh10]
    simp only [Nat.mul_zero, Nat.zero_mul, Nat.mul_one, Nat.zero_add, Nat.add_zero]
  rw [hCostVal] at hCostB
  rw [Nat.mul_one, Nat.add_mul] at hCostB
  have hPosTerm : 0 < dNum * 4 * P.den :=
    mul_pos (mul_pos hdNum (Nat.zero_lt_succ 3)) P.hDen
  have hStrict1 : 3 * dDen * P.den < P.num f2_1 * 4 * dDen :=
    Nat.lt_of_lt_of_le (lt_add_pos (a := 3 * dDen * P.den) hPosTerm) hCostB
  have hStrict2 : dDen * (3 * P.den) < dDen * (4 * P.num f2_1) := by
    have hL : dDen * (3 * P.den) = 3 * dDen * P.den := by
      rw [← Nat.mul_assoc, Nat.mul_comm dDen 3]
    have hR : P.num f2_1 * 4 * dDen = dDen * (4 * P.num f2_1) := by
      rw [Nat.mul_comm (P.num f2_1 * 4) dDen, Nat.mul_comm (P.num f2_1) 4]
    rw [hL, ← hR]
    exact hStrict1
  have hStrict : 3 * P.den < 4 * P.num f2_1 := lt_of_mul_lt_left hStrict2
  exact reject_bound_of_far (P.num f2_0) (P.num f2_1) P.den hSumP hStrict

theorem tc1334_sanity_weak_and_strong_test_pointMass0 :
    isPointMass0 pointMass0 ∧
    IsEpsTestWeak isPointMass0 3 4 singleBitWeakAlg ∧
    IsEpsTestStrong isPointMass0 3 4 singleBitStrongAlg := by
  have hAccW : ∀ P : Dist 1, sumAcceptWeak P singleBitWeakAlg.support = P.num f2_0 := by
    intro P
    change 1 * treeAcceptWeight singleBitDTree P + 0 = P.num f2_0
    rw [Nat.one_mul, Nat.add_zero, singleBitDTree_accept_eq]
  have hAccS : ∀ P : Dist 1, sumAcceptStrong P singleBitStrongAlg.support = P.num f2_0 := by
    intro P
    change 1 * treeAcceptWeight singleBitDTree P + 0 = P.num f2_0
    rw [Nat.one_mul, Nat.add_zero, singleBitDTree_accept_eq]
  refine ⟨rfl, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro P hP
    rw [hAccW P]
    change 2 * 1 * (P.den * 1) < 3 * P.num f2_0
    rw [Nat.mul_one, Nat.mul_one]
    exact accept_bound_of_eq (P.num f2_0) P.den hP P.hDen
  · intro P hFar
    rw [hAccW P]
    change 3 * P.num f2_0 < 1 * (P.den * 1)
    rw [Nat.one_mul, Nat.mul_one]
    exact eps_far_bound_one hFar
  · intro P hP
    rw [hAccS P]
    change 2 * 1 * (P.den * 1) < 3 * P.num f2_0
    rw [Nat.mul_one, Nat.mul_one]
    exact accept_bound_of_eq (P.num f2_0) P.den hP P.hDen
  · intro P hFar
    rw [hAccS P]
    change 3 * P.num f2_0 < 1 * (P.den * 1)
    rw [Nat.one_mul, Nat.mul_one]
    exact eps_far_bound_one hFar

end DriveCurated.Batch269.TC1334
