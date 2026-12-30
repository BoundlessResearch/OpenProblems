/-!
Open Problem TC1319 (`LIPIcs.ICALP.2018.19`, Section 1.1 & Table 1; `arXiv:1804.10791`):
Given an undirected edge-weighted Steiner tree instance `I`, an optimal Steiner
tree `S` of `I` (`rho = 1`), and a locally modified instance `I'` obtained by
adding a single vertex (which may be either a terminal or a Steiner vertex)
along with incident weighted edges, does there exist a polynomial-time
approximation scheme (PTAS) for Steiner tree reoptimization under single vertex
addition?

Primary Source:
- Davide Bilò,
  "New algorithms for Steiner tree reoptimization",
  ICALP 2018, LIPIcs vol. 107, pp. 19:1-19:15 (arXiv:1804.10791),
  Section 1.1, Table 1, and Section 2.
-/

namespace DriveCurated.Batch265.TC1319

-- =========================================================================
-- Prefix-Free Binary Encoding & Deterministic Halting Turing Machines
-- =========================================================================

def natToBitsAux : Nat → Nat → List Bool
  | 0, _ => []
  | _ + 1, 0 => []
  | fuel + 1, n => (if n % 2 = 1 then true else false) :: natToBitsAux fuel (n / 2)

def natToBits (n : Nat) : List Bool :=
  natToBitsAux (n + 1) n

def tagBits : List Bool → List Bool
  | [] => [false]
  | b :: bs => true :: b :: tagBits bs

def encodeBoolPF (b : Bool) : List Bool := [b]

def encodeNatPF (n : Nat) : List Bool :=
  tagBits (natToBits n)

inductive Move : Type
  | left | stay | right
  deriving DecidableEq

def moveHead (h : Nat) : Move → Nat
  | .left => h - 1
  | .stay => h
  | .right => h + 1

def readTape : List (Option Bool) → Nat → Option Bool
  | [], _ => none
  | x :: _, 0 => x
  | _ :: xs, k + 1 => readTape xs k

def writeTape : List (Option Bool) → Nat → Option Bool → List (Option Bool)
  | [], 0, v => [v]
  | [], k + 1, v => none :: writeTape [] k v
  | _ :: xs, 0, v => v :: xs
  | x :: xs, k + 1, v => x :: writeTape xs k v

structure DetOutTM : Type where
  numStates : Nat
  start : Fin numStates
  step : Fin numStates → Option Bool → Option (Fin numStates × Option Bool × Move × Option Bool)

def runDetOutLoop (tm : DetOutTM) (q : Fin tm.numStates) (tape : List (Option Bool))
    (head : Nat) (out : List Bool) : Nat → Option (List Bool)
  | 0 => none
  | fuel + 1 =>
    match tm.step q (readTape tape head) with
    | none => some out
    | some (q', w, m, ob) =>
      let out' := match ob with | none => out | some b => out ++ [b]
      runDetOutLoop tm q' (writeTape tape head w) (moveHead head m) out' fuel

def runDetOut (tm : DetOutTM) (inp : List Bool) (fuel : Nat) : Option (List Bool) :=
  runDetOutLoop tm tm.start (inp.map some) 0 [] fuel

def polyBound (c d n : Nat) : Nat := c * (n + 1) ^ d

-- =========================================================================
-- Undirected Steiner Tree Instances, Subgraph Cost & Single Vertex Addition
-- =========================================================================

structure STPInstance : Type where
  n : Nat
  hVerts : 0 < n
  adj : Fin n → Fin n → Bool
  w : Fin n → Fin n → Nat
  R : Fin n → Bool
  adjIrrefl : ∀ v : Fin n, adj v v = false
  adjSymm : ∀ u v : Fin n, adj u v = adj v u
  wSymm : ∀ u v : Fin n, w u v = w v u
  hasTerm : ∃ t : Fin n, R t = true

def ValidSubgraph {n : Nat} (adj : Fin n → Fin n → Bool) (T : Fin n → Fin n → Bool) : Prop :=
  (∀ u v : Fin n, T u v = T v u) ∧
  (∀ u v : Fin n, T u v = true → adj u v = true)

def ConnectedIn {n : Nat} (T : Fin n → Fin n → Bool) (u v : Fin n) : Prop :=
  ∃ (k : Nat), k ≤ n ∧
    ∃ p : Fin (k + 1) → Fin n,
      p ⟨0, Nat.zero_lt_succ k⟩ = u ∧
      p ⟨k, Nat.lt_succ_self k⟩ = v ∧
      ∀ i : Fin k,
        T (p ⟨i.val, Nat.lt_trans i.isLt (Nat.lt_succ_self k)⟩)
          (p ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) = true

def IsSteinerSolution (I : STPInstance) (T : Fin I.n → Fin I.n → Bool) : Prop :=
  ValidSubgraph I.adj T ∧
  ∀ u v : Fin I.n, I.R u = true → I.R v = true → ConnectedIn T u v

def sumRowUpperAux (n : Nat) (w : Fin n → Fin n → Nat) (T : Fin n → Fin n → Bool)
    (u : Fin n) : (j : Nat) → j ≤ n → Nat
  | 0, _ => 0
  | j + 1, hj =>
    let rest := sumRowUpperAux n w T u j (Nat.le_of_succ_le hj)
    let v : Fin n := ⟨j, hj⟩
    match decide (u.val < j) && T u v with
    | true => rest + w u v
    | false => rest

def sumMatrixUpperAux (n : Nat) (w : Fin n → Fin n → Nat) (T : Fin n → Fin n → Bool) :
    (i : Nat) → i ≤ n → Nat
  | 0, _ => 0
  | i + 1, hi =>
    sumMatrixUpperAux n w T i (Nat.le_of_succ_le hi) +
    sumRowUpperAux n w T ⟨i, hi⟩ n (Nat.le_refl n)

/-- Cost of a symmetric undirected subgraph `T`, summing each edge `{u, v}` (`u < v`) once. -/
def subgraphCost (n : Nat) (w : Fin n → Fin n → Nat) (T : Fin n → Fin n → Bool) : Nat :=
  sumMatrixUpperAux n w T n (Nat.le_refl n)

def IsOptimalSteinerSolution (I : STPInstance) (S : Fin I.n → Fin I.n → Bool) : Prop :=
  IsSteinerSolution I S ∧
  ∀ T : Fin I.n → Fin I.n → Bool,
    IsSteinerSolution I T → subgraphCost I.n I.w S ≤ subgraphCost I.n I.w T

structure VertexAdditionExt (I : STPInstance) : Type where
  newAdj : Fin I.n → Bool
  newWeight : Fin I.n → Nat
  newIsTerminal : Bool

def extAdj (I : STPInstance) (ext : VertexAdditionExt I) (u v : Fin (I.n + 1)) : Bool :=
  if hu : u.val < I.n then
    if hv : v.val < I.n then I.adj ⟨u.val, hu⟩ ⟨v.val, hv⟩
    else ext.newAdj ⟨u.val, hu⟩
  else
    if hv : v.val < I.n then ext.newAdj ⟨v.val, hv⟩
    else false

def extWeight (I : STPInstance) (ext : VertexAdditionExt I) (u v : Fin (I.n + 1)) : Nat :=
  if hu : u.val < I.n then
    if hv : v.val < I.n then I.w ⟨u.val, hu⟩ ⟨v.val, hv⟩
    else ext.newWeight ⟨u.val, hu⟩
  else
    if hv : v.val < I.n then ext.newWeight ⟨v.val, hv⟩
    else 0

def extTerm (I : STPInstance) (ext : VertexAdditionExt I) (u : Fin (I.n + 1)) : Bool :=
  if hu : u.val < I.n then I.R ⟨u.val, hu⟩ else ext.newIsTerminal

def applyVertexAddition (I : STPInstance) (ext : VertexAdditionExt I) : STPInstance where
  n := I.n + 1
  hVerts := Nat.zero_lt_succ I.n
  adj := extAdj I ext
  w := extWeight I ext
  R := extTerm I ext
  adjIrrefl := by
    intro v
    dsimp [extAdj]
    by_cases hv : v.val < I.n
    · simp [hv]
      exact I.adjIrrefl ⟨v.val, hv⟩
    · simp [hv]
  adjSymm := by
    intro u v
    dsimp [extAdj]
    by_cases hu : u.val < I.n <;> by_cases hv : v.val < I.n
    · simp [hu, hv]
      exact I.adjSymm ⟨u.val, hu⟩ ⟨v.val, hv⟩
    · simp [hu, hv]
    · simp [hu, hv]
    · simp [hu, hv]
  wSymm := by
    intro u v
    dsimp [extWeight]
    by_cases hu : u.val < I.n <;> by_cases hv : v.val < I.n
    · simp [hu, hv]
      exact I.wSymm ⟨u.val, hu⟩ ⟨v.val, hv⟩
    · simp [hu, hv]
    · simp [hu, hv]
    · simp [hu, hv]
  hasTerm := by
    rcases I.hasTerm with ⟨t, ht⟩
    refine ⟨⟨t.val, Nat.lt_succ_of_lt t.isLt⟩, ?_⟩
    dsimp [extTerm]
    simp [t.isLt, ht]

-- =========================================================================
-- Prefix-Free Binary Encoding & Output Subgraph Decoding
-- =========================================================================

def encodeBoolRowAux (n : Nat) (f : Fin n → Bool) : (j : Nat) → j ≤ n → List Bool
  | 0, _ => []
  | j + 1, hj => encodeBoolRowAux n f j (Nat.le_of_succ_le hj) ++ [f ⟨j, hj⟩]

def encodeBoolMatrixAux (n : Nat) (m : Fin n → Fin n → Bool) : (i : Nat) → i ≤ n → List Bool
  | 0, _ => []
  | i + 1, hi =>
    encodeBoolMatrixAux n m i (Nat.le_of_succ_le hi) ++
    encodeBoolRowAux n (m ⟨i, hi⟩) n (Nat.le_refl n)

def encodeNatRowAux (n : Nat) (f : Fin n → Nat) : (j : Nat) → j ≤ n → List Bool
  | 0, _ => []
  | j + 1, hj => encodeNatRowAux n f j (Nat.le_of_succ_le hj) ++ encodeNatPF (f ⟨j, hj⟩)

def encodeNatMatrixAux (n : Nat) (m : Fin n → Fin n → Nat) : (i : Nat) → i ≤ n → List Bool
  | 0, _ => []
  | i + 1, hi =>
    encodeNatMatrixAux n m i (Nat.le_of_succ_le hi) ++
    encodeNatRowAux n (m ⟨i, hi⟩) n (Nat.le_refl n)

def encodeBoolVecAux (n : Nat) (f : Fin n → Bool) : (i : Nat) → i ≤ n → List Bool
  | 0, _ => []
  | i + 1, hi => encodeBoolVecAux n f i (Nat.le_of_succ_le hi) ++ [f ⟨i, hi⟩]

def encodeNatVecAux (n : Nat) (f : Fin n → Nat) : (i : Nat) → i ≤ n → List Bool
  | 0, _ => []
  | i + 1, hi => encodeNatVecAux n f i (Nat.le_of_succ_le hi) ++ encodeNatPF (f ⟨i, hi⟩)

def encodeTC1319PF (I : STPInstance) (S : Fin I.n → Fin I.n → Bool)
    (ext : VertexAdditionExt I) : List Bool :=
  encodeNatPF I.n ++
  encodeBoolMatrixAux I.n I.adj I.n (Nat.le_refl I.n) ++
  encodeNatMatrixAux I.n I.w I.n (Nat.le_refl I.n) ++
  encodeBoolVecAux I.n I.R I.n (Nat.le_refl I.n) ++
  encodeBoolMatrixAux I.n S I.n (Nat.le_refl I.n) ++
  encodeBoolVecAux I.n ext.newAdj I.n (Nat.le_refl I.n) ++
  encodeNatVecAux I.n ext.newWeight I.n (Nat.le_refl I.n) ++
  encodeBoolPF ext.newIsTerminal

def boolAt : List Bool → Nat → Bool
  | [], _ => false
  | b :: _, 0 => b
  | _ :: bs, k + 1 => boolAt bs k

def decodeMatrix (m : Nat) (bits : List Bool) (u v : Fin m) : Bool :=
  boolAt bits (u.val * m + v.val)

/-- Open Problem TC1319 (`LIPIcs.ICALP.2018.19`, Section 1.1 & Table 1):
    For every accuracy parameter `eps = 1 / q` (`q >= 1`), does there exist a
    deterministic polynomial-time algorithm that, given a Steiner tree instance `I`,
    an optimal Steiner tree `S` of `I`, and a single-vertex addition `ext` yielding a
    feasible instance `I'`, outputs a Steiner solution `S'` of `I'` with
    `cost(S') <= (1 + 1/q) * OPT(I')`? -/
def TC1319_SteinerTreeReoptVertexAdditionPTAS : Prop :=
  ∀ (q : Nat), 1 ≤ q →
    ∃ (tm : DetOutTM) (c d : Nat),
      ∀ (I : STPInstance) (S : Fin I.n → Fin I.n → Bool) (ext : VertexAdditionExt I),
        IsOptimalSteinerSolution I S →
        (∃ T0 : Fin (I.n + 1) → Fin (I.n + 1) → Bool,
          IsSteinerSolution (applyVertexAddition I ext) T0) →
        let I' := applyVertexAddition I ext
        let inp := encodeTC1319PF I S ext
        ∃ out : List Bool,
          runDetOut tm inp (polyBound c d inp.length) = some out ∧
          out.length = I'.n * I'.n ∧
          let S' := decodeMatrix I'.n out
          IsSteinerSolution I' S' ∧
          ∀ T' : Fin I'.n → Fin I'.n → Bool,
            IsSteinerSolution I' T' →
            q * subgraphCost I'.n I'.w S' ≤ (q + 1) * subgraphCost I'.n I'.w T'

-- =========================================================================
-- Sanity Witness: 3-Vertex Triangle + Added Steiner Vertex 3
-- =========================================================================

def w3Adj (u v : Fin 3) : Bool := decide (u ≠ v)

def w3Weight (u v : Fin 3) : Nat :=
  if u = v then 0
  else if (u.val == 0 && v.val == 2) || (u.val == 2 && v.val == 0) then 3
  else 2

def w3Term (u : Fin 3) : Bool :=
  (u.val == 0) || (u.val == 2)

def witnessI3 : STPInstance where
  n := 3
  hVerts := Nat.zero_lt_succ 2
  adj := w3Adj
  w := w3Weight
  R := w3Term
  adjIrrefl := by
    intro v
    rcases v with ⟨vv, hv⟩
    have hv3 : vv = 0 ∨ vv = 1 ∨ vv = 2 := by omega
    rcases hv3 with rfl | rfl | rfl <;> rfl
  adjSymm := by
    intro u v
    rcases u with ⟨uv, hu⟩
    rcases v with ⟨vv, hv⟩
    have hu3 : uv = 0 ∨ uv = 1 ∨ uv = 2 := by omega
    have hv3 : vv = 0 ∨ vv = 1 ∨ vv = 2 := by omega
    rcases hu3 with rfl | rfl | rfl <;>
    rcases hv3 with rfl | rfl | rfl <;> rfl
  wSymm := by
    intro u v
    rcases u with ⟨uv, hu⟩
    rcases v with ⟨vv, hv⟩
    have hu3 : uv = 0 ∨ uv = 1 ∨ uv = 2 := by omega
    have hv3 : vv = 0 ∨ vv = 1 ∨ vv = 2 := by omega
    rcases hu3 with rfl | rfl | rfl <;>
    rcases hv3 with rfl | rfl | rfl <;> rfl
  hasTerm := ⟨⟨0, by omega⟩, rfl⟩

def witnessS3 (u v : Fin 3) : Bool :=
  (u.val == 0 && v.val == 2) || (u.val == 2 && v.val == 0)

def witnessExt : VertexAdditionExt witnessI3 where
  newAdj := fun u => (u.val == 0) || (u.val == 2)
  newWeight := fun _ => 1
  newIsTerminal := false

def witnessS4 (u v : Fin 4) : Bool :=
  (u.val == 0 && v.val == 3) || (u.val == 3 && v.val == 0) ||
  (u.val == 2 && v.val == 3) || (u.val == 3 && v.val == 2)

private theorem path_cut_cross {n : Nat} (T : Fin n → Fin n → Bool) (P : Fin n → Bool) :
    ∀ (k : Nat) (p : Fin (k + 1) → Fin n),
      P (p ⟨0, Nat.zero_lt_succ k⟩) = false →
      P (p ⟨k, Nat.lt_succ_self k⟩) = true →
      (∀ i : Fin k,
        T (p ⟨i.val, Nat.lt_trans i.isLt (Nat.lt_succ_self k)⟩)
          (p ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) = true) →
      ∃ u v : Fin n, P u = false ∧ P v = true ∧ T u v = true := by
  intro k
  induction k with
  | zero =>
    intro p h0 h1 _
    rw [h0] at h1
    cases h1
  | succ k' ih =>
    intro p h0 hEnd hEdge
    by_cases hMid : P (p ⟨k', Nat.lt_succ_of_lt (Nat.lt_succ_self k')⟩) = true
    · exact ih (fun i => p ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) h0 hMid
        (fun i => hEdge ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
    · have hMidF : P (p ⟨k', Nat.lt_succ_of_lt (Nat.lt_succ_self k')⟩) = false := by
        cases hval : P (p ⟨k', Nat.lt_succ_of_lt (Nat.lt_succ_self k')⟩) with
        | false => rfl
        | true => exact False.elim (hMid hval)
      refine ⟨p ⟨k', Nat.lt_succ_of_lt (Nat.lt_succ_self k')⟩,
              p ⟨k' + 1, Nat.lt_succ_self (k' + 1)⟩,
              hMidF, hEnd, hEdge ⟨k', Nat.lt_succ_self k'⟩⟩

private theorem w3_cost_form (T : Fin 3 → Fin 3 → Bool) :
    subgraphCost 3 w3Weight T =
      (if T ⟨0, by decide⟩ ⟨1, by decide⟩ then 2 else 0) +
      (if T ⟨0, by decide⟩ ⟨2, by decide⟩ then 3 else 0) +
      (if T ⟨1, by decide⟩ ⟨2, by decide⟩ then 2 else 0) := by
  have h : ∀ (b01 b02 b12 : Bool),
      T ⟨0, by decide⟩ ⟨1, by decide⟩ = b01 →
      T ⟨0, by decide⟩ ⟨2, by decide⟩ = b02 →
      T ⟨1, by decide⟩ ⟨2, by decide⟩ = b12 →
      subgraphCost 3 w3Weight T =
        (if b01 then 2 else 0) + (if b02 then 3 else 0) + (if b12 then 2 else 0) := by
    intro b01 b02 b12 h01 h02 h12
    have h01' : T 0 1 = b01 := h01
    have h02' : T 0 2 = b02 := h02
    have h12' : T 1 2 = b12 := h12
    dsimp [subgraphCost, sumMatrixUpperAux, sumRowUpperAux, w3Weight]
    rw [h01', h02', h12']
    cases b01 <;> cases b02 <;> cases b12 <;> rfl
  exact h _ _ _ rfl rfl rfl

private theorem witness_S3_opt : IsOptimalSteinerSolution witnessI3 witnessS3 := by
  refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
  · intro u v
    rcases u with ⟨uv, hu⟩
    rcases v with ⟨vv, hv⟩
    have hu' : uv < 3 := hu
    have hv' : vv < 3 := hv
    have hu3 : uv = 0 ∨ uv = 1 ∨ uv = 2 := by omega
    have hv3 : vv = 0 ∨ vv = 1 ∨ vv = 2 := by omega
    rcases hu3 with rfl | rfl | rfl <;>
    rcases hv3 with rfl | rfl | rfl <;> rfl
  · intro u v hS
    rcases u with ⟨uv, hu⟩
    rcases v with ⟨vv, hv⟩
    have hu' : uv < 3 := hu
    have hv' : vv < 3 := hv
    have hu3 : uv = 0 ∨ uv = 1 ∨ uv = 2 := by omega
    have hv3 : vv = 0 ∨ vv = 1 ∨ vv = 2 := by omega
    rcases hu3 with rfl | rfl | rfl <;>
    rcases hv3 with rfl | rfl | rfl
    all_goals
      first
      | exact rfl
      | exact Bool.noConfusion hS
  · intro u v hu hv
    rcases u with ⟨uv, h1⟩
    rcases v with ⟨vv, h2⟩
    have h1' : uv < 3 := h1
    have h2' : vv < 3 := h2
    have hu3 : uv = 0 ∨ uv = 1 ∨ uv = 2 := by omega
    have hv3 : vv = 0 ∨ vv = 1 ∨ vv = 2 := by omega
    rcases hu3 with rfl | rfl | rfl <;>
    rcases hv3 with rfl | rfl | rfl
    all_goals
      first
      | exact Bool.noConfusion hu
      | exact Bool.noConfusion hv
      | exact ⟨0, Nat.zero_le _, fun _ => ⟨0, Nat.zero_lt_succ 2⟩, rfl, rfl,
          fun i => False.elim (Nat.not_lt_zero i.val i.isLt)⟩
      | exact ⟨0, Nat.zero_le _, fun _ => ⟨2, (by decide : 2 < 3)⟩, rfl, rfl,
          fun i => False.elim (Nat.not_lt_zero i.val i.isLt)⟩
      | exact ⟨1, (by decide : 1 ≤ 3),
          fun i => if i.val = 0 then ⟨0, Nat.zero_lt_succ 2⟩ else ⟨2, (by decide : 2 < 3)⟩,
          rfl, rfl,
          fun i => by
            rcases i with ⟨iv, hi⟩
            match iv with
            | 0 => rfl
            | k + 1 => exact False.elim (Nat.not_lt_zero k (Nat.lt_of_succ_lt_succ hi))⟩
      | exact ⟨1, (by decide : 1 ≤ 3),
          fun i => if i.val = 0 then ⟨2, (by decide : 2 < 3)⟩ else ⟨0, Nat.zero_lt_succ 2⟩,
          rfl, rfl,
          fun i => by
            rcases i with ⟨iv, hi⟩
            match iv with
            | 0 => rfl
            | k + 1 => exact False.elim (Nat.not_lt_zero k (Nat.lt_of_succ_lt_succ hi))⟩
  · intro T ⟨_, hTConn⟩
    have hConn := hTConn ⟨0, (by decide : 0 < 3)⟩ ⟨2, (by decide : 2 < 3)⟩ rfl rfl
    rcases hConn with ⟨k, _, p, hp0, hpk, hpedge⟩
    have hCut1 := path_cut_cross T (fun x => decide (x.val ≠ 0)) k p
      (by rw [hp0]; rfl) (by rw [hpk]; rfl) hpedge
    have hCut2 := path_cut_cross T (fun x => decide (x.val = 2)) k p
      (by rw [hp0]; rfl) (by rw [hpk]; rfl) hpedge
    have h01_or_02 : T ⟨0, (by decide : 0 < 3)⟩ ⟨1, (by decide : 1 < 3)⟩ = true ∨
        T ⟨0, (by decide : 0 < 3)⟩ ⟨2, (by decide : 2 < 3)⟩ = true := by
      rcases hCut1 with ⟨u, v, huF, hvT, huv⟩
      rcases u with ⟨uv, hu⟩
      rcases v with ⟨vv, hv⟩
      have hu' : uv < 3 := hu
      have hv' : vv < 3 := hv
      have hu3 : uv = 0 ∨ uv = 1 ∨ uv = 2 := by omega
      have hv3 : vv = 0 ∨ vv = 1 ∨ vv = 2 := by omega
      rcases hu3 with rfl | rfl | rfl
      · rcases hv3 with rfl | rfl | rfl
        · exact Bool.noConfusion hvT
        · exact Or.inl huv
        · exact Or.inr huv
      · exact Bool.noConfusion huF
      · exact Bool.noConfusion huF
    have h02_or_12 : T ⟨0, (by decide : 0 < 3)⟩ ⟨2, (by decide : 2 < 3)⟩ = true ∨
        T ⟨1, (by decide : 1 < 3)⟩ ⟨2, (by decide : 2 < 3)⟩ = true := by
      rcases hCut2 with ⟨u, v, huF, hvT, huv⟩
      rcases u with ⟨uv, hu⟩
      rcases v with ⟨vv, hv⟩
      have hu' : uv < 3 := hu
      have hv' : vv < 3 := hv
      have hu3 : uv = 0 ∨ uv = 1 ∨ uv = 2 := by omega
      have hv3 : vv = 0 ∨ vv = 1 ∨ vv = 2 := by omega
      rcases hv3 with rfl | rfl | rfl
      · exact Bool.noConfusion hvT
      · exact Bool.noConfusion hvT
      · rcases hu3 with rfl | rfl | rfl
        · exact Or.inl huv
        · exact Or.inr huv
        · exact Bool.noConfusion huF
    have hCases : T ⟨0, (by decide : 0 < 3)⟩ ⟨2, (by decide : 2 < 3)⟩ = true ∨
        (T ⟨0, (by decide : 0 < 3)⟩ ⟨1, (by decide : 1 < 3)⟩ = true ∧
         T ⟨1, (by decide : 1 < 3)⟩ ⟨2, (by decide : 2 < 3)⟩ = true) := by
      rcases h01_or_02 with h01 | h02
      · rcases h02_or_12 with h02 | h12
        · exact Or.inl h02
        · exact Or.inr ⟨h01, h12⟩
      · exact Or.inl h02
    have hCostForm :
        subgraphCost witnessI3.n witnessI3.w T =
          (if T ⟨0, (by decide : 0 < 3)⟩ ⟨1, (by decide : 1 < 3)⟩ then 2 else 0) +
          (if T ⟨0, (by decide : 0 < 3)⟩ ⟨2, (by decide : 2 < 3)⟩ then 3 else 0) +
          (if T ⟨1, (by decide : 1 < 3)⟩ ⟨2, (by decide : 2 < 3)⟩ then 2 else 0) :=
      w3_cost_form T
    have hS3Cost : subgraphCost witnessI3.n witnessI3.w witnessS3 = 3 := rfl
    rw [hS3Cost, hCostForm]
    rcases hCases with h02 | ⟨h01, h12⟩
    · rw [h02]
      cases T ⟨0, (by decide : 0 < 3)⟩ ⟨1, (by decide : 1 < 3)⟩ <;>
      cases T ⟨1, (by decide : 1 < 3)⟩ ⟨2, (by decide : 2 < 3)⟩ <;> decide
    · rw [h01, h12]
      cases T ⟨0, (by decide : 0 < 3)⟩ ⟨2, (by decide : 2 < 3)⟩ <;> decide

theorem tc1319_sanity_witness :
    IsOptimalSteinerSolution witnessI3 witnessS3 ∧
    subgraphCost witnessI3.n witnessI3.w witnessS3 = 3 ∧
    subgraphCost (applyVertexAddition witnessI3 witnessExt).n
      (applyVertexAddition witnessI3 witnessExt).w witnessS4 = 2 := by
  exact ⟨witness_S3_opt, rfl, rfl⟩

end DriveCurated.Batch265.TC1319
