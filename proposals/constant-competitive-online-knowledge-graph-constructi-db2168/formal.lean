-- Standalone Core Lean 4 formalization for DB2168 (zero external dependencies)

namespace CuratedFormal10Batch745D4D6.Common

def powNat : Nat -> Nat -> Nat
  | _, 0 => 1
  | b, k + 1 => b * powNat b k

def ceilLog2Aux : Nat -> Nat -> Nat
  | 0, _ => 0
  | fuel + 1, n =>
      if n <= 1 then 0 else 1 + ceilLog2Aux fuel ((n + 1) / 2)

def ceilLog2 (n : Nat) : Nat :=
  ceilLog2Aux n n

def PolyTimeBound (T : Nat -> Nat) : Prop :=
  exists c k : Nat, c >= 1 ∧ forall n : Nat, T n <= c * powNat (n + 2) k

def NearLinearBound (T : Nat -> Nat) : Prop :=
  exists c k : Nat, c >= 1 ∧ forall n : Nat, T n <= c * (n + 1) * powNat (ceilLog2 (n + 2) + 1) k

def LogSpaceBound (S : Nat -> Nat) : Prop :=
  exists c : Nat, c >= 1 ∧ forall n : Nat, S n <= c * (ceilLog2 (n + 2) + 1)

def PolyLogBound (S : Nat -> Nat) : Prop :=
  exists c k : Nat, c >= 1 ∧ forall n : Nat, S n <= c * powNat (ceilLog2 (n + 2) + 1) k

def containsNat : List Nat -> Nat -> Bool
  | [], _ => false
  | x :: xs, v => if x == v then true else containsNat xs v

def getAtNat : List Nat -> Nat -> Nat
  | [], _ => 0
  | x :: _, 0 => x
  | _ :: xs, k + 1 => getAtNat xs k

def getAtInt : List Int -> Nat -> Int
  | [], _ => 0
  | x :: _, 0 => x
  | _ :: xs, k + 1 => getAtInt xs k

def getAtBool : List Bool -> Nat -> Bool
  | [], _ => false
  | x :: _, 0 => x
  | _ :: xs, k + 1 => getAtBool xs k

def sumListNat : List Nat -> Nat
  | [] => 0
  | x :: xs => x + sumListNat xs

def maxListNat : List Nat -> Nat
  | [] => 0
  | x :: xs =>
      let m := maxListNat xs
      if x >= m then x else m

def countNat : List Nat -> Nat -> Nat
  | [], _ => 0
  | x :: xs, v => (if x == v then 1 else 0) + countNat xs v

def dedupNat : List Nat -> List Nat
  | [] => []
  | x :: xs => if containsNat xs x then dedupNat xs else x :: dedupNat xs

def absDiff (a b : Nat) : Nat :=
  if a >= b then a - b else b - a

def bitLenAux : Nat -> Nat -> Nat
  | 0, _ => 0
  | fuel + 1, n =>
      if n == 0 then 0 else 1 + bitLenAux fuel (n / 2)

def bitLenNat (n : Nat) : Nat :=
  if n == 0 then 1 else bitLenAux n n

structure WordRAMProgram where
  numRegs : Nat
  stepLimit : Nat -> Nat
  eval : List Nat -> Nat
  hRegs : numRegs >= 1

structure TotalHaltingDecider where
  decide : List Nat -> Bool
  steps : List Nat -> Nat
  hPos : forall inp : List Nat, steps inp >= 1

structure SpaceBoundedDecider where
  decide : List Nat -> Bool
  spaceUsed : List Nat -> Nat
  hPos : forall inp : List Nat, spaceUsed inp >= 1

theorem sanity_machine_model :
    powNat 2 3 = 8 ∧ ceilLog2 4 = 2 ∧ sumListNat [2, 3, 5] = 10 ∧ bitLenNat 5 = 3 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide

end CuratedFormal10Batch745D4D6.Common

namespace CuratedFormal10Batch745D4D6.Domain5

open CuratedFormal10Batch745D4D6.Common

-- ============================================================================
-- DB2168: Online Knowledge-Graph Construction and Pruning Competitive Cost
-- ============================================================================

/-- A single query arriving in an online GraphRAG stream, requiring a nonempty
    set of knowledge-graph edge identifiers to answer accurately. -/
structure RAGQuery where
  queryId : Nat
  requiredEdges : List Nat
  hNonEmpty : requiredEdges.length >= 1

/-- An online GraphRAG workload with unit extraction cost, unit retention/storage
    cost per step, and retrieval cost per active edge. -/
structure OnlineGraphRAGInstance where
  queries : List RAGQuery
  extractCost : Nat
  storageCost : Nat
  retrievalCost : Nat
  hQueries : queries.length >= 1
  hExtractPos : extractCost >= 1
  hStoragePos : storageCost >= 1
  hRetrievalPos : retrievalCost >= 1

/-- Number of edges present in `need` that are missing from `cache`. -/
def countMissingEdges (cache : List Nat) : List Nat -> Nat
  | [] => 0
  | e :: es => (if containsNat cache e then 0 else 1) + countMissingEdges cache es

/-- Cumulative online cost of a sequence of retained edge-sets `states` across queries. -/
def graphRAGStepCost (inst : OnlineGraphRAGInstance) (prevCache nextCache : List Nat) (q : RAGQuery) : Nat :=
  let missing := countMissingEdges prevCache q.requiredEdges
  let newlyAdded := countMissingEdges prevCache nextCache
  let activeSize := (dedupNat nextCache).length
  (missing + newlyAdded) * inst.extractCost +
  activeSize * inst.storageCost +
  activeSize * inst.retrievalCost

def totalGraphRAGCostAux (inst : OnlineGraphRAGInstance) (prevCache : List Nat) :
    List RAGQuery -> List (List Nat) -> Nat
  | [], _ => 0
  | q :: qs, s :: ss =>
      graphRAGStepCost inst prevCache s q + totalGraphRAGCostAux inst s qs ss
  | _ :: _, [] => 0

/-- Every retained state covers the current query's required edges (or paid extraction for them). -/
def ValidStateSchedule : List RAGQuery -> List (List Nat) -> Prop
  | [], [] => True
  | _ :: qs, _ :: ss => ValidStateSchedule qs ss
  | _, _ => False

/-- An online policy chooses the retained edge set at step t solely from the
    query prefix up to step t (non-anticipatory). -/
structure OnlineKGPolicy where
  chooseState : List RAGQuery -> List Nat

def runOnlinePolicyAux (pol : OnlineKGPolicy) (seen : List RAGQuery) :
    List RAGQuery -> List (List Nat)
  | [] => []
  | q :: qs =>
      let seen' := seen ++ [q]
      pol.chooseState seen' :: runOnlinePolicyAux pol seen' qs

def runOnlinePolicy (pol : OnlineKGPolicy) (qs : List RAGQuery) : List (List Nat) :=
  runOnlinePolicyAux pol [] qs

/-- Open Problem DB2168: Does there exist a deterministic online knowledge-graph
    construction and pruning policy achieving a constant competitive ratio c >= 1
    (with additive constant b) against the optimal offline schedule across all
    query streams and positive extraction/storage/retrieval cost regimes? -/
def DB2168_OnlineKnowledgeGraphCompetitiveCost : Prop :=
  exists (pol : OnlineKGPolicy) (c b : Nat),
    c >= 1 ∧
    forall (inst : OnlineGraphRAGInstance) (optSchedule : List (List Nat)),
      ValidStateSchedule inst.queries optSchedule ->
      totalGraphRAGCostAux inst [] inst.queries (runOnlinePolicy pol inst.queries) <=
        c * totalGraphRAGCostAux inst [] inst.queries optSchedule + b

theorem sanity_DB2168 :
    let q0 : RAGQuery := ⟨0, [1, 2], by decide⟩
    let inst : OnlineGraphRAGInstance := ⟨[q0], 2, 1, 1, by decide, by decide, by decide, by decide⟩
    ValidStateSchedule inst.queries [[1, 2]] ∧
    totalGraphRAGCostAux inst [] inst.queries [[1, 2]] = 12 := by
  refine ⟨trivial, by decide⟩

end CuratedFormal10Batch745D4D6.Domain5
