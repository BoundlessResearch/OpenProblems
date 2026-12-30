/-!
# DB968: FPT Complexity of Exact Class Probabilities in BID Probabilistic Databases by Incidence Treewidth

Primary source:
  Sotiris Kanellopoulos, Ioannis Koutras, and Aris Pagourtzis,
  "The Complexity of Computing Class Probabilities in BID Probabilistic Databases",
  SOFSEM 2027 / arXiv:2609.21245v2 [cs.DS] (22 Nov 2026), Abstract & Section 6.
  URL: https://arxiv.org/abs/2609.21245

Verbatim open quote (arXiv:2609.21245v2, Abstract & Section 6):
  "Finally, we show that augmenting the problem with certain compatibility constraints between
  block realizations renders it #XLP- and #XALP-hard parameterized by pathwidth and treewidth
  respectively, ruling out FPT algorithms under standard assumptions. We leave as an open
  question whether this also holds in the absence of compatibility constraints."
  (Section 6: "The primary question arising from our work is arguably whether ClassProb is FPT
  parameterized by the pathwidth or the treewidth of the incidence graph.")

Formalization notes:
  - Re-formalized from scratch against arXiv:2609.21245v2, fixing all four fatal defects in
    Batch 226 `Domain5_DatabasesDMIR.lean`:
    1. Exact block distributions: every block `b` realizes exactly one tuple type `t`
       (`∑_t prob b t = denom`), and target multiplicities satisfy `∑_t target t = numBlocks`,
       matching Section 2 of arXiv:2609.21245v2 (no spurious `none` imputation).
    2. Full **binary** injective prefix-free encoding `encodeBIDInstance` serializing
       `numBlocks`, `numTypes`, `denom`, the entire `prob` matrix, and `target` in binary
       (fixing Batch 226's omitted `prob` table and exponential unary encoding of `denom`).
    3. Valid rooted tree decomposition `IncidenceTreeDecomp db w` with unique root `0`,
       strict parent ordering `p.val < i.val`, vertex & edge coverage, and the exact
       connected-subtree running intersection property (fixing Batch 226's vacuous
       `parent := none` treewidth-1 loophole and broken `p.val ≤ j.val` condition).
    4. Parameterized strictly by incidence-graph treewidth `tw` ALONE (`f tw * (|enc| + 1)^c`,
       fixing Batch 226's `(numTypes, tw)` collapse since `tw ≤ numTypes`), deciding the
       exact binary length and bit positions of the scaled numerator `exactClassProb`.
  - Sanity theorems verify `exactClassProb` and a valid width-1 `IncidenceTreeDecomp` on a
    1-block, 2-type BID database.
-/

namespace DriveCurated.Batch226.DB968

/-! ### Self-Contained Deterministic One-Tape Turing Machine & Binary Encoding -/

/-- Transition table entry: `(nextState, writeSymbol, moveRight)`. -/
structure TMTrans (q : Nat) where
  nextState : Fin q
  writeSym : Option Bool
  moveRight : Bool

/-- A deterministic one-tape Turing machine with `q` states and accepting states `accept`. -/
structure DetTM where
  numStates : Nat
  statesPos : 1 ≤ numStates
  accept : Fin numStates → Bool
  step : Fin numStates → Option Bool → Option (TMTrans numStates)

/-- Execute `M` for at most `fuel` steps starting at head position `0` in state `0`. -/
def DetTM.runAux (M : DetTM) : Nat → Fin M.numStates → Int → (Int → Option Bool) → Bool
  | 0, st, _, _ => M.accept st
  | fuel + 1, st, head, tape =>
    match M.step st (tape head) with
    | none => M.accept st
    | some tr =>
      let tape' : Int → Option Bool := fun i => if i = head then tr.writeSym else tape i
      let head' : Int := if tr.moveRight then head + 1 else head - 1
      M.runAux fuel tr.nextState head' tape'

/-- Initialize tape with Boolean input `bs` at cells `0 .. bs.length - 1` and `none` elsewhere. -/
def initTape (bs : List Bool) : Int → Option Bool :=
  fun i =>
    if h : 0 ≤ i ∧ i.toNat < bs.length then
      some (bs[i.toNat]'h.2)
    else
      none

/-- Run `M` on Boolean input `bs` for at most `steps` steps. -/
def DetTM.run (M : DetTM) (steps : Nat) (bs : List Bool) : Bool :=
  M.runAux steps ⟨0, M.statesPos⟩ 0 (initTape bs)

/-- Binary digits of `n` (LSB first). -/
def natToBits : Nat → List Bool
  | 0 => []
  | n + 1 =>
    let m := n + 1
    (m % 2 == 1) :: natToBits (m / 2)
termination_by n => n

/-- Self-delimiting binary encoding (doubled bits + `01` terminator) of a natural number. -/
def encodeNatBin (n : Nat) : List Bool :=
  (natToBits n).flatMap (fun b => [b, b]) ++ [false, true]

/-! ### Block-Independent Disjoint (BID) Probabilistic Databases (`arXiv:2609.21245v2`) -/

/-- A Block-Independent Disjoint (BID) probabilistic database with `numBlocks` independent
    blocks, `numTypes` feasible tuple types, and exact rational probabilities `prob b t / denom`
    summing to `1` (`denom`) in every block (Section 2 of `arXiv:2609.21245v2`). -/
structure BIDDatabase where
  numBlocks : Nat
  numTypes : Nat
  denom : Nat
  denomPos : denom ≥ 1
  blockPos : numBlocks ≥ 1
  typePos : numTypes ≥ 1
  prob : Fin numBlocks → Fin numTypes → Nat
  blockSumEq : ∀ b : Fin numBlocks,
    ((List.finRange numTypes).foldl (fun acc t => acc + prob b t) 0) = denom

/-- Recursive exact sum of scaled world weights matching remaining multiplicities `rem`
    over blocks `0 .. k - 1` (each block chooses exactly one tuple type `t`). -/
def BIDDatabase.classProbAux (db : BIDDatabase) : Nat → List Nat → Nat
  | 0, rem => if rem.all (fun c => c == 0) then 1 else 0
  | k + 1, rem =>
    if hk : k < db.numBlocks then
      let b : Fin db.numBlocks := ⟨k, hk⟩
      (List.finRange db.numTypes).foldl (fun acc t =>
        let cur := rem.getD t.val 0
        if cur > 0 then
          acc + db.prob b t * db.classProbAux k (rem.set t.val (cur - 1))
        else acc) 0
    else 0

/-- Exact scaled class probability `Pr[multiset = target] * denom ^ numBlocks`. -/
def BIDDatabase.exactClassProb (db : BIDDatabase) (target : Fin db.numTypes → Nat) : Nat :=
  db.classProbAux db.numBlocks ((List.finRange db.numTypes).map target)

/-- Valid rooted tree decomposition of width `≤ w` for the bipartite block-tuple incidence
    graph `H = (B ∪ T, E)` of `db` (blocks `0 .. numBlocks - 1`, types
    `numBlocks .. numBlocks + numTypes - 1`, edge `(b, numBlocks + t)` iff `prob b t > 0`). -/
structure IncidenceTreeDecomp (db : BIDDatabase) (w : Nat) where
  numBags : Nat
  numBagsPos : numBags ≥ 1
  parent : Fin numBags → Option (Fin numBags)
  rootNone : parent ⟨0, numBagsPos⟩ = none
  nonrootParent : ∀ i : Fin numBags, i.val > 0 →
    ∃ p : Fin numBags, parent i = some p ∧ p.val < i.val
  bag : Fin numBags → List Nat
  widthBound : ∀ i : Fin numBags, (bag i).length ≤ w + 1
  vertexCovered : ∀ v : Nat, v < db.numBlocks + db.numTypes →
    ∃ i : Fin numBags, v ∈ bag i
  edgeCovered : ∀ (b : Fin db.numBlocks) (t : Fin db.numTypes),
    db.prob b t > 0 →
    ∃ i : Fin numBags, b.val ∈ bag i ∧ (db.numBlocks + t.val) ∈ bag i
  /-- Exact connected-subtree running intersection property: for every vertex `v` appearing
      in at least one bag, there is a unique top bag `r` containing `v` such that every
      other bag containing `v` has its parent also containing `v`. -/
  runningIntersection : ∀ v : Nat, (∃ i : Fin numBags, v ∈ bag i) →
    ∃ r : Fin numBags, v ∈ bag r ∧
      ∀ i : Fin numBags, v ∈ bag i → i ≠ r →
        ∃ p : Fin numBags, parent i = some p ∧ v ∈ bag p

/-- Full injective prefix-free binary encoding of a BID `ClassProb` instance `(db, target)`
    plus a bit-position query `(bitIdx, isLenQuery)`. -/
def encodeBIDBitQuery (db : BIDDatabase) (target : Fin db.numTypes → Nat)
    (bitIdx : Nat) (isLenQuery : Bool) : List Bool :=
  encodeNatBin db.numBlocks ++
  encodeNatBin db.numTypes ++
  encodeNatBin db.denom ++
  ((List.finRange db.numBlocks).flatMap fun b =>
    (List.finRange db.numTypes).flatMap fun t => encodeNatBin (db.prob b t)) ++
  ((List.finRange db.numTypes).flatMap fun t => encodeNatBin (target t)) ++
  encodeNatBin bitIdx ++
  [isLenQuery]

/-- **DB968 (Kanellopoulos, Koutras & Pagourtzis 2026, Abstract & Section 6)**:
    In the absence of compatibility constraints between block realizations, is computing the
    exact class probability `ClassProb` in BID probabilistic databases fixed-parameter
    tractable (FPT) parameterized by the treewidth `tw` of the block-tuple incidence graph
    alone? (Formalized via FPT computation of the exact binary representation of the scaled
    numerator `exactClassProb` in time `f(tw) * (|enc| + 1)^c`.) -/
def BIDClassProbabilitiesFPTByTreewidth : Prop :=
  ∃ (M : DetTM) (c : Nat) (f : Nat → Nat),
    ∀ (db : BIDDatabase) (tw : Nat),
      Nonempty (IncidenceTreeDecomp db tw) →
      ∀ (target : Fin db.numTypes → Nat),
        ((List.finRange db.numTypes).foldl (fun acc t => acc + target t) 0) = db.numBlocks →
        let bits := natToBits (db.exactClassProb target)
        (∀ bitIdx : Nat,
          let bsLen := encodeBIDBitQuery db target bitIdx true
          (bitIdx < bits.length) ↔
            M.run (f tw * (bsLen.length + 1) ^ c) bsLen = true) ∧
        (∀ bitIdx : Nat,
          let bsVal := encodeBIDBitQuery db target bitIdx false
          (bits.getD bitIdx false = true) ↔
            M.run (f tw * (bsVal.length + 1) ^ c) bsVal = true)

/-! ### Sanity Theorems -/

/-- A 1-block, 2-type BID database with probabilities `(1/2, 1/2)` (`denom = 2`). -/
def sampleBID : BIDDatabase where
  numBlocks := 1
  numTypes := 2
  denom := 2
  denomPos := by decide
  blockPos := by decide
  typePos := by decide
  prob := fun _ _ => 1
  blockSumEq := by intro _; decide

/-- Sanity theorem 1: `sampleBID` has exact scaled class probability `1` for target `[1, 0]`. -/
theorem sanity_sampleBID_prob :
    sampleBID.exactClassProb (fun t => if t.val = 0 then 1 else 0) = 1 := by
  decide

/-- Sanity theorem 2: `sampleBID` (a 3-vertex path `type0 - block0 - type1`) admits a valid
    rooted tree decomposition of width `1` (two bags `[0, 1]` and `[0, 2]`). -/
theorem sanity_sampleBID_tw1 : Nonempty (IncidenceTreeDecomp sampleBID 1) := by
  refine ⟨{
    numBags := 2
    numBagsPos := by decide
    parent := fun i => if i.val = 0 then none else some ⟨0, by decide⟩
    rootNone := rfl
    nonrootParent := by
      intro i hi
      match i with
      | ⟨0, _⟩ => simp at hi
      | ⟨1, _⟩ => exact ⟨⟨0, by decide⟩, rfl, by simp⟩
    bag := fun i => if i.val = 0 then [0, 1] else [0, 2]
    widthBound := by
      intro i
      match i with
      | ⟨0, _⟩ => simp
      | ⟨1, _⟩ => simp
    vertexCovered := by
      intro v hv
      have hv3 : v < 3 := hv
      match v with
      | 0 => exact ⟨⟨0, by decide⟩, by simp⟩
      | 1 => exact ⟨⟨0, by decide⟩, by simp⟩
      | 2 => exact ⟨⟨1, by decide⟩, by simp⟩
      | n + 3 => omega
    edgeCovered := by
      intro b t _
      match b, t with
      | ⟨0, _⟩, ⟨0, _⟩ => exact ⟨⟨0, by decide⟩, by simp, by simp [sampleBID]⟩
      | ⟨0, _⟩, ⟨1, _⟩ => exact ⟨⟨1, by decide⟩, by simp, by simp [sampleBID]⟩
    runningIntersection := by
      intro v ⟨i, hi⟩
      match i with
      | ⟨0, _⟩ =>
        refine ⟨⟨0, by decide⟩, hi, ?_⟩
        intro j hj hne
        match j with
        | ⟨0, _⟩ => exact (hne rfl).elim
        | ⟨1, _⟩ => exact ⟨⟨0, by decide⟩, rfl, hi⟩
      | ⟨1, _⟩ =>
        by_cases h0 : v = 0
        · subst h0
          refine ⟨⟨0, by decide⟩, by decide, ?_⟩
          intro j hj hne
          match j with
          | ⟨0, _⟩ => exact (hne rfl).elim
          | ⟨1, _⟩ => exact ⟨⟨0, by decide⟩, rfl, by decide⟩
        · have hv2 : v = 2 := by
            simp at hi
            rcases hi with rfl | rfl
            · exact (h0 rfl).elim
            · rfl
          subst hv2
          refine ⟨⟨1, by decide⟩, by decide, ?_⟩
          intro j hj hne
          match j with
          | ⟨0, _⟩ => simp at hj
          | ⟨1, _⟩ => exact (hne rfl).elim
  }⟩

end DriveCurated.Batch226.DB968
