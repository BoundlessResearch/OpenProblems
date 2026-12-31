/-!
Open Problem TC1299 (`arXiv:1402.4926v3`, Section 1):
Is Vertex Cover Reconfiguration (under the Token Addition/Removal model) already
`PSPACE`-complete when restricted to graphs of treewidth at most 2 (or outerplanar graphs)?

Primary Source:
- Amer E. Mouawad, Naomi Nishimura, Venkatesh Raman, and Sebastian Siebertz,
  "Vertex Cover Reconfiguration and Beyond",
  arXiv:1402.4926v3 [cs.DS], Dec 9, 2020 (Algorithms 2018 / ISAAC 2014), Section 1.
-/

namespace DriveCurated.Batch260.TC1299

-- =========================================================================
-- Prefix-Free Binary Encoding, Polynomial-Time Reductions & `PSPACE`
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

def encodeListPF {α : Type} (ea : α → List Bool) : List α → List Bool
  | [] => [false]
  | x :: xs => true :: (ea x ++ encodeListPF ea xs)

def encodePairPF (x y : List Bool) : List Bool :=
  tagBits x ++ y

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

def FP (fn : List Bool → List Bool) : Prop :=
  ∃ (tm : DetOutTM) (c d : Nat),
    ∀ x : List Bool, runDetOut tm x (polyBound c d x.length) = some (fn x)

def KarpReduces (A B : List Bool → Prop) : Prop :=
  ∃ fn : List Bool → List Bool, FP fn ∧ ∀ x : List Bool, A x ↔ B (fn x)

/-- Read-only input tape plus read-write work tape machine for `PSPACE`. -/
inductive SInst (q : Nat) : Type where
  | accept | reject
  | step (next : Fin (q + 1)) (write : Option Bool) (workMove : Move) (inMove : Move)

abbrev STable (q : Nat) : Type :=
  Fin (q + 1) → Option Bool → Option Bool → SInst q

def getBoolOptAt : List Bool → Nat → Option Bool
  | [], _ => none
  | b :: _, 0 => some b
  | _ :: bs, k + 1 => getBoolOptAt bs k

def inputCell (x : List Bool) (pos : Nat) : Option Bool :=
  if pos = 0 then none else getBoolOptAt x (pos - 1)

def shiftInputPos (n pos : Nat) : Move → Nat
  | .left => pos - 1
  | .stay => pos
  | .right => if pos + 1 ≤ n + 1 then pos + 1 else n + 1

def runSpaceLoop {q : Nat} (m : STable q) (x : List Bool) (width : Nat) :
    Nat → Fin (q + 1) → Nat → List (Option Bool) → Nat → Bool
  | 0, _, _, _, _ => false
  | fuel + 1, st, inPos, workTape, workHead =>
    if width < workTape.length then false
    else
      match m st (inputCell x inPos) (readTape workTape workHead) with
      | .accept => true
      | .reject => false
      | .step next w wm im =>
          runSpaceLoop m x width fuel next (shiftInputPos x.length inPos im)
            (writeTape workTape workHead w) (moveHead workHead wm)

def PSPACE (L : List Bool → Prop) : Prop :=
  ∃ (q c d : Nat) (m : STable q),
    ∀ x : List Bool,
      L x ↔ ∃ fuel : Nat, runSpaceLoop m x (polyBound c d x.length) fuel ⟨0, Nat.zero_lt_succ q⟩ 0 [] 0 = true

-- =========================================================================
-- Graphs, Treewidth <= 2, and Vertex Cover Reconfiguration (TAR Model)
-- =========================================================================

structure SimpleGraph : Type where
  numVerts : Nat
  hVerts : 0 < numVerts
  adj : Fin numVerts → Fin numVerts → Bool
  irrefl : ∀ v : Fin numVerts, adj v v = false
  symm : ∀ u v : Fin numVerts, adj u v = adj v u

/-- Valid tree decomposition of width at most `w` with subtree running-intersection invariant:
    whenever vertex `v` appears in both `bag i` and an earlier bag `j < i`, `v` must also
    appear in `bag (parent i)`, ensuring `{i | v in bag i}` is a connected rooted subtree. -/
structure TreeDecompLe (w : Nat) (G : SimpleGraph) : Type where
  numBags : Nat
  hBags : 0 < numBags
  bag : Fin numBags → List (Fin G.numVerts)
  parent : Fin numBags → Fin numBags
  hParentLt : ∀ i : Fin numBags, 0 < i.val → (parent i).val < i.val
  hBagNodup : ∀ i : Fin numBags, (bag i).Nodup
  hBagSize : ∀ i : Fin numBags, (bag i).length ≤ w + 1
  hEdgeCov : ∀ u v : Fin G.numVerts, G.adj u v = true →
    ∃ i : Fin numBags, u ∈ bag i ∧ v ∈ bag i
  hVertCov : ∀ v : Fin G.numVerts, ∃ i : Fin numBags, v ∈ bag i
  hRunningInt : ∀ (v : Fin G.numVerts) (i : Fin numBags),
    v ∈ bag i →
    (∃ j : Fin numBags, j.val < i.val ∧ v ∈ bag j) →
    v ∈ bag (parent i)

def TreewidthAtMost (G : SimpleGraph) (w : Nat) : Prop :=
  Nonempty (TreeDecompLe w G)

def IsVertexCoverLe (G : SimpleGraph) (k : Nat) (C : List (Fin G.numVerts)) : Prop :=
  C.Nodup ∧ C.length ≤ k ∧ ∀ u v : Fin G.numVerts, G.adj u v = true → u ∈ C ∨ v ∈ C

/-- Token Addition/Removal (TAR) reconfiguration step between vertex covers of size `<= k`:
    either add one vertex or remove one vertex. -/
def VCRStep (G : SimpleGraph) (k : Nat) (C1 C2 : List (Fin G.numVerts)) : Prop :=
  IsVertexCoverLe G k C1 ∧ IsVertexCoverLe G k C2 ∧
  ((∃ x : Fin G.numVerts, x ∉ C1 ∧ ∀ v : Fin G.numVerts, v ∈ C2 ↔ v ∈ C1 ∨ v = x) ∨
   (∃ x : Fin G.numVerts, x ∈ C1 ∧ ∀ v : Fin G.numVerts, v ∈ C2 ↔ v ∈ C1 ∧ v ≠ x))

inductive VCRReach (G : SimpleGraph) (k : Nat) :
    List (Fin G.numVerts) → List (Fin G.numVerts) → Prop where
  | refl {C : List (Fin G.numVerts)} : IsVertexCoverLe G k C → VCRReach G k C C
  | step {C1 C2 C3 : List (Fin G.numVerts)} :
      VCRStep G k C1 C2 → VCRReach G k C2 C3 → VCRReach G k C1 C3

-- =========================================================================
-- Binary Prefix-Free Encoding & `PSPACE`-Completeness Statement
-- =========================================================================

def mapFinRangeAux {n : Nat} {α : Type} (f : Fin n → α) : (k : Nat) → k ≤ n → List α
  | 0, _ => []
  | k + 1, hk =>
      mapFinRangeAux f k (Nat.le_of_lt hk) ++ [f ⟨k, hk⟩]

def listOfFin {n : Nat} {α : Type} (f : Fin n → α) : List α :=
  mapFinRangeAux f n (Nat.le_refl n)

def encodeGraphPF (G : SimpleGraph) : List Bool :=
  encodeNatPF G.numVerts ++
  encodeListPF (fun u : Fin G.numVerts =>
    encodeListPF (fun v : Fin G.numVerts => encodeBoolPF (G.adj u v))
      (listOfFin (fun v : Fin G.numVerts => v)))
    (listOfFin (fun u : Fin G.numVerts => u))

def encodeVCRPF (G : SimpleGraph) (k : Nat) (S T : List (Fin G.numVerts)) : List Bool :=
  encodePairPF (encodeGraphPF G)
    (encodePairPF (encodeNatPF k)
      (encodePairPF (encodeListPF (fun v => encodeNatPF v.val) S)
        (encodeListPF (fun v => encodeNatPF v.val) T)))

def VCRTreewidth2Lang : List Bool → Prop :=
  fun x =>
    ∃ (G : SimpleGraph) (k : Nat) (S T : List (Fin G.numVerts)),
      TreewidthAtMost G 2 ∧
      x = encodeVCRPF G k S T ∧
      VCRReach G k S T

/-- Open Problem TC1299 (`arXiv:1402.4926v3`, Section 1):
    Is Vertex Cover Reconfiguration (`TAR` model) `PSPACE`-complete already on
    graphs of treewidth at most 2? -/
def TC1299_VCRTreewidth2PSPACEComplete : Prop :=
  PSPACE VCRTreewidth2Lang ∧
  ∀ L : List Bool → Prop, PSPACE L → KarpReduces L VCRTreewidth2Lang

-- =========================================================================
-- Sanity Witness: 2-Vertex Edge `K_2` (Treewidth `<= 2`) Reconfiguring `{0}` to `{1}`
-- =========================================================================

def tc1299Edge : SimpleGraph :=
  { numVerts := 2
    hVerts := Nat.zero_lt_succ 1
    adj := fun u v => decide (u ≠ v)
    irrefl := by
      intro v
      rcases v with ⟨vv, hv⟩
      have h : vv = 0 ∨ vv = 1 := by omega
      rcases h with rfl | rfl <;> rfl
    symm := by
      intro u v
      rcases u with ⟨uv, hu⟩
      rcases v with ⟨vv, hv⟩
      have h : (uv = 0 ∨ uv = 1) ∧ (vv = 0 ∨ vv = 1) := by omega
      rcases h with ⟨rfl | rfl, rfl | rfl⟩ <;> rfl }

def tc1299V0 : Fin tc1299Edge.numVerts := ⟨0, Nat.zero_lt_succ 1⟩
def tc1299V1 : Fin tc1299Edge.numVerts := ⟨1, Nat.succ_lt_succ Nat.zero_lt_one⟩

theorem tc1299_sanity_witness :
    TreewidthAtMost tc1299Edge 2 ∧
    VCRReach tc1299Edge 2 [tc1299V0] [tc1299V1] := by
  have hv0ne1 : tc1299V0 ≠ tc1299V1 := by
    intro h
    have hv : (0 : Nat) = 1 := congrArg Fin.val h
    cases hv
  have hv1ne0 : tc1299V1 ≠ tc1299V0 := fun h => hv0ne1 h.symm
  have hmem0 : ∀ y : Fin tc1299Edge.numVerts, y ∈ [tc1299V0] → y = tc1299V0 := by
    intro y hy
    cases hy with
    | head => rfl
    | tail _ htail => cases htail
  have hmem1 : ∀ y : Fin tc1299Edge.numVerts, y ∈ [tc1299V1] → y = tc1299V1 := by
    intro y hy
    cases hy with
    | head => rfl
    | tail _ htail => cases htail
  have hnodup0 : ([tc1299V0] : List (Fin tc1299Edge.numVerts)).Nodup :=
    List.Pairwise.cons (fun _ hmem => by cases hmem) List.Pairwise.nil
  have hnodup1 : ([tc1299V1] : List (Fin tc1299Edge.numVerts)).Nodup :=
    List.Pairwise.cons (fun _ hmem => by cases hmem) List.Pairwise.nil
  have hnodup01 : ([tc1299V0, tc1299V1] : List (Fin tc1299Edge.numVerts)).Nodup :=
    List.Pairwise.cons (fun y hmem heq => hv0ne1 (heq.trans (hmem1 y hmem))) hnodup1
  constructor
  · refine ⟨{
      numBags := 1
      hBags := Nat.zero_lt_one
      bag := fun _ => [tc1299V0, tc1299V1]
      parent := fun i => i
      hParentLt := fun i hi => by
        have hlt := i.isLt
        omega
      hBagNodup := fun _ => hnodup01
      hBagSize := fun _ => Nat.le_succ 2
      hEdgeCov := fun u v _ => by
        refine ⟨⟨0, Nat.zero_lt_one⟩, ?_, ?_⟩
        · rcases u with ⟨uv, hu⟩
          dsimp [tc1299Edge] at hu
          have h : uv = 0 ∨ uv = 1 := by omega
          rcases h with rfl | rfl
          · exact List.Mem.head _
          · exact List.Mem.tail _ (List.Mem.head _)
        · rcases v with ⟨vv, hv⟩
          dsimp [tc1299Edge] at hv
          have h : vv = 0 ∨ vv = 1 := by omega
          rcases h with rfl | rfl
          · exact List.Mem.head _
          · exact List.Mem.tail _ (List.Mem.head _)
      hVertCov := fun v => by
        refine ⟨⟨0, Nat.zero_lt_one⟩, ?_⟩
        rcases v with ⟨vv, hv⟩
        dsimp [tc1299Edge] at hv
        have h : vv = 0 ∨ vv = 1 := by omega
        rcases h with rfl | rfl
        · exact List.Mem.head _
        · exact List.Mem.tail _ (List.Mem.head _)
      hRunningInt := fun _v i _hvi hj => by
        rcases hj with ⟨j, hjlt, _hvj⟩
        have hlt := i.isLt
        omega
    }⟩
  · have hC0 : IsVertexCoverLe tc1299Edge 2 [tc1299V0] := by
      refine ⟨hnodup0, Nat.le_succ 1, ?_⟩
      intro u v huv
      rcases u with ⟨uv, hu⟩
      rcases v with ⟨vv, hv⟩
      dsimp [tc1299Edge] at hu hv
      have h : (uv = 0 ∨ uv = 1) ∧ (vv = 0 ∨ vv = 1) := by omega
      rcases h with ⟨rfl | rfl, rfl | rfl⟩
      · cases huv
      · exact Or.inl (List.Mem.head _)
      · exact Or.inr (List.Mem.head _)
      · cases huv
    have hC01 : IsVertexCoverLe tc1299Edge 2 [tc1299V0, tc1299V1] := by
      refine ⟨hnodup01, Nat.le_refl 2, ?_⟩
      intro u _v _huv
      rcases u with ⟨uv, hu⟩
      dsimp [tc1299Edge] at hu
      have h : uv = 0 ∨ uv = 1 := by omega
      rcases h with rfl | rfl
      · exact Or.inl (List.Mem.head _)
      · exact Or.inl (List.Mem.tail _ (List.Mem.head _))
    have hC1 : IsVertexCoverLe tc1299Edge 2 [tc1299V1] := by
      refine ⟨hnodup1, Nat.le_succ 1, ?_⟩
      intro u v huv
      rcases u with ⟨uv, hu⟩
      rcases v with ⟨vv, hv⟩
      dsimp [tc1299Edge] at hu hv
      have h : (uv = 0 ∨ uv = 1) ∧ (vv = 0 ∨ vv = 1) := by omega
      rcases h with ⟨rfl | rfl, rfl | rfl⟩
      · cases huv
      · exact Or.inr (List.Mem.head _)
      · exact Or.inl (List.Mem.head _)
      · cases huv
    apply VCRReach.step
    · refine ⟨hC0, hC01, Or.inl ⟨tc1299V1, ?_, ?_⟩⟩
      · intro hmem
        exact hv0ne1 (hmem0 tc1299V1 hmem).symm
      · intro v
        rcases v with ⟨vv, hv⟩
        dsimp [tc1299Edge] at hv
        have h : vv = 0 ∨ vv = 1 := by omega
        rcases h with rfl | rfl
        · constructor
          · intro _h; exact Or.inl (List.Mem.head _)
          · intro _h; exact List.Mem.head _
        · constructor
          · intro _h; exact Or.inr rfl
          · intro _h; exact List.Mem.tail _ (List.Mem.head _)
    · apply VCRReach.step
      · refine ⟨hC01, hC1, Or.inr ⟨tc1299V0, List.Mem.head _, ?_⟩⟩
        intro v
        rcases v with ⟨vv, hv⟩
        dsimp [tc1299Edge] at hv
        have h : vv = 0 ∨ vv = 1 := by omega
        rcases h with rfl | rfl
        · constructor
          · intro hmem
            exact False.elim (hv0ne1 (hmem1 tc1299V0 hmem))
          · intro hmem
            exact False.elim (hmem.2 rfl)
        · constructor
          · intro _h
            exact ⟨List.Mem.tail _ (List.Mem.head _), hv1ne0⟩
          · intro _h
            exact List.Mem.head _
      · exact VCRReach.refl hC1

end DriveCurated.Batch260.TC1299
