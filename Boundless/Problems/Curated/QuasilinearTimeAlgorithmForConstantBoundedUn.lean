/-!
Open Problem TC1307 (`LIPIcs.ICALP.2021.12` / `arXiv:2105.02428v2`, Section 5):
When the distance bound `k = O(1)` is constant, can the unit-cost unrooted ordered tree
edit distance problem (under edge contraction, insertion, and relabeling) be solved in
quasilinear time `O(n * polylog(n))`?

Primary Source:
- Shyan Akmal and Ce Jin,
  "Faster Bounded Tree Edit Distance",
  48th International Colloquium on Automata, Languages, and Programming (ICALP 2021),
  LIPIcs Vol. 198, Article 12 (arXiv:2105.02428v2), Section 1.1 and Section 5.
-/

namespace DriveCurated.Batch262.TC1307

-- =========================================================================
-- Standard Word-RAM Model (`w = Theta(log n)` bit words)
-- =========================================================================

def bitLenAux : Nat → Nat → Nat
  | 0, _ => 0
  | _ + 1, 0 => 0
  | fuel + 1, n => 1 + bitLenAux fuel (n / 2)

def bitLen (n : Nat) : Nat :=
  bitLenAux (n + 1) n

def wordMask (w val : Nat) : Nat :=
  val % (2 ^ w)

inductive RAMInstr : Type
  | loadConst (dst : Fin 8) (val : Nat)
  | mov (dst src : Fin 8)
  | add (dst a b : Fin 8)
  | sub (dst a b : Fin 8)
  | mul (dst a b : Fin 8)
  | div (dst a b : Fin 8)
  | mod (dst a b : Fin 8)
  | load (dst addrReg : Fin 8)
  | store (addrReg src : Fin 8)
  | jlt (a b : Fin 8) (target : Nat)
  | jeq (a b : Fin 8) (target : Nat)
  | jmp (target : Nat)
  | haltAccept
  | haltReject

def regUpdate (regs : Fin 8 → Nat) (r : Fin 8) (v : Nat) : Fin 8 → Nat :=
  fun i => if i.val = r.val then v else regs i

def memRead : List Nat → Nat → Nat
  | [], _ => 0
  | x :: _, 0 => x
  | _ :: xs, k + 1 => memRead xs k

def memWrite : List Nat → Nat → Nat → List Nat
  | [], 0, v => [v]
  | [], k + 1, v => 0 :: memWrite [] k v
  | _ :: xs, 0, v => v :: xs
  | x :: xs, k + 1, v => x :: memWrite xs k v

def listGetOpt {α : Type} : List α → Nat → Option α
  | [], _ => none
  | x :: _, 0 => some x
  | _ :: xs, k + 1 => listGetOpt xs k

def stepRAM (prog : List RAMInstr) (w : Nat) (pc : Nat)
    (regs : Fin 8 → Nat) (mem : List Nat) : Nat → Option Bool
  | 0 => none
  | fuel + 1 =>
    match listGetOpt prog pc with
    | none => some false
    | some .haltAccept => some true
    | some .haltReject => some false
    | some (.loadConst dst val) =>
      stepRAM prog w (pc + 1) (regUpdate regs dst (wordMask w val)) mem fuel
    | some (.mov dst src) =>
      stepRAM prog w (pc + 1) (regUpdate regs dst (wordMask w (regs src))) mem fuel
    | some (.add dst a b) =>
      stepRAM prog w (pc + 1) (regUpdate regs dst (wordMask w (regs a + regs b))) mem fuel
    | some (.sub dst a b) =>
      stepRAM prog w (pc + 1) (regUpdate regs dst (wordMask w (regs a - regs b))) mem fuel
    | some (.mul dst a b) =>
      stepRAM prog w (pc + 1) (regUpdate regs dst (wordMask w (regs a * regs b))) mem fuel
    | some (.div dst a b) =>
      let v := if regs b = 0 then 0 else regs a / regs b
      stepRAM prog w (pc + 1) (regUpdate regs dst (wordMask w v)) mem fuel
    | some (.mod dst a b) =>
      let v := if regs b = 0 then 0 else regs a % regs b
      stepRAM prog w (pc + 1) (regUpdate regs dst (wordMask w v)) mem fuel
    | some (.load dst addrReg) =>
      stepRAM prog w (pc + 1) (regUpdate regs dst (wordMask w (memRead mem (regs addrReg)))) mem fuel
    | some (.store addrReg src) =>
      stepRAM prog w (pc + 1) regs (memWrite mem (regs addrReg) (wordMask w (regs src))) fuel
    | some (.jlt a b target) =>
      let pc' := if regs a < regs b then target else pc + 1
      stepRAM prog w pc' regs mem fuel
    | some (.jeq a b target) =>
      let pc' := if regs a = regs b then target else pc + 1
      stepRAM prog w pc' regs mem fuel
    | some (.jmp target) =>
      stepRAM prog w target regs mem fuel

def runRAM (prog : List RAMInstr) (w : Nat) (inp : List Nat) (fuel : Nat) : Option Bool :=
  stepRAM prog w 0 (fun _ => 0) (inp.map (wordMask w)) fuel

-- =========================================================================
-- Unrooted Ordered Edge-Labeled Trees & Unit-Cost Edit Distance
-- =========================================================================

def listOfFinAux : (n i : Nat) → i ≤ n → List (Fin n)
  | _, 0, _ => []
  | n, i + 1, h => listOfFinAux n i (Nat.le_of_succ_le h) ++ [⟨i, h⟩]

def listOfFin (n : Nat) : List (Fin n) :=
  listOfFinAux n n (Nat.le_refl n)

def concatMap {α β : Type} (f : α → List β) : List α → List β
  | [] => []
  | x :: xs => f x ++ concatMap f xs

def memFinBool {n : Nat} (x : Fin n) : List (Fin n) → Bool
  | [] => false
  | y :: ys => decide (x.val = y.val) || memFinBool x ys

def noDupFin {n : Nat} : List (Fin n) → Bool
  | [] => true
  | x :: xs => (!memFinBool x xs) && noDupFin xs

def sumNat : List Nat → Nat
  | [] => 0
  | x :: xs => x + sumNat xs

def totalHalfEdges {n : Nat} (nbrs : Fin n → List (Fin n × Nat)) : Nat :=
  sumNat ((listOfFin n).map (fun u => (nbrs u).length))

inductive GraphReach {n : Nat} (nbrs : Fin n → List (Fin n × Nat)) : Fin n → Fin n → Prop where
  | refl (u : Fin n) : GraphReach nbrs u u
  | step {u v w : Fin n} {lbl : Nat} :
      (v, lbl) ∈ nbrs u → GraphReach nbrs v w → GraphReach nbrs u w

/-- An unrooted ordered edge-labeled tree: a finite connected simple graph on `n >= 1`
    vertices with `|E| = n - 1` (`totalHalfEdges = 2 * (n - 1)`), symmetric edge labels,
    and a cyclic neighbor ordering `nbrs u` around each vertex `u`. -/
structure UnrootedOrderedTree : Type where
  numVerts : Nat
  hVerts : 0 < numVerts
  nbrs : Fin numVerts → List (Fin numVerts × Nat)
  symm : ∀ (u v : Fin numVerts) (lbl : Nat), (v, lbl) ∈ nbrs u ↔ (u, lbl) ∈ nbrs v
  noLoop : ∀ u : Fin numVerts, ∀ p ∈ nbrs u, p.1 ≠ u
  nodupNbrs : ∀ u : Fin numVerts, noDupFin ((nbrs u).map Prod.fst) = true
  edgeCount : totalHalfEdges nbrs = 2 * (numVerts - 1)
  connected : ∀ v : Fin numVerts, GraphReach nbrs ⟨0, hVerts⟩ v

inductive RootedEdgeTree : Type where
  | mk : List (Nat × RootedEdgeTree) → RootedEdgeTree

def rotateOnce {α : Type} : List α → List α
  | [] => []
  | x :: xs => xs ++ [x]

def rotateList {α : Type} : Nat → List α → List α
  | 0, xs => xs
  | k + 1, xs => rotateList k (rotateOnce xs)

def childrenAfterAux {n : Nat} (p : Fin n) (acc : List (Fin n × Nat)) :
    List (Fin n × Nat) → List (Fin n × Nat)
  | [] => acc.reverse
  | (u, lbl) :: rest =>
    if u.val = p.val then rest ++ acc.reverse
    else childrenAfterAux p ((u, lbl) :: acc) rest

def childrenAfter {n : Nat} (p : Fin n) (xs : List (Fin n × Nat)) : List (Fin n × Nat) :=
  childrenAfterAux p [] xs

def mapSubtrees {n : Nat} (f : Fin n → RootedEdgeTree) :
    List (Fin n × Nat) → List (Nat × RootedEdgeTree)
  | [] => []
  | (c, lbl) :: rest => (lbl, f c) :: mapSubtrees f rest

def buildRootedSub (T : UnrootedOrderedTree) :
    Nat → Fin T.numVerts → Fin T.numVerts → RootedEdgeTree
  | 0, _, _ => RootedEdgeTree.mk []
  | fuel + 1, parent, u =>
    RootedEdgeTree.mk (mapSubtrees (buildRootedSub T fuel u) (childrenAfter parent (T.nbrs u)))

/-- Root `T` at vertex `r` starting its cyclic child ordering at rotation offset `rot`. -/
def rootAt (T : UnrootedOrderedTree) (r : Fin T.numVerts) (rot : Nat) : RootedEdgeTree :=
  RootedEdgeTree.mk (mapSubtrees (buildRootedSub T T.numVerts r) (rotateList rot (T.nbrs r)))

/-- One elementary edge contraction (splicing child subtrees in cyclic order). -/
inductive OneContract : RootedEdgeTree → RootedEdgeTree → Prop where
  | here (pre post : List (Nat × RootedEdgeTree)) (lbl : Nat)
      (subCh : List (Nat × RootedEdgeTree)) :
      OneContract
        (RootedEdgeTree.mk (pre ++ (lbl, RootedEdgeTree.mk subCh) :: post))
        (RootedEdgeTree.mk (pre ++ subCh ++ post))
  | deeper (pre post : List (Nat × RootedEdgeTree)) (lbl : Nat)
      (sub sub' : RootedEdgeTree) :
      OneContract sub sub' →
      OneContract
        (RootedEdgeTree.mk (pre ++ (lbl, sub) :: post))
        (RootedEdgeTree.mk (pre ++ (lbl, sub') :: post))

/-- One elementary edge relabeling. -/
inductive OneRelabel : RootedEdgeTree → RootedEdgeTree → Prop where
  | here (pre post : List (Nat × RootedEdgeTree)) (lbl lbl' : Nat)
      (sub : RootedEdgeTree) :
      OneRelabel
        (RootedEdgeTree.mk (pre ++ (lbl, sub) :: post))
        (RootedEdgeTree.mk (pre ++ (lbl', sub) :: post))
  | deeper (pre post : List (Nat × RootedEdgeTree)) (lbl : Nat)
      (sub sub' : RootedEdgeTree) :
      OneRelabel sub sub' →
      OneRelabel
        (RootedEdgeTree.mk (pre ++ (lbl, sub) :: post))
        (RootedEdgeTree.mk (pre ++ (lbl, sub') :: post))

/-- One unit-cost operation: contraction, insertion (inverse contraction), or relabeling. -/
def OneEditStep (A B : RootedEdgeTree) : Prop :=
  OneContract A B ∨ OneContract B A ∨ OneRelabel A B

inductive RootedEdLe : RootedEdgeTree → RootedEdgeTree → Nat → Prop where
  | refl (A : RootedEdgeTree) (k : Nat) : RootedEdLe A A k
  | step {A B C : RootedEdgeTree} {k : Nat} :
      OneEditStep A B → RootedEdLe B C k → RootedEdLe A C (k + 1)

/-- Unrooted ordered tree edit distance between `T1` and `T2` is at most `k`. -/
def UnrootedEdLe (T1 T2 : UnrootedOrderedTree) (k : Nat) : Prop :=
  ∃ (r1 : Fin T1.numVerts) (i1 : Nat) (r2 : Fin T2.numVerts) (i2 : Nat),
    RootedEdLe (rootAt T1 r1 i1) (rootAt T2 r2 i2) k

def encodeAdjPairs {n : Nat} : List (Fin n × Nat) → List Nat
  | [] => []
  | (v, lbl) :: rest => v.val :: lbl :: encodeAdjPairs rest

def encodeTreeWords (T : UnrootedOrderedTree) : List Nat :=
  T.numVerts ::
    concatMap (fun u => (T.nbrs u).length :: encodeAdjPairs (T.nbrs u)) (listOfFin T.numVerts)

def encodeTreePairWords (T1 T2 : UnrootedOrderedTree) : List Nat :=
  let body := encodeTreeWords T1 ++ encodeTreeWords T2
  body.length :: body

/-- Edge labels lie in `[0, 2 * (|V(T1)| + |V(T2)|) - 1]`, fitting in `O(log n)`-bit words. -/
def ValidPairLabels (T1 T2 : UnrootedOrderedTree) : Prop :=
  let bound := 2 * (T1.numVerts + T2.numVerts)
  (∀ u : Fin T1.numVerts, ∀ p ∈ T1.nbrs u, p.2 < bound) ∧
  (∀ u : Fin T2.numVerts, ∀ p ∈ T2.nbrs u, p.2 < bound)

/-- Open Problem TC1307 (Akmal & Jin, ICALP 2021, `LIPIcs.ICALP.2021.12`, Section 5):
    For every constant distance bound `k = O(1)`, can unrooted ordered tree edit distance `<= k`
    be decided in quasilinear time `O(n * polylog(n))` on a Word-RAM? -/
def TC1307_ConstBoundedUnrootedTEDQuasilinear : Prop :=
  ∀ k : Nat, ∃ (prog : List RAMInstr) (c d : Nat),
    0 < c ∧
    ∀ (T1 T2 : UnrootedOrderedTree),
      ValidPairLabels T1 T2 →
      let n := T1.numVerts + T2.numVerts
      let w := bitLen (2 * n + 10) + 16
      let inp := encodeTreePairWords T1 T2
      ∃ b : Bool,
        runRAM prog w inp (c * (n + 2) * (bitLen (n + 2) + 1) ^ d) = some b ∧
        (b = true ↔ UnrootedEdLe T1 T2 k)

-- =========================================================================
-- Sanity Witnesses: Two 2-Vertex Edge-Labeled Trees Have Edit Distance 1
-- =========================================================================

private theorem mem_pair_singleton {α : Type} {a b : α} : a ∈ [b] ↔ a = b := by
  constructor
  · intro h
    cases h with
    | head => rfl
    | tail _ ht => cases ht
  · intro h
    subst h
    exact List.Mem.head _

private def twoVertNbrs (lbl : Nat) (u : Fin 2) : List (Fin 2 × Nat) :=
  match u.val with
  | 0 => [(⟨1, Nat.succ_lt_succ Nat.zero_lt_one⟩, lbl)]
  | _ + 1 => [(⟨0, Nat.zero_lt_succ 1⟩, lbl)]

def mkTwoVertTree (lbl : Nat) : UnrootedOrderedTree where
  numVerts := 2
  hVerts := Nat.zero_lt_succ 1
  nbrs := twoVertNbrs lbl
  symm u v l := by
    rcases u with ⟨uv, hu⟩
    rcases v with ⟨vv, hv⟩
    match uv, vv with
    | 0, 0 => exact Iff.rfl
    | 0, 1 =>
      dsimp [twoVertNbrs]
      rw [mem_pair_singleton, mem_pair_singleton]
      constructor
      · intro h; have hl := congrArg Prod.snd h; subst hl; rfl
      · intro h; have hl := congrArg Prod.snd h; subst hl; rfl
    | 1, 0 =>
      dsimp [twoVertNbrs]
      rw [mem_pair_singleton, mem_pair_singleton]
      constructor
      · intro h; have hl := congrArg Prod.snd h; subst hl; rfl
      · intro h; have hl := congrArg Prod.snd h; subst hl; rfl
    | 1, 1 => exact Iff.rfl
    | _ + 2, _ => omega
    | _, _ + 2 => omega
  noLoop u p hp := by
    rcases u with ⟨uv, hu⟩
    match uv with
    | 0 =>
      dsimp [twoVertNbrs] at hp
      rw [mem_pair_singleton] at hp
      subst hp
      intro hc
      have hv := congrArg Fin.val hc
      cases hv
    | 1 =>
      dsimp [twoVertNbrs] at hp
      rw [mem_pair_singleton] at hp
      subst hp
      intro hc
      have hv := congrArg Fin.val hc
      cases hv
    | _ + 2 => omega
  nodupNbrs u := by
    rcases u with ⟨uv, hu⟩
    match uv with
    | 0 => rfl
    | 1 => rfl
    | _ + 2 => omega
  edgeCount := rfl
  connected v := by
    rcases v with ⟨vv, hv⟩
    match vv with
    | 0 => exact GraphReach.refl _
    | 1 =>
      exact GraphReach.step (v := ⟨1, Nat.succ_lt_succ Nat.zero_lt_one⟩) (lbl := lbl)
        (List.Mem.head _) (GraphReach.refl _)
    | _ + 2 => omega

private theorem rotateList_singleton {α : Type} (i : Nat) (x : α) :
    rotateList i [x] = [x] := by
  induction i with
  | zero => rfl
  | succ i ih =>
    change rotateList i [x] = [x]
    exact ih

private theorem rootedEdLe_zero_eq {A B : RootedEdgeTree} (h : RootedEdLe A B 0) : A = B := by
  cases h with
  | refl => rfl

private theorem rootAt_mkTwoVertTree (lbl : Nat) (r : Fin 2) (i : Nat) :
    rootAt (mkTwoVertTree lbl) r i = RootedEdgeTree.mk [(lbl, RootedEdgeTree.mk [])] := by
  rcases r with ⟨rv, hrv⟩
  match rv with
  | 0 =>
    dsimp [rootAt, mkTwoVertTree, twoVertNbrs]
    rw [rotateList_singleton]
    rfl
  | 1 =>
    dsimp [rootAt, mkTwoVertTree, twoVertNbrs]
    rw [rotateList_singleton]
    rfl
  | _ + 2 => omega

theorem tc1307_sanity_ed_le_one :
    UnrootedEdLe (mkTwoVertTree 1) (mkTwoVertTree 2) 1 := by
  refine ⟨⟨0, Nat.zero_lt_succ 1⟩, 0, ⟨0, Nat.zero_lt_succ 1⟩, 0, ?_⟩
  exact RootedEdLe.step
    (Or.inr (Or.inr (OneRelabel.here [] [] 1 2 (RootedEdgeTree.mk []))))
    (RootedEdLe.refl _ 0)

theorem tc1307_sanity_ed_not_zero :
    ¬ UnrootedEdLe (mkTwoVertTree 1) (mkTwoVertTree 2) 0 := by
  rintro ⟨r1, i1, r2, i2, h⟩
  have hEq := rootedEdLe_zero_eq h
  rw [rootAt_mkTwoVertTree 1 r1 i1, rootAt_mkTwoVertTree 2 r2 i2] at hEq
  cases hEq

end DriveCurated.Batch262.TC1307
