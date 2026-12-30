/-
Curated Open Problem TC1288 (Batch 257):
  Title: Linear Kernelization for Upper Edge Dominating Set on General Graphs
  Source: Ajinkya Gaikwad and Soumen Maity, "Parameterized Complexity of Upper Edge
          Domination", arXiv:2208.02522v1 [cs.DS], Aug 2022, Section 5 (Conclusion (1)).
  Domain: TheoryCS / Parameterized Complexity & Kernelization
  Formalizes whether Upper Edge Dominating Set (Upper EDS) on general graphs
  admits a linear kernel (O(k) vertices and parameter value).
  Standalone Lean 4 (no Mathlib imports).
-/

namespace DriveCurated.Batch257.TC1288

def listAny {α : Type} (p : α → Bool) : List α → Bool
  | [] => false
  | x :: xs => p x || listAny p xs

def listAll {α : Type} (p : α → Bool) : List α → Bool
  | [] => true
  | x :: xs => p x && listAll p xs

def eqEdge (a b : Nat × Nat) : Bool :=
  decide (a.1 = b.1) && decide (a.2 = b.2)

def memEdge (e : Nat × Nat) : List (Nat × Nat) → Bool
  | [] => false
  | x :: xs => eqEdge e x || memEdge e xs

def noDupEdges : List (Nat × Nat) → Bool
  | [] => true
  | x :: xs => !(memEdge x xs) && noDupEdges xs

def eraseFirstEdge (m : Nat × Nat) : List (Nat × Nat) → List (Nat × Nat)
  | [] => []
  | e :: rest => if eqEdge m e then rest else e :: eraseFirstEdge m rest

/-- Simple undirected graph on `0 .. n-1` represented by a duplicate-free list of canonical edges `u < v`. -/
structure SimpleGraph : Type where
  n : Nat
  edges : List (Nat × Nat)

def ValidGraph (G : SimpleGraph) : Bool :=
  listAll (fun e => decide (e.1 < e.2) && decide (e.2 < G.n)) G.edges &&
  noDupEdges G.edges

def edgeMatches (u v : Nat) (e : Nat × Nat) : Bool :=
  (decide (e.1 = u) && decide (e.2 = v)) || (decide (e.1 = v) && decide (e.2 = u))

def hasEdge (G : SimpleGraph) (u v : Nat) : Bool :=
  listAny (edgeMatches u v) G.edges

/-- Two edges dominate each other iff they share at least one endpoint (including `e1 = e2`). -/
def shareEndpoint (e1 e2 : Nat × Nat) : Bool :=
  decide (e1.1 = e2.1) || decide (e1.1 = e2.2) ||
  decide (e1.2 = e2.1) || decide (e1.2 = e2.2)

/-- `M` is a duplicate-free subset of canonical edges of `G`. -/
def IsEdgeSubset (G : SimpleGraph) (M : List (Nat × Nat)) : Bool :=
  listAll (fun e => decide (e.1 < e.2) && hasEdge G e.1 e.2) M &&
  noDupEdges M

/-- `M` is an edge dominating set of `G` iff `M ⊆ E(G)` and every `e ∈ E(G)` shares an endpoint with some `m ∈ M`. -/
def IsEdgeDominatingSet (G : SimpleGraph) (M : List (Nat × Nat)) : Bool :=
  IsEdgeSubset G M &&
  listAll (fun e => listAny (fun m => shareEndpoint m e) M) G.edges

/-- `M` is a minimal edge dominating set iff `M` is an EDS and no `M \ {m}` (`m ∈ M`) is an EDS. -/
def IsMinimalEDS (G : SimpleGraph) (M : List (Nat × Nat)) : Bool :=
  IsEdgeDominatingSet G M &&
  listAll (fun m => !(IsEdgeDominatingSet G (eraseFirstEdge m M))) M

/-- `(G, k)` is a yes-instance of Upper Edge Dominating Set (`upper EDS`) iff `G` has a minimal EDS of size `≥ k`. -/
def HasMinimalEDSOfSizeAtLeast (G : SimpleGraph) (k : Nat) : Prop :=
  ∃ M : List (Nat × Nat), k ≤ M.length ∧ IsMinimalEDS G M = true

-- =========================================================================
-- Prefix-Free Binary Encoding & Deterministic Poly-Time Kernel Machine
-- =========================================================================

def natBitsAux : Nat → Nat → List Bool
  | 0, _ => []
  | _ + 1, 0 => []
  | fuel + 1, n => (if n % 2 = 0 then false else true) :: natBitsAux fuel (n / 2)

def natBits (n : Nat) : List Bool :=
  natBitsAux n n

def natFromBits : List Bool → Nat
  | [] => 0
  | b :: bs => (if b then 1 else 0) + 2 * natFromBits bs

def encodePrefixBits : List Bool → List Bool
  | [] => [true, true]
  | b :: bs => false :: b :: encodePrefixBits bs

def encodeNatPF (n : Nat) : List Bool :=
  encodePrefixBits (natBits n)

def encodePairPF {α β : Type} (encA : α → List Bool) (encB : β → List Bool) (p : α × β) : List Bool :=
  encA p.1 ++ encB p.2

def encodeListPF {α : Type} (enc : α → List Bool) : List α → List Bool
  | [] => [true]
  | x :: xs => false :: enc x ++ encodeListPF enc xs

def encodeGraphPF (G : SimpleGraph) : List Bool :=
  encodePairPF encodeNatPF (encodeListPF (encodePairPF encodeNatPF encodeNatPF)) (G.n, G.edges)

def encodeUpperEDSInst (G : SimpleGraph) (k : Nat) : List Bool :=
  encodePairPF encodeGraphPF encodeNatPF (G, k)

inductive TMDir : Type
  | L | S | R

structure DetOutTM : Type where
  haltState : Nat
  stepFn : Nat → Option Bool → (Nat × Option Bool × TMDir × Option Bool)

structure TMConfig : Type where
  state : Nat
  workLeft : List (Option Bool)
  workHead : Option Bool
  workRight : List (Option Bool)
  outRev : List Bool

def moveTape (left : List (Option Bool)) (written : Option Bool) (right : List (Option Bool)) :
    TMDir → (List (Option Bool) × Option Bool × List (Option Bool))
  | .S => (left, written, right)
  | .L =>
    match left with
    | [] => ([], none, written :: right)
    | l :: ls => (ls, l, written :: right)
  | .R =>
    match right with
    | [] => (written :: left, none, [])
    | r :: rs => (written :: left, r, rs)

def stepDetOut (tm : DetOutTM) (cfg : TMConfig) : TMConfig :=
  let (nextState, writeSym, dir, emitOut) := tm.stepFn cfg.state cfg.workHead
  let (nl, nh, nr) := moveTape cfg.workLeft writeSym cfg.workRight dir
  let nOut := match emitOut with | none => cfg.outRev | some b => b :: cfg.outRev
  { state := nextState, workLeft := nl, workHead := nh, workRight := nr, outRev := nOut }

def runDetOutLoop (tm : DetOutTM) (cfg : TMConfig) : Nat → Option (List Bool)
  | 0 => none
  | fuel + 1 =>
    if cfg.state = tm.haltState then some cfg.outRev.reverse
    else runDetOutLoop tm (stepDetOut tm cfg) fuel

def runDetOut (tm : DetOutTM) (inp : List Bool) (fuel : Nat) : Option (List Bool) :=
  let cfg0 : TMConfig :=
    { state := 0
    , workLeft := []
    , workHead := none
    , workRight := inp.map some
    , outRev := [] }
  runDetOutLoop tm cfg0 fuel

/--
Open Problem TC1288 (`arXiv:2208.02522v1`, Section 5, Conclusion (1)):
Does `Upper Edge Dominating Set` (`upper EDS`) on general graphs possess a linear kernel
(i.e., a deterministic polynomial-time reduction mapping any valid instance `(G, k)` with
`1 ≤ k` to an equivalent valid instance `(G', k')` satisfying `1 ≤ k'`, `G'.n ≤ ck * k`,
and `k' ≤ ck * k`)?
-/
def TC1288_UpperEDSLinearKernel : Prop :=
  ∃ (tm : DetOutTM) (ct dt ck : Nat), 1 ≤ ct ∧ 1 ≤ ck ∧
    ∀ (G : SimpleGraph) (k : Nat),
      ValidGraph G = true →
      1 ≤ k →
      let inp := encodeUpperEDSInst G k
      ∃ (G' : SimpleGraph) (k' : Nat),
        runDetOut tm inp (ct * (inp.length + 2) ^ dt) = some (encodeUpperEDSInst G' k') ∧
        ValidGraph G' = true ∧
        1 ≤ k' ∧
        G'.n ≤ ck * k ∧
        k' ≤ ck * k ∧
        (HasMinimalEDSOfSizeAtLeast G k ↔ HasMinimalEDSOfSizeAtLeast G' k')

-- =========================================================================
-- Non-Vacuity & Exactness Sanity Checks
-- =========================================================================

private def graphP3 : SimpleGraph := ⟨3, [(0, 1), (1, 2)]⟩
private def graphP4 : SimpleGraph := ⟨4, [(0, 1), (1, 2), (2, 3)]⟩
private def graphK3 : SimpleGraph := ⟨3, [(0, 1), (0, 2), (1, 2)]⟩

theorem tc1288_sanity_p3_minimality :
    ValidGraph graphP3 = true ∧
    IsMinimalEDS graphP3 [(0, 1)] = true ∧
    IsMinimalEDS graphP3 [(0, 1), (1, 2)] = false :=
  ⟨rfl, rfl, rfl⟩

theorem tc1288_sanity_p4_size2 :
    ValidGraph graphP4 = true ∧ HasMinimalEDSOfSizeAtLeast graphP4 2 :=
  ⟨rfl, [(0, 1), (2, 3)], by decide, rfl⟩

private theorem bool_and_elim {a b : Bool} (h : (a && b) = true) : a = true ∧ b = true := by
  cases a <;> cases b <;> cases h <;> exact ⟨rfl, rfl⟩

private theorem lt_of_decide_true {a b : Nat} (h : decide (a < b) = true) : a < b := by
  by_cases hlt : a < b
  · exact hlt
  · have hdf : decide (a < b) = false := by simp [hlt]
    rw [hdf] at h
    cases h

private theorem eqEdge_refl (a : Nat × Nat) : eqEdge a a = true := by
  dsimp [eqEdge]
  have h1 : decide (a.1 = a.1) = true := by simp
  have h2 : decide (a.2 = a.2) = true := by simp
  rw [h1, h2]
  rfl

private theorem k3_edge_cases (e : Nat × Nat)
    (hlt : e.1 < e.2) (he : hasEdge graphK3 e.1 e.2 = true) :
    e = (0, 1) ∨ e = (0, 2) ∨ e = (1, 2) := by
  dsimp [graphK3, hasEdge, listAny, edgeMatches] at he
  rcases e with ⟨a, b⟩
  dsimp at hlt he ⊢
  rcases a with _ | _ | _ | a <;> rcases b with _ | _ | _ | b <;>
    first
    | (left; rfl)
    | (right; left; rfl)
    | (right; right; rfl)
    | (exfalso; first | omega | cases he)

theorem tc1288_sanity_k3_no_size2 :
    ValidGraph graphK3 = true ∧ ¬ HasMinimalEDSOfSizeAtLeast graphK3 2 := by
  refine ⟨rfl, ?_⟩
  intro ⟨M, hlen, hmin⟩
  cases M with
  | nil => dsimp [List.length] at hlen; omega
  | cons m1 rest =>
    cases rest with
    | nil => dsimp [List.length] at hlen; omega
    | cons m2 tail =>
      have hminParts := bool_and_elim hmin
      have hdom := hminParts.1
      have hremAll := hminParts.2
      dsimp [listAll] at hremAll
      have hnotDom1 := (bool_and_elim hremAll).1
      dsimp [eraseFirstEdge] at hnotDom1
      rw [eqEdge_refl m1] at hnotDom1
      dsimp at hnotDom1
      have hsub := (bool_and_elim hdom).1
      dsimp [IsEdgeSubset] at hsub
      have hsubParts := bool_and_elim hsub
      have hallM := hsubParts.1
      have hndM := hsubParts.2
      dsimp [listAll] at hallM
      have hallRest := (bool_and_elim hallM).2
      dsimp [noDupEdges] at hndM
      have hndRest := (bool_and_elim hndM).2
      have hsubRest : IsEdgeSubset graphK3 (m2 :: tail) = true := by
        dsimp [IsEdgeSubset, listAll, noDupEdges]
        rw [hallRest, hndRest]
        rfl
      have hm2Props := bool_and_elim (bool_and_elim hallRest).1
      have hm2Lt : m2.1 < m2.2 := lt_of_decide_true hm2Props.1
      have hdomRest : IsEdgeDominatingSet graphK3 (m2 :: tail) = true := by
        dsimp [IsEdgeDominatingSet]
        rw [hsubRest]
        rcases k3_edge_cases m2 hm2Lt hm2Props.2 with h01 | h02 | h12
        · rw [h01]; rfl
        · rw [h02]; rfl
        · rw [h12]; rfl
      rw [hdomRest] at hnotDom1
      cases hnotDom1

private theorem natFromBits_aux (fuel n : Nat) (h : n ≤ fuel) :
    natFromBits (natBitsAux fuel n) = n := by
  induction fuel generalizing n with
  | zero =>
    have hn : n = 0 := by omega
    subst hn
    rfl
  | succ k ih =>
    cases n with
    | zero => rfl
    | succ m =>
      have hdiv : (m + 1) / 2 ≤ k := by omega
      simp only [natBitsAux, natFromBits]
      rw [ih ((m + 1) / 2) hdiv]
      by_cases hmod : (m + 1) % 2 = 0 <;> simp [hmod] <;> omega

private theorem encodePrefixBits_prefix (bs1 bs2 r1 r2 : List Bool)
    (h : encodePrefixBits bs1 ++ r1 = encodePrefixBits bs2 ++ r2) :
    bs1 = bs2 ∧ r1 = r2 := by
  induction bs1 generalizing bs2 with
  | nil =>
    cases bs2 with
    | nil =>
      dsimp [encodePrefixBits] at h
      injection h with _ h1
      injection h1 with _ hr
      exact ⟨rfl, hr⟩
    | cons _ _ =>
      dsimp [encodePrefixBits] at h
      cases h
  | cons b1 bs1' ih =>
    cases bs2 with
    | nil =>
      dsimp [encodePrefixBits] at h
      cases h
    | cons b2 bs2' =>
      dsimp [encodePrefixBits] at h
      injection h with _ h1
      injection h1 with hb h2
      subst hb
      rcases ih bs2' h2 with ⟨hbs, hr⟩
      subst hbs
      subst hr
      exact ⟨rfl, rfl⟩

theorem tc1288_encodeNatPF_prefix (x y : Nat) (r1 r2 : List Bool)
    (h : encodeNatPF x ++ r1 = encodeNatPF y ++ r2) :
    x = y ∧ r1 = r2 := by
  rcases encodePrefixBits_prefix (natBits x) (natBits y) r1 r2 h with ⟨hbits, hr⟩
  have hx : x = natFromBits (natBits x) := (natFromBits_aux x x (Nat.le_refl x)).symm
  have hy : y = natFromBits (natBits y) := (natFromBits_aux y y (Nat.le_refl y)).symm
  rw [hx, hy, hbits]
  exact ⟨rfl, hr⟩

end DriveCurated.Batch257.TC1288
