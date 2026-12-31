/-!
Open Problem TC1308 (`LIPIcs.STACS.2019.25` / `arXiv:1802.08189v1`, Section 5):
Given an edge-weighted directed graph `G` whose underlying undirected graph excludes a
fixed minor `H`, and terminal set `T` (`q = |T|`) with connectivity demands `R ⊆ T x T`,
can Directed Steiner Network (DSN) be solved in `n^{O(q)}` time (improving over `n^{O(q^{3/2})}`)?

Primary Source:
- Eduard Eiben, Dušan Knop, Fahad Panolan, and Ondřej Suchý,
  "Complexity of the Steiner Network Problem with Respect to the Number of Terminals",
  36th International Symposium on Theoretical Aspects of Computer Science (STACS 2019),
  LIPIcs Vol. 126, Article 25 (arXiv:1802.08189v1), Section 2 and Section 5.
-/

namespace DriveCurated.Batch262.TC1308

-- =========================================================================
-- Prefix-Free Binary Encoding & Deterministic Turing Machines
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

def encodeNatPF (n : Nat) : List Bool :=
  tagBits (natToBits n)

def encodeListPF {α : Type} (ea : α → List Bool) : List α → List Bool
  | [] => [false]
  | x :: xs => true :: (ea x ++ encodeListPF ea xs)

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

structure DetTM : Type where
  numStates : Nat
  start : Fin numStates
  accept : Fin numStates
  step : Fin numStates → Option Bool → Option (Fin numStates × Option Bool × Move)

def runDetLoop (tm : DetTM) (q : Fin tm.numStates) (tape : List (Option Bool))
    (head : Nat) : Nat → Option Bool
  | 0 => none
  | fuel + 1 =>
    match tm.step q (readTape tape head) with
    | none => some (decide (q = tm.accept))
    | some (q', w, m) =>
      runDetLoop tm q' (writeTape tape head w) (moveHead head m) fuel

def runDet (tm : DetTM) (inp : List Bool) (fuel : Nat) : Option Bool :=
  runDetLoop tm tm.start (inp.map some) 0 fuel

-- =========================================================================
-- Simple Graphs, Minors, and Directed Steiner Network (DSN)
-- =========================================================================

structure SimpleGraph (n : Nat) : Type where
  adj : Fin n → Fin n → Bool

def IsSimpleGraph {n : Nat} (G : SimpleGraph n) : Prop :=
  (∀ u : Fin n, G.adj u u = false) ∧
  (∀ u v : Fin n, G.adj u v = G.adj v u)

inductive WalkIn {n : Nat} (G : SimpleGraph n) (S : Fin n → Prop) : Fin n → Fin n → Prop where
  | refl {u : Fin n} : S u → WalkIn G S u u
  | step {u v w : Fin n} : S u → G.adj u v = true → WalkIn G S v w → WalkIn G S u w

def IsConnectedSubset {n : Nat} (G : SimpleGraph n) (S : Fin n → Prop) : Prop :=
  (∃ u : Fin n, S u) ∧ (∀ u v : Fin n, S u → S v → WalkIn G S u v)

/-- `G` contains `H` as a minor via pairwise-disjoint non-empty connected branch sets. -/
def HasMinor {n m : Nat} (G : SimpleGraph n) (H : SimpleGraph m) : Prop :=
  ∃ branch : Fin n → Option (Fin m),
    (∀ i : Fin m, IsConnectedSubset G (fun u => branch u = some i)) ∧
    (∀ i j : Fin m, H.adj i j = true →
      ∃ u v : Fin n, branch u = some i ∧ branch v = some j ∧ G.adj u v = true)

structure WeightedDiGraph : Type where
  numVerts : Nat
  hVerts : 0 < numVerts
  hasArc : Fin numVerts → Fin numVerts → Bool
  weight : Fin numVerts → Fin numVerts → Nat
  noSelfLoop : ∀ v : Fin numVerts, hasArc v v = false
  posWeight : ∀ u v : Fin numVerts, hasArc u v = true → 0 < weight u v

def symGraph (G : WeightedDiGraph) : SimpleGraph G.numVerts where
  adj u v := G.hasArc u v || G.hasArc v u

inductive DiPath {n : Nat} (sub : Fin n → Fin n → Bool) : Fin n → Fin n → Prop where
  | refl (u : Fin n) : DiPath sub u u
  | step {u v w : Fin n} : sub u v = true → DiPath sub v w → DiPath sub u w

def listOfFinAux : (n i : Nat) → i ≤ n → List (Fin n)
  | _, 0, _ => []
  | n, i + 1, h => listOfFinAux n i (Nat.le_of_succ_le h) ++ [⟨i, h⟩]

def listOfFin (n : Nat) : List (Fin n) :=
  listOfFinAux n n (Nat.le_refl n)

def sumNat : List Nat → Nat
  | [] => 0
  | x :: xs => x + sumNat xs

def concatMap {α β : Type} (f : α → List β) : List α → List β
  | [] => []
  | x :: xs => f x ++ concatMap f xs

def mapList {α β : Type} (f : α → β) : List α → List β
  | [] => []
  | x :: xs => f x :: mapList f xs

def memFinBool {n : Nat} (x : Fin n) : List (Fin n) → Bool
  | [] => false
  | y :: ys => decide (x.val = y.val) || memFinBool x ys

def noDupFin {n : Nat} : List (Fin n) → Bool
  | [] => true
  | x :: xs => (!memFinBool x xs) && noDupFin xs

def listGetFin {α : Type} : (xs : List α) → Fin xs.length → α
  | [], ⟨_, h⟩ => False.elim (Nat.not_lt_zero _ h)
  | x :: _, ⟨0, _⟩ => x
  | _ :: xs, ⟨i + 1, h⟩ => listGetFin xs ⟨i, Nat.lt_of_succ_lt_succ h⟩

def arcWeightSum (G : WeightedDiGraph) (sub : Fin G.numVerts → Fin G.numVerts → Bool) : Nat :=
  sumNat (concatMap (fun u => mapList (fun v =>
    match sub u v with
    | true => G.weight u v
    | false => 0) (listOfFin G.numVerts))
    (listOfFin G.numVerts))

structure DSNInstance : Type where
  G : WeightedDiGraph
  terms : List (Fin G.numVerts)
  hNodup : noDupFin terms = true
  req : Fin terms.length → Fin terms.length → Bool
  budget : Nat

def HasDSNSubgraph (inst : DSNInstance) : Prop :=
  ∃ sub : Fin inst.G.numVerts → Fin inst.G.numVerts → Bool,
    (∀ u v : Fin inst.G.numVerts, sub u v = true → inst.G.hasArc u v = true) ∧
    arcWeightSum inst.G sub ≤ inst.budget ∧
    ∀ i j : Fin inst.terms.length,
      inst.req i j = true →
      DiPath sub (listGetFin inst.terms i) (listGetFin inst.terms j)

def encodeGraphPF (G : WeightedDiGraph) : List Bool :=
  let vs := listOfFin G.numVerts
  encodeNatPF G.numVerts ++
    concatMap (fun u => concatMap (fun v => [G.hasArc u v] ++ encodeNatPF (G.weight u v)) vs) vs

def encodeDSNPF (inst : DSNInstance) : List Bool :=
  let ts := listOfFin inst.terms.length
  encodeGraphPF inst.G ++
    encodeListPF encodeNatPF (inst.terms.map Fin.val) ++
    concatMap (fun i => ts.map (fun j => inst.req i j)) ts ++
    encodeNatPF inst.budget

/-- Open Problem TC1308 (Eiben, Knop, Panolan & Suchý, STACS 2019, `LIPIcs.STACS.2019.25`, Sec. 5):
    For every fixed excluded minor `H`, can Directed Steiner Network on directed graphs whose
    underlying undirected graph excludes `H` be solved in `n^{O(q)}` time, where `q = |T|` is
    the number of terminals? -/
def TC1308_MinorFreeDSNTerminalsXP : Prop :=
  ∀ (m : Nat) (_ : 0 < m) (H : SimpleGraph m),
    IsSimpleGraph H →
    ∃ (tm : DetTM) (c0 c d : Nat),
      0 < c0 ∧ 0 < d ∧
      ∀ inst : DSNInstance,
        ¬ HasMinor (symGraph inst.G) H →
        let q := inst.terms.length
        let inp := encodeDSNPF inst
        ∃ b : Bool,
          runDet tm inp (c0 * (inp.length + 2) ^ (c * q + d)) = some b ∧
          (b = true ↔ HasDSNSubgraph inst)

-- =========================================================================
-- Sanity Witnesses: 3-Vertex Directed Path `0 -> 1 -> 2` Excludes `K_4` Minor
-- and Separates Budget `2` (Feasible) from Budget `1` (Infeasible)
-- =========================================================================

def k4Graph : SimpleGraph 4 where
  adj u v := decide (u.val ≠ v.val)

def path3DiGraph : WeightedDiGraph where
  numVerts := 3
  hVerts := Nat.zero_lt_succ 2
  hasArc u v := decide ((u.val = 0 ∧ v.val = 1) ∨ (u.val = 1 ∧ v.val = 2))
  weight _ _ := 1
  noSelfLoop v := by
    rcases v with ⟨vv, hv⟩
    match vv with
    | 0 => rfl
    | 1 => rfl
    | 2 => rfl
    | _ + 3 => omega
  posWeight _ _ _ := Nat.zero_lt_succ 0

def path3DSN (bgt : Nat) : DSNInstance where
  G := path3DiGraph
  terms := [⟨0, Nat.zero_lt_succ 2⟩, ⟨2, Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 0))⟩]
  hNodup := rfl
  req i j := decide (i.val = 0 ∧ j.val = 1)
  budget := bgt

theorem tc1308_sanity_path3_k4_minor_free :
    ¬ HasMinor (symGraph path3DiGraph) k4Graph := by
  rintro ⟨branch, hconn, _⟩
  obtain ⟨u0, hu0⟩ := (hconn ⟨0, Nat.zero_lt_succ 3⟩).1
  obtain ⟨u1, hu1⟩ := (hconn ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 2)⟩).1
  obtain ⟨u2, hu2⟩ := (hconn ⟨2, Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 1))⟩).1
  obtain ⟨u3, hu3⟩ := (hconn ⟨3, Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 0)))⟩).1
  have h01 : u0.val ≠ u1.val := by intro he; have hv : u0 = u1 := Fin.ext he; subst hv; rw [hu0] at hu1; cases hu1
  have h02 : u0.val ≠ u2.val := by intro he; have hv : u0 = u2 := Fin.ext he; subst hv; rw [hu0] at hu2; cases hu2
  have h03 : u0.val ≠ u3.val := by intro he; have hv : u0 = u3 := Fin.ext he; subst hv; rw [hu0] at hu3; cases hu3
  have h12 : u1.val ≠ u2.val := by intro he; have hv : u1 = u2 := Fin.ext he; subst hv; rw [hu1] at hu2; cases hu2
  have h13 : u1.val ≠ u3.val := by intro he; have hv : u1 = u3 := Fin.ext he; subst hv; rw [hu1] at hu3; cases hu3
  have h23 : u2.val ≠ u3.val := by intro he; have hv : u2 = u3 := Fin.ext he; subst hv; rw [hu2] at hu3; cases hu3
  have hb0 := u0.isLt
  have hb1 := u1.isLt
  have hb2 := u2.isLt
  have hb3 := u3.isLt
  dsimp [symGraph, path3DiGraph] at hb0 hb1 hb2 hb3
  omega

theorem tc1308_sanity_dsn_feasible : HasDSNSubgraph (path3DSN 2) := by
  refine ⟨path3DiGraph.hasArc, fun _ _ h => h, ?_, ?_⟩
  · dsimp [path3DSN]
    have hsum : arcWeightSum path3DiGraph path3DiGraph.hasArc = 2 := rfl
    rw [hsum]
    exact Nat.le_refl 2
  · intro i j hij
    rcases i with ⟨iv, hi⟩
    rcases j with ⟨jv, hj⟩
    dsimp [path3DSN] at hi hj hij
    match iv, jv with
    | 0, 1 =>
      exact DiPath.step (v := ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 1)⟩) rfl
        (DiPath.step (v := ⟨2, Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 0))⟩) rfl
          (DiPath.refl _))
    | 0, 0 => cases hij
    | 1, 0 => cases hij
    | 1, 1 => cases hij
    | _ + 2, _ => omega
    | _, _ + 2 => omega

private theorem path3_step_from_0 {sub : Fin 3 → Fin 3 → Bool}
    (hsub : ∀ u v : Fin 3, sub u v = true → path3DiGraph.hasArc u v = true)
    (v : Fin 3) (h0v : sub ⟨0, Nat.zero_lt_succ 2⟩ v = true) :
    v = ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 1)⟩ := by
  rcases v with ⟨vv, hv⟩
  have ha := hsub ⟨0, Nat.zero_lt_succ 2⟩ ⟨vv, hv⟩ h0v
  match vv with
  | 0 => cases ha
  | 1 => rfl
  | 2 => cases ha
  | _ + 3 => omega

private theorem path3_step_from_1 {sub : Fin 3 → Fin 3 → Bool}
    (hsub : ∀ u v : Fin 3, sub u v = true → path3DiGraph.hasArc u v = true)
    (v : Fin 3) (h1v : sub ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 1)⟩ v = true) :
    v = ⟨2, Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 0))⟩ := by
  rcases v with ⟨vv, hv⟩
  have ha := hsub ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 1)⟩ ⟨vv, hv⟩ h1v
  match vv with
  | 0 => cases ha
  | 1 => cases ha
  | 2 => rfl
  | _ + 3 => omega

private theorem arcWeightSum_path3_ge_two (sub : Fin 3 → Fin 3 → Bool)
    (h01 : sub 0 1 = true) (h12 : sub 1 2 = true) :
    2 ≤ arcWeightSum path3DiGraph sub := by
  dsimp [arcWeightSum, path3DiGraph, listOfFin, listOfFinAux, concatMap, mapList, sumNat]
  rw [h01, h12]
  dsimp
  omega

theorem tc1308_sanity_dsn_infeasible : ¬ HasDSNSubgraph (path3DSN 1) := by
  rintro ⟨sub, hsub, hbudget, hreq⟩
  have hp02 :
      DiPath sub ⟨0, Nat.zero_lt_succ 2⟩
        ⟨2, Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 0))⟩ :=
    hreq ⟨0, Nat.zero_lt_succ 1⟩ ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 0)⟩ rfl
  cases hp02 with
  | step h0v hpv =>
    have hv1 := path3_step_from_0 hsub _ h0v
    subst hv1
    cases hpv with
    | step h1w _ =>
      have hw2 := path3_step_from_1 hsub _ h1w
      subst hw2
      have hsum := arcWeightSum_path3_ge_two sub h0v h1w
      have hb : arcWeightSum path3DiGraph sub ≤ 1 := hbudget
      omega

end DriveCurated.Batch262.TC1308
