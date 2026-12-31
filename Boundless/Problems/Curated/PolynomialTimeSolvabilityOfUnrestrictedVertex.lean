namespace DriveCurated.Batch256.TC1283

/-- Prefix-free property for binary encodings. -/
def PrefixInj {α : Type} (enc : α → List Bool) : Prop :=
  ∀ a b r1 r2 : _, enc a ++ r1 = enc b ++ r2 → a = b ∧ r1 = r2

private theorem append_assoc_local {α : Type} :
    ∀ (xs ys zs : List α), (xs ++ ys) ++ zs = xs ++ (ys ++ zs)
  | [], _, _ => rfl
  | x :: xs, ys, zs => congrArg (x :: ·) (append_assoc_local xs ys zs)

def natToBitsAux : Nat → Nat → List Bool
  | 0, _ => []
  | _ + 1, 0 => []
  | fuel + 1, n => (if n % 2 = 1 then true else false) :: natToBitsAux fuel (n / 2)

def natToBits (n : Nat) : List Bool :=
  natToBitsAux (n + 1) n

def bitsToNat : List Bool → Nat
  | [] => 0
  | b :: bs => (if b then 1 else 0) + 2 * bitsToNat bs

private theorem lt_two_pow_succ : ∀ n : Nat, n < 2 ^ (n + 1)
  | 0 => by decide
  | n + 1 => by
    have h := lt_two_pow_succ n
    change n + 1 < (2 ^ (n + 1)) * 2
    omega

private theorem bitsToNat_natToBitsAux :
    ∀ (k n : Nat), n < 2 ^ k → bitsToNat (natToBitsAux k n) = n
  | 0, n, hn => by
    change n < 1 at hn
    have h0 : n = 0 := by omega
    subst h0; rfl
  | _ + 1, 0, _ => rfl
  | k + 1, m + 1, hn => by
    have hdiv : (m + 1) / 2 < 2 ^ k := by
      change m + 1 < (2 ^ k) * 2 at hn
      omega
    have ih := bitsToNat_natToBitsAux k ((m + 1) / 2) hdiv
    simp only [natToBitsAux, bitsToNat]
    rw [ih]
    by_cases h : (m + 1) % 2 = 1 <;> simp [h] <;> omega

private theorem bitsToNat_natToBits (n : Nat) : bitsToNat (natToBits n) = n :=
  bitsToNat_natToBitsAux (n + 1) n (lt_two_pow_succ n)

def tagBits : List Bool → List Bool
  | [] => [false]
  | b :: bs => true :: b :: tagBits bs

private theorem prefixInj_tagBits : PrefixInj tagBits := by
  intro bs1
  induction bs1 with
  | nil =>
    intro bs2 r1 r2 h
    cases bs2 with
    | nil =>
      dsimp [tagBits] at h
      injection h with _ hr
      exact ⟨rfl, hr⟩
    | cons _ _ =>
      dsimp [tagBits] at h
      cases h
  | cons b1 bs1 ih =>
    intro bs2 r1 r2 h
    cases bs2 with
    | nil =>
      dsimp [tagBits] at h
      cases h
    | cons b2 bs2 =>
      dsimp [tagBits] at h
      injection h with _ h1
      injection h1 with hb h2
      have res := ih bs2 r1 r2 h2
      have eq1 := res.1
      subst hb; subst eq1
      exact ⟨rfl, res.2⟩

def encodeNatPF (n : Nat) : List Bool :=
  tagBits (natToBits n)

theorem prefixInj_encodeNatPF : PrefixInj encodeNatPF := by
  intro a b r1 r2 h
  have res := prefixInj_tagBits (natToBits a) (natToBits b) r1 r2 h
  have ha := bitsToNat_natToBits a
  have hb := bitsToNat_natToBits b
  have hbits : bitsToNat (natToBits a) = bitsToNat (natToBits b) := congrArg bitsToNat res.1
  rw [ha, hb] at hbits
  exact ⟨hbits, res.2⟩

def encodePairPF {α β : Type} (ea : α → List Bool) (eb : β → List Bool) : α × β → List Bool
  | (a, b) => ea a ++ eb b

theorem prefixInj_encodePairPF {α β : Type} {ea : α → List Bool} {eb : β → List Bool}
    (ha : PrefixInj ea) (hb : PrefixInj eb) : PrefixInj (encodePairPF ea eb) := by
  intro p1 p2 r1 r2 h
  cases p1 with | mk a1 b1 =>
  cases p2 with | mk a2 b2 =>
  dsimp [encodePairPF] at h
  rw [append_assoc_local, append_assoc_local] at h
  have ra := ha a1 a2 (eb b1 ++ r1) (eb b2 ++ r2) h
  have rb := hb b1 b2 r1 r2 ra.2
  cases ra.1; cases rb.1
  exact ⟨rfl, rb.2⟩

def encodeListPF {α : Type} (ea : α → List Bool) : List α → List Bool
  | [] => [false]
  | x :: xs => true :: (ea x ++ encodeListPF ea xs)

theorem prefixInj_encodeListPF {α : Type} {ea : α → List Bool}
    (ha : PrefixInj ea) : PrefixInj (encodeListPF ea) := by
  intro xs
  induction xs with
  | nil =>
    intro ys r1 r2 h
    cases ys with
    | nil =>
      dsimp [encodeListPF] at h
      injection h with _ hr
      exact ⟨rfl, hr⟩
    | cons _ _ =>
      dsimp [encodeListPF] at h
      cases h
  | cons x xs ih =>
    intro ys r1 r2 h
    cases ys with
    | nil =>
      dsimp [encodeListPF] at h
      cases h
    | cons y ys =>
      dsimp [encodeListPF] at h
      injection h with _ h1
      rw [append_assoc_local, append_assoc_local] at h1
      have rx := ha x y (encodeListPF ea xs ++ r1) (encodeListPF ea ys ++ r2) h1
      have rxs := ih ys r1 r2 rx.2
      cases rx.1; cases rxs.1
      exact ⟨rfl, rxs.2⟩

/-- Deterministic single-tape Turing transducer. -/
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

/-- Instance `(G, S, T, k, ℓ)` of Vertex Cover Reconfiguration (VCR). -/
structure VCRInst where
  numVerts : Nat
  edges : List (Nat × Nat)
  iS : List Nat
  iT : List Nat
  k : Nat
  ell : Nat
  deriving DecidableEq

def encodeVCRInstRaw : VCRInst → Nat × (List (Nat × Nat) × (List Nat × (List Nat × (Nat × Nat))))
  | inst => (inst.numVerts, (inst.edges, (inst.iS, (inst.iT, (inst.k, inst.ell)))))

def encodeVCRInstPF (inst : VCRInst) : List Bool :=
  encodePairPF encodeNatPF
    (encodePairPF (encodeListPF (encodePairPF encodeNatPF encodeNatPF))
      (encodePairPF (encodeListPF encodeNatPF)
        (encodePairPF (encodeListPF encodeNatPF)
          (encodePairPF encodeNatPF encodeNatPF))))
    (encodeVCRInstRaw inst)

theorem prefixInj_encodeVCRInstPF : PrefixInj encodeVCRInstPF := by
  intro a b r1 r2 h
  have hp :=
    (prefixInj_encodePairPF prefixInj_encodeNatPF
      (prefixInj_encodePairPF
        (prefixInj_encodeListPF (prefixInj_encodePairPF prefixInj_encodeNatPF prefixInj_encodeNatPF))
        (prefixInj_encodePairPF (prefixInj_encodeListPF prefixInj_encodeNatPF)
          (prefixInj_encodePairPF (prefixInj_encodeListPF prefixInj_encodeNatPF)
            (prefixInj_encodePairPF prefixInj_encodeNatPF prefixInj_encodeNatPF)))))
      (encodeVCRInstRaw a) (encodeVCRInstRaw b) r1 r2 h
  cases a; cases b
  dsimp [encodeVCRInstRaw] at hp
  injection hp.1 with hnv hrest1
  injection hrest1 with hed hrest2
  injection hrest2 with hS hrest3
  injection hrest3 with hT hrest4
  injection hrest4 with hk hell
  subst hnv; subst hed; subst hS; subst hT; subst hk; subst hell
  exact ⟨rfl, hp.2⟩

/-- Computable membership test on `List Nat`. -/
def memNat (x : Nat) : List Nat → Bool
  | [] => false
  | y :: ys => if x = y then true else memNat x ys

/-- Computable duplicate-freeness test on `List Nat`. -/
def noDupNat : List Nat → Bool
  | [] => true
  | x :: xs => if memNat x xs then false else noDupNat xs

/-- Undirected edge lookup in edge list. -/
def hasEdge (edges : List (Nat × Nat)) (u v : Nat) : Bool :=
  edges.any (fun e => decide ((e.1 = u ∧ e.2 = v) ∨ (e.1 = v ∧ e.2 = u)))

/-- Collect consecutive cycle edges around a cyclic vertex list. -/
def pairEdges : Nat → List Nat → List (Nat × Nat)
  | first, [x] => [(x, first)]
  | first, x :: y :: rest => (x, y) :: pairEdges first (y :: rest)
  | _, [] => []

/-- Undirected edge list of a vertex list viewed as a cycle. -/
def cycleEdges : List Nat → List (Nat × Nat)
  | [] => []
  | x :: xs => pairEdges x (x :: xs)

/-- Check whether undirected edge `{a, b}` belongs to cycle `c`. -/
def hasCycleEdge (a b : Nat) (c : List Nat) : Bool :=
  (cycleEdges c).any (fun e => decide ((e.1 = a ∧ e.2 = b) ∨ (e.1 = b ∧ e.2 = a)))

/-- `c` forms a simple cycle of length at least `3` in `edges`. -/
def IsSimpleCycle (n : Nat) (edges : List (Nat × Nat)) (c : List Nat) : Prop :=
  3 ≤ c.length ∧
  noDupNat c = true ∧
  c.all (fun x => decide (x < n)) = true ∧
  (cycleEdges c).all (fun e => hasEdge edges e.1 e.2) = true

/-- Graph reachability along `edges`. -/
inductive GReach (edges : List (Nat × Nat)) : Nat → Nat → Prop where
  | refl (u : Nat) : GReach edges u u
  | step (u v w : Nat) : hasEdge edges u v = true → GReach edges v w → GReach edges u w

/-- Every pair of vertices `< n` is mutually reachable. -/
def ConnectedGraph (n : Nat) (edges : List (Nat × Nat)) : Prop :=
  ∀ u v : Nat, u < n → v < n → GReach edges u v

/-- A cactus graph is a connected graph in which no two distinct simple cycles share an edge
(equivalently, any two simple cycles sharing an edge have identical edge sets). -/
def IsCactusGraph (n : Nat) (edges : List (Nat × Nat)) : Prop :=
  ConnectedGraph n edges ∧
  ∀ c1 c2 : List Nat,
    IsSimpleCycle n edges c1 →
    IsSimpleCycle n edges c2 →
    (∃ u v : Nat, hasCycleEdge u v c1 = true ∧ hasCycleEdge u v c2 = true) →
    ∀ a b : Nat, hasCycleEdge a b c1 = hasCycleEdge a b c2

/-- Check that `S` covers every edge of `edges`. -/
def IsVertexCover (edges : List (Nat × Nat)) (S : List Nat) : Bool :=
  edges.all (fun e => memNat e.1 S || memNat e.2 S)

/-- Valid cactus-graph VCR instance `(G, S, T, k, ℓ)`. -/
def ValidVCRInst (inst : VCRInst) : Prop :=
  inst.edges.all (fun e => decide (e.1 < inst.numVerts ∧ e.2 < inst.numVerts ∧ e.1 ≠ e.2)) = true ∧
  IsCactusGraph inst.numVerts inst.edges ∧
  noDupNat inst.iS = true ∧
  noDupNat inst.iT = true ∧
  inst.iS.all (fun x => decide (x < inst.numVerts)) = true ∧
  inst.iT.all (fun x => decide (x < inst.numVerts)) = true ∧
  IsVertexCover inst.edges inst.iS = true ∧
  IsVertexCover inst.edges inst.iT = true ∧
  inst.iS.length ≤ inst.k ∧
  inst.iT.length ≤ inst.k

/-- One VCR reconfiguration step adds or removes a single vertex while preserving
the vertex-cover property and size bound `≤ k`. -/
def VCStep (inst : VCRInst) (A B : List Nat) : Prop :=
  noDupNat B = true ∧
  B.all (fun x => decide (x < inst.numVerts)) = true ∧
  IsVertexCover inst.edges B = true ∧
  B.length ≤ inst.k ∧
  ((∃ v : Nat, v < inst.numVerts ∧ memNat v A = false ∧ memNat v B = true ∧
      ∀ x : Nat, memNat x B = true ↔ (x = v ∨ memNat x A = true)) ∨
   (∃ v : Nat, v < inst.numVerts ∧ memNat v A = true ∧ memNat v B = false ∧
      ∀ x : Nat, memNat x A = true ↔ (x = v ∨ memNat x B = true)))

/-- Reachability between vertex covers in at most `d` single-vertex addition/removal steps. -/
inductive VCRReach (inst : VCRInst) : List Nat → List Nat → Nat → Prop where
  | same (A B : List Nat) (d : Nat) :
      (∀ x : Nat, memNat x A = true ↔ memNat x B = true) → VCRReach inst A B d
  | step (A B C : List Nat) (d : Nat) :
      VCStep inst A B → VCRReach inst B C d → VCRReach inst A C (d + 1)

/-- Yes-instances of VCR have a valid reconfiguration sequence of length at most `inst.ell`. -/
def HasBoundedVCRSeq (inst : VCRInst) : Prop :=
  VCRReach inst inst.iS inst.iT inst.ell

/--
Open problem (`arXiv:1402.4926v3`, Mouawad, Nishimura, Raman, Siebertz, Section 6 / Conclusion):
Can the Vertex Cover Reconfiguration problem `(G, S, T, k, ℓ)` be solved in polynomial time
on cactus graphs without any restrictions on the size of `S` and `T`?
-/
def TC1283_VCRCactusPolyTime : Prop :=
  ∃ (tm : DetOutTM) (c d : Nat),
    1 ≤ c ∧
    ∀ inst : VCRInst, ValidVCRInst inst →
      let inp := encodeVCRInstPF inst
      let budget := c * (inp.length + 2) ^ d
      (HasBoundedVCRSeq inst → runDetOut tm inp budget = some [true]) ∧
      (¬ HasBoundedVCRSeq inst → runDetOut tm inp budget = some [false])

/-! ## Sanity Checks -/

private def k4Edges : List (Nat × Nat) :=
  [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]

theorem tc1283_sanity_k4_not_cactus : ¬ IsCactusGraph 4 k4Edges := by
  intro hCac
  have hc1 : IsSimpleCycle 4 k4Edges [0, 1, 2] :=
    ⟨by decide, by decide, by decide, by decide⟩
  have hc2 : IsSimpleCycle 4 k4Edges [0, 1, 3] :=
    ⟨by decide, by decide, by decide, by decide⟩
  have hShare : ∃ u v : Nat, hasCycleEdge u v [0, 1, 2] = true ∧ hasCycleEdge u v [0, 1, 3] = true :=
    ⟨0, 1, by decide, by decide⟩
  have hEq := hCac.2 [0, 1, 2] [0, 1, 3] hc1 hc2 hShare 1 2
  have hTrue : hasCycleEdge 1 2 [0, 1, 2] = true := by decide
  have hFalse : hasCycleEdge 1 2 [0, 1, 3] = false := by decide
  rw [hTrue, hFalse] at hEq
  exact Bool.noConfusion hEq

private def p2Edges : List (Nat × Nat) := [(0, 1)]

private theorem memNat_head (x : Nat) (xs : List Nat) : memNat x (x :: xs) = true := by
  dsimp [memNat]; simp

private theorem memNat_tail (x y : Nat) (xs : List Nat) (h : memNat x xs = true) :
    memNat x (y :: xs) = true := by
  dsimp [memNat]
  by_cases hxy : x = y <;> simp [hxy, h]

private theorem noDupNat_head (x : Nat) (xs : List Nat) (hm : memNat x xs = true) :
    noDupNat (x :: xs) = false := by
  dsimp [noDupNat]
  rw [hm]
  rfl

private theorem noDupNat_tail (x : Nat) (xs : List Nat) (hn : noDupNat (x :: xs) = true) :
    noDupNat xs = true := by
  dsimp [noDupNat] at hn
  cases hm : memNat x xs
  · rw [hm] at hn; exact hn
  · rw [hm] at hn; exact Bool.noConfusion hn

private theorem all_lt2_cons (x : Nat) (xs : List Nat)
    (h : (x :: xs).all (fun a => decide (a < 2)) = true) :
    x < 2 ∧ xs.all (fun a => decide (a < 2)) = true := by
  simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h

private theorem no_3elem_lt2 (c : List Nat)
    (hLen : 3 ≤ c.length) (hNodup : noDupNat c = true)
    (hLt : c.all (fun x => decide (x < 2)) = true) : False := by
  match c with
  | [] => exact absurd hLen (by simp)
  | [_] => exact absurd hLen (by simp)
  | [_, _] => exact absurd hLen (by simp)
  | x :: y :: z :: rest =>
    have hx1 := all_lt2_cons x (y :: z :: rest) hLt
    have hy1 := all_lt2_cons y (z :: rest) hx1.2
    have hz1 := all_lt2_cons z rest hy1.2
    have hx : x < 2 := hx1.1
    have hy : y < 2 := hy1.1
    have hz : z < 2 := hz1.1
    by_cases hxy : x = y
    · subst hxy
      have hf := noDupNat_head x (x :: z :: rest) (memNat_head x (z :: rest))
      rw [hf] at hNodup
      exact Bool.noConfusion hNodup
    · by_cases hxz : x = z
      · subst hxz
        have hf := noDupNat_head x (y :: x :: rest) (memNat_tail x y (x :: rest) (memNat_head x rest))
        rw [hf] at hNodup
        exact Bool.noConfusion hNodup
      · by_cases hyz : y = z
        · subst hyz
          have ht := noDupNat_tail x (y :: y :: rest) hNodup
          have hf := noDupNat_head y (y :: rest) (memNat_head y rest)
          rw [hf] at ht
          exact Bool.noConfusion ht
        · omega

theorem tc1283_sanity_p2_cactus : IsCactusGraph 2 p2Edges := by
  refine ⟨?_, ?_⟩
  · intro u v hu hv
    match u, v with
    | 0, 0 => exact GReach.refl 0
    | 0, 1 => exact GReach.step 0 1 1 (by decide) (GReach.refl 1)
    | 1, 0 => exact GReach.step 1 0 0 (by decide) (GReach.refl 0)
    | 1, 1 => exact GReach.refl 1
    | _ + 2, _ => omega
    | _, _ + 2 => omega
  · intro c1 _ hc1 _ _
    exact absurd hc1.1 (fun hLen => no_3elem_lt2 c1 hLen hc1.2.1 hc1.2.2.1)

private def instP2 (ell : Nat) : VCRInst :=
  ⟨2, p2Edges, [0], [1], 2, ell⟩

theorem tc1283_sanity_p2_valid : ∀ ell : Nat, ValidVCRInst (instP2 ell) := by
  intro _
  exact ⟨rfl, tc1283_sanity_p2_cactus, rfl, rfl, rfl, rfl, rfl, rfl, Nat.le_succ 1, Nat.le_succ 1⟩

theorem tc1283_sanity_p2_ell2_yes : HasBoundedVCRSeq (instP2 2) := by
  refine VCRReach.step [0] [0, 1] [1] 1 ?_ ?_
  · refine ⟨by decide, by decide, by decide, by decide, Or.inl ⟨1, by decide, by decide, by decide, ?_⟩⟩
    intro x
    by_cases h0 : x = 0 <;> by_cases h1 : x = 1 <;> simp [memNat, h0, h1]
  · refine VCRReach.step [0, 1] [1] [1] 0 ?_ ?_
    · refine ⟨by decide, by decide, by decide, by decide, Or.inr ⟨0, by decide, by decide, by decide, ?_⟩⟩
      intro x
      by_cases h0 : x = 0 <;> by_cases h1 : x = 1 <;> simp [memNat, h0, h1]
    · exact VCRReach.same [1] [1] 0 (fun _ => Iff.rfl)

theorem tc1283_sanity_p2_ell1_no : ¬ HasBoundedVCRSeq (instP2 1) := by
  intro h
  cases h with
  | same _ _ _ hsame =>
    have h0 := (hsame 0).mp (by decide)
    exact Bool.noConfusion h0
  | step _ B _ _ hstep hrest =>
    cases hrest with
    | same _ _ _ hsame =>
      rcases hstep.2.2.2.2 with ⟨v, _, _, _, hiff⟩ | ⟨v, _, hvS, _, hiff⟩
      · have h0inB := (hiff 0).mpr (Or.inr (by decide))
        have h0in1 := (hsame 0).mp h0inB
        exact Bool.noConfusion h0in1
      · have hv0 : v = 0 := by
          by_cases h0 : v = 0
          · exact h0
          · dsimp [instP2, memNat] at hvS
            simp [h0] at hvS
        subst hv0
        have h1inB := (hsame 1).mpr (by decide)
        have h1in0 := (hiff 1).mpr (Or.inr h1inB)
        dsimp [instP2] at h1in0
        have hf : memNat 1 [0] = false := by decide
        rw [h1in0] at hf
        exact Bool.noConfusion hf

end DriveCurated.Batch256.TC1283
