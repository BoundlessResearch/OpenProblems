/-!
Open Problem TC1289 (`arXiv:2607.18878v1`, Section 3.3 Corollary 3.16 / Remark 3.17 and Section 4):
Is the unrestricted domatic criticality recognition problem `DomCrit` `Theta^p_2`-hard
under polynomial-time many-one reductions (and hence `Theta^p_2`-complete)?

Primary Source:
- Holger Spakowski,
  "The Complexity of Domatic Criticality",
  arXiv:2607.18878v1 [cs.CC], Jul 2026, Definition 2.2, Section 3.3, and Section 4.
-/

namespace DriveCurated.Batch258.TC1289

-- =========================================================================
-- Standalone Turing-Machine & Complexity-Class Infrastructure (`P`, `NP`, `FP`, `Theta^p_2`)
-- =========================================================================

abbrev Language := List Bool → Prop

abbrev Cell := Option Bool

structure Tape : Type where
  left : List Cell
  right : List Cell

def readHead : List Cell → Cell
  | [] => none
  | c :: _ => c

def move (t : Tape) (write : Cell) (goRight : Bool) : Tape :=
  if goRight then ⟨write :: t.left, t.right.tail⟩
  else ⟨t.left.tail, readHead t.left :: write :: t.right.tail⟩

inductive Instruction (q : Nat) : Type
  | accept | reject
  | step (next : Fin (q + 1)) (write : Cell) (goRight : Bool)

abbrev Table (q : Nat) :=
  Fin (q + 1) → Cell → Bool → Instruction q

def run {q : Nat} (m : Table q) (choose : Nat → Bool) :
    Nat → Fin (q + 1) → Tape → Bool
  | 0, _, _ => false
  | fuel + 1, state, tape =>
    match m state (readHead tape.right) (choose fuel) with
    | .accept => true
    | .reject => false
    | .step next write dir => run m choose fuel next (move tape write dir)

def initTape (x : List Bool) : Tape := ⟨[], x.map some⟩

def TimeRecognized (branching : Bool) (T : Nat → Nat) (L : Language) : Prop :=
  ∃ (q : Nat) (m : Table q), ∀ x,
    L x ↔ ∃ choices : Nat → Bool,
      run m (fun i => branching && choices i) (T x.length) 0 (initTape x) = true

def polyBound (c k n : Nat) : Nat := c * (n + 1) ^ k

def P (L : Language) : Prop := ∃ c k, TimeRecognized false (polyBound c k) L
def NP (L : Language) : Prop := ∃ c k, TimeRecognized true (polyBound c k) L

def pair (x y : List Bool) : List Bool :=
  List.replicate x.length true ++ [false] ++ x ++ y

def encodeNat (k : Nat) : List Bool :=
  List.replicate k true ++ [false]

def natToBitsAux : Nat → Nat → List Bool
  | 0, _ => []
  | _ + 1, 0 => []
  | fuel + 1, n => (if n % 2 = 1 then true else false) :: natToBitsAux fuel (n / 2)

def natToBits (n : Nat) : List Bool :=
  natToBitsAux (n + 1) n

def getBool : List Bool → Nat → Bool
  | [], _ => false
  | b :: _, 0 => b
  | _ :: bs, k + 1 => getBool bs k

def lengthLang (f : List Bool → List Bool) : Language :=
  fun z => ∃ x i, z = pair x (natToBits i) ∧ i < (f x).length

def bitLang (f : List Bool → List Bool) : Language :=
  fun z => ∃ x i, z = pair x (natToBits i) ∧ getBool (f x) i = true

def PolyLength (f : List Bool → List Bool) : Prop :=
  ∃ c k, ∀ x, (f x).length ≤ polyBound c k x.length

/-- Polynomial-time computable string functions (`FP`). -/
def FP (f : List Bool → List Bool) : Prop :=
  PolyLength f ∧ P (lengthLang f) ∧ P (bitLang f)

/-- Polynomial-time many-one (Karp) reducibility. -/
def KarpReduces (A B : Language) : Prop :=
  ∃ f, FP f ∧ ∀ x, A x ↔ B (f x)

-- =========================================================================
-- Graphs, Domatic Number, and Domatic Criticality (`DomCrit`)
-- =========================================================================

/-- Simple undirected nonempty graph on `Fin n` (`n >= 1`). -/
structure SimpleGraph : Type where
  n : Nat
  n_pos : 0 < n
  adj : Fin n → Fin n → Bool
  symm : ∀ u v, adj u v = adj v u
  irrefl : ∀ u, adj u u = false

def encodeSimpleGraph (G : SimpleGraph) : List Bool :=
  encodeNat G.n ++ (List.finRange G.n).flatMap fun i =>
    (List.finRange G.n).map fun j => G.adj i j

/-- A coloring `col : Fin G.n -> Fin k` is a domatic `k`-partition iff every color
    class `c` dominates all vertices of `G`. -/
def IsDomaticPartition (G : SimpleGraph) (k : Nat) (col : Fin G.n → Fin k) : Prop :=
  ∀ c : Fin k, ∀ v : Fin G.n, col v = c ∨ ∃ u : Fin G.n, G.adj v u = true ∧ col u = c

def HasDomaticGe (G : SimpleGraph) (k : Nat) : Prop :=
  ∃ col : Fin G.n → Fin k, IsDomaticPartition G k col

def IsDomaticNumber (G : SimpleGraph) (k : Nat) : Prop :=
  HasDomaticGe G k ∧ ∀ k' : Nat, HasDomaticGe G k' → k' ≤ k

/-- Deleting edge `{u, v}` from `G`. -/
def deleteEdge (G : SimpleGraph) (u v : Fin G.n) : SimpleGraph :=
  { n := G.n, n_pos := G.n_pos,
    adj := fun x y =>
      if (x = u ∧ y = v) ∨ (x = v ∧ y = u) then false else G.adj x y,
    symm := fun x y => by
      by_cases h : (x = u ∧ y = v) ∨ (x = v ∧ y = u)
      · have h' : (y = u ∧ x = v) ∨ (y = v ∧ x = u) := by
          rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact Or.inr ⟨rfl, rfl⟩
          · exact Or.inl ⟨rfl, rfl⟩
        simp [h, h']
      · have h' : ¬ ((y = u ∧ x = v) ∨ (y = v ∧ x = u)) := by
          intro hc; apply h
          rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact Or.inr ⟨rfl, rfl⟩
          · exact Or.inl ⟨rfl, rfl⟩
        simp [h, h', G.symm x y],
    irrefl := fun x => by
      by_cases h : (x = u ∧ x = v) ∨ (x = v ∧ x = u)
      · simp [h]
      · simp [h, G.irrefl x] }

/-- Unrestricted domatic criticality (`arXiv:2607.18878v1`, Definition 2.2):
    every edge deletion strictly lowers the domatic number (including vacuously
    for nonempty edgeless graphs). -/
def IsDomCrit (G : SimpleGraph) : Prop :=
  ∀ k : Nat, IsDomaticNumber G k →
    ∀ u v : Fin G.n, G.adj u v = true → ¬ HasDomaticGe (deleteEdge G u v) k

def DomCritLang : Language :=
  fun x => ∃ G : SimpleGraph, encodeSimpleGraph G = x ∧ IsDomCrit G

/-- `Theta^p_2 = P^{NP}_{||}` (`arXiv:2607.18878v1`, Section 2.3):
    decidable in polynomial time using polynomially many nonadaptive queries
    to an `NP` oracle generated by a single uniform `FP` function `queryGen`
    taking `pair x (natToBits i)`. -/
def ThetaP2 (L : Language) : Prop :=
  ∃ (O : Language), NP O ∧
    ∃ (c deg : Nat) (queryGen : List Bool → List Bool)
      (evalAns : List Bool → List Bool → Bool),
      FP queryGen ∧
      P (fun z => ∃ x a, z = pair x a ∧ evalAns x a = true) ∧
      ∀ x : List Bool,
        let m := polyBound c deg x.length
        let ans : List Bool := (List.range m).map fun i =>
          @decide (O (queryGen (pair x (natToBits i)))) (Classical.propDecidable _)
        L x ↔ evalAns x ans = true

/--
Open Problem TC1289 (`arXiv:2607.18878v1`, Section 3.3 and Section 4):
Is the unrestricted domatic criticality recognition problem `DomCrit` `Theta^p_2`-hard
under polynomial-time many-one reductions (and hence `Theta^p_2`-complete)?
-/
def TC1289_DomCritThetaP2Hard : Prop :=
  ∀ L : Language, ThetaP2 L → KarpReduces L DomCritLang

-- =========================================================================
-- Non-Vacuity & Structural Sanity Checks
-- =========================================================================

private def graphK1 : SimpleGraph :=
  { n := 1, n_pos := Nat.zero_lt_one,
    adj := fun _ _ => false,
    symm := fun _ _ => rfl,
    irrefl := fun _ => rfl }

private def graphK2 : SimpleGraph :=
  { n := 2, n_pos := by decide,
    adj := fun u v => decide (u.val ≠ v.val),
    symm := fun u v => by
      rcases u with ⟨uv, hu⟩; rcases v with ⟨vv, hv⟩
      change uv < 2 at hu; change vv < 2 at hv
      have : (uv = 0 ∨ uv = 1) ∧ (vv = 0 ∨ vv = 1) := by omega
      rcases this with ⟨rfl | rfl, rfl | rfl⟩ <;> rfl,
    irrefl := fun u => by
      rcases u with ⟨uv, hu⟩
      change uv < 2 at hu
      have : uv = 0 ∨ uv = 1 := by omega
      rcases this with rfl | rfl <;> rfl }

/-- Disjoint union `K_2 + K_1` on 3 vertices: edge `(0, 1)` only, vertex `2` isolated. -/
private def graphK2PlusK1 : SimpleGraph :=
  { n := 3, n_pos := by decide,
    adj := fun u v => decide ((u.val = 0 ∧ v.val = 1) ∨ (u.val = 1 ∧ v.val = 0)),
    symm := fun u v => by
      rcases u with ⟨uv, hu⟩; rcases v with ⟨vv, hv⟩
      change uv < 3 at hu; change vv < 3 at hv
      have : (uv = 0 ∨ uv = 1 ∨ uv = 2) ∧ (vv = 0 ∨ vv = 1 ∨ vv = 2) := by omega
      rcases this with ⟨rfl | rfl | rfl, rfl | rfl | rfl⟩ <;> rfl,
    irrefl := fun u => by
      rcases u with ⟨uv, hu⟩
      change uv < 3 at hu
      have : uv = 0 ∨ uv = 1 ∨ uv = 2 := by omega
      rcases this with rfl | rfl | rfl <;> rfl }

theorem tc1289_sanity_k1_domcrit : IsDomCrit graphK1 := by
  intro _ _ _ _ huv
  cases huv

theorem tc1289_sanity_k2_domcrit : IsDomCrit graphK2 := by
  intro k ⟨_, hmax⟩ u v huv ⟨col, hpart⟩
  have h2 : HasDomaticGe graphK2 2 := by
    refine ⟨fun x => x, fun c x => ?_⟩
    rcases c with ⟨cv, hc⟩; rcases x with ⟨xv, hx⟩
    change cv < 2 at hc; change xv < 2 at hx
    have hcases : (cv = 0 ∨ cv = 1) ∧ (xv = 0 ∨ xv = 1) := by omega
    rcases hcases with ⟨rfl | rfl, rfl | rfl⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨⟨0, by decide⟩, rfl, rfl⟩
    · exact Or.inr ⟨⟨1, by decide⟩, rfl, rfl⟩
    · exact Or.inl rfl
  have hk2 : 2 ≤ k := hmax 2 h2
  have hnoEdge : ∀ w : Fin graphK2.n, (deleteEdge graphK2 u v).adj u w = false := by
    intro w
    rcases u with ⟨uv, hu⟩; rcases v with ⟨vv, hv⟩; rcases w with ⟨wv, hw⟩
    change uv < 2 at hu; change vv < 2 at hv; change wv < 2 at hw
    have hcases : (uv = 0 ∨ uv = 1) ∧ (vv = 0 ∨ vv = 1) ∧ (wv = 0 ∨ wv = 1) := by omega
    rcases hcases with ⟨rfl | rfl, rfl | rfl, rfl | rfl⟩
    · cases huv
    · cases huv
    · rfl
    · rfl
    · rfl
    · rfl
    · cases huv
    · cases huv
  have h0 : col u = ⟨0, by omega⟩ := by
    rcases hpart ⟨0, by omega⟩ u with hc | ⟨w, hadj, _⟩
    · exact hc
    · rw [hnoEdge w] at hadj; cases hadj
  have h1 : col u = ⟨1, by omega⟩ := by
    rcases hpart ⟨1, by omega⟩ u with hc | ⟨w, hadj, _⟩
    · exact hc
    · rw [hnoEdge w] at hadj; cases hadj
  have heq := congrArg Fin.val (h0.symm.trans h1)
  cases heq

private theorem fin1_eq (x y : Fin 1) : x = y := by
  rcases x with ⟨a, ha⟩
  rcases y with ⟨b, hb⟩
  have : a = b := by omega
  subst this
  rfl

theorem tc1289_sanity_k2_plus_k1_not_domcrit : ¬ IsDomCrit graphK2PlusK1 := by
  intro hcrit
  have hdom1 : IsDomaticNumber graphK2PlusK1 1 := by
    refine ⟨⟨fun _ => 0, fun c _ => Or.inl (fin1_eq _ c)⟩, fun k' ⟨col, hpart⟩ => ?_⟩
    cases k' with
    | zero => exact Nat.zero_le 1
    | succ m =>
      cases m with
      | zero => exact Nat.le_refl 1
      | succ r =>
        have hno2 : ∀ w : Fin graphK2PlusK1.n, graphK2PlusK1.adj ⟨2, by decide⟩ w = false := by
          intro w
          rcases w with ⟨wv, hw⟩
          change wv < 3 at hw
          have : wv = 0 ∨ wv = 1 ∨ wv = 2 := by omega
          rcases this with rfl | rfl | rfl <;> rfl
        have c0 : col ⟨2, by decide⟩ = ⟨0, Nat.zero_lt_succ _⟩ := by
          rcases hpart ⟨0, Nat.zero_lt_succ _⟩ ⟨2, by decide⟩ with h | ⟨w, hadj, _⟩
          · exact h
          · rw [hno2 w] at hadj; cases hadj
        have c1 : col ⟨2, by decide⟩ = ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ _)⟩ := by
          rcases hpart ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ _)⟩ ⟨2, by decide⟩ with h | ⟨w, hadj, _⟩
          · exact h
          · rw [hno2 w] at hadj; cases hadj
        have heq := congrArg Fin.val (c0.symm.trans c1)
        cases heq
  exact hcrit 1 hdom1 ⟨0, by decide⟩ ⟨1, by decide⟩ rfl ⟨fun _ => 0, fun c _ => Or.inl (fin1_eq _ c)⟩

end DriveCurated.Batch258.TC1289
