/-!
# TC1258 — Polynomial-Time Solvability of `Directed Bandwidth` on Downward and Upward Directed Caterpillars

Primary source:
  Hans L. Bodlaender and Maher Mallem (2026),
  "The Parameterized Complexity of Scheduling with Precedence Delays:
   Shuffle Product and Directed Bandwidth",
  IWOCA 2026 / arXiv:2605.03727v1 [cs.DS] (May 2026), Section 2 & Section 5 ("Discussion").
  URL: https://arxiv.org/abs/2605.03727

Related open problem on the same source:
  `B249ccf-TC1253` (`CS-F-ALG-0176`, `arxiv-version.tex` Section 5 L970) asks whether `Directed
  Bandwidth` on general directed trees is fixed-parameter tractable parameterized by width;
  `TC1258` is the distinct subsequent conjecture (`arxiv-version.tex` Section 5 L974) proposing
  polynomial-time solvability on downward or upward directed caterpillars.

Verbatim open quote (`arxiv-version.tex` Section 5, L974):
  "In~\cite{Bodlaender:21:Parameterized,BodlaenderGJJL22}, it was shown that \textsc{Bandwidth}
   is XNLP-complete for caterpillars with hair length at most three. We do not expect this result
   to hold for the directed variant --- i.e., if we have a downward or upward directed tree with
   all vertices of degree more than two on one path --- but conjecture this case to be polynomial
   time solvable."

Immediately following paragraph (`arxiv-version.tex` Section 5, L976):
  "Finally, regarding single machine scheduling with exact delays, results seem to differ
   significantly between maximum delay value taken alone and combined with the width as parameter
   (see Tables 1 and 2 in~\cite{MallemHanenMunier:25:Single})."

Formalization notes:
  - Zero-import standalone Lean 4 `v4.36.0` formalization.
  - Fixes Batch 250 `Domain6_TheoryCS.lean`'s dependency on `CuratedFormal10Batch250D4D6.Common.MachineModel`
    (which targets Lean `4.37.0-rc1`) and its unproved unary `MachineModel.encodeNat` encoding
    `encodeDiGraphAndK` (which inflated input length linearly in target bandwidth `k`).
  - Uses canonical prefix-free binary encodings (`encodeNatPF`, `encodeBoolPF`, `encodeOptionPF`,
    `encodeListPF`, `encodeDirectedTree` proved injective in `encodeDirectedTree_injective`),
    rooted tree structure (`IsRootedTree`) paired with orientation bit `upward : Bool` covering
    both downward (`u -> v`) and upward (`v -> u`) directed trees, exact undirected degree and
    caterpillar spine path predicate (`IsDirectedCaterpillar`), and deterministic polynomial-time
    solvability (`DirectedBandwidthCaterpillarsInP`) via `DetTM` in `(x.length + 2) ^ c` steps.
  - Sanity proofs verify `encodeDirectedTree_injective`, a downward YES witness on the 3-vertex
    path `0 -> 1 -> 2` (`targetBandwidth = 1`), an upward YES witness on `2 -> 1 -> 0`
    (`targetBandwidth = 1`), and a downward caterpillar NO witness on the 4-vertex star
    (`targetBandwidth = 2`).
-/

namespace DriveCurated.Batch250.TC1258

/-! ### Standalone Deterministic Turing Machine Model -/

abbrev Cell := Option Bool

inductive Dir where
  | left | stay | right
  deriving DecidableEq, Repr

structure Tape where
  left : List Cell
  head : Cell
  right : List Cell
  deriving DecidableEq, Repr

def Tape.init : List Bool → Tape
  | [] => { left := [], head := none, right := [] }
  | b :: bs => { left := [], head := some b, right := bs.map some }

def Tape.move (t : Tape) (wr : Cell) : Dir → Tape
  | .stay => { t with head := wr }
  | .left =>
      match t.left with
      | [] => { left := [], head := none, right := wr :: t.right }
      | c :: cs => { left := cs, head := c, right := wr :: t.right }
  | .right =>
      match t.right with
      | [] => { left := wr :: t.left, head := none, right := [] }
      | c :: cs => { left := wr :: t.left, head := c, right := cs }

inductive DetAction (q : Nat) where
  | step (next : Fin (q + 1)) (wr : Cell) (d : Dir)
  | halt (acc : Bool)
  deriving DecidableEq, Repr

structure DetTM (q : Nat) where
  step : Fin (q + 1) → Cell → DetAction q

def runDetSteps {q : Nat} (M : DetTM q) (x : List Bool) (steps : Nat) : Option Bool :=
  let rec loop (k : Nat) (st : Fin (q + 1)) (t : Tape) : Option Bool :=
    match k with
    | 0 => none
    | k' + 1 =>
        match M.step st t.head with
        | .halt acc => some acc
        | .step next wr d => loop k' next (t.move wr d)
  loop steps ⟨0, Nat.zero_lt_succ q⟩ (Tape.init x)

/-! ### Prefix-Free Binary Encodings -/

def PrefixInj {α : Type} (enc : α → List Bool) : Prop :=
  ∀ a b : α, ∀ r₁ r₂ : List Bool, enc a ++ r₁ = enc b ++ r₂ → a = b ∧ r₁ = r₂

def encodeNatPF : Nat → List Bool
  | 0 => [true]
  | n + 1 => false :: ((n + 1) % 2 == 1) :: encodeNatPF ((n + 1) / 2)
decreasing_by omega

def decodeNatPF : List Bool → Option (Nat × List Bool)
  | true :: rest => some (0, rest)
  | false :: b :: rest =>
      match decodeNatPF rest with
      | some (q, tail) => some (2 * q + (if b then 1 else 0), tail)
      | none => none
  | _ => none

theorem decodeNatPF_encodeNatPF (k : Nat) (rest : List Bool) :
    decodeNatPF (encodeNatPF k ++ rest) = some (k, rest) := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    cases k with
    | zero => simp [encodeNatPF, decodeNatPF]
    | succ n =>
        have ihm := ih ((n + 1) / 2) (by omega)
        have heq : encodeNatPF (n + 1) ++ rest =
            false :: ((n + 1) % 2 == 1) :: (encodeNatPF ((n + 1) / 2) ++ rest) := by
          rw [encodeNatPF]
          rfl
        rw [heq, decodeNatPF, ihm]
        dsimp only
        by_cases hmod : (n + 1) % 2 = 1
        · rw [hmod]
          have hb : (if (1 == 1 : Bool) then (1 : Nat) else 0) = 1 := by decide
          rw [hb]
          exact congrArg (fun x => some (x, rest)) (by omega)
        · have hmod0 : (n + 1) % 2 = 0 := by omega
          rw [hmod0]
          have hb : (if (0 == 1 : Bool) then (1 : Nat) else 0) = 0 := by decide
          rw [hb]
          exact congrArg (fun x => some (x, rest)) (by omega)

theorem prefixInj_encodeNatPF : PrefixInj encodeNatPF := by
  intro a b r₁ r₂ h
  have ha := congrArg decodeNatPF h
  rw [decodeNatPF_encodeNatPF a r₁, decodeNatPF_encodeNatPF b r₂] at ha
  injection ha with hpair
  injection hpair with hnum htail
  exact ⟨hnum, htail⟩

def encodeBoolPF : Bool → List Bool
  | false => [false]
  | true => [true]

theorem prefixInj_encodeBoolPF : PrefixInj encodeBoolPF := by
  intro a b r₁ r₂ heq
  cases a <;> cases b <;> dsimp only [encodeBoolPF] at heq
  · injection heq with _ hr
    exact ⟨rfl, hr⟩
  · cases heq
  · cases heq
  · injection heq with _ hr
    exact ⟨rfl, hr⟩

def encodeOptionPF {α : Type} (enc : α → List Bool) : Option α → List Bool
  | none => [false]
  | some a => true :: enc a

theorem prefixInj_encodeOptionPF {α : Type} {enc : α → List Bool} (h : PrefixInj enc) :
    PrefixInj (encodeOptionPF enc) := by
  intro a b r₁ r₂ heq
  cases a <;> cases b <;> dsimp only [encodeOptionPF] at heq
  · injection heq with _ hr
    exact ⟨rfl, hr⟩
  · cases heq
  · cases heq
  · injection heq with _ htail
    obtain ⟨rfl, hr⟩ := h _ _ r₁ r₂ htail
    exact ⟨rfl, hr⟩

def encodeListPF {α : Type} (enc : α → List Bool) : List α → List Bool
  | [] => [false]
  | x :: xs => true :: (enc x ++ encodeListPF enc xs)

theorem prefixInj_encodeListPF {α : Type} {enc : α → List Bool} (h : PrefixInj enc) :
    PrefixInj (encodeListPF enc) := by
  intro xs ys r₁ r₂ heq
  induction xs generalizing ys r₁ r₂ with
  | nil =>
      cases ys with
      | nil =>
          dsimp only [encodeListPF] at heq
          injection heq with _ hr
          exact ⟨rfl, hr⟩
      | cons _ _ =>
          dsimp only [encodeListPF] at heq
          cases heq
  | cons x xs ih =>
      cases ys with
      | nil =>
          dsimp only [encodeListPF] at heq
          cases heq
      | cons y ys =>
          dsimp only [encodeListPF] at heq
          injection heq with _ htail
          change enc x ++ encodeListPF enc xs ++ r₁ = enc y ++ encodeListPF enc ys ++ r₂ at htail
          rw [List.append_assoc, List.append_assoc] at htail
          obtain ⟨rfl, hrest⟩ := h x y _ _ htail
          obtain ⟨rfl, hr⟩ := ih ys r₁ r₂ hrest
          exact ⟨rfl, hr⟩

/-! ### Downward/Upward Directed Trees, Caterpillars, and Directed Bandwidth -/

/-- A directed tree instance (`upward = false` encodes downward out-tree arcs `u -> v` for
    `parent[v] = some u`; `upward = true` encodes upward in-tree arcs `v -> u`). -/
structure DirectedTreeInstance where
  n : Nat
  upward : Bool
  targetBandwidth : Nat
  parent : List (Option Nat)
  deriving DecidableEq, Repr

def nthOption : List (Option Nat) → Nat → Option Nat
  | [], _ => none
  | x :: _, 0 => x
  | _ :: xs, k + 1 => nthOption xs k

def allOptionLt (n : Nat) : List (Option Nat) → Bool
  | [] => true
  | none :: rest => allOptionLt n rest
  | some u :: rest => decide (u < n) && allOptionLt n rest

def validDirectedTreeData (inst : DirectedTreeInstance) : Bool :=
  decide (1 ≤ inst.n) &&
  decide (inst.parent.length = inst.n) &&
  allOptionLt inst.n inst.parent

/-- Underlying rooted tree structure: unique root `r < inst.n` with `parent[r] = none`,
    and a valid parent-to-child depth witnessing connectedness and acyclicity. -/
def IsRootedTree (inst : DirectedTreeInstance) : Prop :=
  ∃ (r : Nat) (depth : Nat → Nat),
    r < inst.n ∧
    nthOption inst.parent r = none ∧
    (∀ v : Nat, v < inst.n → nthOption inst.parent v = none → v = r) ∧
    depth r = 0 ∧
    (∀ v u : Nat, v < inst.n → nthOption inst.parent v = some u →
      u < inst.n ∧ depth v = depth u + 1)

def countEqSome (u : Nat) : List (Option Nat) → Nat
  | [] => 0
  | none :: rest => countEqSome u rest
  | some x :: rest => countEqSome u rest + (if x == u then 1 else 0)

/-- Undirected degree of vertex `v` in the underlying tree of `inst`. -/
def DirectedTreeInstance.undirDeg (inst : DirectedTreeInstance) (v : Nat) : Nat :=
  countEqSome v inst.parent +
    (match nthOption inst.parent v with
     | none => 0
     | some _ => 1)

/-- Undirected adjacency in the underlying tree of `inst`. -/
def UndirAdj (inst : DirectedTreeInstance) (x y : Nat) : Prop :=
  nthOption inst.parent x = some y ∨ nthOption inst.parent y = some x

def IsUndirChain (inst : DirectedTreeInstance) : List Nat → Prop
  | [] => True
  | [_] => True
  | x :: y :: rest => UndirAdj inst x y ∧ IsUndirChain inst (y :: rest)

def InNatList (v : Nat) : List Nat → Prop
  | [] => False
  | x :: xs => v = x ∨ InNatList v xs

def ListNodup : List Nat → Prop
  | [] => True
  | x :: xs => ¬ InNatList x xs ∧ ListNodup xs

def AllLtNat (n : Nat) : List Nat → Prop
  | [] => True
  | x :: xs => x < n ∧ AllLtNat n xs

/-- A downward or upward directed caterpillar (`2605.03727v1`, Section 5, L974):
    a downward or upward directed tree in which all vertices of undirected degree strictly
    greater than 2 lie on a single simple undirected path (`spine`). -/
def IsDirectedCaterpillar (inst : DirectedTreeInstance) : Prop :=
  IsRootedTree inst ∧
  ∃ spine : List Nat,
    AllLtNat inst.n spine ∧
    ListNodup spine ∧
    IsUndirChain inst spine ∧
    (∀ v : Nat, v < inst.n → inst.undirDeg v > 2 → InNatList v spine)

/-- A topological ordering `ord : [0, n-1] -> [0, n-1]` of directed bandwidth at most
    `inst.targetBandwidth`, respecting either downward (`u -> v`) or upward (`v -> u`) arcs. -/
def ValidDirectedBandwidthOrder (inst : DirectedTreeInstance) (ord : Nat → Nat) : Prop :=
  (∀ v : Nat, v < inst.n → ord v < inst.n) ∧
  (∀ y : Nat, y < inst.n → ∃ v : Nat, v < inst.n ∧ ord v = y) ∧
  (∀ i j : Nat, i < inst.n → j < inst.n → ord i = ord j → i = j) ∧
  (∀ u v : Nat, v < inst.n → nthOption inst.parent v = some u →
    match inst.upward with
    | true => ord v < ord u ∧ ord u - ord v ≤ inst.targetBandwidth
    | false => ord u < ord v ∧ ord v - ord u ≤ inst.targetBandwidth)

def encodeDirectedTree (inst : DirectedTreeInstance) : List Bool :=
  encodeNatPF inst.n ++
  encodeBoolPF inst.upward ++
  encodeNatPF inst.targetBandwidth ++
  encodeListPF (encodeOptionPF encodeNatPF) inst.parent

theorem prefixInj_encodeDirectedTree : PrefixInj encodeDirectedTree := by
  intro a b r₁ r₂ heq
  rcases a with ⟨na, ua, ba, pa⟩
  rcases b with ⟨nb, ub, bb, pb⟩
  dsimp only [encodeDirectedTree] at heq
  rw [List.append_assoc, List.append_assoc] at heq
  rw [List.append_assoc, List.append_assoc] at heq
  rw [List.append_assoc, List.append_assoc] at heq
  obtain ⟨rfl, h1⟩ := prefixInj_encodeNatPF na nb _ _ heq
  obtain ⟨rfl, h2⟩ := prefixInj_encodeBoolPF ua ub _ _ h1
  obtain ⟨rfl, h3⟩ := prefixInj_encodeNatPF ba bb _ _ h2
  obtain ⟨rfl, h4⟩ := prefixInj_encodeListPF
    (prefixInj_encodeOptionPF prefixInj_encodeNatPF) pa pb r₁ r₂ h3
  exact ⟨rfl, h4⟩

theorem encodeDirectedTree_injective : Function.Injective encodeDirectedTree := by
  intro a b heq
  have ha : encodeDirectedTree a ++ [] = encodeDirectedTree b ++ [] := by
    rw [List.append_nil, List.append_nil]
    exact heq
  exact (prefixInj_encodeDirectedTree a b [] [] ha).1

/--
**TC1258 (`arXiv:2605.03727v1`, Section 5, "Discussion"):**
`Directed Bandwidth` on downward and upward directed caterpillars (directed trees whose
vertices of degree `> 2` all lie on a single path) is solvable in deterministic polynomial time.
-/
def DirectedBandwidthCaterpillarsInP : Prop :=
  ∃ (q c : Nat) (M : DetTM q),
    1 ≤ c ∧
    ∀ inst : DirectedTreeInstance,
      validDirectedTreeData inst = true →
      IsDirectedCaterpillar inst →
      let x := encodeDirectedTree inst
      let budget := (x.length + 2) ^ c
      ∃ acc : Bool,
        runDetSteps M x budget = some acc ∧
        (acc = true ↔ ∃ ord : Nat → Nat, ValidDirectedBandwidthOrder inst ord)

/-! ### Non-Vacuity Sanity Witnesses -/

private def path3DownCat : DirectedTreeInstance :=
  { n := 3, upward := false, targetBandwidth := 1, parent := [none, some 0, some 1] }

private def path3UpCat : DirectedTreeInstance :=
  { n := 3, upward := true, targetBandwidth := 1, parent := [none, some 0, some 1] }

private def star3NoCat : DirectedTreeInstance :=
  { n := 4, upward := false, targetBandwidth := 2, parent := [none, some 0, some 0, some 0] }

/-- Sanity witness 1 (downward YES): the 3-vertex downward path `0 -> 1 -> 2` is a directed
    caterpillar and admits a topological ordering of directed bandwidth `1`. -/
theorem tc1258_sanity_path3_down_yes :
    validDirectedTreeData path3DownCat = true ∧
    IsDirectedCaterpillar path3DownCat ∧
    ∃ ord : Nat → Nat, ValidDirectedBandwidthOrder path3DownCat ord := by
  refine ⟨rfl, ?_, ?_⟩
  · refine ⟨⟨0, id, by decide, rfl, ?_, rfl, ?_⟩, [0, 1, 2], ?_, ?_, ?_, ?_⟩
    · intro v hv hnone
      have hvc : v = 0 ∨ v = 1 ∨ v = 2 := by dsimp only [path3DownCat] at hv; omega
      rcases hvc with rfl | rfl | rfl
      · rfl
      · cases hnone
      · cases hnone
    · intro v u hv hsome
      have hvc : v = 0 ∨ v = 1 ∨ v = 2 := by dsimp only [path3DownCat] at hv; omega
      rcases hvc with rfl | rfl | rfl
      · cases hsome
      · dsimp only [path3DownCat, nthOption] at hsome
        injection hsome with hu
        subst hu
        exact ⟨by decide, rfl⟩
      · dsimp only [path3DownCat, nthOption] at hsome
        injection hsome with hu
        subst hu
        exact ⟨by decide, rfl⟩
    · exact ⟨by decide, by decide, by decide, trivial⟩
    · refine ⟨?_, ?_, ?_, trivial⟩
      · intro h; rcases h with h | h | h <;> cases h
      · intro h; rcases h with h | h <;> cases h
      · exact False.elim
    · exact ⟨Or.inr rfl, Or.inr rfl, trivial⟩
    · intro v hv hdeg
      have hvc : v = 0 ∨ v = 1 ∨ v = 2 := by dsimp only [path3DownCat] at hv; omega
      rcases hvc with rfl | rfl | rfl
      · have h0 : path3DownCat.undirDeg 0 = 1 := rfl
        omega
      · have h1 : path3DownCat.undirDeg 1 = 2 := rfl
        omega
      · have h2 : path3DownCat.undirDeg 2 = 1 := rfl
        omega
  · refine ⟨id, fun v hv => hv, fun y hy => ⟨y, hy, rfl⟩, fun i j _ _ h => h, ?_⟩
    intro u v hv hsome
    have hvc : v = 0 ∨ v = 1 ∨ v = 2 := by dsimp only [path3DownCat] at hv; omega
    rcases hvc with rfl | rfl | rfl
    · cases hsome
    · dsimp only [path3DownCat, nthOption] at hsome
      injection hsome with hu
      subst hu
      exact ⟨by decide, by decide⟩
    · dsimp only [path3DownCat, nthOption] at hsome
      injection hsome with hu
      subst hu
      exact ⟨by decide, by decide⟩

/-- Sanity witness 2 (upward YES): the 3-vertex upward path `2 -> 1 -> 0` is an upward
    directed caterpillar and admits a topological ordering (`ord v = 2 - v`) of directed
    bandwidth `1`. -/
theorem tc1258_sanity_path3_up_yes :
    validDirectedTreeData path3UpCat = true ∧
    IsDirectedCaterpillar path3UpCat ∧
    ∃ ord : Nat → Nat, ValidDirectedBandwidthOrder path3UpCat ord := by
  refine ⟨rfl, ?_, ?_⟩
  · refine ⟨⟨0, id, by decide, rfl, ?_, rfl, ?_⟩, [0, 1, 2], ?_, ?_, ?_, ?_⟩
    · intro v hv hnone
      have hvc : v = 0 ∨ v = 1 ∨ v = 2 := by dsimp only [path3UpCat] at hv; omega
      rcases hvc with rfl | rfl | rfl
      · rfl
      · cases hnone
      · cases hnone
    · intro v u hv hsome
      have hvc : v = 0 ∨ v = 1 ∨ v = 2 := by dsimp only [path3UpCat] at hv; omega
      rcases hvc with rfl | rfl | rfl
      · cases hsome
      · dsimp only [path3UpCat, nthOption] at hsome
        injection hsome with hu
        subst hu
        exact ⟨by decide, rfl⟩
      · dsimp only [path3UpCat, nthOption] at hsome
        injection hsome with hu
        subst hu
        exact ⟨by decide, rfl⟩
    · exact ⟨by decide, by decide, by decide, trivial⟩
    · refine ⟨?_, ?_, ?_, trivial⟩
      · intro h; rcases h with h | h | h <;> cases h
      · intro h; rcases h with h | h <;> cases h
      · exact False.elim
    · exact ⟨Or.inr rfl, Or.inr rfl, trivial⟩
    · intro v hv hdeg
      have hvc : v = 0 ∨ v = 1 ∨ v = 2 := by dsimp only [path3UpCat] at hv; omega
      rcases hvc with rfl | rfl | rfl
      · have h0 : path3UpCat.undirDeg 0 = 1 := rfl
        omega
      · have h1 : path3UpCat.undirDeg 1 = 2 := rfl
        omega
      · have h2 : path3UpCat.undirDeg 2 = 1 := rfl
        omega
  · refine ⟨fun v => 2 - v,
      fun v hv => by have hv3 : v < 3 := hv; change 2 - v < 3; omega,
      fun y hy => have hy3 : y < 3 := hy; ⟨2 - y, by change 2 - y < 3; omega, by dsimp only; omega⟩,
      fun i j hi hj h => have hi3 : i < 3 := hi; have hj3 : j < 3 := hj; by dsimp only at h; omega, ?_⟩
    intro u v hv hsome
    have hvc : v = 0 ∨ v = 1 ∨ v = 2 := by dsimp only [path3UpCat] at hv; omega
    rcases hvc with rfl | rfl | rfl
    · cases hsome
    · dsimp only [path3UpCat, nthOption] at hsome
      injection hsome with hu
      subst hu
      exact ⟨by decide, by decide⟩
    · dsimp only [path3UpCat, nthOption] at hsome
      injection hsome with hu
      subst hu
      exact ⟨by decide, by decide⟩

/-- Sanity witness 3 (NO): the 4-vertex downward star `0 -> 1, 0 -> 2, 0 -> 3` is a
    directed caterpillar (`0` is the sole vertex of degree `3`, lying on spine `[0]`), yet
    admits no topological ordering of directed bandwidth `≤ 2`. -/
theorem tc1258_sanity_star3_no :
    validDirectedTreeData star3NoCat = true ∧
    IsDirectedCaterpillar star3NoCat ∧
    ¬ ∃ ord : Nat → Nat, ValidDirectedBandwidthOrder star3NoCat ord := by
  refine ⟨rfl, ?_, ?_⟩
  · refine ⟨⟨0, (fun v => if v = 0 then 0 else 1), by decide, rfl, ?_, rfl, ?_⟩,
      [0], ⟨by decide, trivial⟩, ⟨False.elim, trivial⟩, trivial, ?_⟩
    · intro v hv hnone
      have hvc : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 := by dsimp only [star3NoCat] at hv; omega
      rcases hvc with rfl | rfl | rfl | rfl
      · rfl
      · cases hnone
      · cases hnone
      · cases hnone
    · intro v u hv hsome
      have hvc : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 := by dsimp only [star3NoCat] at hv; omega
      rcases hvc with rfl | rfl | rfl | rfl
      · cases hsome
      · dsimp only [star3NoCat, nthOption] at hsome
        injection hsome with hu
        subst hu
        exact ⟨by decide, rfl⟩
      · dsimp only [star3NoCat, nthOption] at hsome
        injection hsome with hu
        subst hu
        exact ⟨by decide, rfl⟩
      · dsimp only [star3NoCat, nthOption] at hsome
        injection hsome with hu
        subst hu
        exact ⟨by decide, rfl⟩
    · intro v hv hdeg
      have hvc : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 := by dsimp only [star3NoCat] at hv; omega
      rcases hvc with rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · have h1 : star3NoCat.undirDeg 1 = 1 := rfl
        omega
      · have h2 : star3NoCat.undirDeg 2 = 1 := rfl
        omega
      · have h3 : star3NoCat.undirDeg 3 = 1 := rfl
        omega
  · rintro ⟨ord, hlt, _, hinj, harc⟩
    have h0lt : ord 0 < 4 := hlt 0 (by decide)
    have h1lt : ord 1 < 4 := hlt 1 (by decide)
    have h2lt : ord 2 < 4 := hlt 2 (by decide)
    have h3lt : ord 3 < 4 := hlt 3 (by decide)
    have hne12 : ord 1 ≠ ord 2 := fun h => by
      have heq := hinj 1 2 (by decide) (by decide) h
      cases heq
    have hne13 : ord 1 ≠ ord 3 := fun h => by
      have heq := hinj 1 3 (by decide) (by decide) h
      cases heq
    have hne23 : ord 2 ≠ ord 3 := fun h => by
      have heq := hinj 2 3 (by decide) (by decide) h
      cases heq
    have ha1 : ord 0 < ord 1 ∧ ord 1 - ord 0 ≤ 2 := harc 0 1 (by decide) rfl
    have ha2 : ord 0 < ord 2 ∧ ord 2 - ord 0 ≤ 2 := harc 0 2 (by decide) rfl
    have ha3 : ord 0 < ord 3 ∧ ord 3 - ord 0 ≤ 2 := harc 0 3 (by decide) rfl
    omega

end DriveCurated.Batch250.TC1258
