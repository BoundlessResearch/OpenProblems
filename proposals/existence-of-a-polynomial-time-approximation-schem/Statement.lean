/-!
# DB1104 — Existence of a Polynomial-Time Approximation Scheme (PTAS) for Weighted Quartet Consensus

Primary source:
  Manuel Lafond and Céline Scornavacca,
  "On the Weighted Quartet Consensus Problem",
  28th Annual Symposium on Combinatorial Pattern Matching (CPM 2017),
  LIPIcs Vol. 78, Article 28, pp. 28:1-28:18 (`10.4230/LIPIcs.CPM.2017.28` /
  `arXiv:1610.00505v2`, also Theoretical Computer Science 769 (2019), 1-17),
  Section 2, Section 5, and Section 7 (Conclusion, p. 28:12).

Verbatim open quote (Section 7, p. 28:12):
  "One open question is whether the problem admits a PTAS as the related CMQC problem."

Immediately following sentence (Section 7, p. 28:12):
  "The fixed-parameter tractability aspects of WQC also deserve further investigation."

Formalization notes:
  - Zero-import standalone Lean 4 `v4.36.0` formalization of whether the Weighted Quartet
    Consensus (`WQC`) maximization problem on binary unrooted phylogenetic trees admits a
    deterministic polynomial-time approximation scheme (`PTAS`).
  - Represents an unrooted binary phylogenetic tree on `n ≥ 4` leaves `Fin n` by a rooted
    binary leaf-labeled tree whose root-degree contraction yields the unique unrooted binary
    topology (exact correspondence with induced quartets `Q(T)` via restriction to 4 leaves).
  - Computes exact quartet agreement `wqcScore n trees M = ∑_{T ∈ trees} |Q(M) ∩ Q(T)|`
    without free fields, and uses deterministic polynomial-time string functions `FP` with a
    proved prefix-free injective binary encoding `encodeWQCInstance`.
  - Sanity proofs verify `encodeWQCInstance_injective`, invariance of quartet agreement under
    rerooting on 4 leaves, suboptimal quartet agreement `0`, and full agreement `5` on 5 leaves.
-/

namespace DriveCurated.Batch271.DB1104

/-! ## Standalone Deterministic Turing Machine and `FP` Complexity Model -/

abbrev Language := List Bool → Prop
abbrev Cell := Option Bool

structure Tape where
  left  : List Cell
  right : List Cell

def move (t : Tape) (write : Cell) (goRight : Bool) : Tape :=
  if goRight then ⟨write :: t.left, t.right.tail⟩
  else ⟨t.left.tail, t.left.head?.join :: write :: t.right.tail⟩

inductive Instruction (q : Nat) where
  | accept
  | reject
  | step (next : Fin (q + 1)) (write : Cell) (goRight : Bool)

abbrev Table (q : Nat) := Fin (q + 1) → Cell → Bool → Instruction q

def run {q : Nat} (m : Table q) (choose : Nat → Bool) :
    Nat → Fin (q + 1) → Tape → Bool
  | 0, _, _ => false
  | fuel + 1, state, tape =>
    match m state tape.right.head?.join (choose fuel) with
    | .accept => true
    | .reject => false
    | .step next write dir => run m choose fuel next (move tape write dir)

def initTape (x : List Bool) : Tape := ⟨[], x.map some⟩

def TimeRecognized (branching : Bool) (T : Nat → Nat) (L : Language) : Prop :=
  ∃ (q : Nat) (m : Table q), ∀ x,
    L x ↔ ∃ choices : Nat → Bool,
      run m (fun i => branching && choices i) (T x.length) ⟨0, Nat.zero_lt_succ q⟩ (initTape x) = true

def polyBound (c k n : Nat) : Nat := c * (n + 1) ^ k

def P (L : Language) : Prop := ∃ c k, TimeRecognized false (polyBound c k) L

def pair (x y : List Bool) : List Bool := List.replicate x.length true ++ [false] ++ x ++ y

def binaryAux : Nat → Nat → List Bool
  | 0, _ => []
  | _, 0 => []
  | fuel + 1, n + 1 => ((n + 1) % 2 == 1) :: binaryAux fuel ((n + 1) / 2)

def binary (n : Nat) : List Bool := binaryAux (n + 1) n

def lengthLang (f : List Bool → List Bool) : Language :=
  fun z => ∃ x i, z = pair x (binary i) ∧ i < (f x).length

def bitLang (f : List Bool → List Bool) : Language :=
  fun z => ∃ x i, z = pair x (binary i) ∧ (f x).getD i false = true

def PolyLength (f : List Bool → List Bool) : Prop :=
  ∃ c k, ∀ x, (f x).length ≤ polyBound c k x.length

def FP (f : List Bool → List Bool) : Prop :=
  PolyLength f ∧ P (lengthLang f) ∧ P (bitLang f)

/-! ## Prefix-Free Binary Encodings and Verified Injectivity -/

def PrefixInj {α : Type} (f : α → List Bool) : Prop :=
  ∀ x1 x2 s1 s2, f x1 ++ s1 = f x2 ++ s2 → x1 = x2 ∧ s1 = s2

theorem prefixInj_inj {α : Type} {f : α → List Bool} (hf : PrefixInj f)
    {x1 x2 : α} (h : f x1 = f x2) : x1 = x2 := by
  have h0 : f x1 ++ [] = f x2 ++ [] := by simpa using h
  exact (hf x1 x2 [] [] h0).1

def encodeNatAux : Nat → Nat → List Bool
  | 0, _ => [false]
  | _, 0 => [false]
  | fuel + 1, n + 1 =>
    true :: decide ((n + 1) % 2 = 1) :: encodeNatAux fuel ((n + 1) / 2)

def encodeNatPF (n : Nat) : List Bool :=
  encodeNatAux (n + 1) n

private theorem mod2_cases (k : Nat) : k % 2 = 0 ∨ k % 2 = 1 := by
  omega

private theorem prefixInj_encodeNatAux :
    ∀ f1 f2 n1 n2 s1 s2,
      n1 < f1 → n2 < f2 →
      encodeNatAux f1 n1 ++ s1 = encodeNatAux f2 n2 ++ s2 →
      n1 = n2 ∧ s1 = s2 := by
  intro f1
  induction f1 with
  | zero =>
    intro f2 n1 _ _ _ hn1 _ _
    omega
  | succ f1 ih =>
    intro f2 n1 n2 s1 s2 hn1 hn2 h
    cases f2 with
    | zero => omega
    | succ f2 =>
      cases n1 with
      | zero =>
        cases n2 with
        | zero =>
          simp [encodeNatAux] at h
          exact ⟨rfl, h⟩
        | succ n2 =>
          simp [encodeNatAux] at h
      | succ n1 =>
        cases n2 with
        | zero =>
          simp [encodeNatAux] at h
        | succ n2 =>
          dsimp [encodeNatAux] at h
          injection h with _ h1
          injection h1 with hb htail
          have hsub := ih f2 ((n1 + 1) / 2) ((n2 + 1) / 2) s1 s2 (by omega) (by omega) htail
          have hm1 : (n1 + 1) % 2 = 0 ∨ (n1 + 1) % 2 = 1 := mod2_cases (n1 + 1)
          have hm2 : (n2 + 1) % 2 = 0 ∨ (n2 + 1) % 2 = 1 := mod2_cases (n2 + 1)
          have hmod : (n1 + 1) % 2 = (n2 + 1) % 2 := by
            cases hm1 with
            | inl h01 =>
              cases hm2 with
              | inl h02 => omega
              | inr h12 => simp [h01, h12] at hb
            | inr h11 =>
              cases hm2 with
              | inl h02 => simp [h11, h02] at hb
              | inr h12 => omega
          exact ⟨by omega, hsub.2⟩

theorem prefixInj_encodeNatPF : PrefixInj encodeNatPF := by
  intro n1 n2 s1 s2 h
  exact prefixInj_encodeNatAux (n1 + 1) (n2 + 1) n1 n2 s1 s2
    (Nat.lt_succ_self n1) (Nat.lt_succ_self n2) h

def encodeListPF {α : Type} (f : α → List Bool) : List α → List Bool
  | [] => [false]
  | x :: xs => true :: (f x ++ encodeListPF f xs)

theorem prefixInj_encodeListPF {α : Type} {f : α → List Bool} (hf : PrefixInj f) :
    PrefixInj (encodeListPF f) := by
  intro xs1
  induction xs1 with
  | nil =>
    intro xs2 s1 s2 h
    cases xs2 with
    | nil =>
      simp [encodeListPF] at h
      exact ⟨rfl, h⟩
    | cons _ _ =>
      simp [encodeListPF] at h
  | cons x1 xs1 ih =>
    intro xs2 s1 s2 h
    cases xs2 with
    | nil =>
      simp [encodeListPF] at h
    | cons x2 xs2 =>
      dsimp [encodeListPF] at h
      injection h with _ h1
      rw [List.append_assoc, List.append_assoc] at h1
      have hfst := hf x1 x2 (encodeListPF f xs1 ++ s1) (encodeListPF f xs2 ++ s2) h1
      have hrest := ih xs2 s1 s2 hfst.2
      exact ⟨by rw [hfst.1, hrest.1], hrest.2⟩

def encodePairPF {α β : Type} (f : α → List Bool) (g : β → List Bool) (p : α × β) : List Bool :=
  f p.1 ++ g p.2

theorem prefixInj_encodePairPF {α β : Type} {f : α → List Bool} {g : β → List Bool}
    (hf : PrefixInj f) (hg : PrefixInj g) : PrefixInj (encodePairPF f g) := by
  intro p1 p2 s1 s2 h
  cases p1 with
  | mk a1 b1 =>
    cases p2 with
    | mk a2 b2 =>
      dsimp [encodePairPF] at h
      rw [List.append_assoc, List.append_assoc] at h
      have h1 := hf a1 a2 (g b1 ++ s1) (g b2 ++ s2) h
      have h2 := hg b1 b2 s1 s2 h1.2
      exact ⟨by rw [h1.1, h2.1], h2.2⟩

/-! ## Binary Unrooted Phylogenetic Trees and Quartet Consensus -/

/-- Binary leaf-labeled tree representation (`n ≥ 4` leaves determine a unique unrooted
    binary phylogenetic tree by suppressing the degree-2 root). -/
inductive RootedBinTree : Type
  | leaf (x : Nat) : RootedBinTree
  | node (l r : RootedBinTree) : RootedBinTree
  deriving DecidableEq, Repr

def treeLeaves : RootedBinTree → List Nat
  | .leaf x => [x]
  | .node l r => treeLeaves l ++ treeLeaves r

def countNat (x : Nat) : List Nat → Nat
  | [] => 0
  | y :: ys => (if x == y then 1 else 0) + countNat x ys

def checkRangeCount (ls : List Nat) : Nat → Bool
  | 0 => true
  | i + 1 => (countNat i ls == 1) && checkRangeCount ls i

/-- `ValidLeafTree n T` holds iff `n ≥ 4` and the leaves of `T` are in bijection with `{0, ..., n-1}`. -/
def ValidLeafTree (n : Nat) (T : RootedBinTree) : Bool :=
  let ls := treeLeaves T
  Nat.ble 4 n && (ls.length == n) && checkRangeCount ls n

def memNatBool (x : Nat) : List Nat → Bool
  | [] => false
  | y :: ys => (x == y) || memNatBool x ys

/-- Topological restriction `T|_{keep}` obtained by deleting leaves outside `keep` and
    contracting resulting degree-2 vertices. -/
def restrictTree (keep : List Nat) : RootedBinTree → Option RootedBinTree
  | .leaf x => if memNatBool x keep then some (.leaf x) else none
  | .node l r =>
    match restrictTree keep l, restrictTree keep r with
    | some l', some r' => some (.node l' r')
    | some l', none    => some l'
    | none,    some r' => some r'
    | none,    none    => none

def normPair (a b : Nat) : Nat × Nat :=
  if Nat.ble a b then (a, b) else (b, a)

def normQuartet (a b c d : Nat) : (Nat × Nat) × (Nat × Nat) :=
  let p1 := normPair a b
  let p2 := normPair c d
  if (!Nat.ble p2.1 p1.1) || (p1.1 == p2.1 && Nat.ble p1.2 p2.2) then (p1, p2) else (p2, p1)

/-- Canonical unrooted quartet split `ab|cd` induced by any 4-leaf binary tree topology. -/
def extractQuartet : RootedBinTree → Option ((Nat × Nat) × (Nat × Nat))
  | .node (.node (.leaf a) (.leaf b)) (.node (.leaf c) (.leaf d)) => some (normQuartet a b c d)
  | .node (.leaf a) (.node (.leaf b) (.node (.leaf c) (.leaf d))) => some (normQuartet a b c d)
  | .node (.leaf a) (.node (.node (.leaf c) (.leaf d)) (.leaf b)) => some (normQuartet a b c d)
  | .node (.node (.leaf b) (.node (.leaf c) (.leaf d))) (.leaf a) => some (normQuartet a b c d)
  | .node (.node (.node (.leaf c) (.leaf d)) (.leaf b)) (.leaf a) => some (normQuartet a b c d)
  | _ => none

def sameQuartet (M T : RootedBinTree) (a b c d : Nat) : Bool :=
  match restrictTree [a, b, c, d] M, restrictTree [a, b, c, d] T with
  | some rM, some rT =>
    match extractQuartet rM, extractQuartet rT with
    | some q1, some q2 => q1 == q2
    | _, _ => false
  | _, _ => false

def sumQuartetsD (M T : RootedBinTree) : Nat → Nat → Nat → Nat → Nat
  | 0, _, _, _ => 0
  | a + 1, b, c, d => (if sameQuartet M T a b c d then 1 else 0) + sumQuartetsD M T a b c d

def sumQuartetsCD (M T : RootedBinTree) : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | b + 1, c, d => sumQuartetsD M T b b c d + sumQuartetsCD M T b c d

def sumQuartetsBCD (M T : RootedBinTree) : Nat → Nat → Nat
  | 0, _ => 0
  | c + 1, d => sumQuartetsCD M T c c d + sumQuartetsBCD M T c d

def sumQuartetsABCD (M T : RootedBinTree) : Nat → Nat
  | 0 => 0
  | d + 1 => sumQuartetsBCD M T d d + sumQuartetsABCD M T d

/-- Total weighted quartet consensus objective `∑_{T ∈ trees} |Q(M) ∩ Q(T)|`. -/
def wqcScore (n : Nat) (trees : List RootedBinTree) (M : RootedBinTree) : Nat :=
  trees.foldl (fun acc T => acc + sumQuartetsABCD M T n) 0

def encodeBinTree : RootedBinTree → List Bool
  | .leaf x => false :: encodeNatPF x
  | .node l r => true :: (encodeBinTree l ++ encodeBinTree r)

theorem prefixInj_encodeBinTree : PrefixInj encodeBinTree := by
  intro t1
  induction t1 with
  | leaf x1 =>
    intro t2 s1 s2 h
    cases t2 with
    | leaf x2 =>
      dsimp [encodeBinTree] at h
      injection h with _ htail
      have h1 := prefixInj_encodeNatPF x1 x2 s1 s2 htail
      exact ⟨by rw [h1.1], h1.2⟩
    | node _ _ =>
      simp [encodeBinTree] at h
  | node l1 r1 ihl ihr =>
    intro t2 s1 s2 h
    cases t2 with
    | leaf _ =>
      simp [encodeBinTree] at h
    | node l2 r2 =>
      dsimp [encodeBinTree] at h
      injection h with _ h1
      rw [List.append_assoc, List.append_assoc] at h1
      have hl := ihl l2 (encodeBinTree r1 ++ s1) (encodeBinTree r2 ++ s2) h1
      have hr := ihr r2 s1 s2 hl.2
      exact ⟨by rw [hl.1, hr.1], hr.2⟩

def encodeWQCInstance (n : Nat) (trees : List RootedBinTree) : List Bool :=
  encodePairPF encodeNatPF (encodeListPF encodeBinTree) (n, trees)

theorem encodeWQCInstance_injective {n1 n2 : Nat} {ts1 ts2 : List RootedBinTree}
    (h : encodeWQCInstance n1 ts1 = encodeWQCInstance n2 ts2) :
    n1 = n2 ∧ ts1 = ts2 := by
  have hpi := prefixInj_encodePairPF
    prefixInj_encodeNatPF (prefixInj_encodeListPF prefixInj_encodeBinTree)
  have hp := prefixInj_inj hpi h
  injection hp with hn hts
  exact ⟨hn, hts⟩

/--
**Open Problem DB1104 (Lafond & Scornavacca, CPM 2017, Section 7):**
Does the Weighted Quartet Consensus (`WQC`) problem possess a polynomial-time
approximation scheme (`PTAS`), i.e., for every `ε = epsNum / epsDen ∈ (0, 1)`,
a deterministic polynomial-time algorithm outputting a binary unrooted tree `M_out`
achieving at least `(1 - ε) * OPT` quartets?
-/
def DB1104_WQCPTAS : Prop :=
  ∀ (epsNum epsDen : Nat), 0 < epsNum → epsNum < epsDen →
    ∃ f : List Bool → List Bool, FP f ∧
      ∀ (n : Nat) (trees : List RootedBinTree),
        4 ≤ n → trees ≠ [] → (∀ T ∈ trees, ValidLeafTree n T = true) →
          ∃ M_out : RootedBinTree,
            f (encodeWQCInstance n trees) = encodeBinTree M_out ∧
            ValidLeafTree n M_out = true ∧
            ∀ M_opt : RootedBinTree, ValidLeafTree n M_opt = true →
              epsDen * wqcScore n trees M_out ≥
                (epsDen - epsNum) * wqcScore n trees M_opt

/-! ## Sanity Theorems -/

private def qTreeBalanced : RootedBinTree :=
  .node (.node (.leaf 0) (.leaf 1)) (.node (.leaf 2) (.leaf 3))

private def qTreeCaterpillarSame : RootedBinTree :=
  .node (.leaf 0) (.node (.leaf 1) (.node (.leaf 2) (.leaf 3)))

private def qTreeAltSplit : RootedBinTree :=
  .node (.node (.leaf 0) (.leaf 2)) (.node (.leaf 1) (.leaf 3))

private def treeFiveLeaves : RootedBinTree :=
  .node (.node (.leaf 0) (.leaf 1)) (.node (.leaf 2) (.node (.leaf 3) (.leaf 4)))

theorem sanity_qtrees_valid :
    ValidLeafTree 4 qTreeBalanced = true ∧
    ValidLeafTree 4 qTreeCaterpillarSame = true ∧
    ValidLeafTree 4 qTreeAltSplit = true ∧
    ValidLeafTree 5 treeFiveLeaves = true := by
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem sanity_reroot_invariance :
    wqcScore 4 [qTreeBalanced] qTreeCaterpillarSame = 1 := by
  rfl

theorem sanity_suboptimal_quartet :
    wqcScore 4 [qTreeBalanced] qTreeAltSplit = 0 := by
  rfl

theorem sanity_five_leaf_full_score :
    wqcScore 5 [treeFiveLeaves] treeFiveLeaves = 5 := by
  rfl

end DriveCurated.Batch271.DB1104
