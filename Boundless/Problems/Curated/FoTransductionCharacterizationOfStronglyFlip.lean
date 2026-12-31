/-!
# SE1125: FO-Transduction Characterization of Strongly Flip-Flat Graph Classes

Source: Fatemeh Ghasemi, Julien Grange, Mamadou Moustapha Kante, and Florent Madelaine,
"Weakly-Sparse and Strongly Flip-Flat Classes of Graphs Are Uniformly Almost-Wide",
CSL 2026, LIPIcs Vol. 363, pp. 41:1-41:18 (Conjecture 16).
-/

namespace Boundless.Problems.Curated.SE1125

/-! ## SE1125: Strongly Flip-Flat Graph Classes & FO-Transductions (CSL 2026, Conjecture 16) -/

/-- A simple finite undirected graph on vertex set `{0, ..., n - 1}`. -/
structure SimpleGraph where
  n : Nat
  adj : Nat → Nat → Bool
  symm : ∀ u v, u < n → v < n → adj u v = adj v u
  irrefl : ∀ u, u < n → adj u u = false

/-- A `k`-flip of a graph `G` partitions vertices into `k` parts (`col : Nat -> Nat` with
    `col u < k`) and toggles edges between pairs of parts marked in `flipPair : Nat -> Nat -> Bool`. -/
structure GraphFlip (k : Nat) where
  col : Nat → Nat
  flipPair : Nat → Nat → Bool

def applyFlip (G : SimpleGraph) (k : Nat) (F : GraphFlip k) : SimpleGraph where
  n := G.n
  adj := fun u v =>
    if u == v then false
    else if F.flipPair (F.col u % k) (F.col v % k) || F.flipPair (F.col v % k) (F.col u % k)
         then !G.adj u v
         else G.adj u v
  symm := by
    intro u v hu hv
    by_cases h : u = v
    · subst h; simp
    · have hne1 : (u == v) = false := beq_false_of_ne h
      have hne2 : (v == u) = false := beq_false_of_ne (Ne.symm h)
      simp only [hne1, hne2, Bool.false_eq_true, ↓reduceIte, Bool.or_comm]
      rw [G.symm u v hu hv]
  irrefl := by
    intro u _
    simp

/-- Graph distance at most `r` via existence of a path of length `<= r` avoiding a deleted
    vertex set `S`. -/
inductive PathAvoid (G : SimpleGraph) (S : List Nat) : Nat → Nat → Nat → Prop where
  | zero {u : Nat} : u < G.n → u ∉ S → PathAvoid G S 0 u u
  | step {r u w v : Nat} :
      PathAvoid G S r u w → v < G.n → v ∉ S → G.adj w v = true →
      PathAvoid G S (r + 1) u v

def DistGtAvoid (G : SimpleGraph) (S : List Nat) (r u v : Nat) : Prop :=
  ∀ d ≤ r, ¬ PathAvoid G S d u v

/-- A set `B` of vertices is `r`-independent in `G \ S` if every pair of distinct vertices
    in `B` has distance strictly greater than `r` in `G \ S`. -/
def IsRIndep (G : SimpleGraph) (S : List Nat) (r : Nat) (B : List Nat) : Prop :=
  B.Nodup ∧ (∀ u ∈ B, u < G.n ∧ u ∉ S) ∧
  (∀ u ∈ B, ∀ v ∈ B, u ≠ v → DistGtAvoid G S r u v)

/-- Induced subgraph of `G` on a vertex subset `A` (re-indexed by `0 .. A.length - 1`). -/
def inducedSubgraph (G : SimpleGraph) (A : List Nat) (hA : ∀ u ∈ A, u < G.n) : SimpleGraph where
  n := A.length
  adj := fun i j =>
    if hi : i < A.length then
      if hj : j < A.length then
        if i == j then false else G.adj A[i] A[j]
      else false
    else false
  symm := by
    intro i j hi hj
    by_cases hij : i = j
    · subst hij; simp [hi]
    · have hne1 : (i == j) = false := beq_false_of_ne hij
      have hne2 : (j == i) = false := beq_false_of_ne (Ne.symm hij)
      simp only [hi, hj, ↓reduceDIte, hne1, hne2, Bool.false_eq_true, ↓reduceIte]
      exact G.symm A[i] A[j] (hA A[i] (List.getElem_mem hi)) (hA A[j] (List.getElem_mem hj))
  irrefl := by
    intro i hi
    simp [hi]

/-- Uniformly almost-wide class of graphs: there is a single constant `s` (independent of
    radius `r`) and a function `N(r, m)` such that every graph `G` in `C` and every vertex
    subset `A` of size `>= N(r, m)` has a deleted set `S` of size `<= s` and an `r`-independent
    subset `B` of `A \ S` of size `m`. -/
def IsUniformlyAlmostWide (C : SimpleGraph → Prop) : Prop :=
  ∃ (s : Nat) (N : Nat → Nat → Nat),
    ∀ (G : SimpleGraph) (A : List Nat) (r m : Nat),
      C G → A.Nodup → (∀ u ∈ A, u < G.n) → A.length ≥ N r m →
      ∃ (S B : List Nat),
        S.length ≤ s ∧ B.length = m ∧ (∀ u ∈ B, u ∈ A) ∧ IsRIndep G S r B

/-- Strongly flip-flat class of graphs (Ghasemi et al., CSL 2026): there is a single constant
    `k` (independent of radius `r`) and a function `N(r, m)` such that for every `G in C`
    and every `A` of size `>= N(r, m)`, there is a `k`-flip `F` of `G` in which `A` contains
    an `r`-independent set `B` of size `m`. -/
def IsStronglyFlipFlat (C : SimpleGraph → Prop) : Prop :=
  ∃ (k : Nat) (N : Nat → Nat → Nat),
    k ≥ 1 ∧
    ∀ (G : SimpleGraph) (A : List Nat) (r m : Nat),
      C G → A.Nodup → (∀ u ∈ A, u < G.n) → A.length ≥ N r m →
      ∃ (F : GraphFlip k) (B : List Nat),
        B.length = m ∧ (∀ u ∈ B, u ∈ A) ∧ IsRIndep (applyFlip G k F) [] r B

/-- Uniformly quasi-wide (= nowhere dense, Nesetril & Ossona de Mendez): same as uniformly
    almost-wide except the deletion bound `s(r)` may depend on the radius `r`. -/
def IsNowhereDense (D : SimpleGraph → Prop) : Prop :=
  ∃ (s : Nat → Nat) (N : Nat → Nat → Nat),
    ∀ (G : SimpleGraph) (A : List Nat) (r m : Nat),
      D G → A.Nodup → (∀ u ∈ A, u < G.n) → A.length ≥ N r m →
      ∃ (S B : List Nat),
        S.length ≤ s r ∧ B.length = m ∧ (∀ u ∈ B, u ∈ A) ∧ IsRIndep G S r B

/-- First-order formulas over `c`-colored graphs (equality, adjacency, unary color predicates). -/
inductive FOFormula where
  | eq (x y : Nat)
  | edge (x y : Nat)
  | color (colIdx x : Nat)
  | neg (phi : FOFormula)
  | conj (phi psi : FOFormula)
  | ex (phi : FOFormula)

def evalFO (G : SimpleGraph) (cols : Nat → Nat → Bool) :
    List Nat → FOFormula → Prop
  | env, .eq x y => env.getD x 0 = env.getD y 0
  | env, .edge x y => G.adj (env.getD x 0) (env.getD y 0) = true
  | env, .color c x => cols c (env.getD x 0) = true
  | env, .neg phi => ¬ evalFO G cols env phi
  | env, .conj phi psi => evalFO G cols env phi ∧ evalFO G cols env psi
  | env, .ex phi => ∃ v < G.n, evalFO G cols (v :: env) phi

/-- An FO-transduction `(numColors, domainFormula, edgeFormula)` maps a graph `H` to all
    graphs `G` definable on a vertex subset of `H` via some `numColors`-coloring of `H`. -/
structure FOTransduction where
  numColors : Nat
  domPhi : FOFormula
  edgePhi : FOFormula

def InTransductionImage (T : FOTransduction) (D : SimpleGraph → Prop) (G : SimpleGraph) : Prop :=
  ∃ (H : SimpleGraph) (cols : Nat → Nat → Bool) (f : Nat → Nat),
    D H ∧
    (∀ u < G.n, f u < H.n ∧ evalFO H cols [f u] T.domPhi) ∧
    (∀ u v, u < G.n → v < G.n → u ≠ v → f u ≠ f v) ∧
    (∀ u v, u < G.n → v < G.n → u ≠ v →
      (G.adj u v = true ↔ evalFO H cols [f u, f v] T.edgePhi))

/-- **SE1125** (Ghasemi, Grange, Kante & Madelaine, CSL 2026, Conjecture 16):
    For every strongly flip-flat class of graphs `C` and every nowhere dense class `D`,
    if there exists an FO-transduction `T` such that `C subset T(D)`, then there exists a
    uniformly almost-wide class `D'` and an FO-transduction `T'` such that `C subset T'(D')`. -/
def SE1125_StronglyFlipFlatTransduction : Prop :=
  ∀ (C D : SimpleGraph → Prop) (T : FOTransduction),
    IsStronglyFlipFlat C → IsNowhereDense D →
    (∀ G, C G → InTransductionImage T D G) →
    ∃ (D' : SimpleGraph → Prop) (T' : FOTransduction),
      IsUniformlyAlmostWide D' ∧ ∀ G, C G → InTransductionImage T' D' G

private theorem nodup_take {α : Type} : ∀ (m : Nat) (l : List α), l.Nodup → (l.take m).Nodup
  | 0, _, _ => List.nodup_nil
  | _ + 1, [], _ => List.nodup_nil
  | m + 1, a :: l, h => by
    have ⟨hna, hl⟩ := List.nodup_cons.mp h
    exact List.nodup_cons.mpr ⟨fun hm => hna (List.mem_of_mem_take hm), nodup_take m l hl⟩

theorem se1125_sanity_witness :
    let EmptyClass : SimpleGraph → Prop := fun G => ∀ u v, u < G.n → v < G.n → G.adj u v = false
    IsUniformlyAlmostWide EmptyClass ∧ IsStronglyFlipFlat EmptyClass := by
  dsimp only
  refine ⟨⟨0, fun _ m => m, ?_⟩, ⟨1, fun _ m => m, by decide, ?_⟩⟩
  · intro G A r m hG hnd hbd hlen
    dsimp only at hlen
    refine ⟨[], A.take m, by simp, by rw [List.length_take]; omega,
      fun u hu => List.mem_of_mem_take hu, ?_⟩
    refine ⟨nodup_take m A hnd, fun u hu => ⟨hbd u (List.mem_of_mem_take hu), by simp⟩, ?_⟩
    intro u hu v hv hne d _ hp
    cases hp with
    | zero _ _ => exact hne rfl
    | step hp' hv' _ hadj =>
      have hw : ∀ {x y k}, PathAvoid G [] k x y → y < G.n := by
        intro x y k h
        cases h with
        | zero hlt _ => exact hlt
        | step _ hlt _ _ => exact hlt
      have := hG _ v (hw hp') hv'
      rw [this] at hadj
      exact Bool.false_ne_true hadj
  · intro G A r m hG hnd hbd hlen
    dsimp only at hlen
    let F : GraphFlip 1 := ⟨fun _ => 0, fun _ _ => false⟩
    refine ⟨F, A.take m, by rw [List.length_take]; omega,
      fun u hu => List.mem_of_mem_take hu, ?_⟩
    refine ⟨nodup_take m A hnd, fun u hu => ⟨hbd u (List.mem_of_mem_take hu), by simp⟩, ?_⟩
    intro u hu v hv hne d _ hp
    cases hp with
    | zero _ _ => exact hne rfl
    | step hp' hv' _ hadj =>
      have hw : ∀ {x y k}, PathAvoid (applyFlip G 1 F) [] k x y → y < G.n := by
        intro x y k h
        cases h with
        | zero hlt _ => exact hlt
        | step _ hlt _ _ => exact hlt
      simp only [applyFlip, F, Bool.or_self, Bool.false_eq_true, ↓reduceIte] at hadj
      split at hadj
      · exact Bool.false_ne_true hadj
      · have := hG _ v (hw hp') hv'
        rw [this] at hadj
        exact Bool.false_ne_true hadj


end Boundless.Problems.Curated.SE1125
