/-!
# TC1250 — Constant-Factor Treedepth Approximation in Subquadratic-Exponential Parameterized Time

Primary source:
  Michał Pilipczuk (2025),
  "Graph classes through the lens of logic",
  arXiv:2501.04166v1 [cs.LO, cs.DM, cs.DS] (January 2025), Section 3.1.1 ("Treedepth"), p. 16.
  URL: https://arxiv.org/abs/2501.04166

Recent confirmation (2025–2026):
  - Édouard Bonnet, Daniel Neuen, and Marek Sokołowski (2025),
    "Treedepth Inapproximability and Exponential ETH Lower Bound" (`arXiv:2507.13818v1`),
    proved `1.0003`-approximation of treedepth is NP-hard and `2^{Ω(n)}` ETH lower bound for exact.
  - Benjamin Bergougnoux, Vera Chekan, and Giannos Stamoulis (SODA 2026 / `arXiv:2510.19793v2`,
    updated October 2026), Section 1 (`1-intro.tex` L30–31), explicitly state:
    "it is a major open question whether one can obtain a constant-factor approximation of
     treedepth in time $2^{o(\td^2)}n^{\Oh(1)}$."

Verbatim open quote (`treedepth.tex` L67):
  "Obtaining a constant-factor approximation algorithm running in time $2^{o(\td(G)^2)}\cdot n^c$,
   for any constant $c\in \N$, remains a notorious open problem."

Context (`treedepth.tex` L67–69):
  Preceded by "More generally, the treedepth of a graph $G$ can be computed exactly in
  fixed-parameter time $2^{\Oh(\td(G)^2)}\cdot n$~\cite{ReidlRVS14}."
  and followed by "\subsubsection{Shrubdepth}\label{sec:shrubdepth}".

Formalization notes:
  - Zero-import standalone Lean 4 `v4.36.0` formalization.
  - Fixes Batch 248 `Domain6_TheoryCS.lean`'s fatal Word-RAM word-size defect: Batch `Domain6`
    ran `runWordRAM` with word width `w = Nat.log2 (n + 2) + 8`, which makes `n^2 + 1 ≥ 2^w` for
    all `n ≥ 512`, rendering adjacency-matrix input unaddressable on large graphs. Here we
    use a standard deterministic output-tape Turing machine (`DetOutTM`), which is polynomially
    equivalent (`(n^{O(1)})^2 = n^{O(1)}` leaves `2^{o(td^2)} · n^c` invariant) with zero word-size
    truncation, and encode simple undirected graphs canonically by vertex count and strictly sorted
    edges (`encodeSimpleGraph`, proved injective in `encodeSimpleGraph_injective`).
  - Faithfully defines elimination forests (`ElimForest`), ancestor-descendant edge coverage,
    `HasTreedepthAtMost`, and exact `IsTreedepth` per `treedepth.tex` L11–15.
  - Sanity proofs verify `encodeSimpleGraph_injective`, exact treedepth `2` on the 3-vertex path
    `P_3` (`tc1250_sanity_path3`), and exact treedepth `3` on the triangle `K_3` (`tc1250_sanity_k3`).
-/

namespace DriveCurated.Batch248.TC1250

/-! ### Standalone Deterministic Output-Tape Turing Machine Model -/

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

inductive DetOutAction (q : Nat) where
  | step (next : Fin (q + 1)) (wr : Cell) (d : Dir) (emit : Option Bool)
  | halt
  deriving DecidableEq, Repr

structure DetOutTM (q : Nat) where
  step : Fin (q + 1) → Cell → DetOutAction q

def runDetOutSteps {q : Nat} (M : DetOutTM q) (x : List Bool) (steps : Nat) : Option (List Bool) :=
  let rec loop (k : Nat) (st : Fin (q + 1)) (t : Tape) (revOut : List Bool) : Option (List Bool) :=
    match k with
    | 0 => none
    | k' + 1 =>
        match M.step st t.head with
        | .halt => some revOut.reverse
        | .step next wr d emit =>
            let revOut' := match emit with | some b => b :: revOut | none => revOut
            loop k' next (t.move wr d) revOut'
  loop steps ⟨0, Nat.zero_lt_succ q⟩ (Tape.init x) []

/-! ### Prefix-Free Injective Binary Encodings -/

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

def encodePairPF {α β : Type} (encA : α → List Bool) (encB : β → List Bool) : α × β → List Bool
  | (a, b) => encA a ++ encB b

theorem prefixInj_encodePairPF {α β : Type} {encA : α → List Bool} {encB : β → List Bool}
    (ha : PrefixInj encA) (hb : PrefixInj encB) : PrefixInj (encodePairPF encA encB) := by
  intro p₁ p₂ r₁ r₂ heq
  rcases p₁ with ⟨a₁, b₁⟩
  rcases p₂ with ⟨a₂, b₂⟩
  dsimp only [encodePairPF] at heq
  rw [List.append_assoc, List.append_assoc] at heq
  obtain ⟨rfl, h1⟩ := ha a₁ a₂ _ _ heq
  obtain ⟨rfl, h2⟩ := hb b₁ b₂ r₁ r₂ h1
  exact ⟨rfl, h2⟩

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

/-! ### Simple Graphs, Elimination Forests, and Exact Treedepth -/

structure SimpleGraph where
  n : Nat
  edges : List (Nat × Nat)
  deriving DecidableEq, Repr

def edgeLt (a b : Nat × Nat) : Bool :=
  decide (a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 < b.2))

def strictlySortedEdges : List (Nat × Nat) → Bool
  | [] => true
  | [_] => true
  | e₁ :: e₂ :: rest => edgeLt e₁ e₂ && strictlySortedEdges (e₂ :: rest)

def allEdgesInBounds (n : Nat) : List (Nat × Nat) → Bool
  | [] => true
  | (u, v) :: rest => decide (u < v ∧ v < n) && allEdgesInBounds n rest

def validSimpleGraph (G : SimpleGraph) : Bool :=
  decide (1 ≤ G.n) && allEdgesInBounds G.n G.edges && strictlySortedEdges G.edges

structure ElimForest (n : Nat) where
  parent : Fin n → Option (Fin n)
  depth : Fin n → Nat
  depth_root : ∀ v, parent v = none → depth v = 1
  depth_child : ∀ v u, parent v = some u → depth v = depth u + 1

inductive ElimForest.IsAncestor {n : Nat} (F : ElimForest n) : Fin n → Fin n → Prop where
  | refl (v : Fin n) : F.IsAncestor v v
  | step {u v w : Fin n} : F.parent v = some u → F.IsAncestor w u → F.IsAncestor w v

def ElimForest.ValidFor (G : SimpleGraph) (F : ElimForest G.n) : Prop :=
  ∀ e ∈ G.edges, ∀ (hu : e.1 < G.n) (hv : e.2 < G.n),
    F.IsAncestor ⟨e.1, hu⟩ ⟨e.2, hv⟩ ∨ F.IsAncestor ⟨e.2, hv⟩ ⟨e.1, hu⟩

def HasTreedepthAtMost (G : SimpleGraph) (d : Nat) : Prop :=
  ∃ F : ElimForest G.n, F.ValidFor G ∧ ∀ v : Fin G.n, F.depth v ≤ d

def IsTreedepth (G : SimpleGraph) (td : Nat) : Prop :=
  HasTreedepthAtMost G td ∧ ∀ d' < td, ¬ HasTreedepthAtMost G d'

/-! ### Encoding and Subquadratic-Exponential Approximation Question -/

def encodeSimpleGraph (G : SimpleGraph) : List Bool :=
  encodeNatPF G.n ++ encodeListPF (encodePairPF encodeNatPF encodeNatPF) G.edges

theorem prefixInj_encodeSimpleGraph : PrefixInj encodeSimpleGraph := by
  intro a b r₁ r₂ heq
  rcases a with ⟨na, ea⟩
  rcases b with ⟨nb, eb⟩
  dsimp only [encodeSimpleGraph] at heq
  rw [List.append_assoc, List.append_assoc] at heq
  obtain ⟨rfl, h1⟩ := prefixInj_encodeNatPF na nb _ _ heq
  obtain ⟨rfl, h2⟩ := prefixInj_encodeListPF
    (prefixInj_encodePairPF prefixInj_encodeNatPF prefixInj_encodeNatPF) ea eb r₁ r₂ h1
  exact ⟨rfl, h2⟩

theorem encodeSimpleGraph_injective : Function.Injective encodeSimpleGraph := by
  intro a b heq
  have ha : encodeSimpleGraph a ++ [] = encodeSimpleGraph b ++ [] := by
    rw [List.append_nil, List.append_nil]
    exact heq
  exact (prefixInj_encodeSimpleGraph a b [] [] ha).1

def IsSubquadratic (f : Nat → Nat) : Prop :=
  ∀ K : Nat, 1 ≤ K → ∃ td₀ : Nat, ∀ td : Nat, td₀ ≤ td → K * f td ≤ td * td

/--
**TC1250 (`arXiv:2501.04166v1`, Section 3.1.1, p. 16):**
Does there exist a constant-factor `α`-approximation algorithm for treedepth running in
time `2^{o(td(G)^2)} · n^c` for some constant `c ∈ ℕ`?
-/
def TreedepthSubquadExpApprox : Prop :=
  ∃ (alpha c q : Nat) (M : DetOutTM q) (f : Nat → Nat),
    1 ≤ alpha ∧ 1 ≤ c ∧ IsSubquadratic f ∧
    ∀ (G : SimpleGraph) (td : Nat),
      validSimpleGraph G = true →
      IsTreedepth G td →
      ∃ out : List Bool, ∃ approx : Nat,
        runDetOutSteps M (encodeSimpleGraph G) (2 ^ f td * (G.n + 1) ^ c) = some out ∧
        decodeNatPF out = some (approx, []) ∧
        td ≤ approx ∧ approx ≤ alpha * td

/-! ### Non-Vacuity Sanity Witnesses -/

private theorem elimForest_depth_pos {n : Nat} (F : ElimForest n) (v : Fin n) :
    1 ≤ F.depth v := by
  cases hp : F.parent v with
  | none =>
      rw [F.depth_root v hp]
      exact Nat.le_refl 1
  | some u =>
      rw [F.depth_child v u hp]
      omega

private theorem elimForest_ancestor_depth_le {n : Nat} (F : ElimForest n) {x y : Fin n}
    (h : F.IsAncestor x y) : F.depth x ≤ F.depth y := by
  induction h with
  | refl _ => exact Nat.le_refl _
  | step hp _ ih =>
      rw [F.depth_child _ _ hp]
      omega

private theorem elimForest_ancestor_depth_eq {n : Nat} (F : ElimForest n) {x y : Fin n}
    (h : F.IsAncestor x y) (heq : F.depth x = F.depth y) : x = y := by
  cases h with
  | refl _ => rfl
  | step hp hwu =>
      have h1 := elimForest_ancestor_depth_le F hwu
      have h2 := F.depth_child _ _ hp
      omega

private def path3Graph : SimpleGraph :=
  { n := 3, edges := [(0, 1), (1, 2)] }

private def k3Graph : SimpleGraph :=
  { n := 3, edges := [(0, 1), (0, 2), (1, 2)] }

/-- Sanity witness 1 (`P_3`): the 3-vertex path has exact treedepth `2`. -/
theorem tc1250_sanity_path3 :
    validSimpleGraph path3Graph = true ∧ IsTreedepth path3Graph 2 := by
  refine ⟨rfl, ?_, ?_⟩
  · let F : ElimForest 3 := {
      parent := fun v => if v.val = 1 then none else some ⟨1, by decide⟩
      depth := fun v => if v.val = 1 then 1 else 2
      depth_root := fun v hv => by
        match v with
        | ⟨0, _⟩ => simp at hv
        | ⟨1, _⟩ => rfl
        | ⟨2, _⟩ => simp at hv
      depth_child := fun v u hv => by
        match v with
        | ⟨0, _⟩ => simp at hv; subst hv; rfl
        | ⟨1, _⟩ => simp at hv
        | ⟨2, _⟩ => simp at hv; subst hv; rfl
    }
    refine ⟨F, ?_, ?_⟩
    · intro e he hu hv
      dsimp only [path3Graph] at he
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl
      · exact Or.inr (.step (by rfl) (.refl _))
      · exact Or.inl (.step (by rfl) (.refl _))
    · intro v
      match v with | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ => simp [F]
  · intro d' hd' ⟨F, hvalid, hdepth⟩
    have h1 := elimForest_depth_pos F ⟨0, by decide⟩
    have h2 := elimForest_depth_pos F ⟨1, by decide⟩
    have hd0 : F.depth ⟨0, by decide⟩ ≤ d' := hdepth ⟨0, by decide⟩
    have hd1 : F.depth ⟨1, by decide⟩ ≤ d' := hdepth ⟨1, by decide⟩
    have heq : F.depth ⟨0, by decide⟩ = F.depth ⟨1, by decide⟩ := by omega
    have hanc := hvalid (0, 1) (by simp [path3Graph]) (by decide) (by decide)
    rcases hanc with h | h
    · have := elimForest_ancestor_depth_eq F h heq
      cases this
    · have := elimForest_ancestor_depth_eq F h heq.symm
      cases this

/-- Sanity witness 2 (`K_3`): the triangle has exact treedepth `3` (`¬ HasTreedepthAtMost K_3 2`). -/
theorem tc1250_sanity_k3 :
    validSimpleGraph k3Graph = true ∧ IsTreedepth k3Graph 3 := by
  refine ⟨rfl, ?_, ?_⟩
  · let F : ElimForest 3 := {
      parent := fun v =>
        match v.val with
        | 0 => none
        | 1 => some ⟨0, by decide⟩
        | _ => some ⟨1, by decide⟩
      depth := fun v => v.val + 1
      depth_root := fun v hv => by
        match v with
        | ⟨0, _⟩ => rfl
        | ⟨1, _⟩ | ⟨2, _⟩ => simp at hv
      depth_child := fun v u hv => by
        match v with
        | ⟨0, _⟩ => simp at hv
        | ⟨1, _⟩ => simp at hv; subst hv; rfl
        | ⟨2, _⟩ => simp at hv; subst hv; rfl
    }
    refine ⟨F, ?_, ?_⟩
    · intro e he hu hv
      dsimp only [k3Graph] at he
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl
      · exact Or.inl (.step rfl (.refl _))
      · exact Or.inl (.step (u := ⟨1, by decide⟩) rfl (.step rfl (.refl _)))
      · exact Or.inl (.step rfl (.refl _))
    · intro v
      match v with | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ => simp [F]
  · intro d' hd' ⟨F, hvalid, hdepth⟩
    have hp0 := elimForest_depth_pos F ⟨0, by decide⟩
    have hp1 := elimForest_depth_pos F ⟨1, by decide⟩
    have hp2 := elimForest_depth_pos F ⟨2, by decide⟩
    have le0 := hdepth ⟨0, by decide⟩
    have le1 := hdepth ⟨1, by decide⟩
    have le2 := hdepth ⟨2, by decide⟩
    have has_eq :
        F.depth ⟨0, by decide⟩ = F.depth ⟨1, by decide⟩ ∨
        F.depth ⟨0, by decide⟩ = F.depth ⟨2, by decide⟩ ∨
        F.depth ⟨1, by decide⟩ = F.depth ⟨2, by decide⟩ := by
      omega
    rcases has_eq with h01 | h02 | h12
    · rcases hvalid (0, 1) (by simp [k3Graph]) (by decide) (by decide) with h | h
      · cases elimForest_ancestor_depth_eq F h h01
      · cases elimForest_ancestor_depth_eq F h h01.symm
    · rcases hvalid (0, 2) (by simp [k3Graph]) (by decide) (by decide) with h | h
      · cases elimForest_ancestor_depth_eq F h h02
      · cases elimForest_ancestor_depth_eq F h h02.symm
    · rcases hvalid (1, 2) (by simp [k3Graph]) (by decide) (by decide) with h | h
      · cases elimForest_ancestor_depth_eq F h h12
      · cases elimForest_ancestor_depth_eq F h h12.symm

end DriveCurated.Batch248.TC1250
