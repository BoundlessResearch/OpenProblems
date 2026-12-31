/-!
# TC1244 — Polynomial-Time O(polylog k)-Approximation for Vertex Sparsest Cut Removing poly(log log n phi) Dependence

Primary source:
  Aditya Anand, Euiwoong Lee, Jason Li, and Thatchaphol Saranurak (2024),
  "Approximating Small Sparse Cuts",
  STOC 2024 / arXiv:2403.08983v1 [cs.DS] (March 2024), Section 1.1 (Theorems 1.7 and 1.8)
  and Section 9 ("Open Problems").
  URL: https://arxiv.org/abs/2403.08983

Verbatim open quote (`open.tex` L8-9):
  "Can we remove the \poly(\log\log n\phi) term in \Cref{thm:logkvertex,thm:cutmatchingvertexlogk}
   for approximating \VSC{} and obtain O(\polylog k) approximation algorithms?"

Immediately following sentence (`open.tex` L9):
  "We have shown a fundamental barrier of our current approach based on sample sets in
   \Cref{subsec:sample_set_lower_bound}."

Formalization notes:
  - Zero-import standalone Lean 4 `v4.36.0` formalization.
  - Formalizes Vertex Sparsest Cut (`VSC`) on undirected graphs `(n, edges)` parameterized by target
    sparsity `ϕ = phiNum / phiDen` (`phiDen ≥ 1`): a vertex cut `(L, C, R)` is encoded as a
    3-way partition `part : List Nat` of length `n` with `0 = L`, `1 = C`, `2 = R`, `0 < |L| ≤ |R|`,
    and no edges between `L` and `R`.
  - Crucial fix over Batch 246: defines `k` (`IsOptVSCCutSize`) as the minimum separator size `|C|`
    among all **`ϕ`-sparse vertex cuts** (`IsPhiSparseVertexCut`, satisfying `|C| ≤ ϕ |L ∪ C|`),
    NOT among arbitrary non-sparse cuts. If no `ϕ`-sparse vertex cut exists, the algorithm must
    report `none`; otherwise it must return a valid vertex cut `(L', C', R')` of vertex sparsity
    at most `aConst * (bitLen (k + 2))^cDeg * ϕ` in polynomial time.
  - Sanity proofs verify `encodeVSCInst_injective`, `encodeVSCOut_injective`, optimal cut size
    `k = 1` on a 4-vertex path at `ϕ = 1/2` (`tc1244_sanity_path4`), and a connected 4-vertex graph
    (`K_3` plus pendant edge) that admits a size-1 vertex cut `[C] = {2}` yet NO `(1/3)`-sparse
    vertex cut (`tc1244_sanity_k_respects_phi`), directly witnessing the `ϕ`-restricted minimum.
-/

namespace DriveCurated.Batch246.TC1244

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

def encodeOptPF {α : Type} (enc : α → List Bool) : Option α → List Bool
  | none => [false]
  | some a => true :: enc a

theorem prefixInj_encodeOptPF {α : Type} {enc : α → List Bool} (h : PrefixInj enc) :
    PrefixInj (encodeOptPF enc) := by
  intro a b r₁ r₂ heq
  cases a with
  | none =>
      cases b with
      | none =>
          dsimp only [encodeOptPF] at heq
          injection heq with _ hr
          exact ⟨rfl, hr⟩
      | some _ =>
          dsimp only [encodeOptPF] at heq
          cases heq
  | some x =>
      cases b with
      | none =>
          dsimp only [encodeOptPF] at heq
          cases heq
      | some y =>
          dsimp only [encodeOptPF] at heq
          injection heq with _ htail
          obtain ⟨rfl, hr⟩ := h x y r₁ r₂ htail
          exact ⟨rfl, hr⟩

/-! ### Vertex Sparsest Cut (`VSC`) and `O(polylog k)`-Approximation -/

structure VSCInst where
  n : Nat
  edges : List (Nat × Nat)
  phiNum : Nat
  phiDen : Nat
  deriving DecidableEq, Repr

def ValidVSCInst (inst : VSCInst) : Prop :=
  2 ≤ inst.n ∧
  inst.edges.Nodup ∧
  (∀ e ∈ inst.edges, e.1 < e.2 ∧ e.2 < inst.n) ∧
  1 ≤ inst.phiDen

def nthNat : List Nat → Nat → Nat
  | [], _ => 0
  | x :: _, 0 => x
  | _ :: xs, k + 1 => nthNat xs k

def countClass : List Nat → Nat → Nat
  | [], _ => 0
  | x :: xs, cls => (if x == cls then 1 else 0) + countClass xs cls

/-- A vertex cut `(L, C, R)` encoded by `part : List Nat` of length `n` with `0 = L`, `1 = C`,
    `2 = R`, `0 < |L| ≤ |R|`, and no edges between `L` and `R`. -/
def IsVertexCut (inst : VSCInst) (part : List Nat) : Prop :=
  part.length = inst.n ∧
  (∀ x ∈ part, x < 3) ∧
  0 < countClass part 0 ∧
  countClass part 0 ≤ countClass part 2 ∧
  ∀ e ∈ inst.edges,
    ¬ ((nthNat part e.1 = 0 ∧ nthNat part e.2 = 2) ∨
       (nthNat part e.1 = 2 ∧ nthNat part e.2 = 0))

def IsPhiSparseVertexCut (inst : VSCInst) (part : List Nat) : Prop :=
  IsVertexCut inst part ∧
  countClass part 1 * inst.phiDen ≤ inst.phiNum * (countClass part 0 + countClass part 1)

/-- `k` is the minimum separator size `|C|` among all `ϕ`-sparse vertex cuts. -/
def IsOptVSCCutSize (inst : VSCInst) (k : Nat) : Prop :=
  (∃ part : List Nat, IsPhiSparseVertexCut inst part ∧ countClass part 1 = k) ∧
  (∀ part : List Nat, IsPhiSparseVertexCut inst part → k ≤ countClass part 1)

def bitLen : Nat → Nat
  | 0 => 0
  | n + 1 => 1 + bitLen ((n + 1) / 2)
decreasing_by omega

theorem bitLen_pos (k : Nat) : 1 ≤ bitLen (k + 2) := by
  rw [bitLen]
  omega

def encodeVSCInst (inst : VSCInst) : List Bool :=
  encodeNatPF inst.n ++
  encodeListPF (encodePairPF encodeNatPF encodeNatPF) inst.edges ++
  encodeNatPF inst.phiNum ++
  encodeNatPF inst.phiDen

theorem encodeVSCInst_injective : Function.Injective encodeVSCInst := by
  intro a b heq
  rcases a with ⟨na, ea, pna, pda⟩
  rcases b with ⟨nb, eb, pnb, pdb⟩
  dsimp only [encodeVSCInst] at heq
  have ha : encodeNatPF na ++
      encodeListPF (encodePairPF encodeNatPF encodeNatPF) ea ++
      encodeNatPF pna ++ encodeNatPF pda ++ [] =
      encodeNatPF nb ++
      encodeListPF (encodePairPF encodeNatPF encodeNatPF) eb ++
      encodeNatPF pnb ++ encodeNatPF pdb ++ [] := by
    rw [List.append_nil, List.append_nil]
    exact heq
  rw [List.append_assoc, List.append_assoc, List.append_assoc] at ha
  rw [List.append_assoc, List.append_assoc, List.append_assoc] at ha
  obtain ⟨rfl, h1⟩ := prefixInj_encodeNatPF na nb _ _ ha
  obtain ⟨rfl, h2⟩ :=
    prefixInj_encodeListPF (prefixInj_encodePairPF prefixInj_encodeNatPF prefixInj_encodeNatPF)
      ea eb _ _ h1
  obtain ⟨rfl, h3⟩ := prefixInj_encodeNatPF pna pnb _ _ h2
  obtain ⟨rfl, _⟩ := prefixInj_encodeNatPF pda pdb [] [] h3
  rfl

def encodeVSCOut : Option (List Nat) → List Bool :=
  encodeOptPF (encodeListPF encodeNatPF)

theorem encodeVSCOut_injective : Function.Injective encodeVSCOut := by
  intro a b heq
  have ha : encodeVSCOut a ++ [] = encodeVSCOut b ++ [] := by
    rw [List.append_nil, List.append_nil]
    exact heq
  exact (prefixInj_encodeOptPF (prefixInj_encodeListPF prefixInj_encodeNatPF) a b [] [] ha).1

/--
**TC1244 (`arXiv:2403.08983v1`, Section 1.1 & Section 9):**
Can the `poly(log log n phi)` factor in Theorem 1.7 / Theorem 1.8 for Vertex Sparsest Cut (`VSC`)
be removed to obtain a polynomial-time `O(polylog k)`-approximation algorithm, where `k` is the
minimum separator size `|C|` of a `ϕ`-sparse vertex cut?
-/
def VertexSparsestCutPolylogKApproxInP : Prop :=
  ∃ (q : Nat) (M : DetOutTM q) (cDeg aConst C d : Nat),
    1 ≤ cDeg ∧ 1 ≤ aConst ∧
    ∀ inst : VSCInst, ValidVSCInst inst →
      let w := encodeVSCInst inst
      let steps := C * (w.length + 1) ^ d + 1
      ∃ out : List Bool, runDetOutSteps M w steps = some out ∧
        ((¬ ∃ part : List Nat, IsPhiSparseVertexCut inst part) → out = encodeVSCOut none) ∧
        (∀ k : Nat, IsOptVSCCutSize inst k →
          ∃ part' : List Nat,
            out = encodeVSCOut (some part') ∧
            IsVertexCut inst part' ∧
            countClass part' 1 * inst.phiDen ≤
              aConst * (bitLen (k + 2)) ^ cDeg * inst.phiNum *
                (countClass part' 0 + countClass part' 1))

/-! ### Non-Vacuity Sanity Witnesses -/

private theorem pairNodup (e₁ e₂ : Nat × Nat) (hne : e₁ ≠ e₂) : [e₁, e₂].Nodup := by
  refine List.Pairwise.cons (fun y hy => ?_) (List.Pairwise.cons (fun _ h => nomatch h) List.Pairwise.nil)
  simp only [List.mem_singleton] at hy
  subst hy
  exact hne

private theorem tripleEdgesNodup : ([(0, 1), (1, 2), (2, 3)] : List (Nat × Nat)).Nodup := by
  refine List.Pairwise.cons (fun y hy => ?_) (pairNodup (1, 2) (2, 3) (by decide))
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
  rcases hy with rfl | rfl <;> decide

private theorem k3PendantNodup : ([(0, 1), (0, 2), (1, 2), (2, 3)] : List (Nat × Nat)).Nodup := by
  refine List.Pairwise.cons (fun y hy => ?_)
    (List.Pairwise.cons (fun y hy => ?_) (pairNodup (1, 2) (2, 3) (by decide)))
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl | rfl <;> decide
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl <;> decide

private theorem countClass_sum : ∀ part : List Nat,
    (∀ x ∈ part, x < 3) →
    countClass part 0 + countClass part 1 + countClass part 2 = part.length := by
  intro part
  induction part with
  | nil =>
      intro _
      rfl
  | cons x xs ih =>
      intro hx
      have hx3 : x < 3 := hx x (by simp)
      have hxs : ∀ y ∈ xs, y < 3 := fun y hy => hx y (by simp [hy])
      have ihxs := ih hxs
      have hcases : x = 0 ∨ x = 1 ∨ x = 2 := by omega
      rcases hcases with rfl | rfl | rfl
      · change (1 + countClass xs 0) + (0 + countClass xs 1) + (0 + countClass xs 2) = xs.length + 1
        omega
      · change (0 + countClass xs 0) + (1 + countClass xs 1) + (0 + countClass xs 2) = xs.length + 1
        omega
      · change (0 + countClass xs 0) + (0 + countClass xs 1) + (1 + countClass xs 2) = xs.length + 1
        omega

private theorem countClass1_zero_ne :
    ∀ xs : List Nat, countClass xs 1 = 0 → ∀ x ∈ xs, x ≠ 1 := by
  intro xs h x hx heq
  subst heq
  induction xs with
  | nil => cases hx
  | cons y ys ih =>
      dsimp only [countClass] at h
      simp only [List.mem_cons] at hx
      rcases hx with rfl | hys
      · have h1 : (if (1 == 1 : Bool) then (1 : Nat) else 0) = 1 := rfl
        rw [h1] at h
        omega
      · apply ih
        · omega
        · exact hys

/-- Sanity witness 1: on the 4-vertex path `0-1-2-3` with `ϕ = 1/2`, optimal VSC separator size is `1`. -/
theorem tc1244_sanity_path4 :
    let inst : VSCInst := { n := 4, edges := [(0, 1), (1, 2), (2, 3)], phiNum := 1, phiDen := 2 }
    ValidVSCInst inst ∧ IsOptVSCCutSize inst 1 := by
  let inst : VSCInst := { n := 4, edges := [(0, 1), (1, 2), (2, 3)], phiNum := 1, phiDen := 2 }
  refine ⟨⟨by decide, tripleEdgesNodup, ?_, by decide⟩, ?_⟩
  · intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl <;> decide
  · refine ⟨⟨[0, 1, 2, 2], ?_, rfl⟩, ?_⟩
    · refine ⟨⟨rfl, ?_, by decide, by decide, ?_⟩, ?_⟩
      · intro x hx
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> decide
      · intro e he
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl <;> simp [nthNat]
      · dsimp only [inst]; decide
    · intro part ⟨⟨hlen, hbound, hpos0, hle02, hsep⟩, _⟩
      apply Classical.byContradiction
      intro hlt1
      have hc1 : countClass part 1 = 0 := by omega
      rcases part with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, rest⟩⟩⟩⟩
      · simp at hlen
      · simp at hlen
      · simp at hlen
      · simp at hlen
      · cases rest with
        | cons _ _ => simp at hlen
        | nil =>
            have ha : a < 3 := hbound a (by simp)
            have hb : b < 3 := hbound b (by simp)
            have hc : c < 3 := hbound c (by simp)
            have hd : d < 3 := hbound d (by simp)
            have ha1 : a ≠ 1 := countClass1_zero_ne [a, b, c, d] hc1 a (by simp)
            have hb1 : b ≠ 1 := countClass1_zero_ne [a, b, c, d] hc1 b (by simp)
            have hc1' : c ≠ 1 := countClass1_zero_ne [a, b, c, d] hc1 c (by simp)
            have hd1 : d ≠ 1 := countClass1_zero_ne [a, b, c, d] hc1 d (by simp)
            have he01 := hsep (0, 1) (by simp)
            have he12 := hsep (1, 2) (by simp)
            have he23 := hsep (2, 3) (by simp)
            simp [nthNat] at he01 he12 he23
            have hab : a = b := by omega
            have hbc : b = c := by omega
            have hcd : c = d := by omega
            subst hab; subst hbc; subst hcd
            have ha02 : a = 0 ∨ a = 2 := by omega
            rcases ha02 with rfl | rfl
            · exact absurd hle02 (by decide)
            · exact absurd hpos0 (by decide)

/-- Sanity witness 2: `K_3` plus pendant edge `(2,3)` admits a size-1 vertex cut `[C]={2}`
    (not `1/3`-sparse), while admitting NO `(1/3)`-sparse vertex cut (`k` respects `ϕ`). -/
theorem tc1244_sanity_k_respects_phi :
    let inst : VSCInst := { n := 4, edges := [(0, 1), (0, 2), (1, 2), (2, 3)], phiNum := 1, phiDen := 3 }
    ValidVSCInst inst ∧
    IsVertexCut inst [2, 2, 1, 0] ∧
    ¬ ∃ part : List Nat, IsPhiSparseVertexCut inst part := by
  let inst : VSCInst := { n := 4, edges := [(0, 1), (0, 2), (1, 2), (2, 3)], phiNum := 1, phiDen := 3 }
  refine ⟨⟨by decide, k3PendantNodup, ?_, by decide⟩, ⟨rfl, ?_, by decide, by decide, ?_⟩, ?_⟩
  · intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl <;> decide
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> decide
  · intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl <;> simp [nthNat]
  · rintro ⟨part, ⟨hlen, hbound, hpos0, hle02, hsep⟩, hphi⟩
    have hsum := countClass_sum part hbound
    dsimp only [inst] at hlen hphi
    rw [hlen] at hsum
    have hc1zero : countClass part 1 = 0 := by omega
    rcases part with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, rest⟩⟩⟩⟩
    · simp at hlen
    · simp at hlen
    · simp at hlen
    · simp at hlen
    · cases rest with
      | cons _ _ => simp at hlen
      | nil =>
          have ha : a < 3 := hbound a (by simp)
          have hb : b < 3 := hbound b (by simp)
          have hc : c < 3 := hbound c (by simp)
          have hd : d < 3 := hbound d (by simp)
          have ha1 : a ≠ 1 := countClass1_zero_ne [a, b, c, d] hc1zero a (by simp)
          have hb1 : b ≠ 1 := countClass1_zero_ne [a, b, c, d] hc1zero b (by simp)
          have hc1' : c ≠ 1 := countClass1_zero_ne [a, b, c, d] hc1zero c (by simp)
          have hd1 : d ≠ 1 := countClass1_zero_ne [a, b, c, d] hc1zero d (by simp)
          have he01 := hsep (0, 1) (by simp)
          have he02 := hsep (0, 2) (by simp)
          have he23 := hsep (2, 3) (by simp)
          simp [nthNat] at he01 he02 he23
          have hab : a = b := by omega
          have hac : a = c := by omega
          have hcd : c = d := by omega
          subst hab; subst hac; subst hcd
          have ha02 : a = 0 ∨ a = 2 := by omega
          rcases ha02 with rfl | rfl
          · exact absurd hle02 (by decide)
          · exact absurd hpos0 (by decide)

end DriveCurated.Batch246.TC1244
