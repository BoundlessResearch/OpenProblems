/-!
Open Problem TC1285 (`arXiv:2603.05406v2`, Sections 1, 6, and 7):
Can `Uniquely Restricted Matching` (equivalently `Alternating-Cycle-Free Matching`)
parameterized by treewidth `k` be solved on general graphs in `2^{O(k log k)} n^{O(1)}` time
(matching the ETH-tight `2^{Θ(k log k)} n^{O(1)}` bound Philip and Vågset established for
bipartite graphs, and improving upon Chaudhary, Sau, and Zehavi's `O(2^{k^2/2} n)` general-graph
dynamic program)?

Note: `arXiv:2603.05406v2` resolved the `2^{Θ(k log k)} n^{O(1)}` treewidth complexity of
`Optimal Morse Matching` (`OMM`) via order-based DP and left `URM`/`AC-FM` on general graphs
(`2^{O(k log k)} n^{O(1)}` vs `2^{o(k^2)}` under ETH) as an explicit open problem.

Primary Source:
- Geevarghese Philip and Erlend Raa Vågset,
  "ETH-Tight Complexity of Optimal Morse Matching on Bounded-Treewidth Complexes",
  arXiv:2603.05406v2 [cs.DS], Jun 2026 (SoCG 2026), Sections 1, 6, and 7.
- Related general-graph `2^{O(k^2)} n` DP: Juhi Chaudhary, Ignasi Sau, and Meirav Zehavi,
  "A Parameterized Perspective on Uniquely Restricted Matchings",
  arXiv:2508.12004v1 [cs.DS], Aug 2025 (LAGOS 2025), Theorem 3.
-/

namespace DriveCurated.Batch257.TC1285

def memNat (x : Nat) : List Nat → Bool
  | [] => false
  | y :: ys => decide (y = x) || memNat x ys

def noDupNat : List Nat → Bool
  | [] => true
  | x :: xs => !(memNat x xs) && noDupNat xs

structure SimpleGraph : Type where
  n : Nat
  edges : List (Nat × Nat)
  deriving DecidableEq

def ValidGraph (G : SimpleGraph) : Bool :=
  G.edges.all (fun e => decide (e.1 < G.n && e.2 < G.n && e.1 ≠ e.2))

def hasEdge (G : SimpleGraph) (u v : Nat) : Bool :=
  G.edges.any (fun e => decide ((e.1 = u ∧ e.2 = v) ∨ (e.1 = v ∧ e.2 = u)))

/-- Rooted tree decomposition of width `≤ tw` with exact parent-closed running intersection. -/
structure TreeDecomp (m : Nat) : Type where
  parent : Fin m → Fin m
  bag : Fin m → List Nat

def HasTreewidthLE (G : SimpleGraph) (tw : Nat) : Prop :=
  ∃ m : Nat, 1 ≤ m ∧ ∃ td : TreeDecomp m,
    (∀ t : Fin m, 0 < t.1 → (td.parent t).1 < t.1) ∧
    (∀ t : Fin m, noDupNat (td.bag t) = true ∧ (td.bag t).length ≤ tw + 1 ∧
      (td.bag t).all (fun x => decide (x < G.n)) = true) ∧
    (∀ v : Nat, v < G.n →
      ∃ rv : Fin m, memNat v (td.bag rv) = true ∧
        ∀ t : Fin m, memNat v (td.bag t) = true →
          t = rv ∨ (0 < t.1 ∧ memNat v (td.bag (td.parent t)) = true)) ∧
    (∀ e : Nat × Nat, e ∈ G.edges →
      ∃ t : Fin m, memNat e.1 (td.bag t) = true ∧ memNat e.2 (td.bag t) = true)

def matchEndpoints : List (Nat × Nat) → List Nat
  | [] => []
  | e :: rest => e.1 :: e.2 :: matchEndpoints rest

def validMatchEdges (G : SimpleGraph) : List (Nat × Nat) → Bool
  | [] => true
  | e :: rest => decide (e.1 < e.2) && hasEdge G e.1 e.2 && validMatchEdges G rest

/-- `M` is a valid canonical matching in `G` (`e.1 < e.2` and pairwise disjoint endpoints). -/
def IsValidMatching (G : SimpleGraph) (M : List (Nat × Nat)) : Bool :=
  validMatchEdges G M && noDupNat (matchEndpoints M)

/-- `M` is a uniquely restricted matching (`URM`) in `G` iff `M` is the unique perfect
    matching in the induced subgraph `G[V(M)]` (`Golumbic et al., 2001`; `arXiv:2508.12004v1`). -/
def IsUniquelyRestrictedMatching (G : SimpleGraph) (M : List (Nat × Nat)) : Prop :=
  IsValidMatching G M = true ∧
  let vm := matchEndpoints M
  ∀ M' : List (Nat × Nat),
    IsValidMatching G M' = true →
    (let vm' := matchEndpoints M'
     (∀ v : Nat, memNat v vm' = true ↔ memNat v vm = true)) →
    (∀ e : Nat × Nat, e ∈ M' ↔ e ∈ M)

def HasURMOfSizeAtLeast (G : SimpleGraph) (ell : Nat) : Prop :=
  ∃ M : List (Nat × Nat), ell ≤ M.length ∧ IsUniquelyRestrictedMatching G M

def encodeURMInstWords (G : SimpleGraph) (ell : Nat) : List Nat :=
  [G.n, G.edges.length, ell] ++ G.edges.flatMap (fun e => [e.1, e.2])

/-- Standalone deterministic Word-RAM model. -/
abbrev Reg := Fin 16

inductive RAMInstr : Type
  | loadConst (r : Reg) (c : Nat)
  | mov (dst src : Reg)
  | add (dst a b : Reg)
  | sub (dst a b : Reg)
  | mul (dst a b : Reg)
  | div (dst a b : Reg)
  | mod (dst a b : Reg)
  | load (dst addr : Reg)
  | store (addr val : Reg)
  | jz (r : Reg) (target : Nat)
  | jlt (a b : Reg) (target : Nat)
  | halt
  deriving DecidableEq

structure RAMState : Type where
  pc : Nat
  regs : Reg → Nat
  mem : Nat → Nat

def maskWord (w x : Nat) : Nat :=
  x % (2 ^ w)

def setReg (regs : Reg → Nat) (r : Reg) (v : Nat) : Reg → Nat :=
  fun r' => if r' = r then v else regs r'

def setMem (mem : Nat → Nat) (a v : Nat) : Nat → Nat :=
  fun a' => if a' = a then v else mem a'

def initMemAux (w : Nat) : Nat → List Nat → Nat → Nat
  | _, [], _ => 0
  | i, x :: xs, a => if a = i then maskWord w x else initMemAux w (i + 1) xs a

def listGet? {α : Type} : List α → Nat → Option α
  | [], _ => none
  | x :: _, 0 => some x
  | _ :: xs, k + 1 => listGet? xs k

def runRAMLoop (prog : List RAMInstr) (w : Nat) (st : RAMState) : Nat → Option Bool
  | 0 => none
  | fuel + 1 =>
    match listGet? prog st.pc with
    | none => some (decide (st.regs 1 ≠ 0))
    | some .halt => some (decide (st.regs 1 ≠ 0))
    | some instr =>
      let st' : RAMState := match instr with
        | .loadConst r c => { st with pc := st.pc + 1, regs := setReg st.regs r (maskWord w c) }
        | .mov d s => { st with pc := st.pc + 1, regs := setReg st.regs d (st.regs s) }
        | .add d a b => { st with pc := st.pc + 1, regs := setReg st.regs d (maskWord w (st.regs a + st.regs b)) }
        | .sub d a b => { st with pc := st.pc + 1, regs := setReg st.regs d (st.regs a - st.regs b) }
        | .mul d a b => { st with pc := st.pc + 1, regs := setReg st.regs d (maskWord w (st.regs a * st.regs b)) }
        | .div d a b => { st with pc := st.pc + 1, regs := setReg st.regs d (st.regs a / st.regs b) }
        | .mod d a b => { st with pc := st.pc + 1, regs := setReg st.regs d (st.regs a % st.regs b) }
        | .load d a => { st with pc := st.pc + 1, regs := setReg st.regs d (maskWord w (st.mem (st.regs a))) }
        | .store a v => { st with pc := st.pc + 1, mem := setMem st.mem (st.regs a) (maskWord w (st.regs v)) }
        | .jz r tgt => { st with pc := if st.regs r = 0 then tgt else st.pc + 1 }
        | .jlt a b tgt => { st with pc := if st.regs a < st.regs b then tgt else st.pc + 1 }
        | .halt => st
      runRAMLoop prog w st' fuel

def runWordRAM (prog : List RAMInstr) (w : Nat) (inp : List Nat) (fuel : Nat) : Option Bool :=
  let st0 : RAMState :=
    { pc := 0
    , regs := setReg (fun _ => 0) 0 (maskWord w inp.length)
    , mem := initMemAux w 0 inp }
  runRAMLoop prog w st0 fuel

/--
Open Problem TC1285 (`arXiv:2603.05406v2`, Section 6 and Section 7):
Does there exist a deterministic Word-RAM algorithm solving `Uniquely Restricted Matching`
on general graphs `G` of treewidth `≤ tw` in `2^{O(tw log tw)} · n^{O(1)}` time (with word
width sufficient to address the `2^{O(tw log tw)} · n^{O(1)}` DP state space)?
-/
def TC1285_URMGeneralGraphs2OkLogk : Prop :=
  ∃ (prog : List RAMInstr) (c d : Nat), 1 ≤ c ∧ 1 ≤ d ∧
    ∀ (G : SimpleGraph) (tw ell : Nat),
      ValidGraph G = true →
      1 ≤ G.n →
      1 ≤ ell →
      HasTreewidthLE G tw →
      let w := (d + 2) * (Nat.log2 (G.n + 2) + 1) + c * (tw + 1) * (Nat.log2 (tw + 2) + 1) + 16
      let budget := 2 ^ (c * (tw + 1) * (Nat.log2 (tw + 2) + 1)) * (G.n + 2) ^ d
      ∃ ans : Bool,
        runWordRAM prog w (encodeURMInstWords G ell) budget = some ans ∧
        (ans = true ↔ HasURMOfSizeAtLeast G ell)

-- =========================================================================
-- Non-Vacuity & Exactness Sanity Checks
-- =========================================================================

private def graphC4 : SimpleGraph := ⟨4, [(0, 1), (1, 2), (2, 3), (3, 0)]⟩
private def graphP4 : SimpleGraph := ⟨4, [(0, 1), (1, 2), (2, 3)]⟩

theorem tc1285_sanity_c4_not_urm :
    ValidGraph graphC4 = true ∧ ¬ IsUniquelyRestrictedMatching graphC4 [(0, 1), (2, 3)] := by
  refine ⟨rfl, ?_⟩
  intro ⟨_, huniq⟩
  have hm' := huniq [(1, 2), (0, 3)] rfl (by
    intro vm' v
    dsimp [vm', matchEndpoints, memNat]
    by_cases h0 : 0 = v <;> by_cases h1 : 1 = v <;> by_cases h2 : 2 = v <;> by_cases h3 : 3 = v <;>
      simp [h0, h1, h2, h3])
  have h12 : (1, 2) ∈ [(0, 1), (2, 3)] := (hm' (1, 2)).1 (List.Mem.head _)
  cases h12 with
  | tail _ h => cases h with | tail _ h2 => cases h2

private def countNat (x : Nat) : List Nat → Nat
  | [] => 0
  | y :: ys => (if x = y then 1 else 0) + countNat x ys

private theorem countNat_append (x : Nat) (xs ys : List Nat) :
    countNat x (xs ++ ys) = countNat x xs + countNat x ys := by
  induction xs with
  | nil => dsimp [countNat]; omega
  | cons a xs ih => dsimp [countNat]; rw [ih]; omega

private theorem countNat_zero_of_not_mem (x : Nat) (xs : List Nat)
    (h : memNat x xs = false) : countNat x xs = 0 := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    dsimp [memNat] at h
    have hneq : decide (a = x) = false := by
      cases hc : decide (a = x)
      · rfl
      · rw [hc] at h; cases h
    have hrest : memNat x xs = false := by
      rw [hneq] at h
      exact h
    have hne : x ≠ a := by
      intro heq
      subst heq
      simp at hneq
    dsimp [countNat]
    simp [hne, ih hrest]

private theorem countNat_le_one_of_noDup (x : Nat) (xs : List Nat)
    (h : noDupNat xs = true) : countNat x xs ≤ 1 := by
  induction xs with
  | nil => dsimp [countNat]; omega
  | cons a xs ih =>
    dsimp [noDupNat] at h
    have hnot : memNat a xs = false := by
      cases hm : memNat a xs
      · rfl
      · rw [hm] at h; cases h
    have hnd : noDupNat xs = true := by
      rw [hnot] at h
      exact h
    by_cases heq : x = a
    · subst heq
      dsimp [countNat]
      simp [countNat_zero_of_not_mem x xs hnot]
    · dsimp [countNat]
      simp [heq]
      have := ih hnd
      omega

private theorem mem_split_list {α : Type} {x : α} {xs : List α} (h : x ∈ xs) :
    ∃ pre post : List α, xs = pre ++ x :: post := by
  induction h with
  | head as => exact ⟨[], as, rfl⟩
  | tail a _ ih =>
    rcases ih with ⟨pre, post, rfl⟩
    exact ⟨a :: pre, post, rfl⟩

private theorem matchEndpoints_append (xs ys : List (Nat × Nat)) :
    matchEndpoints (xs ++ ys) = matchEndpoints xs ++ matchEndpoints ys := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    dsimp [matchEndpoints]
    rw [ih]

private theorem countNat_in_ep_ge (x : Nat) (M : List (Nat × Nat)) (e : Nat × Nat)
    (hm : e ∈ M) (hx : x = e.1 ∨ x = e.2) :
    1 ≤ countNat x (matchEndpoints M) := by
  rcases mem_split_list hm with ⟨pre, post, rfl⟩
  rw [matchEndpoints_append, countNat_append]
  dsimp [matchEndpoints, countNat]
  rcases hx with rfl | rfl
  · simp; omega
  · simp; omega

private theorem mem_append_cons_ne {α : Type} {x y : α} {pre post : List α}
    (hne : x ≠ y) (h : x ∈ pre ++ y :: post) : x ∈ pre ∨ x ∈ post := by
  induction pre with
  | nil =>
    cases h with
    | head => exact absurd rfl hne
    | tail _ hr => exact Or.inr hr
  | cons a _ ih =>
    cases h with
    | head => exact Or.inl (List.Mem.head _)
    | tail _ hr =>
      rcases ih hr with hp | hq
      · exact Or.inl (List.Mem.tail a hp)
      · exact Or.inr hq

private theorem not_both_edges_in_matching (M : List (Nat × Nat))
    (hnd : noDupNat (matchEndpoints M) = true)
    (e1 e2 : Nat × Nat) (h1 : e1 ∈ M) (h2 : e2 ∈ M) (hne : e1 ≠ e2)
    (x : Nat) (hx1 : x = e1.1 ∨ x = e1.2) (hx2 : x = e2.1 ∨ x = e2.2) : False := by
  have hle := countNat_le_one_of_noDup x (matchEndpoints M) hnd
  rcases mem_split_list h1 with ⟨pre, post, rfl⟩
  have hm2 : e2 ∈ pre ∨ e2 ∈ post := mem_append_cons_ne hne.symm h2
  rw [matchEndpoints_append, countNat_append] at hle
  dsimp [matchEndpoints, countNat] at hle
  have hc1 : 1 ≤ (if x = e1.1 then 1 else 0) + (if x = e1.2 then 1 else 0) := by
    rcases hx1 with rfl | rfl
    · simp
    · simp
  rcases hm2 with hp | hq
  · have hc2 := countNat_in_ep_ge x pre e2 hp hx2
    omega
  · have hc2 := countNat_in_ep_ge x post e2 hq hx2
    omega

private theorem p4_valid_edge_cases (e : Nat × Nat)
    (hlt : e.1 < e.2) (he : hasEdge graphP4 e.1 e.2 = true) :
    e = (0, 1) ∨ e = (1, 2) ∨ e = (2, 3) := by
  dsimp [graphP4, hasEdge] at he
  rcases e with ⟨a, b⟩
  dsimp at hlt he ⊢
  rcases a with _ | _ | _ | _ | a <;> rcases b with _ | _ | _ | _ | b <;>
    first | (left; rfl) | (right; left; rfl) | (right; right; rfl) | (exfalso; first | omega | cases he)

private theorem memNat_cons_true (a : Nat) (xs : List Nat) (v : Nat)
    (h : memNat v (a :: xs) = true) : v = a ∨ memNat v xs = true := by
  dsimp [memNat] at h
  by_cases heq : a = v
  · exact Or.inl heq.symm
  · have hnd : decide (a = v) = false := by simp [heq]
    rw [hnd] at h
    exact Or.inr h

private theorem exists_edge_covering_vert (M : List (Nat × Nat)) (v : Nat)
    (hmem : memNat v (matchEndpoints M) = true) :
    ∃ e : Nat × Nat, e ∈ M ∧ (v = e.1 ∨ v = e.2) := by
  induction M with
  | nil => cases hmem
  | cons a M ih =>
    dsimp [matchEndpoints] at hmem
    rcases memNat_cons_true a.1 (a.2 :: matchEndpoints M) v hmem with h1 | hrest
    · exact ⟨a, List.Mem.head _, Or.inl h1⟩
    · rcases memNat_cons_true a.2 (matchEndpoints M) v hrest with h2 | hrest2
      · exact ⟨a, List.Mem.head _, Or.inr h2⟩
      · rcases ih hrest2 with ⟨e, he, hv⟩
        exact ⟨e, List.Mem.tail a he, hv⟩

private theorem bool_and_elim {a b : Bool} (h : (a && b) = true) : a = true ∧ b = true := by
  cases a <;> cases b <;> cases h <;> exact ⟨rfl, rfl⟩

private theorem validMatchEdges_mem_true {G : SimpleGraph} {M : List (Nat × Nat)}
    (hall : validMatchEdges G M = true) {e : Nat × Nat} (he : e ∈ M) :
    decide (e.1 < e.2) = true ∧ hasEdge G e.1 e.2 = true := by
  induction he with
  | head =>
    dsimp [validMatchEdges] at hall
    exact bool_and_elim (bool_and_elim hall).1
  | tail _ _ ih =>
    dsimp [validMatchEdges] at hall
    exact ih (bool_and_elim hall).2

private theorem lt_of_decide_true {a b : Nat} (h : decide (a < b) = true) : a < b := by
  by_cases hlt : a < b
  · exact hlt
  · have hdf : decide (a < b) = false := by simp [hlt]
    rw [hdf] at h
    cases h

theorem tc1285_sanity_p4_urm :
    ValidGraph graphP4 = true ∧ IsUniquelyRestrictedMatching graphP4 [(0, 1), (2, 3)] := by
  refine ⟨rfl, rfl, ?_⟩
  intro _ M' hm' hvm e
  have hparts := bool_and_elim hm'
  have hall := hparts.1
  have hnd := hparts.2
  have h0mem : memNat 0 (matchEndpoints M') = true := (hvm 0).2 rfl
  rcases exists_edge_covering_vert M' 0 h0mem with ⟨e0, he0m, h0v⟩
  have he0p := validMatchEdges_mem_true hall he0m
  have he0lt : e0.1 < e0.2 := lt_of_decide_true he0p.1
  have h01 : (0, 1) ∈ M' := by
    rcases p4_valid_edge_cases e0 he0lt he0p.2 with rfl | rfl | rfl
    · exact he0m
    · rcases h0v with h | h <;> cases h
    · rcases h0v with h | h <;> cases h
  have h3mem : memNat 3 (matchEndpoints M') = true := (hvm 3).2 rfl
  rcases exists_edge_covering_vert M' 3 h3mem with ⟨e3, he3m, h3v⟩
  have he3p := validMatchEdges_mem_true hall he3m
  have he3lt : e3.1 < e3.2 := lt_of_decide_true he3p.1
  have h23 : (2, 3) ∈ M' := by
    rcases p4_valid_edge_cases e3 he3lt he3p.2 with rfl | rfl | rfl
    · rcases h3v with h | h <;> cases h
    · rcases h3v with h | h <;> cases h
    · exact he3m
  constructor
  · intro he
    have hep := validMatchEdges_mem_true hall he
    have helt : e.1 < e.2 := lt_of_decide_true hep.1
    rcases p4_valid_edge_cases e helt hep.2 with rfl | rfl | rfl
    · exact List.Mem.head _
    · exact False.elim
        (not_both_edges_in_matching M' hnd (0, 1) (1, 2) h01 he (by decide) 1 (Or.inr rfl) (Or.inl rfl))
    · exact List.Mem.tail _ (List.Mem.head _)
  · intro he
    cases he with
    | head => exact h01
    | tail _ h =>
      cases h with
      | head => exact h23
      | tail _ h2 => cases h2

end DriveCurated.Batch257.TC1285
