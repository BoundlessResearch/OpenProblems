/-!
# SE966: Groups with EDT0L Word Problem Are Finite

Primary source:
  Alex Bishop, Murray Elder, Alex Evetts, Paul Gallot, and Alex Levine,
  "On groups with EDT0L word problem",
  arXiv:2505.20057v3 [math.GR] (20 Jan 2026) / Int. J. Algebra Comput. (2026),
  Abstract and Section 1 (Conjecture B).
  URL: https://arxiv.org/abs/2505.20057

Verbatim open quote (arXiv:2505.20057v3, Section 1, Conjecture B):
  "Conjecture B (Conjecture 8.2 in [8]). If G has an EDT0L word problem, then G is finite."

Formalization notes:
  - Self-contained zero-Mathlib formalization adapted faithfully from Batch 225 `Domain4_SoftwarePL.lean`.
  - `FinGenGroup` models a finitely generated group with an explicit finite symmetric generating set.
  - `EDT0LSystem` models an Extended Deterministic Table 0-interaction Lindenmayer system over
    a terminal generating alphabet of size `termSize`, matching Definition 3.1 / Rozenberg's EDT0L definition.
  - `EDT0LWordProblemGroupsAreFinite` formalizes Conjecture B (`HasEDT0LWordProblem G → IsFiniteGroup G`).
  - Sanity theorem `sanity_trivial_group_finite` verifies that the trivial group satisfies both
    `IsFiniteGroup` and `HasEDT0LWordProblem`.
-/

namespace DriveCurated.Batch225.SE966

/-- A finitely generated group presented via carrier, operations, laws, and finite symmetric generating set. -/
structure FinGenGroup where
  Carrier : Type
  mul : Carrier → Carrier → Carrier
  one : Carrier
  inv : Carrier → Carrier
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_one : ∀ a, mul a one = a
  inv_mul : ∀ a, mul (inv a) a = one
  mul_inv : ∀ a, mul a (inv a) = one
  numGens : Nat
  numGens_pos : numGens ≥ 1
  genVal : Fin numGens → Carrier
  genInv : Fin numGens → Fin numGens
  genInv_spec : ∀ i, genVal (genInv i) = inv (genVal i)
  generates : ∀ g : Carrier, ∃ w : List (Fin numGens),
    w.foldl (fun acc i => mul acc (genVal i)) one = g

/-- Evaluation of a generator word in a finitely generated group. -/
def evalWord (G : FinGenGroup) (w : List (Fin G.numGens)) : G.Carrier :=
  w.foldl (fun acc i => G.mul acc (G.genVal i)) G.one

/-- The word problem of a finitely generated group `G` over its generating alphabet. -/
def WordProblem (G : FinGenGroup) (w : List (Fin G.numGens)) : Prop :=
  evalWord G w = G.one

/-- An EDT0L system (Extended Deterministic Table 0-interaction Lindenmayer system)
    over a terminal alphabet of size `termSize`. -/
structure EDT0LSystem (termSize : Nat) where
  nontermSize : Nat
  startSym : Fin (termSize + nontermSize)
  numTables : Nat
  numTables_pos : numTables ≥ 1
  table : Fin numTables → Fin (termSize + nontermSize) → List (Fin (termSize + nontermSize))

/-- Apply a single EDT0L table homomorphically to a sentential form. -/
def applyEDT0LTable {k : Nat} (E : EDT0LSystem k) (t : Fin E.numTables)
    (u : List (Fin (k + E.nontermSize))) : List (Fin (k + E.nontermSize)) :=
  u.flatMap (E.table t)

/-- Apply a sequence of tables starting from the start symbol. -/
def deriveEDT0L {k : Nat} (E : EDT0LSystem k) (ts : List (Fin E.numTables)) :
    List (Fin (k + E.nontermSize)) :=
  ts.foldl (fun acc t => applyEDT0LTable E t acc) [E.startSym]

/-- Embed a terminal word into the full EDT0L alphabet. -/
def embedTerminal {k m : Nat} (w : List (Fin k)) : List (Fin (k + m)) :=
  w.map (fun i => ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right k m)⟩)

/-- A terminal word belongs to the EDT0L language `L(E)` iff some table sequence derives it. -/
def InEDT0LLang {k : Nat} (E : EDT0LSystem k) (w : List (Fin k)) : Prop :=
  ∃ ts : List (Fin E.numTables), deriveEDT0L E ts = embedTerminal w

/-- A finitely generated group has EDT0L word problem if its word problem equals `L(E)` for some EDT0L system. -/
def HasEDT0LWordProblem (G : FinGenGroup) : Prop :=
  ∃ E : EDT0LSystem G.numGens, ∀ w : List (Fin G.numGens),
    WordProblem G w ↔ InEDT0LLang E w

/-- A group carrier is finite if all elements are covered by a finite list. -/
def IsFiniteGroup (G : FinGenGroup) : Prop :=
  ∃ elems : List G.Carrier, ∀ g : G.Carrier, g ∈ elems

/-- SE966 Open Conjecture (`arXiv:2505.20057v3`, Conjecture B): Every finitely generated group
    with EDT0L word problem is finite. -/
def EDT0LWordProblemGroupsAreFinite : Prop :=
  ∀ G : FinGenGroup, HasEDT0LWordProblem G → IsFiniteGroup G

private theorem replicate_succ_append {α : Type} (n : Nat) (x : α) :
    List.replicate (n + 1) x = List.replicate n x ++ [x] := by
  induction n with
  | zero => rfl
  | succ k ih =>
    change x :: List.replicate (k + 1) x = x :: (List.replicate k x ++ [x])
    rw [ih]

/-- Sanity witness for SE966: the trivial 1-element group is finite and has EDT0L word problem. -/
theorem sanity_trivial_group_finite :
    ∃ G : FinGenGroup, IsFiniteGroup G ∧ HasEDT0LWordProblem G := by
  let G : FinGenGroup := {
    Carrier := Unit
    mul := fun _ _ => ()
    one := ()
    inv := fun _ => ()
    mul_assoc := fun _ _ _ => rfl
    one_mul := fun _ => rfl
    mul_one := fun _ => rfl
    inv_mul := fun _ => rfl
    mul_inv := fun _ => rfl
    numGens := 1
    numGens_pos := Nat.le_refl 1
    genVal := fun _ => ()
    genInv := fun i => i
    genInv_spec := fun _ => rfl
    generates := fun g => ⟨[], by cases g; rfl⟩
  }
  refine ⟨G, ⟨[()], fun g => by cases g; exact List.Mem.head _⟩, ?_⟩
  let a0 : Fin (1 + 1) := ⟨0, by decide⟩
  let s1 : Fin (1 + 1) := ⟨1, by decide⟩
  let t0 : Fin 2 := ⟨0, by decide⟩
  let t1 : Fin 2 := ⟨1, by decide⟩
  let E : EDT0LSystem 1 := {
    nontermSize := 1
    startSym := s1
    numTables := 2
    numTables_pos := by decide
    table := fun t sym =>
      if t.val = 0 then
        if sym.val = 1 then [a0, s1] else [a0]
      else
        if sym.val = 1 then [] else [a0]
  }
  have hflat0 : ∀ m : Nat, (List.replicate m a0).flatMap (E.table t0) = List.replicate m a0 := by
    intro m
    induction m with
    | zero => rfl
    | succ j ihj =>
      change E.table t0 a0 ++ (List.replicate j a0).flatMap (E.table t0) = a0 :: List.replicate j a0
      rw [ihj]
      rfl
  have hflat1 : ∀ m : Nat, (List.replicate m a0).flatMap (E.table t1) = List.replicate m a0 := by
    intro m
    induction m with
    | zero => rfl
    | succ j ihj =>
      change E.table t1 a0 ++ (List.replicate j a0).flatMap (E.table t1) = a0 :: List.replicate j a0
      rw [ihj]
      rfl
  have hpref : ∀ n : Nat, deriveEDT0L E (List.replicate n t0) = List.replicate n a0 ++ [s1] := by
    intro n
    induction n with
    | zero => rfl
    | succ k ih =>
      rw [deriveEDT0L, replicate_succ_append k t0, List.foldl_append]
      change applyEDT0LTable E t0 (deriveEDT0L E (List.replicate k t0)) = _
      rw [ih, applyEDT0LTable, List.flatMap_append, hflat0 k]
      simp [E, t0, a0, s1, List.append_assoc]
  refine ⟨E, fun w => ?_⟩
  constructor
  · intro _
    refine ⟨List.replicate w.length t0 ++ [t1], ?_⟩
    rw [deriveEDT0L, List.foldl_append]
    change applyEDT0LTable E t1 (deriveEDT0L E (List.replicate w.length t0)) = embedTerminal w
    rw [hpref w.length, applyEDT0LTable, List.flatMap_append, hflat1 w.length]
    change List.replicate w.length a0 ++ [] = embedTerminal w
    rw [List.append_nil]
    induction w with
    | nil => rfl
    | cons x xs ihw =>
      have hx : x = ⟨0, by decide⟩ := Fin.ext (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ x.isLt))
      subst hx
      change a0 :: List.replicate xs.length a0 = a0 :: embedTerminal xs
      rw [ihw (Subsingleton.elim _ _)]
  · intro _
    exact Subsingleton.elim _ _

end DriveCurated.Batch225.SE966
