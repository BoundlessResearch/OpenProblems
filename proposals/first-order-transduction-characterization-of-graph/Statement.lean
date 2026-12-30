/-
  Open Problem: SE1045 (Batch251)
  Title: First-Order Transduction Characterization of Graph Classes with Unbounded Cliquewidth via Wall Subdivisions
  Source: Michał Pilipczuk, "Graph classes through the lens of logic", arXiv:2501.04166v1,
          Section 5 (Outlook), Conjecture 5 (attributing Gajarský, Pilipczuk, and Toruńczyk, 2022).
-/

namespace DriveCurated.Batch251.SE1045

/-! ## Finite simple graphs and isomorphism -/

structure SGraph where
  n      : Nat
  adj    : Fin n → Fin n → Bool
  symm   : ∀ u v, adj u v = adj v u
  irrefl : ∀ v, adj v v = false

def Isomorphic (G H : SGraph) : Prop :=
  ∃ (f : Fin G.n → Fin H.n) (g : Fin H.n → Fin G.n),
    (∀ u, g (f u) = u) ∧
    (∀ v, f (g v) = v) ∧
    (∀ u v, H.adj (f u) (f v) = G.adj u v)

/-! ## Cliquewidth via k-expressions -/

inductive CWExpr (k : Nat) where
  | empty   : CWExpr k
  | vertex  : Fin k → CWExpr k
  | union   : CWExpr k → CWExpr k → CWExpr k
  | join    : (i j : Fin k) → i ≠ j → CWExpr k → CWExpr k
  | relabel : Fin k → Fin k → CWExpr k → CWExpr k

def cwSize {k : Nat} : CWExpr k → Nat
  | .empty => 0
  | .vertex _ => 1
  | .union e1 e2 => cwSize e1 + cwSize e2
  | .join _ _ _ e => cwSize e
  | .relabel _ _ e => cwSize e

def cwColor {k : Nat} : CWExpr (k + 1) → Nat → Fin (k + 1)
  | .empty, _ => ⟨0, Nat.zero_lt_succ k⟩
  | .vertex c, _ => c
  | .union e1 e2, x =>
    if x < cwSize e1 then cwColor e1 x else cwColor e2 (x - cwSize e1)
  | .join _ _ _ e, x => cwColor e x
  | .relabel i j e, x =>
    let c := cwColor e x
    if c == i then j else c

def cwAdj {k : Nat} : CWExpr (k + 1) → Nat → Nat → Bool
  | .empty, _, _ => false
  | .vertex _, _, _ => false
  | .union e1 e2, x, y =>
    if x < cwSize e1 then
      if y < cwSize e1 then cwAdj e1 x y else false
    else
      if y < cwSize e1 then false else cwAdj e2 (x - cwSize e1) (y - cwSize e1)
  | .join i j _ e, x, y =>
    cwAdj e x y ||
    (!(x == y) && ((cwColor e x == i && cwColor e y == j) ||
                  (cwColor e x == j && cwColor e y == i)))
  | .relabel _ _ e, x, y => cwAdj e x y

private theorem natBeq_refl (x : Nat) : (x == x) = true := by
  induction x with
  | zero => rfl
  | succ x ih => exact ih

private theorem natBeq_symm (x y : Nat) : (x == y) = (y == x) := by
  induction x generalizing y with
  | zero =>
    cases y with
    | zero => rfl
    | succ _ => rfl
  | succ x ih =>
    cases y with
    | zero => rfl
    | succ y => exact ih y

private theorem boolJoinPair_comm (a b c d : Bool) : ((a && b) || (c && d)) = ((d && c) || (b && a)) := by
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

theorem cwAdj_symm {k : Nat} (e : CWExpr (k + 1)) : ∀ x y, cwAdj e x y = cwAdj e y x := by
  induction e with
  | empty => intro _ _; rfl
  | vertex _ => intro _ _; rfl
  | union e1 e2 ih1 ih2 =>
    intro x y
    dsimp [cwAdj]
    by_cases hx : x < cwSize e1 <;> by_cases hy : y < cwSize e1
    · simp [hx, hy, ih1 x y]
    · simp [hx, hy]
    · simp [hx, hy]
    · simp [hx, hy, ih2 (x - cwSize e1) (y - cwSize e1)]
  | join i j hij e ih =>
    intro x y
    dsimp [cwAdj]
    rw [ih x y, natBeq_symm x y, boolJoinPair_comm (cwColor e x == i) (cwColor e y == j) (cwColor e x == j) (cwColor e y == i)]
  | relabel i j e ih =>
    intro x y
    exact ih x y

theorem cwAdj_irrefl {k : Nat} (e : CWExpr (k + 1)) : ∀ x, cwAdj e x x = false := by
  induction e with
  | empty => intro _; rfl
  | vertex _ => intro _; rfl
  | union e1 e2 ih1 ih2 =>
    intro x
    dsimp [cwAdj]
    by_cases hx : x < cwSize e1
    · simp [hx, ih1 x]
    · simp [hx, ih2 (x - cwSize e1)]
  | join i j hij e ih =>
    intro x
    dsimp [cwAdj]
    rw [ih x, natBeq_refl x]
    rfl
  | relabel i j e ih =>
    intro x
    exact ih x

def cwToSGraph {k : Nat} (e : CWExpr (k + 1)) : SGraph where
  n      := cwSize e
  adj    := fun u v => cwAdj e u.1 v.1
  symm   := fun u v => cwAdj_symm e u.1 v.1
  irrefl := fun v => cwAdj_irrefl e v.1

def BoundedCliquewidth (C : SGraph → Prop) : Prop :=
  ∃ k : Nat, ∀ G : SGraph, C G → ∃ e : CWExpr (k + 1), Isomorphic G (cwToSGraph e)

def UnboundedCliquewidth (C : SGraph → Prop) : Prop :=
  ¬ BoundedCliquewidth C

/-! ## First-order transductions on graphs (1-dimensional, color + simple interpretation + restriction) -/

inductive FOFormula (c : Nat) where
  | eq      : Nat → Nat → FOFormula c
  | adj     : Nat → Nat → FOFormula c
  | color   : Fin c → Nat → FOFormula c
  | not     : FOFormula c → FOFormula c
  | and     : FOFormula c → FOFormula c → FOFormula c
  | exists_ : FOFormula c → FOFormula c

def anyFin : (n : Nat) → (Fin n → Bool) → Bool
  | 0, _ => false
  | n + 1, p => p ⟨n, Nat.lt_succ_self n⟩ || anyFin n (fun i => p ⟨i.1, Nat.lt_succ_of_lt i.2⟩)

def evalFO (G : SGraph) {c : Nat} (col : Fin c → Fin G.n → Bool)
    (env : Nat → Option (Fin G.n)) : FOFormula c → Bool
  | .eq i j =>
    match env i, env j with
    | some u, some v => u.1 == v.1
    | _, _ => false
  | .adj i j =>
    match env i, env j with
    | some u, some v => G.adj u v
    | _, _ => false
  | .color a i =>
    match env i with
    | some u => col a u
    | none => false
  | .not f => !(evalFO G col env f)
  | .and f g => evalFO G col env f && evalFO G col env g
  | .exists_ f =>
    anyFin G.n (fun u => evalFO G col (fun k => if k == 0 then some u else env (k - 1)) f)

structure FOTransduction where
  c    : Nat
  dom  : FOFormula c
  edge : FOFormula c

private def env1 {n : Nat} (u : Fin n) : Nat → Option (Fin n)
  | 0 => some u
  | _ => none

private def env2 {n : Nat} (u v : Fin n) : Nat → Option (Fin n)
  | 0 => some u
  | 1 => some v
  | _ => none

/-- Non-copying 1-dimensional FO transduction matching Pilipczuk (arXiv:2501.04166v1, Sec. 2). -/
def FOTransduces (T : FOTransduction) (G H : SGraph) : Prop :=
  ∃ (col : Fin T.c → Fin G.n → Bool) (f : Fin H.n → Fin G.n),
    (∀ u1 u2, f u1 = f u2 → u1 = u2) ∧
    (∀ y : Fin G.n,
      evalFO G col (env1 y) T.dom = true ↔ ∃ x : Fin H.n, f x = y) ∧
    (∀ u v : Fin H.n,
      H.adj u v =
        (!(u.1 == v.1) &&
          (evalFO G col (env2 (f u) (f v)) T.edge ||
           evalFO G col (env2 (f v) (f u)) T.edge)))

def TransducesClass (C D : SGraph → Prop) : Prop :=
  ∃ T : FOTransduction, ∀ H : SGraph, D H → ∃ G : SGraph, C G ∧ FOTransduces T G H

/-! ## Elementary walls and graph subdivisions -/

def isWallCorner (r i j : Nat) : Bool :=
  (i == 0 && j == 2 * r + 3) ||
  (if r % 2 == 0 then (i == r + 1 && j == 2 * r + 3) else (i == r + 1 && j == 0))

private def buildWallCoords (r : Nat) : List (Nat × Nat) :=
  let rec goRow (i j : Nat) : List (Nat × Nat) :=
    if isWallCorner r i j then [] else [(i, j)]
  let rec goCols (i : Nat) : Nat → List (Nat × Nat)
    | 0 => []
    | c + 1 => goCols i c ++ goRow i c
  let rec goRows : Nat → List (Nat × Nat)
    | 0 => []
    | row + 1 => goRows row ++ goCols row (2 * r + 4)
  goRows (r + 2)

private def listGetD {α : Type} (xs : List α) (idx : Nat) (dft : α) : α :=
  match xs, idx with
  | [], _ => dft
  | x :: _, 0 => x
  | _ :: xs, n + 1 => listGetD xs n dft

def wallGridAdj (r i1 j1 i2 j2 : Nat) : Bool :=
  !(isWallCorner r i1 j1) && !(isWallCorner r i2 j2) &&
  ((i1 == i2 && (j1 + 1 == j2 || j2 + 1 == j1)) ||
   (j1 == j2 &&
     ((i1 + 1 == i2 && (i1 + j1) % 2 == 0) ||
      (i2 + 1 == i1 && (i2 + j2) % 2 == 0))))

private theorem bool_or_comm (a b : Bool) : (a || b) = (b || a) := by
  cases a <;> cases b <;> rfl

private theorem nat_succ_beq_false (k : Nat) : (k + 1 == k) = false := by
  induction k with
  | zero => rfl
  | succ k ih => exact ih

private theorem wallGridAdj_symm (r i1 j1 i2 j2 : Nat) :
    wallGridAdj r i1 j1 i2 j2 = wallGridAdj r i2 j2 i1 j1 := by
  dsimp [wallGridAdj]
  have b1 : (i1 == i2) = (i2 == i1) := natBeq_symm i1 i2
  have b2 : (j1 == j2) = (j2 == j1) := natBeq_symm j1 j2
  have o1 : (j1 + 1 == j2 || j2 + 1 == j1) = (j2 + 1 == j1 || j1 + 1 == j2) := bool_or_comm _ _
  have o2 :
      ((i1 + 1 == i2 && (i1 + j1) % 2 == 0) || (i2 + 1 == i1 && (i2 + j2) % 2 == 0)) =
      ((i2 + 1 == i1 && (i2 + j2) % 2 == 0) || (i1 + 1 == i2 && (i1 + j1) % 2 == 0)) :=
    bool_or_comm _ _
  rw [b1, b2, o1, o2]
  cases isWallCorner r i1 j1 <;> cases isWallCorner r i2 j2 <;> rfl

private theorem wallGridAdj_irrefl (r i j : Nat) :
    wallGridAdj r i j i j = false := by
  dsimp [wallGridAdj]
  rw [nat_succ_beq_false j, nat_succ_beq_false i]
  cases isWallCorner r i j <;> simp

/-- Elementary wall W_r of order r (subcubic 2-connected hexagonal brick grid). -/
def wallGraph (r : Nat) : SGraph where
  n := (buildWallCoords r).length
  adj := fun u v =>
    let p1 := listGetD (buildWallCoords r) u.1 (0, 0)
    let p2 := listGetD (buildWallCoords r) v.1 (0, 0)
    wallGridAdj r p1.1 p1.2 p2.1 p2.2
  symm := fun _ _ => wallGridAdj_symm r _ _ _ _
  irrefl := fun _ => wallGridAdj_irrefl r _ _

def listMem {α : Type} (x : α) : List α → Prop
  | [] => False
  | y :: ys => x = y ∨ listMem x ys

def NoDup {α : Type} : List α → Prop
  | [] => True
  | x :: xs => ¬ listMem x xs ∧ NoDup xs

def IsChainAdj (G : SGraph) (a : Fin G.n) (mid : List (Fin G.n)) (b : Fin G.n) : Prop :=
  match mid with
  | [] => G.adj a b = true
  | m :: rest => G.adj a m = true ∧ IsChainAdj G m rest b

/-- H appears as a subdivision in G via branch embedding `emb` and mutually disjoint internal paths. -/
def IsSubdivisionOf (H G : SGraph) : Prop :=
  ∃ (emb : Fin H.n → Fin G.n)
    (internal : (u v : Fin H.n) → H.adj u v = true → List (Fin G.n)),
    (∀ u v, emb u = emb v → u = v) ∧
    (∀ u v (h : H.adj u v = true),
      internal u v h = (internal v u (by rw [H.symm]; exact h)).reverse) ∧
    (∀ u v h, IsChainAdj G (emb u) (internal u v h) (emb v)) ∧
    (∀ u v h, NoDup (internal u v h)) ∧
    (∀ u v h w x, listMem x (internal u v h) → x ≠ emb w) ∧
    (∀ u1 v1 h1 u2 v2 h2 x,
      listMem x (internal u1 v1 h1) →
      listMem x (internal u2 v2 h2) →
      (u1 = u2 ∧ v1 = v2) ∨ (u1 = v2 ∧ v1 = u2))

/-! ## Open Problem Statement -/

/--
Conjecture 5 of Pilipczuk (arXiv:2501.04166v1, attributing Gajarský, Pilipczuk, and Toruńczyk):
A class of graphs C has unbounded cliquewidth if and only if C FO-transduces a class D
that contains some subdivision of every wall W_r.
-/
def CliquewidthWallTransductionConjecture : Prop :=
  ∀ C : SGraph → Prop,
    UnboundedCliquewidth C ↔
    ∃ D : SGraph → Prop,
      TransducesClass C D ∧
      (∀ r : Nat, ∃ H : SGraph, D H ∧ IsSubdivisionOf (wallGraph r) H)

/-! ## Non-vacuity and sanity theorems -/

private def k3Expr : CWExpr 2 :=
  .join ⟨0, by omega⟩ ⟨1, by omega⟩ (by intro h; cases h)
    (.union (.vertex ⟨1, by omega⟩)
      (.relabel ⟨1, by omega⟩ ⟨0, by omega⟩
        (.join ⟨0, by omega⟩ ⟨1, by omega⟩ (by intro h; cases h)
          (.union (.vertex ⟨0, by omega⟩) (.vertex ⟨1, by omega⟩)))))

theorem sanity_k3_cliquewidth_size : (cwToSGraph k3Expr).n = 3 := by
  rfl

theorem sanity_k3_complete :
    ∀ u v : Fin 3, (cwToSGraph k3Expr).adj u v = !(u.1 == v.1) := by
  rintro ⟨u, hu⟩ ⟨v, hv⟩
  have hu' : u = 0 ∨ u = 1 ∨ u = 2 := by omega
  have hv' : v = 0 ∨ v = 1 ∨ v = 2 := by omega
  rcases hu' with rfl | rfl | rfl <;> rcases hv' with rfl | rfl | rfl <;> rfl

theorem sanity_wall0_size : (wallGraph 0).n = 6 := by
  rfl

theorem sanity_wall0_edge01 :
    (wallGraph 0).adj ⟨0, by decide⟩ ⟨1, by decide⟩ = true := by
  rfl

theorem sanity_subdivision_refl (G : SGraph) : IsSubdivisionOf G G := by
  refine ⟨id, fun _ _ _ => [], fun _ _ h => h, fun _ _ _ => rfl, ?_, ?_, ?_, ?_⟩
  · intro u v h; exact h
  · intro _ _ _; trivial
  · intro _ _ _ _ _ hm; cases hm
  · intro _ _ _ _ _ _ _ hm; cases hm

end DriveCurated.Batch251.SE1045
