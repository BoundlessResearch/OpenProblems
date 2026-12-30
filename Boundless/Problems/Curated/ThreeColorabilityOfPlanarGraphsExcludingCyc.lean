/-!
Open Problem TC1304 (`arXiv:2305.02414v2`, Section 1, p. 1):
Is every planar graph with no cycles of length 4, 5, or 6 properly 3-colorable?
(Erdos/Steinberg relaxation; Borodin et al. 2005 settled 4-to-7-cycle-free planar graphs,
while Cohen-Addad et al. 2017 disproved Steinberg's conjecture for 4- and 5-cycle-free.)

Primary Source:
- Tom Kelly, Sid Kolichala, Caleb McFarland, and Jatong Su,
  "The independence ratio of 4-cycle-free planar graphs",
  Journal of Graph Theory (2026) / arXiv:2305.02414v2, Section 1.
-/

namespace DriveCurated.Batch261.TC1304

-- =========================================================================
-- Finite Simple Graphs, Kuratowski Planarity, Cycles, and 3-Colorability
-- =========================================================================

abbrev Graph (n : Nat) : Type := Fin n → Fin n → Bool

def Simple {n : Nat} (G : Graph n) : Prop :=
  (∀ v : Fin n, G v v = false) ∧ ∀ u v : Fin n, G u v = G v u

def IsProperKColoring {n : Nat} (G : Graph n) (k : Nat) (col : Fin n → Fin k) : Prop :=
  ∀ u v : Fin n, G u v = true → col u ≠ col v

def IsKColorable {n : Nat} (G : Graph n) (k : Nat) : Prop :=
  ∃ col : Fin n → Fin k, IsProperKColoring G k col

/-- Simple cycle of exact length `L >= 3` in graph `G`. -/
def HasCycleOfLen {n : Nat} (G : Graph n) (L : Nat) : Prop :=
  ∃ (hL : L ≥ 3) (cyc : List (Fin n)) (hlen : cyc.length = L),
    cyc.Nodup ∧
    ∀ i : Nat, (hi : i < cyc.length) →
      let u := cyc[i]'hi
      let v := cyc[(i + 1) % cyc.length]'(Nat.mod_lt _ (by omega))
      G u v = true

def IsSimplePath {n : Nat} (G : Graph n) (u v : Fin n) (path : List (Fin n)) : Prop :=
  path.Nodup ∧ path.head? = some u ∧ path.getLast? = some v ∧
  ∀ i : Nat, i + 1 < path.length →
    match path[i]?, path[i + 1]? with
    | some a, some b => G a b = true
    | _, _ => False

def InternalVerts {n : Nat} (path : List (Fin n)) : List (Fin n) :=
  (path.drop 1).dropLast

/-- Kuratowski obstruction: subdivision of `K_5`. -/
def HasK5Subdivision {n : Nat} (G : Graph n) : Prop :=
  ∃ (branch : Fin 5 → Fin n) (paths : Fin 5 → Fin 5 → List (Fin n)),
    (∀ i j : Fin 5, branch i = branch j → i = j) ∧
    (∀ i j : Fin 5, i.val < j.val →
      IsSimplePath G (branch i) (branch j) (paths i j) ∧
      (∀ k : Fin 5, branch k ∉ InternalVerts (paths i j))) ∧
    (∀ i1 j1 i2 j2 : Fin 5, i1.val < j1.val → i2.val < j2.val → (i1, j1) ≠ (i2, j2) →
      ∀ v ∈ InternalVerts (paths i1 j1), v ∉ InternalVerts (paths i2 j2))

/-- Kuratowski obstruction: subdivision of `K_{3,3}`. -/
def HasK33Subdivision {n : Nat} (G : Graph n) : Prop :=
  ∃ (A B : Fin 3 → Fin n) (paths : Fin 3 → Fin 3 → List (Fin n)),
    (∀ i j : Fin 3, A i = A j → i = j) ∧
    (∀ i j : Fin 3, B i = B j → i = j) ∧
    (∀ i j : Fin 3, A i ≠ B j) ∧
    (∀ i j : Fin 3,
      IsSimplePath G (A i) (B j) (paths i j) ∧
      (∀ k : Fin 3, A k ∉ InternalVerts (paths i j) ∧ B k ∉ InternalVerts (paths i j))) ∧
    (∀ i1 j1 i2 j2 : Fin 3, (i1, j1) ≠ (i2, j2) →
      ∀ v ∈ InternalVerts (paths i1 j1), v ∉ InternalVerts (paths i2 j2))

/-- Planarity by Kuratowski's theorem: simple graph with neither a `K_5` nor a `K_{3,3}` subdivision. -/
def IsPlanar {n : Nat} (G : Graph n) : Prop :=
  Simple G ∧ ¬ HasK5Subdivision G ∧ ¬ HasK33Subdivision G

/-- TC1304 (Open Problem, Kelly, Kolichala, McFarland & Su 2026 / Borodin):
    Is every planar graph with no cycles of length 4, 5, or 6 properly 3-colorable? -/
def TC1304_PlanarNo456Cycles3Colorable : Prop :=
  ∀ (n : Nat) (G : Graph n),
    IsPlanar G →
    ¬ HasCycleOfLen G 4 → ¬ HasCycleOfLen G 5 → ¬ HasCycleOfLen G 6 →
    IsKColorable G 3

-- =========================================================================
-- Sanity Witness: Triangle `K_3` Is Planar, `{C_4, C_5, C_6}`-Free, and 3-Colorable
-- =========================================================================

def tc1304Triangle : Graph 3 := fun u v => decide (u ≠ v)

theorem tc1304_sanity_witness :
    IsPlanar tc1304Triangle ∧
    ¬ HasCycleOfLen tc1304Triangle 4 ∧
    ¬ HasCycleOfLen tc1304Triangle 5 ∧
    ¬ HasCycleOfLen tc1304Triangle 6 ∧
    IsKColorable tc1304Triangle 3 := by
  have hno_ge4 : ∀ L : Nat, L ≥ 4 → ¬ HasCycleOfLen tc1304Triangle L := by
    intro L hL hcyc
    rcases hcyc with ⟨_, cyc, hlen, hnodup, _⟩
    match cyc with
    | [] => simp [List.length] at hlen; omega
    | [_] => simp [List.length] at hlen; omega
    | [_, _] => simp [List.length] at hlen; omega
    | [_, _, _] => simp [List.length] at hlen; omega
    | a :: b :: c :: d :: _ =>
      have hna := (List.nodup_cons.mp hnodup).1
      have hnb := (List.nodup_cons.mp (List.nodup_cons.mp hnodup).2).1
      have hnc := (List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mp hnodup).2).2).1
      have hab : a.val ≠ b.val := fun h => hna (by rw [Fin.ext h]; exact List.Mem.head _)
      have hac : a.val ≠ c.val := fun h => hna (by rw [Fin.ext h]; exact List.Mem.tail _ (List.Mem.head _))
      have had : a.val ≠ d.val := fun h => hna (by rw [Fin.ext h]; exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))
      have hbc : b.val ≠ c.val := fun h => hnb (by rw [Fin.ext h]; exact List.Mem.head _)
      have hbd : b.val ≠ d.val := fun h => hnb (by rw [Fin.ext h]; exact List.Mem.tail _ (List.Mem.head _))
      have hcd : c.val ≠ d.val := fun h => hnc (by rw [Fin.ext h]; exact List.Mem.head _)
      have ha := a.isLt
      have hb := b.isLt
      have hc := c.isLt
      have hd := d.isLt
      omega
  refine ⟨?_, hno_ge4 4 (by decide), hno_ge4 5 (by decide), hno_ge4 6 (by decide), ?_⟩
  · refine ⟨⟨fun v => by dsimp [tc1304Triangle]; exact decide_eq_false (fun h => h rfl),
      fun u v => by
        dsimp [tc1304Triangle]
        by_cases huv : u = v
        · subst huv
          rw [decide_eq_false (fun h => h rfl)]
        · have hvu : v ≠ u := fun h => huv h.symm
          rw [decide_eq_true huv, decide_eq_true hvu]⟩, ?_, ?_⟩
    · intro h5
      rcases h5 with ⟨branch, _, hinj, _, _⟩
      have h01 : (branch ⟨0, by decide⟩).val ≠ (branch ⟨1, by decide⟩).val := fun h => by
        have heq := hinj _ _ (Fin.ext h)
        have hv : (0 : Nat) = 1 := congrArg Fin.val heq
        cases hv
      have h02 : (branch ⟨0, by decide⟩).val ≠ (branch ⟨2, by decide⟩).val := fun h => by
        have heq := hinj _ _ (Fin.ext h)
        have hv : (0 : Nat) = 2 := congrArg Fin.val heq
        cases hv
      have h03 : (branch ⟨0, by decide⟩).val ≠ (branch ⟨3, by decide⟩).val := fun h => by
        have heq := hinj _ _ (Fin.ext h)
        have hv : (0 : Nat) = 3 := congrArg Fin.val heq
        cases hv
      have h12 : (branch ⟨1, by decide⟩).val ≠ (branch ⟨2, by decide⟩).val := fun h => by
        have heq := hinj _ _ (Fin.ext h)
        have hv : (1 : Nat) = 2 := congrArg Fin.val heq
        cases hv
      have h13 : (branch ⟨1, by decide⟩).val ≠ (branch ⟨3, by decide⟩).val := fun h => by
        have heq := hinj _ _ (Fin.ext h)
        have hv : (1 : Nat) = 3 := congrArg Fin.val heq
        cases hv
      have h23 : (branch ⟨2, by decide⟩).val ≠ (branch ⟨3, by decide⟩).val := fun h => by
        have heq := hinj _ _ (Fin.ext h)
        have hv : (2 : Nat) = 3 := congrArg Fin.val heq
        cases hv
      have ha := (branch ⟨0, by decide⟩).isLt
      have hb := (branch ⟨1, by decide⟩).isLt
      have hc := (branch ⟨2, by decide⟩).isLt
      have hd := (branch ⟨3, by decide⟩).isLt
      omega
    · intro h33
      rcases h33 with ⟨A, B, _, hinjA, _, hdisj, _, _⟩
      have h01 : (A ⟨0, by decide⟩).val ≠ (A ⟨1, by decide⟩).val := fun h => by
        have heq := hinjA _ _ (Fin.ext h)
        have hv : (0 : Nat) = 1 := congrArg Fin.val heq
        cases hv
      have h02 : (A ⟨0, by decide⟩).val ≠ (A ⟨2, by decide⟩).val := fun h => by
        have heq := hinjA _ _ (Fin.ext h)
        have hv : (0 : Nat) = 2 := congrArg Fin.val heq
        cases hv
      have h12 : (A ⟨1, by decide⟩).val ≠ (A ⟨2, by decide⟩).val := fun h => by
        have heq := hinjA _ _ (Fin.ext h)
        have hv : (1 : Nat) = 2 := congrArg Fin.val heq
        cases hv
      have h03 : (A ⟨0, by decide⟩).val ≠ (B ⟨0, by decide⟩).val := fun h =>
        hdisj ⟨0, by decide⟩ ⟨0, by decide⟩ (Fin.ext h)
      have h13 : (A ⟨1, by decide⟩).val ≠ (B ⟨0, by decide⟩).val := fun h =>
        hdisj ⟨1, by decide⟩ ⟨0, by decide⟩ (Fin.ext h)
      have h23 : (A ⟨2, by decide⟩).val ≠ (B ⟨0, by decide⟩).val := fun h =>
        hdisj ⟨2, by decide⟩ ⟨0, by decide⟩ (Fin.ext h)
      have ha := (A ⟨0, by decide⟩).isLt
      have hb := (A ⟨1, by decide⟩).isLt
      have hc := (A ⟨2, by decide⟩).isLt
      have hd := (B ⟨0, by decide⟩).isLt
      omega
  · refine ⟨fun v => v, fun u v huv heq => by
      dsimp only at heq
      dsimp only [tc1304Triangle] at huv
      rw [heq, decide_eq_false (fun h => h rfl)] at huv
      cases huv⟩

end DriveCurated.Batch261.TC1304
