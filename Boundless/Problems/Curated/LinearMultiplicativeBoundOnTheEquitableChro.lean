/-!
Open Problem TC1302 (`arXiv:2608.14517v1`, Section 3, p. 5):
Does there exist an absolute constant `C > 0` such that every connected block graph `G`
satisfies `chi_=(G) <= C * L(G)`, where `chi_=(G)` is the equitable chromatic number of `G`
and `L(G) = max(omega(G), ceil((|V(G)| + 1) / (alpha_min(G) + 1)))`?

Primary Source:
- Juho Lauri,
  "A disproof of a gap-one conjecture for the equitable chromatic number of block graphs",
  arXiv:2608.14517v1 [math.CO], Aug 14, 2026, Sections 1 and 3.
-/

namespace DriveCurated.Batch261.TC1302

-- =========================================================================
-- Finite Simple Graphs & Prefix-Free Vertex Enumeration
-- =========================================================================

abbrev Graph (n : Nat) : Type := Fin n → Fin n → Bool

def Simple {n : Nat} (G : Graph n) : Prop :=
  (∀ v : Fin n, G v v = false) ∧ ∀ u v : Fin n, G u v = G v u

def mapFinRangeAux {n : Nat} {α : Type} (f : Fin n → α) : (k : Nat) → k ≤ n → List α
  | 0, _ => []
  | k + 1, hk =>
      mapFinRangeAux f k (Nat.le_of_lt hk) ++ [f ⟨k, hk⟩]

def listOfFin {n : Nat} {α : Type} (f : Fin n → α) : List α :=
  mapFinRangeAux f n (Nat.le_refl n)

-- =========================================================================
-- Equitable Coloring & Block Graphs
-- =========================================================================

/-- Proper `k`-vertex coloring of a simple graph `G` on `n` vertices. -/
def IsProperKColoring {n : Nat} (G : Graph n) (k : Nat) (col : Fin n → Fin k) : Prop :=
  ∀ u v : Fin n, G u v = true → col u ≠ col v

/-- Size of color class `c` under coloring `col`. -/
def colorClassSize {n k : Nat} (col : Fin n → Fin k) (c : Fin k) : Nat :=
  ((listOfFin (fun v : Fin n => v)).filter fun v => decide (col v = c)).length

/-- Equitable `q`-coloring: proper `q`-coloring (`q >= 1`) in which color class sizes
    differ by at most `1`. -/
def IsEquitablyKColorable {n : Nat} (G : Graph n) (q : Nat) : Prop :=
  q ≥ 1 ∧
  ∃ col : Fin n → Fin q,
    IsProperKColoring G q col ∧
    ∀ c1 c2 : Fin q, colorClassSize col c1 ≤ colorClassSize col c2 + 1

/-- Connectivity via existence of a walk between any two vertices. -/
def Reachable {n : Nat} (G : Graph n) (u v : Fin n) : Prop :=
  ∃ walk : List (Fin n),
    walk.head? = some u ∧ walk.getLast? = some v ∧
    ∀ i : Nat, i + 1 < walk.length →
      match walk[i]?, walk[i + 1]? with
      | some a, some b => G a b = true
      | _, _ => False

/-- Induced cycle of length at least `4` (chordality obstruction). -/
def HasInducedCycleGe4 {n : Nat} (G : Graph n) : Prop :=
  ∃ (L : Nat) (_ : L ≥ 4) (cyc : List (Fin n)) (_ : cyc.length = L),
    cyc.Nodup ∧
    ∀ i j : Nat, (hi : i < cyc.length) → (hj : j < cyc.length) → i ≠ j →
      (G (cyc[i]'hi) (cyc[j]'hj) = true ↔
        (i + 1) % cyc.length = j ∨ (j + 1) % cyc.length = i)

/-- Induced diamond `K_4 - e` (block graph obstruction in chordal graphs). -/
def HasInducedDiamond {n : Nat} (G : Graph n) : Prop :=
  ∃ a b c d : Fin n,
    a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
    G a b = true ∧ G a c = true ∧ G a d = true ∧
    G b c = true ∧ G c d = true ∧ G b d = false

/-- A finite simple graph is a connected block graph iff it is connected, chordal,
    and diamond-free. -/
def IsConnectedBlockGraph {n : Nat} (G : Graph n) : Prop :=
  Simple G ∧
  (∀ u v : Fin n, Reachable G u v) ∧
  ¬ HasInducedCycleGe4 G ∧
  ¬ HasInducedDiamond G

def IsCliqueList {n : Nat} (G : Graph n) (S : List (Fin n)) : Prop :=
  S.Nodup ∧ ∀ u ∈ S, ∀ v ∈ S, u ≠ v → G u v = true

def IsIndepList {n : Nat} (G : Graph n) (S : List (Fin n)) : Prop :=
  S.Nodup ∧ ∀ u ∈ S, ∀ v ∈ S, G u v = false

/-- Exact characterization of `L(G) = max(omega(G), ceil((n + 1) / (alpha_min(G) + 1)))`. -/
def IsEquitableLowerBound {n : Nat} (G : Graph n) (L : Nat) : Prop :=
  (∀ S : List (Fin n), IsCliqueList G S → S.length ≤ L) ∧
  (∀ v : Fin n, ∀ a : Nat,
    (∀ I : List (Fin n), IsIndepList G I → v ∈ I → I.length ≤ a) →
    n + 1 ≤ L * (a + 1)) ∧
  ((∃ S : List (Fin n), IsCliqueList G S ∧ S.length = L) ∨
   (∃ (v : Fin n) (a : Nat),
      (∃ I : List (Fin n), IsIndepList G I ∧ v ∈ I ∧ I.length = a) ∧
      (∀ I : List (Fin n), IsIndepList G I → v ∈ I → I.length ≤ a) ∧
      L * (a + 1) < n + 1 + (a + 1)))

/-- TC1302 (Open Problem, Lauri, Aug 2026):
    Does there exist a constant `C >= 1` such that every connected block graph `G`
    satisfies `chi_=(G) <= C * L(G)`? -/
def TC1302_BlockGraphEquitableChromaticMultiplicativeBound : Prop :=
  ∃ C : Nat, C ≥ 1 ∧
    ∀ (n L : Nat) (G : Graph n),
      n ≥ 1 → IsConnectedBlockGraph G → IsEquitableLowerBound G L →
      ∃ q : Nat, q ≤ C * L ∧ IsEquitablyKColorable G q

-- =========================================================================
-- Sanity Witness: `K_2` (Connected Block Graph Equitably 2-Colorable)
-- =========================================================================

def tc1302Edge : Graph 2 := fun u v => decide (u ≠ v)

theorem tc1302_sanity_witness :
    IsConnectedBlockGraph tc1302Edge ∧ IsEquitablyKColorable tc1302Edge 2 := by
  refine ⟨⟨⟨fun v => by dsimp [tc1302Edge]; exact decide_eq_false (fun h => h rfl),
    fun u v => by
      dsimp [tc1302Edge]
      by_cases huv : u = v
      · subst huv
        rw [decide_eq_false (fun h => h rfl)]
      · have hvu : v ≠ u := fun h => huv h.symm
        rw [decide_eq_true huv, decide_eq_true hvu]⟩, ?_, ?_, ?_⟩, ?_⟩
  · intro u v
    by_cases huv : u = v
    · subst huv
      refine ⟨[u], rfl, rfl, fun i hi => ?_⟩
      dsimp [List.length] at hi
      omega
    · refine ⟨[u, v], rfl, rfl, fun i hi => ?_⟩
      cases i with
      | zero =>
        dsimp [tc1302Edge]
        exact decide_eq_true huv
      | succ j =>
        dsimp [List.length] at hi
        omega
  · intro hcyc
    rcases hcyc with ⟨L, hL, cyc, hlen, hnodup, _⟩
    match cyc with
    | [] => simp [List.length] at hlen; omega
    | [_] => simp [List.length] at hlen; omega
    | [_, _] => simp [List.length] at hlen; omega
    | a :: b :: c :: _ =>
      have hna := (List.nodup_cons.mp hnodup).1
      have hnb := (List.nodup_cons.mp (List.nodup_cons.mp hnodup).2).1
      have hab : a.val ≠ b.val := fun h => hna (by rw [Fin.ext h]; exact List.Mem.head _)
      have hac : a.val ≠ c.val := fun h => hna (by rw [Fin.ext h]; exact List.Mem.tail _ (List.Mem.head _))
      have hbc : b.val ≠ c.val := fun h => hnb (by rw [Fin.ext h]; exact List.Mem.head _)
      have ha := a.isLt
      have hb := b.isLt
      have hc := c.isLt
      omega
  · intro hdiam
    rcases hdiam with ⟨a, b, c, _d, hab, hac, _, hbc, _, _, _⟩
    have ha := a.isLt
    have hb := b.isLt
    have hc := c.isLt
    have h01 : a.val ≠ b.val := fun h => hab (Fin.ext h)
    have h02 : a.val ≠ c.val := fun h => hac (Fin.ext h)
    have h12 : b.val ≠ c.val := fun h => hbc (Fin.ext h)
    omega
  · refine ⟨by decide, fun v => v, ?_, ?_⟩
    · intro u v huv heq
      dsimp only at heq
      dsimp only [tc1302Edge] at huv
      rw [heq, decide_eq_false (fun h => h rfl)] at huv
      cases huv
    · intro c1 c2
      have hc1 : c1 = ⟨0, Nat.zero_lt_succ 1⟩ ∨ c1 = ⟨1, Nat.succ_lt_succ Nat.zero_lt_one⟩ := by
        rcases c1 with ⟨v, hv⟩
        have h : v = 0 ∨ v = 1 := by omega
        rcases h with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr rfl
      have hc2 : c2 = ⟨0, Nat.zero_lt_succ 1⟩ ∨ c2 = ⟨1, Nat.succ_lt_succ Nat.zero_lt_one⟩ := by
        rcases c2 with ⟨v, hv⟩
        have h : v = 0 ∨ v = 1 := by omega
        rcases h with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr rfl
      rcases hc1 with rfl | rfl <;> rcases hc2 with rfl | rfl <;> decide

end DriveCurated.Batch261.TC1302
