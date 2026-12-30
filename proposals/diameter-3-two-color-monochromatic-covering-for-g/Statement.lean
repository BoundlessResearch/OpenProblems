/-!
Open Problem FM655 (`arXiv:2505.02564v1`, Abstract & Section 5, Problem 1):
Can the vertices of every 2-edge-colored graph `G` with independence number
`alpha(G) = 2` be covered by the vertices of two monochromatic subgraphs each
of diameter at most `3` (strengthening the `(4,4)`-cover bound)?

Primary Source:
- András Gyárfás and Gábor N. Sárközy,
  "Bounded diameter variations of Ryser's conjecture",
  arXiv:2505.02564v1 [math.CO], May 5, 2025, Abstract, Theorem 2.1, and Section 5.
-/

namespace DriveCurated.Batch229.FM655

abbrev Graph (n : Nat) := Fin n → Fin n → Bool

/-- `G` is a finite simple undirected graph on `Fin n`. -/
def Simple {n : Nat} (G : Graph n) : Prop :=
  (∀ v : Fin n, G v v = false) ∧ (∀ u v : Fin n, G u v = G v u)

/-- `c` assigns a symmetric color (`false` or `true`) to every unordered pair. -/
def SymColor {n : Nat} (c : Graph n) : Prop :=
  ∀ u v : Fin n, c u v = c v u

/-- `G` has independence number at most `2` (`alpha(G) <= 2`):
    every triple of distinct vertices contains at least one edge. -/
def HasIndependenceNumberLeTwo {n : Nat} (G : Graph n) : Prop :=
  ∀ u v w : Fin n, u ≠ v → u ≠ w → v ≠ w →
    G u v = true ∨ G u w = true ∨ G v w = true

/-- Distance at most `3` between `u` and `v` in the color-`col` subgraph
    induced by vertex subset `S`. -/
def MonochromaticDistLeThree {n : Nat} (G c : Graph n)
    (S : Fin n → Bool) (col : Bool) (u v : Fin n) : Prop :=
  u = v ∨
  (G u v = true ∧ c u v = col) ∨
  (∃ w : Fin n, S w = true ∧
    G u w = true ∧ c u w = col ∧ G w v = true ∧ c w v = col) ∨
  (∃ w1 w2 : Fin n, S w1 = true ∧ S w2 = true ∧
    G u w1 = true ∧ c u w1 = col ∧
    G w1 w2 = true ∧ c w1 w2 = col ∧
    G w2 v = true ∧ c w2 v = col)

/-- Open Problem FM655 (Gyárfás & Sárközy, `arXiv:2505.02564v1`):
    In every 2-edge-coloring of a nonempty simple graph `G` with `alpha(G) <= 2`
    (equivalently `alpha(G) = 2`, since `alpha(G) = 1` is settled by diameter 3),
    can `V(G)` be covered by two monochromatic subgraphs of diameter at most `3`? -/
def FM655_RyserDiameterThreeAlphaTwo : Prop :=
  ∀ (n : Nat), n ≥ 1 →
    ∀ (G c : Graph n), Simple G → SymColor c → HasIndependenceNumberLeTwo G →
      ∃ (S1 S2 : Fin n → Bool) (col1 col2 : Bool),
        (∀ v : Fin n, S1 v = true ∨ S2 v = true) ∧
        (∀ u v : Fin n, S1 u = true → S1 v = true →
          MonochromaticDistLeThree G c S1 col1 u v) ∧
        (∀ u v : Fin n, S2 u = true → S2 v = true →
          MonochromaticDistLeThree G c S2 col2 u v)

-- =========================================================================
-- Sanity Witness: 2-Colored 5-Cycle `C_5` (`alpha(C_5) = 2`) with `(3, 0)`-Cover
-- =========================================================================

def all5 (P : Fin 5 → Bool) : Bool :=
  P 0 && P 1 && P 2 && P 3 && P 4

theorem all5_spec (P : Fin 5 → Bool) (h : all5 P = true) (x : Fin 5) : P x = true := by
  have h0 : P 0 = true := by
    cases c0 : P 0
    · dsimp [all5] at h; rw [c0] at h; cases h
    · rfl
  have h1 : P 1 = true := by
    cases c1 : P 1
    · dsimp [all5] at h; rw [h0, c1] at h; cases h
    · rfl
  have h2 : P 2 = true := by
    cases c2 : P 2
    · dsimp [all5] at h; rw [h0, h1, c2] at h; cases h
    · rfl
  have h3 : P 3 = true := by
    cases c3 : P 3
    · dsimp [all5] at h; rw [h0, h1, h2, c3] at h; cases h
    · rfl
  have h4 : P 4 = true := by
    cases c4 : P 4
    · dsimp [all5] at h; rw [h0, h1, h2, h3, c4] at h; cases h
    · rfl
  rcases x with ⟨xv, hx⟩
  have hx5 : xv = 0 ∨ xv = 1 ∨ xv = 2 ∨ xv = 3 ∨ xv = 4 := by omega
  rcases hx5 with rfl | rfl | rfl | rfl | rfl
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4

def c5Graph : Graph 5 :=
  fun u v => decide ((u.val + 1) % 5 = v.val ∨ (v.val + 1) % 5 = u.val)

def c5Col : Graph 5 :=
  fun u v => decide ((u.val = 0 ∧ v.val = 4) ∨ (u.val = 4 ∧ v.val = 0))

def c5S1 : Fin 5 → Bool :=
  fun v => decide (v.val ≠ 4)

def c5S2 : Fin 5 → Bool :=
  fun v => decide (v.val = 4)

theorem fm655_sanity_witness :
    Simple c5Graph ∧
    SymColor c5Col ∧
    HasIndependenceNumberLeTwo c5Graph ∧
    (∀ v : Fin 5, c5S1 v = true ∨ c5S2 v = true) ∧
    (∀ u v : Fin 5, c5S1 u = true → c5S1 v = true →
      MonochromaticDistLeThree c5Graph c5Col c5S1 false u v) ∧
    (∀ u v : Fin 5, c5S2 u = true → c5S2 v = true →
      MonochromaticDistLeThree c5Graph c5Col c5S2 true u v) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · constructor
    · intro v
      rcases v with ⟨vv, hv⟩
      have h : vv = 0 ∨ vv = 1 ∨ vv = 2 ∨ vv = 3 ∨ vv = 4 := by omega
      rcases h with rfl | rfl | rfl | rfl | rfl <;> simp [c5Graph]
    · intro u v
      rcases u with ⟨uv, hu⟩; rcases v with ⟨vv, hv⟩
      have h : (uv = 0 ∨ uv = 1 ∨ uv = 2 ∨ uv = 3 ∨ uv = 4) ∧
               (vv = 0 ∨ vv = 1 ∨ vv = 2 ∨ vv = 3 ∨ vv = 4) := by omega
      rcases h with ⟨rfl | rfl | rfl | rfl | rfl, rfl | rfl | rfl | rfl | rfl⟩ <;> simp [c5Graph]
  · intro u v
    rcases u with ⟨uv, hu⟩; rcases v with ⟨vv, hv⟩
    have h : (uv = 0 ∨ uv = 1 ∨ uv = 2 ∨ uv = 3 ∨ uv = 4) ∧
             (vv = 0 ∨ vv = 1 ∨ vv = 2 ∨ vv = 3 ∨ vv = 4) := by omega
    rcases h with ⟨rfl | rfl | rfl | rfl | rfl, rfl | rfl | rfl | rfl | rfl⟩ <;> rfl
  · intro u v w huv huw hvw
    have hb : all5 (fun a => all5 (fun b => all5 (fun c =>
        decide (a.val = b.val) || decide (a.val = c.val) || decide (b.val = c.val) ||
        c5Graph a b || c5Graph a c || c5Graph b c))) = true := rfl
    have h1 : all5 (fun b => all5 (fun c =>
        decide (u.val = b.val) || decide (u.val = c.val) || decide (b.val = c.val) ||
        c5Graph u b || c5Graph u c || c5Graph b c)) = true := all5_spec _ hb u
    have h2 : all5 (fun c =>
        decide (u.val = v.val) || decide (u.val = c.val) || decide (v.val = c.val) ||
        c5Graph u v || c5Graph u c || c5Graph v c) = true := all5_spec _ h1 v
    have h3 : (decide (u.val = v.val) || decide (u.val = w.val) || decide (v.val = w.val) ||
        c5Graph u v || c5Graph u w || c5Graph v w) = true := all5_spec _ h2 w
    have huv' : u.val ≠ v.val := fun h => huv (Fin.ext h)
    have huw' : u.val ≠ w.val := fun h => huw (Fin.ext h)
    have hvw' : v.val ≠ w.val := fun h => hvw (Fin.ext h)
    cases hcab : c5Graph u v
    · cases hcac : c5Graph u w
      · cases hcbc : c5Graph v w
        · exfalso
          have duv : decide (u.val = v.val) = false := decide_eq_false huv'
          have duw : decide (u.val = w.val) = false := decide_eq_false huw'
          have dvw : decide (v.val = w.val) = false := decide_eq_false hvw'
          rw [duv, duw, dvw, hcab, hcac, hcbc] at h3
          cases h3
        · exact Or.inr (Or.inr rfl)
      · exact Or.inr (Or.inl rfl)
    · exact Or.inl rfl
  · intro v
    rcases v with ⟨vv, hv⟩
    have h : vv = 0 ∨ vv = 1 ∨ vv = 2 ∨ vv = 3 ∨ vv = 4 := by omega
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inl rfl
    · exact Or.inl rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  · intro u v hu hv
    rcases u with ⟨uv, huLt⟩; rcases v with ⟨vv, hvLt⟩
    have h : (uv = 0 ∨ uv = 1 ∨ uv = 2 ∨ uv = 3 ∨ uv = 4) ∧
             (vv = 0 ∨ vv = 1 ∨ vv = 2 ∨ vv = 3 ∨ vv = 4) := by omega
    rcases h with ⟨rfl | rfl | rfl | rfl | rfl, rfl | rfl | rfl | rfl | rfl⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 3)⟩, rfl, rfl, rfl, rfl, rfl⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 3)⟩,
        ⟨2, Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 2))⟩,
        rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩))
    · cases hv
    · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    · exact Or.inl rfl
    · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨⟨2, Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 2))⟩, rfl, rfl, rfl, rfl, rfl⟩))
    · cases hv
    · exact Or.inr (Or.inr (Or.inl ⟨⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 3)⟩, rfl, rfl, rfl, rfl, rfl⟩))
    · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    · exact Or.inl rfl
    · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    · cases hv
    · exact Or.inr (Or.inr (Or.inr ⟨⟨2, Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 2))⟩,
        ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 3)⟩,
        rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩))
    · exact Or.inr (Or.inr (Or.inl ⟨⟨2, Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 2))⟩, rfl, rfl, rfl, rfl, rfl⟩))
    · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    · exact Or.inl rfl
    · cases hv
    · cases hu
    · cases hu
    · cases hu
    · cases hu
    · cases hu
  · intro u v hu hv
    rcases u with ⟨uv, huLt⟩; rcases v with ⟨vv, hvLt⟩
    have h : (uv = 0 ∨ uv = 1 ∨ uv = 2 ∨ uv = 3 ∨ uv = 4) ∧
             (vv = 0 ∨ vv = 1 ∨ vv = 2 ∨ vv = 3 ∨ vv = 4) := by omega
    rcases h with ⟨rfl | rfl | rfl | rfl | rfl, rfl | rfl | rfl | rfl | rfl⟩ <;>
      simp [c5S2] at hu hv <;>
      exact Or.inl rfl

end DriveCurated.Batch229.FM655
