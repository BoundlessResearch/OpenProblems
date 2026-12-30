/-!
Open Problem TC1295 (`arXiv:2112.01910v2`, Section 5.1 Open Problem 1 & Abstract):
Does there exist a class of graphs `G` such that every `G` on `n` vertices in
the class has upper directed location-domination number `Gamma_LD^(->)(G)`
logarithmic in `n` (`O(log n)`)?

Primary Source:
- Nicolas Bousquet, Quentin Deschamps, Tuomo Lehtilä, and Aline Parreau,
  "Locating-dominating sets: from graphs to oriented graphs",
  arXiv:2112.01910v2 [math.CO], Jun 2022 (Discrete Mathematics 346(1), 2023),
  Abstract and Section 5.1 (Problem 1).
-/

namespace DriveCurated.Batch259.TC1295

abbrev Graph (n : Nat) := Fin n → Fin n → Bool

def Simple {n : Nat} (G : Graph n) : Prop :=
  (∀ v : Fin n, G v v = false) ∧ (∀ u v : Fin n, G u v = G v u)

/-- An orientation `D` of a simple undirected graph `G`: for every edge `G u v = true`,
    exactly one of `D u v` or `D v u` holds; non-edges have `D u v = false`. -/
def IsOrientation {n : Nat} (G : Graph n) (D : Graph n) : Prop :=
  (∀ v : Fin n, D v v = false) ∧
  (∀ u v : Fin n, G u v = true → (D u v = true ∧ D v u = false) ∨ (D u v = false ∧ D v u = true)) ∧
  (∀ u v : Fin n, G u v = false → D u v = false)

/-- A locating-dominating set `S` in an oriented graph `D`:
    every vertex `w` outside `S` has at least one in-neighbor in `S`, and distinct
    vertices `u != v` outside `S` have distinct in-neighborhoods in `S`. -/
def IsDirLocatingDominating {n : Nat} (D : Graph n) (S : Fin n → Bool) : Prop :=
  (∀ w : Fin n, S w = false → ∃ s : Fin n, S s = true ∧ D s w = true) ∧
  (∀ u v : Fin n, S u = false → S v = false → u ≠ v →
    ∃ s : Fin n, S s = true ∧ D s u ≠ D s v)

def countSelected {n : Nat} (S : Fin n → Bool) : Nat → Nat
  | 0 => 0
  | k + 1 =>
    (if h : k < n then (if S ⟨k, h⟩ then 1 else 0) else 0) + countSelected S k

def subsetSize {n : Nat} (S : Fin n → Bool) : Nat :=
  countSelected S n

/-- Upper directed location-domination number `Gamma_LD^(->)(G) <= B`:
    for every orientation `D` of `G`, there exists a locating-dominating set `S`
    of `D` with `|S| <= B`. -/
def UpperDirLDLe {n : Nat} (G : Graph n) (B : Nat) : Prop :=
  ∀ D : Graph n, IsOrientation G D →
    ∃ S : Fin n → Bool, IsDirLocatingDominating D S ∧ subsetSize S ≤ B

/-- TC1295 (Open Problem, Bousquet, Deschamps, Lehtilä & Parreau 2022, Problem 1):
    Does there exist a constant `C > 0` and an infinite family of arbitrarily large
    simple graphs `G` on `n` vertices with `Gamma_LD^(->)(G) <= C * (log2 n + 1)`? -/
def TC1295_LogarithmicUpperDirLDExists : Prop :=
  ∃ C : Nat, C > 0 ∧
    ∀ N : Nat, ∃ (n : Nat) (G : Graph n),
      n ≥ N ∧ Simple G ∧ UpperDirLDLe G (C * (Nat.log2 n + 1))

-- =========================================================================
-- Sanity Witness: Oriented `C_3`
-- =========================================================================

def tc1295Cycle3 : Graph 3 :=
  fun u v => decide (u.val ≠ v.val)

def tc1295DirCycle3 : Graph 3 :=
  fun u v => decide ((u.val + 1) % 3 = v.val)

theorem tc1295_sanity_witness :
    Simple tc1295Cycle3 ∧
    IsOrientation tc1295Cycle3 tc1295DirCycle3 ∧
    IsDirLocatingDominating tc1295DirCycle3 (fun v => decide (v.val ≠ 2)) := by
  refine ⟨?_, ?_, ?_⟩
  · constructor
    · intro v
      rcases v with ⟨vv, hv⟩
      have h : vv = 0 ∨ vv = 1 ∨ vv = 2 := by omega
      rcases h with rfl | rfl | rfl <;> rfl
    · intro u v
      rcases u with ⟨uv, hu⟩; rcases v with ⟨vv, hv⟩
      have h : (uv = 0 ∨ uv = 1 ∨ uv = 2) ∧ (vv = 0 ∨ vv = 1 ∨ vv = 2) := by omega
      rcases h with ⟨rfl | rfl | rfl, rfl | rfl | rfl⟩ <;> rfl
  · refine ⟨?_, ?_, ?_⟩
    · intro v
      rcases v with ⟨vv, hv⟩
      have h : vv = 0 ∨ vv = 1 ∨ vv = 2 := by omega
      rcases h with rfl | rfl | rfl <;> simp [tc1295DirCycle3]
    · intro u v huv
      rcases u with ⟨uv, hu⟩; rcases v with ⟨vv, hv⟩
      have h : (uv = 0 ∨ uv = 1 ∨ uv = 2) ∧ (vv = 0 ∨ vv = 1 ∨ vv = 2) := by omega
      rcases h with ⟨rfl | rfl | rfl, rfl | rfl | rfl⟩ <;>
        simp [tc1295Cycle3, tc1295DirCycle3] at huv ⊢
    · intro u v huv
      rcases u with ⟨uv, hu⟩; rcases v with ⟨vv, hv⟩
      have h : (uv = 0 ∨ uv = 1 ∨ uv = 2) ∧ (vv = 0 ∨ vv = 1 ∨ vv = 2) := by omega
      rcases h with ⟨rfl | rfl | rfl, rfl | rfl | rfl⟩ <;>
        simp [tc1295Cycle3, tc1295DirCycle3] at huv ⊢
  · constructor
    · intro w hw
      rcases w with ⟨wv, hwl⟩
      have h : wv = 0 ∨ wv = 1 ∨ wv = 2 := by omega
      rcases h with rfl | rfl | rfl
      · cases hw
      · cases hw
      · exact ⟨⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 1)⟩, rfl, rfl⟩
    · intro u v hu hv huv
      rcases u with ⟨uv, hul⟩; rcases v with ⟨vv, hvl⟩
      have h : (uv = 0 ∨ uv = 1 ∨ uv = 2) ∧ (vv = 0 ∨ vv = 1 ∨ vv = 2) := by omega
      rcases h with ⟨rfl | rfl | rfl, rfl | rfl | rfl⟩
      · cases hu
      · cases hu
      · cases hu
      · cases hu
      · cases hu
      · cases hu
      · cases hv
      · cases hv
      · exact False.elim (huv rfl)

end DriveCurated.Batch259.TC1295
