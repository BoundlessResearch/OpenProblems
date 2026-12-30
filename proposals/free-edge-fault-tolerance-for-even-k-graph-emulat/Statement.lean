/-!
# TC1207: Free Edge-Fault Tolerance for Even-k Graph Emulators

Primary source:
  Greg Bodwin, Michael Dinitz, and Yasamin Nazari,
  "Epic Fail: Emulators can tolerate polynomially many edge faults for free",
  ITCS 2023 (LIPIcs 251, 20:1-20:24) / arXiv:2209.03675v2 [cs.DS] (November 2022),
  Section 1.1-1.2, Definitions 2 and 4, and Open Question 1.8.
  URL: https://arxiv.org/abs/2209.03675

Verbatim open quote (arXiv:2209.03675v2, `eft_emulators.tex` L278-280):
  "Is there any even constant k >= 4 and constant c > 0 such that, for every n-node
   graph and parameter f = O(n^c), there is an f-EFT (2k-1)-emulator H satisfying
   |E(H)| = O(n^{1+1/k})?"
Immediately following sentence (`eft_emulators.tex` L281):
  "Our current arguments do not confer any advantage for even k, relative to the size
   bounds inherited from EFT spanners and VFT emulators."

Formalization notes:
  - Self-contained formalization in core Lean 4 (no local batch imports).
  - Upgraded from Batch 237 `Domain6_TheoryCS.lean` to positive integer edge-weighted
    simple graphs `WeightedGraphN n` (`weight u v ≥ 1` on edges), matching Definitions 2
    and 4 (`G = (V, E, w)`) and Algorithm 1 of `arXiv:2209.03675v2` while subsuming
    unweighted graphs (`weight ≡ 1`).
  - Sanity witness uses the non-empty 2-vertex edge graph `K_2` (`H.edgeCount = 1`)
    rather than an empty graph.
-/

namespace DriveCurated.Batch237.TC1207

/-- An undirected simple graph on `n` vertices with positive integer edge weights. -/
structure WeightedGraphN (n : Nat) where
  adj : Fin n → Fin n → Bool
  symm : ∀ u v, adj u v = adj v u
  irrefl : ∀ u, adj u u = false
  weight : Fin n → Fin n → Nat
  weight_pos : ∀ u v, adj u v = true → weight u v ≥ 1
  weight_symm : ∀ u v, weight u v = weight v u

/-- Unweighted simple graph `H = (V, E')` representing emulator edge topology. -/
structure SimpleGraphN (n : Nat) where
  adj : Fin n → Fin n → Bool
  symm : ∀ u v, adj u v = adj v u
  irrefl : ∀ u, adj u u = false

/-- Edge count `|E(H)|` (unordered pairs `{u, v}` with `u < v`). -/
def SimpleGraphN.edgeCount {n : Nat} (H : SimpleGraphN n) : Nat :=
  ((List.finRange n).flatMap (fun u =>
    (List.finRange n).filter (fun v => u.val < v.val && H.adj u v))).length

/-- A walk of total weight `d` in `G \ F` avoiding faulty edges `F`. -/
inductive WalkAvoid {n : Nat} (G : WeightedGraphN n) (F : Fin n → Fin n → Bool) :
    Fin n → Fin n → Nat → Prop where
  | refl (u : Fin n) : WalkAvoid G F u u 0
  | step {u v w : Fin n} {d : Nat} :
      G.adj u v = true →
      F u v = false →
      F v u = false →
      WalkAvoid G F v w d →
      WalkAvoid G F u w (G.weight u v + d)

/-- Shortest-path distance `dist_{G \ F}(u, v) = d`. -/
def IsDistIn {n : Nat} (G : WeightedGraphN n) (F : Fin n → Fin n → Bool)
    (u v : Fin n) (d : Nat) : Prop :=
  WalkAvoid G F u v d ∧ ∀ d', WalkAvoid G F u v d' → d ≤ d'

/-- Weighted walk in `H^F`, where every edge `(u, v) ∈ E(H)` carries dynamic weight
`w_F(u, v) = dist_{G \ F}(u, v)` (Definition 4 of `arXiv:2209.03675v2`). -/
inductive EmulatorWalk {n : Nat} (G : WeightedGraphN n) (H : SimpleGraphN n)
    (F : Fin n → Fin n → Bool) : Fin n → Fin n → Nat → Prop where
  | refl (u : Fin n) : EmulatorWalk G H F u u 0
  | step {u v w : Fin n} {duv drest : Nat} :
      H.adj u v = true →
      IsDistIn G F u v duv →
      EmulatorWalk G H F v w drest →
      EmulatorWalk G H F u w (duv + drest)

/-- Number of unordered edges in fault set `F`. -/
def faultCount {n : Nat} (F : Fin n → Fin n → Bool) : Nat :=
  ((List.finRange n).flatMap (fun u =>
    (List.finRange n).filter (fun v => u.val < v.val && (F u v || F v u)))).length

/-- `H` is an `f`-EFT `t`-emulator of `G` when under every edge fault set `F` of size `≤ f`
and every connected pair `(u, v)` in `G \ F`, `dist_{H^F}(u, v) ≤ t · dist_{G \ F}(u, v)`.
(The lower bound `dist_{G \ F}(u, v) ≤ dist_{H^F}(u, v)` holds automatically by the triangle
inequality.) -/
def IsEFTEmulator {n : Nat} (G : WeightedGraphN n) (H : SimpleGraphN n) (f t : Nat) : Prop :=
  ∀ (F : Fin n → Fin n → Bool), faultCount F ≤ f →
    ∀ (u v : Fin n) (d : Nat), IsDistIn G F u v d →
      ∃ dH : Nat, EmulatorWalk G H F u v dH ∧ dH ≤ t * d

/-- TC1207 Open Question 1.8 (Bodwin, Dinitz, Nazari, `arXiv:2209.03675v2`):
Does there exist an even integer `k ≥ 4` and rational exponent `c = p / q > 0` such that
every `n`-node positive-weighted graph `G` admits an `f`-EFT `(2k - 1)`-emulator `H`
for `f = O(n^c)` with `|E(H)| = O(n^{1 + 1/k})`? -/
def EvenKFreeEFTEmulator : Prop :=
  ∃ (k p q C1 C2 : Nat),
    k ≥ 4 ∧ k % 2 = 0 ∧ p ≥ 1 ∧ q ≥ 1 ∧ C1 ≥ 1 ∧ C2 ≥ 1 ∧
    ∀ (n : Nat), n ≥ 1 → ∀ (G : WeightedGraphN n) (f : Nat),
      f ^ q ≤ C1 * n ^ p →
      ∃ H : SimpleGraphN n,
        IsEFTEmulator G H f (2 * k - 1) ∧ H.edgeCount ^ k ≤ C2 * n ^ (k + 1)

/-- Non-empty sanity witness for TC1207: the 2-vertex unit-weight edge `K_2`
is a `1`-EFT `3`-emulator of itself with `1` edge (`edgeCount = 1`). -/
theorem tc1207_sanity_witness :
    ∃ (G : WeightedGraphN 2) (H : SimpleGraphN 2),
      IsEFTEmulator G H 1 3 ∧ H.edgeCount = 1 := by
  let G : WeightedGraphN 2 :=
    { adj := fun u v => decide (u ≠ v)
      symm := fun u v => by cases u with | mk uv uh => cases v with | mk vv vh =>
        simp only [decide_eq_decide]; omega
      irrefl := fun u => by simp
      weight := fun _ _ => 1
      weight_pos := fun _ _ _ => by omega
      weight_symm := fun _ _ => rfl }
  let H : SimpleGraphN 2 :=
    { adj := fun u v => decide (u ≠ v)
      symm := fun u v => by cases u with | mk uv uh => cases v with | mk vv vh =>
        simp only [decide_eq_decide]; omega
      irrefl := fun u => by simp }
  refine ⟨G, H, ?_, ?_⟩
  · intro F _ u v d hd
    rcases hd with ⟨hwalk, hmin⟩
    rcases Decidable.em (u = v) with rfl | huv
    · have hd0 : d ≤ 0 := hmin 0 (WalkAvoid.refl u)
      have hdz : d = 0 := by omega
      subst hdz
      exact ⟨0, EmulatorWalk.refl u, by omega⟩
    · have hstep_ex : ∃ x, G.adj u x = true ∧ F u x = false ∧ F x u = false ∧
          ∃ d', d = G.weight u x + d' := by
        cases hwalk with
        | refl => exact absurd rfl huv
        | step hadj hF1 hF2 _ => exact ⟨_, hadj, hF1, hF2, _, rfl⟩
      rcases hstep_ex with ⟨x, hadj, hF1, hF2, d', rfl⟩
      have hx : x = v := by
        cases u with | mk uv uh => cases v with | mk vv vh => cases x with | mk xv xh =>
          simp only [G, decide_eq_true_eq, ne_eq, Fin.mk.injEq] at hadj huv ⊢
          omega
      subst x
      have hstep1 : WalkAvoid G F u v 1 :=
        WalkAvoid.step hadj hF1 hF2 (WalkAvoid.refl v)
      have hdle1 : G.weight u v + d' ≤ 1 := hmin 1 hstep1
      have hwt : G.weight u v = 1 := rfl
      have hd0' : d' = 0 := by omega
      subst hd0'
      have hdist1 : IsDistIn G F u v 1 :=
        ⟨hstep1, fun d'' hw => by have := hmin d'' hw; omega⟩
      have hadjH : H.adj u v = true := by simpa [G, H] using hadj
      refine ⟨1, ?_, by omega⟩
      exact EmulatorWalk.step hadjH hdist1 (EmulatorWalk.refl v)
  · decide

end DriveCurated.Batch237.TC1207
