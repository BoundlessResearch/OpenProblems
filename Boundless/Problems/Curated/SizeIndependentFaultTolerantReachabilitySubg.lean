/-!
# TC1383: Size-Independent Fault-Tolerant Reachability Subgraphs FTR(S, S) on P_alpha-Free Undirected Graphs

Source: William Lochet, Daniel Lokshtanov, Pranabendu Misra, Saket Saurabh,
Roohani Sharma, and Meirav Zehavi, "Fault Tolerant Subgraphs with Applications in
Kernelization", 11th Innovations in Theoretical Computer Science Conference (ITCS 2020),
LIPIcs Vol. 151, Article 47, pp. 47:1-47:22, Section 5, Question 2 (p. 47:20).

Open problem (Question 2): Does `FTR(S, S)` have a subgraph of size independent of `n`
when the input graph is undirected and has no induced `P_alpha`, for some fixed positive
integer `alpha`?
-/

namespace Boundless.Problems.Curated.TC1383

/-- Adjacency matrix on `n` vertices. -/
abbrev Graph (n : Nat) := Fin n → Fin n → Bool

/-- Simple undirected graph: loopless and symmetric. -/
def Simple {n : Nat} (G : Graph n) : Prop :=
  (∀ v, G v v = false) ∧ ∀ u v, G u v = G v u

/-- A graph `G` has an induced path `P_alpha` (on `alpha` vertices) if there is an injective
    sequence of `alpha` vertices where consecutive vertices are adjacent and non-consecutive are not. -/
def HasInducedPath {n : Nat} (G : Graph n) (alpha : Nat) : Prop :=
  ∃ seq : Fin alpha → Fin n,
    (∀ i j : Fin alpha, i ≠ j → seq i ≠ seq j) ∧
    (∀ i j : Fin alpha,
      G (seq i) (seq j) = true ↔ (i.val + 1 = j.val ∨ j.val + 1 = i.val))

/-- Undirected reachability from `u` to `v` in `G` after deleting the edge set `F`. -/
inductive ReachAvoidingEdges {n : Nat} (G F : Graph n) : Fin n → Fin n → Prop where
  | refl : ∀ u, ReachAvoidingEdges G F u u
  | step : ∀ u v w, G u v = true → F u v = false →
      ReachAvoidingEdges G F v w → ReachAvoidingEdges G F u w

/-- Number of vertices in a Boolean subset `S : Fin n → Bool`. -/
def vertCard {n : Nat} (S : Fin n → Bool) : Nat :=
  ((List.finRange n).filter S).length

/-- Number of undirected edges (counted as ordered pairs `u < v`) in a graph `H`. -/
def edgeCount {n : Nat} (H : Graph n) : Nat :=
  ((List.finRange n).flatMap (fun u =>
    (List.finRange n).filter (fun v => decide (u.val < v.val) && H u v))).length

/-- `H` is a `k`-edge-fault-tolerant reachability subgraph `FTR(S, S)` of `G`. -/
def IsEdgeFTRSubgraph {n : Nat} (G H : Graph n) (S : Fin n → Bool) (k : Nat) : Prop :=
  (∀ u v, H u v = true → G u v = true) ∧
  Simple H ∧
  ∀ (F : Graph n), Simple F → edgeCount F ≤ k →
    ∀ u v : Fin n, S u = true → S v = true →
      (ReachAvoidingEdges G F u v → ReachAvoidingEdges H F u v)

/--
**TC1383 (Lochet, Lokshtanov, Misra, Saurabh, Sharma, Zehavi, ITCS 2020, Question 2)**:
For every fixed positive integer `alpha >= 1`, does `FTR(S, S)` have a subgraph `H`
of edge count bounded by a function `f(k, |S|)` independent of `n` whenever the input
undirected simple graph `G` has no induced path `P_alpha`?
-/
def tc1383_ftr_size_independent_p_alpha_free : Prop :=
  ∀ alpha : Nat, alpha ≥ 1 →
    ∃ f : Nat → Nat → Nat,
      ∀ (n k : Nat) (G : Graph n) (S : Fin n → Bool),
        Simple G →
        ¬ HasInducedPath G alpha →
        ∃ H : Graph n, IsEdgeFTRSubgraph G H S k ∧ edgeCount H ≤ f k (vertCard S)

/-- Sanity witness: on the 2-vertex complete graph `K_2`, `K_2` is `P_3`-free and is its own edge-FTR subgraph with 1 edge. -/
theorem tc1383_sanity_witness :
    let K2 : Graph 2 := fun u v => decide (u ≠ v)
    Simple K2 ∧ ¬ HasInducedPath K2 3 ∧ IsEdgeFTRSubgraph K2 K2 (fun _ => true) 1 ∧ edgeCount K2 = 1 := by
  let K2 : Graph 2 := fun u v => decide (u ≠ v)
  refine ⟨?_, ?_, ?_, by decide⟩
  · refine ⟨fun v => by simp, fun u v => by by_cases h : u = v <;> simp [h, eq_comm]⟩
  · intro ⟨seq, hinj, _⟩
    have h0 : (seq ⟨0, by decide⟩).val < 2 := (seq ⟨0, by decide⟩).isLt
    have h1 : (seq ⟨1, by decide⟩).val < 2 := (seq ⟨1, by decide⟩).isLt
    have h2 : (seq ⟨2, by decide⟩).val < 2 := (seq ⟨2, by decide⟩).isLt
    have n01 : seq ⟨0, by decide⟩ ≠ seq ⟨1, by decide⟩ := hinj _ _ (by decide)
    have n02 : seq ⟨0, by decide⟩ ≠ seq ⟨2, by decide⟩ := hinj _ _ (by decide)
    have n12 : seq ⟨1, by decide⟩ ≠ seq ⟨2, by decide⟩ := hinj _ _ (by decide)
    have v01 : (seq ⟨0, by decide⟩).val ≠ (seq ⟨1, by decide⟩).val := fun h => n01 (Fin.ext h)
    have v02 : (seq ⟨0, by decide⟩).val ≠ (seq ⟨2, by decide⟩).val := fun h => n02 (Fin.ext h)
    have v12 : (seq ⟨1, by decide⟩).val ≠ (seq ⟨2, by decide⟩).val := fun h => n12 (Fin.ext h)
    omega
  · refine ⟨fun _ _ h => h, ⟨fun v => by simp, fun u v => by by_cases h : u = v <;> simp [h, eq_comm]⟩, ?_⟩
    intro _ _ _ _ _ _ _ hr
    exact hr

end Boundless.Problems.Curated.TC1383
