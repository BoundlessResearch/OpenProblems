/-
Boundless Curated (literature): is there a single-pass insertion-only semi-streaming algorithm
achieving an `O(n^{1/2 - ε})`-coloring of 3-colorable graphs in adversarial streams?

Source (Sepehr Assadi, Janani Sundaresan and Helia Yazdanyar, "Coloring Graphs with Few Colors in
the Streaming Model", SODA 2026 / arXiv:2510.18177, Section 1.2, Open Problem 2):
"Is it possible to obtain an n^{1/2-ε}-coloring of 3-colorable graphs, for some constant ε > 0,
via semi-streaming algorithms in adversarial streams?"

What `Goal` states: there exist constants `ε > 0`, `C_col > 0`, and `C_space, e_space : Nat` such
that for every `n ≥ 2`, there is a randomized single-pass insertion-only streaming algorithm using
at most `C_space * n * (log₂(n + 2) + 1)^e_space` bits of memory (with free public randomness and
an oblivious adversary) that outputs a proper coloring of any 3-colorable `n`-vertex simple graph
using at most `C_col * n^{1/2 - ε}` colors with probability at least `2/3`.
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Card

namespace Boundless.Problems.Curated.SemiStreaming3Colorable

/-- A simple undirected graph on `Fin n`. -/
structure SimpleGraphFin (n : Nat) where
  adj : Fin n → Fin n → Prop
  symm : ∀ u v, adj u v → adj v u
  loopless : ∀ u, ¬ adj u u

/-- A proper `K`-coloring of `G`. -/
def IsProperColoring {n K : Nat} (G : SimpleGraphFin n) (c : Fin n → Fin K) : Prop :=
  ∀ u v, G.adj u v → c u ≠ c v

/-- An insertion-only edge stream presenting every edge of `G` (each as an ordered pair). -/
def IsInsertionStream {n : Nat} (G : SimpleGraphFin n) (s : List (Fin n × Fin n)) : Prop :=
  (∀ e ∈ s, G.adj e.1 e.2) ∧
  (∀ u v, G.adj u v → (u, v) ∈ s ∨ (v, u) ∈ s) ∧
  (∀ u v, (u, v) ∈ s → (v, u) ∉ s) ∧
  s.Nodup

/-- A randomized single-pass streaming algorithm on `n`-vertex graphs with `B` bits of memory,
    uniform public random seed in `Fin R`, and output in `Fin K`. -/
structure SemiStreamAlg (n B R K : Nat) where
  init : Fin R → Fin (2 ^ B)
  step : Fin R → Fin (2 ^ B) → Fin n × Fin n → Fin (2 ^ B)
  out : Fin R → Fin (2 ^ B) → Fin n → Fin K

/-- Final memory state after a single pass over stream `s` under random seed `r`. -/
def runAlg {n B R K : Nat} (alg : SemiStreamAlg n B R K) (r : Fin R)
    (s : List (Fin n × Fin n)) : Fin (2 ^ B) :=
  s.foldl (alg.step r) (alg.init r)

/-- **CS-E-STRM-0104 (Assadi, Sundaresan, Yazdanyar, SODA 2026, Open Problem 2)**:
    does there exist a single-pass insertion-only semi-streaming algorithm that properly
    `O(n^{1/2 - ε})`-colors every 3-colorable `n`-vertex graph with probability at least `2/3`? -/
def Goal : Prop :=
  open Classical in
  ∃ (ε : ℝ), 0 < ε ∧
  ∃ (C_space e_space : Nat) (C_col : ℝ), 0 < C_col ∧
  ∀ (n : Nat), n ≥ 2 →
    ∃ (B R K : Nat) (alg : SemiStreamAlg n B R K),
      R ≥ 1 ∧
      B ≤ C_space * n * (Nat.log 2 (n + 2) + 1) ^ e_space ∧
      (K : ℝ) ≤ C_col * (n : ℝ) ^ ((1 / 2 : ℝ) - ε) ∧
      ∀ (G : SimpleGraphFin n),
        (∃ c : Fin n → Fin 3, IsProperColoring G c) →
        ∀ (s : List (Fin n × Fin n)), IsInsertionStream G s →
          3 * ((Finset.univ.filter fun r : Fin R =>
            IsProperColoring G (alg.out r (runAlg alg r s))).card) ≥ 2 * R

end Boundless.Problems.Curated.SemiStreaming3Colorable
