/-
Boundless Curated (literature; Curated Formal Open Problems (Drive), B143fm-FM482): is the capture
time of the localization game linear in the order of the graph for every connected graph?

Source: Natalie C. Behague, Anthony Bonato, Melissa A. Huggan, Trent G. Marbach and Brittany
Pittman, "The localization capture time of a graph" (arXiv:2105.09806, submitted 20 May 2021),
whose abstract reads: "We conjecture that the capture time is linear in the order of the graph, and
show that the conjecture holds for graph families such as trees and interval graphs."

The localization game is a pursuit-evasion game on a finite connected graph `G`: an invisible robber
occupies a vertex, and in each round the cops query a probe set `P` of at most `k` vertices and learn
the graph distance from the robber to each probe. The localization number `ζ(G)` is the least number
of probes per round that guarantees the cops eventually pin the robber to a single vertex; the
capture time `capt_ζ(G)` is the least number of rounds needed by `ζ(G)` probes. The conjecture (still
open in general as of 2026; arXiv:2508.10443 only advances trees and a subclass of outerplanar
graphs) asserts there is an absolute constant `C` with `capt_ζ(G) ≤ C · n` for every connected graph
on `n` vertices.

What `Goal` states: there is a constant `C ≥ 1` such that for every `n ≥ 2` and every connected
simple graph `G` on `Fin n`, the localization capture time satisfies `capt_ζ(G) ≤ C · n`.

Modelling choices and caveats:
* A position of the game is modelled by `CanCaptureIn G k t S`: the robber is known to lie in a
  candidate set `S`, and `k` probes locate it (narrow `S` to a singleton) within at most `t` rounds.
  It is defined by recursion on the round budget `t`: with no rounds left the robber must already be
  located (`S.card ≤ 1`); otherwise the cops may choose a probe set `P` of size at most `k`, which
  splits `S` into distance-signature equivalence classes, and for each class that is not already a
  singleton the game continues on some set `S'` that contains the one-step neighbourhood closure of
  that class (the robber is adaptive and may move along an edge each round). This is the standard
  worst-case (adaptive-robber) formulation; `CanCaptureIn` is equivalent to the inductive
  "cops win within `t` rounds" predicate.
* `localizationNum G` and `localizationCaptureTime G` are defined by `sInf` over the (nonempty for a
  finite graph) sets of feasible probe counts / round counts.
* The quantities are natural numbers, so the bound `capt_ζ(G) ≤ C · n` is stated over `ℕ`.
* This is the FULL linear-capture-time conjecture for ALL connected graphs; it is currently proved
  only for restricted classes (trees and interval graphs by Behague et al.; a subclass of outerplanar
  graphs by Iršič Chenoweth–Skrt). It is distinct from the classical cops-and-robbers capture time.
-/
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Finset.Basic

namespace Boundless.Problems.Curated.LocalizationCaptureTime

/-- A round of the localization game on a finite connected graph `G` with `k` cops: given robber
position `r` and cop probe set `P` of size `k`, the cops observe the distance vector
`v ↦ dist_G(r, v)` for `v ∈ P`. -/
noncomputable def DistSignature {n : ℕ} (G : SimpleGraph (Fin n)) (P : Finset (Fin n)) (r : Fin n) :
    Fin n → ℕ :=
  fun v => if v ∈ P then G.dist r v else 0

/-- Capture predicate `CanCaptureIn G k t S`: `k` cops can guarantee locating a robber known to lie
in candidate set `S ⊆ V(G)` within at most `t` rounds. Defined by recursion on the round budget `t`:
with `t + 1` rounds the cops either are already done (`S.card ≤ 1`) or choose a probe set `P` of size
`≤ k` so that, for every robber position `r ∈ S`, its distance-signature class is already a singleton
or the game continues for `t` more rounds on some set `S'` containing the one-step neighbourhood
closure of that class. -/
noncomputable def CanCaptureIn {n : ℕ} (G : SimpleGraph (Fin n)) (k : ℕ) :
    ℕ → Finset (Fin n) → Prop
  | 0, S => S.card ≤ 1
  | t + 1, S =>
      S.card ≤ 1 ∨
        ∃ P : Finset (Fin n), P.card ≤ k ∧
          ∀ r ∈ S,
            let eqClass := S.filter (fun r' => DistSignature G P r' = DistSignature G P r)
            eqClass.card ≤ 1 ∨
            ∃ S' : Finset (Fin n),
              (∀ u ∈ eqClass, ∀ v : Fin n, (u = v ∨ G.Adj u v) → v ∈ S') ∧
              CanCaptureIn G k t S'

/-- Localization number `ζ(G)`: minimum number of cops `k ≥ 1` that can capture the robber. -/
noncomputable def localizationNum {n : ℕ} (G : SimpleGraph (Fin n)) : ℕ :=
  sInf {k : ℕ | 1 ≤ k ∧ ∃ t : ℕ, CanCaptureIn G k t Finset.univ}

/-- Localization capture time `capt_ζ(G)`: minimum rounds needed by `ζ(G)` cops. -/
noncomputable def localizationCaptureTime {n : ℕ} (G : SimpleGraph (Fin n)) : ℕ :=
  sInf {t : ℕ | CanCaptureIn G (localizationNum G) t Finset.univ}

/--
**Open Problem** (Behague, Bonato, Huggan, Marbach, Pittman, 2021, arXiv:2105.09806):
There exists an absolute constant `C > 0` such that for every finite connected graph `G` on
`n ≥ 2` vertices, the localization capture time satisfies `capt_ζ(G) ≤ C · n`.
-/
def Goal : Prop :=
  ∃ C : ℕ, 1 ≤ C ∧
    ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
      2 ≤ n → G.Connected → localizationCaptureTime G ≤ C * n

end Boundless.Problems.Curated.LocalizationCaptureTime
