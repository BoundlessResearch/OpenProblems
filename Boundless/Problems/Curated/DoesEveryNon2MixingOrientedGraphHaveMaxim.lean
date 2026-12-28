/-
Boundless Curated (literature; Curated Formal Open Problems (Drive), B186ccf-TC1003): does every
non 2-mixing oriented graph have maximum average degree at least 4?

Source: N. Bousquet, F. Havet, N. Nisse, L. Picasarri-Arrieta and A. Reinald, "Digraph
redicolouring", arXiv:2301.03417. Abstract: "We conjecture that every non 2-mixing oriented graph
has maximum average degree at least 4". (Proved for 2-freezable oriented graphs; the general bound
proved is 7/2.)

What `Goal` states: for every finite oriented graph `D` on `n ≥ 1` vertices, if the 2-dicolouring
graph of `D` is disconnected (`D` is not 2-mixing), then `D` has a non-empty vertex set `S` whose
induced subdigraph has at least `2 |S|` arcs, i.e. maximum average degree `mad(D) ≥ 4`
(the underlying graph of an oriented graph has one edge per arc, so the average degree of `D[S]`
is `2 |A(D[S])| / |S|`).

Modelling choices: an oriented graph is an irreflexive, asymmetric arc relation on `Fin n`. A
2-dicolouring is a map to `Bool` such that no colour class contains a directed cycle, expressed by
a topological order of each monochromatic arc set. Two dicolourings are adjacent when they differ
at exactly one vertex; `D` is 2-mixing when any two dicolourings are joined by such a path.
-/
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod

namespace Boundless.Problems.Curated.DigraphNon2MixingMad

/-- A finite oriented graph: irreflexive and asymmetric arc relation. -/
structure OrientedGraph (n : Nat) where
  arc : Fin n → Fin n → Prop
  irrefl : ∀ v, ¬ arc v v
  asymm : ∀ u v, arc u v → ¬ arc v u

/-- A 2-dicolouring: no colour class induces a directed cycle (witnessed by a topological order). -/
def IsDicolouring {n : Nat} (D : OrientedGraph n) (c : Fin n → Bool) : Prop :=
  ∃ topo : Fin n → Nat, ∀ u v : Fin n, D.arc u v → c u = c v → topo u < topo v

/-- Adjacent dicolourings: they differ at exactly one vertex. -/
def RecolourStep {n : Nat} (c₁ c₂ : Fin n → Bool) : Prop :=
  ∃ v : Fin n, c₁ v ≠ c₂ v ∧ ∀ w, w ≠ v → c₁ w = c₂ w

/-- `D` is 2-mixing: any two 2-dicolourings are joined by a path of single-vertex recolourings
through dicolourings. -/
def Is2Mixing {n : Nat} (D : OrientedGraph n) : Prop :=
  ∀ c₁ c₂ : Fin n → Bool, IsDicolouring D c₁ → IsDicolouring D c₂ →
    ∃ seq : List (Fin n → Bool),
      seq.head? = some c₁ ∧ seq.getLast? = some c₂ ∧
      (∀ c ∈ seq, IsDicolouring D c) ∧
      (∀ i (hi : i + 1 < seq.length),
        RecolourStep (seq[i]'(Nat.lt_of_succ_lt hi)) (seq[i + 1]'hi))

open Classical in
/-- `mad(D) ≥ 4`: some non-empty `S` induces at least `2 |S|` arcs. -/
def HasMadGe4 {n : Nat} (D : OrientedGraph n) : Prop :=
  ∃ S : Finset (Fin n), S.Nonempty ∧
    2 * S.card ≤ ((S ×ˢ S).filter fun p => D.arc p.1 p.2).card

/-- Conjecture of Bousquet, Havet, Nisse, Picasarri-Arrieta and Reinald. -/
def Goal : Prop :=
  ∀ (n : Nat) (D : OrientedGraph n), 1 ≤ n → ¬ Is2Mixing D → HasMadGe4 D

end Boundless.Problems.Curated.DigraphNon2MixingMad
