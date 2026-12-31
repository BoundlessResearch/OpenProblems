/-!
# TC1228 — Nash-Solvability of Finite n-Person Deterministic Graphical Games on Bidirected Digraphs

Primary source:
  Vladimir Gurvich (2021),
  "On Nash-solvability of finite n-person deterministic graphical games; Catch 22",
  arXiv:2111.06278v1 [cs.GT] (November 2021), Section 1.
  URL: https://arxiv.org/abs/2111.06278

Verbatim open conjecture (`2111.06278.tex` L189-193):
  "Digraph G is called bidirected if each non-terminal move in it is reversible, that is,
   v' v'' ∈ E(G) if and only if v'' v' ∈ E(G) unless v' or v'' is a terminal position.
   We conjecture that every n-person DG game on a finite bidirected digraph is NS."

Follow-up context:
  - Bogdan Butyrin and Vladimir Gurvich (`arXiv:2406.14587v2`) refuted the separate Catch 22
    conjecture on a non-bidirected digraph; Endre Boros, Vladimir Gurvich, and Kazuhisa Makino
    (`arXiv:2503.17387v1`) settled play-once and `≤ 3`-terminal games; the bidirected digraph
    conjecture remains open.

Formalization notes:
  - Zero-import standalone Lean 4 `v4.36.0` formalization (dropping the batch shared-module
    dependency).
  - Models `n`-person deterministic graphical games `(V, E)` with owner map, initial vertex `v0`,
    terminal positions `isTerminal`, bidirectedness (`adj u w = adj w u` for all non-terminals
    `u, w`), pure stationary strategies `strat : Fin v → Fin v`, finite-walk outcome evaluation
    `playFrom` (where `none` merges all infinite plays into cyclic outcome `c`), and pure
    stationary Nash equilibria `IsNashEquilibrium`.
  - Sanity theorem proves a concrete 3-person 4-vertex bidirected DG game is bidirected and
    Nash-solvable (`tc1228_sanity_bidirected_NE`).
-/

namespace DriveCurated.Batch242.TC1228

/-- A finite `n`-person deterministic graphical (DG) game on `v` vertices. -/
structure DGGame (n v : Nat) where
  nPos : 1 ≤ n
  vPos : 1 ≤ v
  adj : Fin v → Fin v → Bool
  owner : Fin v → Fin n
  v0 : Fin v
  /-- Player preferences over outcomes: `some t` for terminal vertex `t`, `none` for cyclic play `c`. -/
  payoff : Fin n → Option (Fin v) → Int

/-- A vertex `u` is terminal iff it has no outgoing directed edges. -/
def DGGame.isTerminal {n v : Nat} (G : DGGame n v) (u : Fin v) : Bool :=
  (List.finRange v).all fun w => !(G.adj u w)

/-- Every non-terminal move is reversible: `u → w` iff `w → u` whenever neither `u` nor `w`
    is terminal (`2111.06278.tex` L189-192). -/
def IsBidirected {n v : Nat} (G : DGGame n v) : Prop :=
  ∀ u w : Fin v, G.isTerminal u = false → G.isTerminal w = false → G.adj u w = G.adj w u

/-- A pure stationary strategy assigns each non-terminal vertex `u` a valid outgoing move. -/
def ValidStrat {n v : Nat} (G : DGGame n v) (strat : Fin v → Fin v) : Prop :=
  ∀ u : Fin v, G.isTerminal u = false → G.adj u (strat u) = true

/-- Step `fuel` moves from `pos` under stationary profile `strat`: reaching any terminal vertex
    yields `some t`, while exceeding `v` steps in a `v`-vertex graph detects an infinite cycle
    and yields `none`. -/
def playSteps {n v : Nat} (G : DGGame n v) (strat : Fin v → Fin v) : Nat → Fin v → Option (Fin v)
  | 0, pos => if G.isTerminal pos then some pos else none
  | fuel + 1, pos => if G.isTerminal pos then some pos else playSteps G strat fuel (strat pos)

def playOutcome {n v : Nat} (G : DGGame n v) (strat : Fin v → Fin v) : Option (Fin v) :=
  playSteps G strat v G.v0

/-- Pure stationary Nash equilibrium: no player `p` can strictly improve their outcome from `v0`
    by changing `strat` at vertices owned by `p`. -/
def IsNashEquilibrium {n v : Nat} (G : DGGame n v) (strat : Fin v → Fin v) : Prop :=
  ValidStrat G strat ∧
  ∀ (p : Fin n) (strat' : Fin v → Fin v),
    ValidStrat G strat' →
    (∀ u : Fin v, G.owner u ≠ p → strat' u = strat u) →
    G.payoff p (playOutcome G strat') ≤ G.payoff p (playOutcome G strat)

/--
**TC1228 (`arXiv:2111.06278v1`, Section 1):**
Every finite `n`-person deterministic graphical game on a bidirected digraph is Nash-solvable
in pure stationary strategies.
-/
def BidirectedDGGamesNashSolvable : Prop :=
  ∀ (n v : Nat) (G : DGGame n v), IsBidirected G → ∃ strat : Fin v → Fin v, IsNashEquilibrium G strat

/-! ### Non-Vacuity Sanity Witness -/

private def sanityDG4 : DGGame 3 4 where
  nPos := by omega
  vPos := by omega
  adj := fun u w =>
    (u.val == 0 && (w.val == 1 || w.val == 2)) ||
    (u.val == 1 && (w.val == 0 || w.val == 3))
  owner := fun u =>
    if u.val == 0 then ⟨0, by omega⟩
    else if u.val == 1 then ⟨1, by omega⟩
    else ⟨2, by omega⟩
  v0 := ⟨0, by omega⟩
  payoff := fun _ out =>
    match out with
    | some t => if t.val == 2 then 2 else 1
    | none => 0

private def sanityStrat4 : Fin 4 → Fin 4 :=
  fun u => if u.val == 0 then ⟨2, by omega⟩ else ⟨3, by omega⟩

/-- Sanity theorem: `sanityDG4` (with reversible `0 ↔ 1` and terminal exits `0 → 2`, `1 → 3`)
    is bidirected and admits a pure stationary Nash equilibrium reaching terminal `2`. -/
theorem tc1228_sanity_bidirected_NE :
    IsBidirected sanityDG4 ∧ ∃ strat : Fin 4 → Fin 4, IsNashEquilibrium sanityDG4 strat := by
  refine ⟨?_, ?_⟩
  · intro u w hu hw
    revert u w hu hw
    decide
  · refine ⟨sanityStrat4, ?_, ?_⟩
    · intro u hu
      revert u hu
      decide
    · intro p strat' _ _
      have hout : playOutcome sanityDG4 sanityStrat4 = some ⟨2, by omega⟩ := by decide
      have hmax : ∀ out : Option (Fin 4), sanityDG4.payoff p out ≤ 2 := by
        intro out
        rcases out with _ | t
        · simp [sanityDG4]
        · simp only [sanityDG4]
          revert t
          decide
      rw [hout]
      exact hmax (playOutcome sanityDG4 strat')

end DriveCurated.Batch242.TC1228
