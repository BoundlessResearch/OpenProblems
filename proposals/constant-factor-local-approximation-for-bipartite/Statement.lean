/-!
Open Problem TC1277 (`arXiv:2610.24114v1`, Section 5):
Using only a number of adjacency-list neighbor queries depending on `k` (independent of
graph size and maximum degree), can a deterministic local algorithm starting from a seed
vertex `v ∈ S` of a cohesive target `(S, T)` with `|S|, |T| ≤ k` return a constant-factor
approximation `(X, Y)` to `d(S, T) = e(S, T) / sqrt(|S||T|)` with output size `O(k^2)`?

Primary Source:
- Michael Kapralov, Jakub Łącki, Silvio Lattanzi, and Guy Weissenberg,
  "Constant-Factor Local Approximation for Bipartite Densest Subgraph",
  arXiv:2610.24114v1 [cs.DS], Oct 2026, Section 2 and Section 5.
-/

namespace DriveCurated.Batch255.TC1277

structure BipGraph : Type where
  nL : Nat
  nR : Nat
  nbrL : Nat → List Nat
  nbrR : Nat → List Nat

def memNat (x : Nat) : List Nat → Bool
  | [] => false
  | y :: ys => decide (y = x) || memNat x ys

def noDupNat : List Nat → Bool
  | [] => true
  | x :: xs => !(memNat x xs) && noDupNat xs

def listGet? {α : Type} : List α → Nat → Option α
  | [], _ => none
  | x :: _, 0 => some x
  | _ :: xs, k + 1 => listGet? xs k

def ValidSet (n : Nat) (S : List Nat) : Bool :=
  noDupNat S && S.all (fun v => decide (v < n))

def ValidBipGraph (G : BipGraph) : Prop :=
  (∀ u : Nat, u < G.nL → ValidSet G.nR (G.nbrL u) = true) ∧
  (∀ u : Nat, G.nL ≤ u → G.nbrL u = []) ∧
  (∀ w : Nat, w < G.nR → ValidSet G.nL (G.nbrR w) = true) ∧
  (∀ w : Nat, G.nR ≤ w → G.nbrR w = []) ∧
  (∀ u w : Nat, u < G.nL → w < G.nR →
    (memNat w (G.nbrL u) = true ↔ memNat u (G.nbrR w) = true))

def countInList (xs target : List Nat) : Nat :=
  xs.foldl (fun acc x => if memNat x target then acc + 1 else acc) 0

def degTo (nbr : Nat → List Nat) (v : Nat) (T : List Nat) : Nat :=
  countInList (nbr v) T

def edgeCount (G : BipGraph) (S T : List Nat) : Nat :=
  S.foldl (fun acc u => acc + degTo G.nbrL u T) 0

/-- Cohesive target `(S, T)` (`arXiv:2610.24114v1`, Section 2):
    each `u ∈ S` has `e(u, T) ≥ e(S, T) / (2|S|)` and each `w ∈ T` has `e(S, w) ≥ e(S, T) / (2|T|)`. -/
def Cohesive (G : BipGraph) (S T : List Nat) : Prop :=
  ValidSet G.nL S = true ∧
  ValidSet G.nR T = true ∧
  S ≠ [] ∧
  T ≠ [] ∧
  (∀ u : Nat, memNat u S = true → 2 * S.length * degTo G.nbrL u T ≥ edgeCount G S T) ∧
  (∀ w : Nat, memNat w T = true → 2 * T.length * degTo G.nbrR w S ≥ edgeCount G S T)

/-- Adaptive local algorithm tree making adjacency-list neighbor and degree probes. -/
inductive LocalBipTree : Type
  | done (X Y : List Nat)
  | queryLeftNbr (u idx : Nat) (next : Option Nat → LocalBipTree)
  | queryRightNbr (w idx : Nat) (next : Option Nat → LocalBipTree)
  | queryLeftDeg (u : Nat) (next : Nat → LocalBipTree)
  | queryRightDeg (w : Nat) (next : Nat → LocalBipTree)

inductive LocalDepthLE : Nat → LocalBipTree → Prop
  | done (d : Nat) (X Y : List Nat) : LocalDepthLE d (.done X Y)
  | qLN (d u i : Nat) (next : Option Nat → LocalBipTree) :
      (∀ o : Option Nat, LocalDepthLE d (next o)) →
      LocalDepthLE (d + 1) (.queryLeftNbr u i next)
  | qRN (d w i : Nat) (next : Option Nat → LocalBipTree) :
      (∀ o : Option Nat, LocalDepthLE d (next o)) →
      LocalDepthLE (d + 1) (.queryRightNbr w i next)
  | qLD (d u : Nat) (next : Nat → LocalBipTree) :
      (∀ deg : Nat, LocalDepthLE d (next deg)) →
      LocalDepthLE (d + 1) (.queryLeftDeg u next)
  | qRD (d w : Nat) (next : Nat → LocalBipTree) :
      (∀ deg : Nat, LocalDepthLE d (next deg)) →
      LocalDepthLE (d + 1) (.queryRightDeg w next)

def runLocalBipTree (G : BipGraph) : LocalBipTree → List Nat × List Nat
  | .done X Y => (X, Y)
  | .queryLeftNbr u i next => runLocalBipTree G (next (listGet? (G.nbrL u) i))
  | .queryRightNbr w i next => runLocalBipTree G (next (listGet? (G.nbrR w) i))
  | .queryLeftDeg u next => runLocalBipTree G (next (G.nbrL u).length)
  | .queryRightDeg w next => runLocalBipTree G (next (G.nbrR w).length)

/-- Cross-multiplied bipartite density comparison:
    `d(X, Y) ≥ d(S, T) / α` where `d(S, T) = e(S, T) / sqrt(|S| |T|)`. -/
def BipDensityApprox (alpha : Nat) (G : BipGraph) (S T X Y : List Nat) : Prop :=
  ValidSet G.nL X = true ∧
  ValidSet G.nR Y = true ∧
  X ≠ [] ∧
  Y ≠ [] ∧
  alpha * alpha * (edgeCount G X Y) * (edgeCount G X Y) * S.length * T.length ≥
    (edgeCount G S T) * (edgeCount G S T) * X.length * Y.length

/--
Open Problem TC1277 (`arXiv:2610.24114v1`, Section 5):
Does there exist a deterministic local algorithm making `q(k)` adjacency-list queries
(depending only on `k`, independent of `nL`, `nR`, and maximum degree) from a seed
`v ∈ S` of a cohesive pair `(S, T)` (`|S|, |T| ≤ k`) that returns sets `(X, Y)` of
size `O(k^2)` achieving a constant-factor approximation `α` to `d(S, T)`?
-/
def TC1277_ConstantFactorQuadraticLocalBipDensest : Prop :=
  ∃ (alg : Nat → Nat → LocalBipTree) (q : Nat → Nat) (C_out alpha : Nat),
    1 ≤ C_out ∧ 1 ≤ alpha ∧
    ∀ (k : Nat) (G : BipGraph) (S T : List Nat) (seed : Nat),
      1 ≤ k →
      ValidBipGraph G →
      Cohesive G S T →
      S.length ≤ k →
      T.length ≤ k →
      memNat seed S = true →
      LocalDepthLE (q k) (alg k seed) ∧
      let res := runLocalBipTree G (alg k seed)
      res.1.length + res.2.length ≤ C_out * (k * k + 1) ∧
      BipDensityApprox alpha G S T res.1 res.2

-- =========================================================================
-- Non-Vacuity & Exactness Sanity Checks
-- =========================================================================

def K22 : BipGraph :=
  { nL := 2
  , nR := 2
  , nbrL := fun u => if u < 2 then [0, 1] else []
  , nbrR := fun w => if w < 2 then [0, 1] else []
  }

theorem tc1277_sanity_K22_valid : ValidBipGraph K22 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro u hu
    change u < 2 at hu
    cases u with
    | zero => rfl
    | succ u => cases u with | zero => rfl | succ _ => omega
  · intro u hu
    change 2 ≤ u at hu
    dsimp [K22]; split
    · omega
    · rfl
  · intro w hw
    change w < 2 at hw
    cases w with
    | zero => rfl
    | succ w => cases w with | zero => rfl | succ _ => omega
  · intro w hw
    change 2 ≤ w at hw
    dsimp [K22]; split
    · omega
    · rfl
  · intro u w hu hw
    change u < 2 at hu
    change w < 2 at hw
    cases u with
    | zero =>
      cases w with
      | zero => exact ⟨fun _ => rfl, fun _ => rfl⟩
      | succ w => cases w with | zero => exact ⟨fun _ => rfl, fun _ => rfl⟩ | succ _ => omega
    | succ u =>
      cases u with
      | zero =>
        cases w with
        | zero => exact ⟨fun _ => rfl, fun _ => rfl⟩
        | succ w => cases w with | zero => exact ⟨fun _ => rfl, fun _ => rfl⟩ | succ _ => omega
      | succ _ => omega

theorem tc1277_sanity_K22_cohesive_approx :
    Cohesive K22 [0, 1] [0, 1] ∧ BipDensityApprox 1 K22 [0, 1] [0, 1] [0, 1] [0, 1] := by
  refine ⟨⟨rfl, rfl, (by intro h; cases h), (by intro h; cases h), ?_, ?_⟩,
          ⟨rfl, rfl, (by intro h; cases h), (by intro h; cases h), by decide⟩⟩
  · intro u hu
    cases u with
    | zero => decide
    | succ u =>
      cases u with
      | zero => decide
      | succ _ => change false = true at hu; cases hu
  · intro w hw
    cases w with
    | zero => decide
    | succ w =>
      cases w with
      | zero => decide
      | succ _ => change false = true at hw; cases hw

end DriveCurated.Batch255.TC1277
