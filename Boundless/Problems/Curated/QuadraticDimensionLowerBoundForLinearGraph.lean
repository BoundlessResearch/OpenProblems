/-!
# DB1025: Quadratic Dimension Lower Bound for Linear Graph Connectivity Sketches

Open problem (Conjecture 1.10, Section 1.5) from:
Sanjeev Khanna, Aaron Putterman, and Madhu Sudan,
"Deterministic Connectivity Sketches Under Edge Deletions",
arXiv:2611.06626v1 (November 2026).

Does every `m × (n choose 2)` integer linear sketching matrix `S` with polynomially bounded
entries that deterministically separates connected `n`-vertex graphs from disconnected ones
(`S · 1_G ≠ S · 1_{G'}` whenever exactly one of `G, G'` is connected) require
`m = Ω~(n^2)` rows?
-/

namespace DriveCurated.Batch245.DB1025

/-- An undirected simple graph on `n` vertices given by a symmetric irreflexive adjacency matrix. -/
structure UGraph (n : Nat) where
  edge : Fin n → Fin n → Bool
  symm : ∀ u v, edge u v = edge v u
  irrefl : ∀ u, edge u u = false

/-- Reachability between vertices in `G`. -/
inductive UReach {n : Nat} (G : UGraph n) : Fin n → Fin n → Prop where
  | refl (u : Fin n) : UReach G u u
  | step {u v w : Fin n} : G.edge u v = true → UReach G v w → UReach G u w

/-- A finite graph on `n` vertices is connected iff every pair of vertices is mutually reachable. -/
def IsConnected {n : Nat} (G : UGraph n) : Prop :=
  ∀ u v : Fin n, UReach G u v

/-- Integer linear sketching matrix `S` with `m` measurements on `n`-vertex graphs, with every
    entry bounded in absolute value by `B`. -/
structure LinearGraphSketch (n m B : Nat) where
  entry : Fin m → Fin n → Fin n → Int
  entryBound : ∀ r u v, -(B : Int) ≤ entry r u v ∧ entry r u v ≤ (B : Int)

/-- Matrix-vector product `(S · 1_G)_r` summed over all unordered pairs `{u, v}` with `u < v`. -/
def applyLinearSketch {n m B : Nat} (S : LinearGraphSketch n m B) (G : UGraph n) :
    Fin m → Int :=
  fun r =>
    (List.finRange n).foldl
      (fun acc u =>
        (List.finRange n).foldl
          (fun acc2 v =>
            if u.val < v.val then
              if G.edge u v = true then acc2 + S.entry r u v else acc2
            else acc2)
          acc)
      0

/-- `S` separates connectivity iff `S · 1_G ≠ S · 1_{G'}` whenever exactly one of `G, G'` is
    connected. -/
def SeparatesConnectivity {n m B : Nat} (S : LinearGraphSketch n m B) : Prop :=
  ∀ G G' : UGraph n, (IsConnected G ↔ ¬ IsConnected G') →
    applyLinearSketch S G ≠ applyLinearSketch S G'

/-- **DB1025 Open Problem** (Khanna, Putterman & Sudan, arXiv:2611.06626, Conjecture 1.10):
    For every polynomial entry-bound exponent `k`, there exist `c > 0` and `d` such that every
    linear connectivity sketch on `n ≥ 2` vertices with entries bounded in magnitude by `(n + 1)^k`
    must have `m = Ω~(n^2)` rows, i.e. `n^2 ≤ c · m · (log2 n + 1)^d`. -/
def DB1025_LinearConnectivitySketchQuadraticLB : Prop :=
  ∀ k : Nat, ∃ c d : Nat, 0 < c ∧
    ∀ (n m : Nat), 2 ≤ n →
      ∀ (S : LinearGraphSketch n m ((n + 1) ^ k)),
        SeparatesConnectivity S →
        n * n ≤ c * m * (Nat.log2 n + 1) ^ d

private abbrev sanitySketch : LinearGraphSketch 2 1 1 :=
  { entry := fun _ _ _ => 1
    entryBound := fun _ _ _ => ⟨by omega, by omega⟩ }

/-- Non-vacuity sanity witness: for `n = 2`, the `1 × 1` all-ones sketch separates connected
    2-vertex graphs from disconnected 2-vertex graphs. -/
theorem db1025_sanity_witness :
    ∃ S : LinearGraphSketch 2 1 1, SeparatesConnectivity S := by
  refine ⟨sanitySketch, ?_⟩
  intro G G' hsep heq
  have hfr2 : List.finRange 2 = [⟨0, by decide⟩, ⟨1, by decide⟩] := by decide
  have hval : ∀ H : UGraph 2,
      applyLinearSketch sanitySketch H ⟨0, by decide⟩ =
        if H.edge ⟨0, by decide⟩ ⟨1, by decide⟩ = true then (1 : Int) else 0 := by
    intro H
    simp [applyLinearSketch, hfr2]
  have heq0 :
      (if G.edge ⟨0, by decide⟩ ⟨1, by decide⟩ = true then (1 : Int) else 0) =
      (if G'.edge ⟨0, by decide⟩ ⟨1, by decide⟩ = true then (1 : Int) else 0) := by
    have h0 := congrArg (fun f => f ⟨0, by decide⟩) heq
    rwa [hval G, hval G'] at h0
  have hedge : G.edge ⟨0, by decide⟩ ⟨1, by decide⟩ = G'.edge ⟨0, by decide⟩ ⟨1, by decide⟩ := by
    cases h1 : G.edge ⟨0, by decide⟩ ⟨1, by decide⟩ <;>
    cases h2 : G'.edge ⟨0, by decide⟩ ⟨1, by decide⟩ <;>
    simp_all
  have hreach_edge : ∀ (H : UGraph 2) (u v : Fin 2), UReach H u v → u ≠ v →
      H.edge ⟨0, by decide⟩ ⟨1, by decide⟩ = true := by
    intro H u v hr
    induction hr with
    | refl _ =>
      intro hne
      exact False.elim (hne rfl)
    | @step a b _ hadj _ _ =>
      intro _
      rcases a with ⟨_ | _ | ma, ha⟩ <;> rcases b with ⟨_ | _ | mb, hb⟩
      · have hirr := H.irrefl ⟨0, ha⟩
        rw [hirr] at hadj
        cases hadj
      · exact hadj
      · change mb + 2 < 2 at hb; omega
      · rw [H.symm]; exact hadj
      · have hirr := H.irrefl ⟨1, ha⟩
        rw [hirr] at hadj
        cases hadj
      · change mb + 2 < 2 at hb; omega
      · change ma + 2 < 2 at ha; omega
      · change ma + 2 < 2 at ha; omega
      · change ma + 2 < 2 at ha; omega
  have hconn : ∀ H : UGraph 2, IsConnected H ↔ H.edge ⟨0, by decide⟩ ⟨1, by decide⟩ = true := by
    intro H
    constructor
    · intro hc
      exact hreach_edge H ⟨0, by decide⟩ ⟨1, by decide⟩ (hc ⟨0, by decide⟩ ⟨1, by decide⟩)
        (by decide)
    · intro he u v
      rcases u with ⟨_ | _ | ma, ha⟩ <;> rcases v with ⟨_ | _ | mb, hb⟩
      · exact UReach.refl _
      · exact UReach.step he (UReach.refl _)
      · change mb + 2 < 2 at hb; omega
      · have he' : H.edge ⟨1, by decide⟩ ⟨0, by decide⟩ = true := by
          rw [H.symm]; exact he
        exact UReach.step he' (UReach.refl _)
      · exact UReach.refl _
      · change mb + 2 < 2 at hb; omega
      · change ma + 2 < 2 at ha; omega
      · change ma + 2 < 2 at ha; omega
      · change ma + 2 < 2 at ha; omega
  have hiff : IsConnected G ↔ IsConnected G' := by
    rw [hconn G, hconn G', hedge]
  have hcG : IsConnected G := hsep.mpr (fun hg' => (hsep.mp (hiff.mpr hg')) hg')
  exact (hsep.mp hcG) (hiff.mp hcG)

end DriveCurated.Batch245.DB1025
