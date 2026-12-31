/-!
# TC1370: Smooth Circuit Counting Bound for Max-Flow Min-Cut Matroids

Source: Sanjeev Khanna, Aaron Putterman, and Junkai Song,
"Optimal Parallel Basis Finding in Graphic and Related Matroids",
ICALP 2026, LIPIcs Vol. 374, pp. 125:1-125:20 (Conjecture 8).
-/

namespace Boundless.Problems.Curated.TC1370

/-! ## TC1370: Smooth Circuit Counting Bound for Max-Flow Min-Cut Matroids (ICALP 2026, Conjecture 8) -/

/-- A finite matroid on ground set `{0, ..., m - 1}` given by its independent-set predicate
    satisfying non-emptiness, hereditary closure, and the augmentation property. -/
structure FiniteMatroid where
  m : Nat
  indep : List Nat → Prop
  indep_valid : ∀ I, indep I → I.Nodup ∧ ∀ e ∈ I, e < m
  empty_indep : indep []
  hereditary : ∀ I J, indep J → (∀ e ∈ I, e ∈ J) → I.Nodup → indep I
  augment : ∀ I J, indep I → indep J → I.length < J.length →
    ∃ e ∈ J, e ∉ I ∧ indep (e :: I)

/-- A circuit of a finite matroid is a minimal dependent subset of `{0, ..., m - 1}`. -/
def IsCircuit (M : FiniteMatroid) (C : List Nat) : Prop :=
  C.Nodup ∧ (∀ e ∈ C, e < M.m) ∧ ¬ M.indep C ∧
  (∀ e ∈ C, M.indep (C.erase e))

/-- Minimum circuit length `ell` of a finite matroid `M`. -/
def HasMinCircuitLength (M : FiniteMatroid) (ell : Nat) : Prop :=
  ell ≥ 1 ∧
  (∃ C, IsCircuit M C ∧ C.length = ell) ∧
  (∀ C, IsCircuit M C → ell ≤ C.length)

/-- A binary matroid over `GF(2)` represented by a parity-check matrix `H` (`r` rows, `m` cols):
    a subset `I` is independent iff no nonempty subset of `I` has zero XOR-sum in all rows. -/
def xorSumRows (rows : List (List Bool)) (S : List Nat) : List Bool :=
  rows.map fun row =>
    S.foldl (fun acc idx => xor acc (row.getD idx false)) false

def IsBinaryRepresented (M : FiniteMatroid) (rows : List (List Bool)) : Prop :=
  (∀ row ∈ rows, row.length = M.m) ∧
  (∀ I, I.Nodup → (∀ e ∈ I, e < M.m) →
    (M.indep I ↔ ∀ S : List Nat, S.Nodup → S ≠ [] → (∀ e ∈ S, e ∈ I) →
      ∃ b ∈ xorSumRows rows S, b = true))

/-- Seymour's max-flow min-cut (MFMC) property on a binary matroid `M` (characterized via
    integer packing of circuits through a distinguished element `e0` versus minimum-weight
    cocircuits through `e0`, here phrased for every nonnegative integer capacity `w` and
    distinguished element `e0 < M.m`). -/
def IsCocircuit (M : FiniteMatroid) (D : List Nat) : Prop :=
  D.Nodup ∧ (∀ e ∈ D, e < M.m) ∧
  (∀ B, M.indep B → (∀ e < M.m, e ∉ B → ¬ M.indep (e :: B)) → ∃ e ∈ D, e ∈ B) ∧
  (∀ x ∈ D, ∃ B, M.indep B ∧ (∀ e < M.m, e ∉ B → ¬ M.indep (e :: B)) ∧
    ∀ e ∈ D.erase x, e ∉ B)

def IsMFMCMatroid (M : FiniteMatroid) : Prop :=
  (∃ rows, IsBinaryRepresented M rows) ∧
  (∀ (e0 : Nat), e0 < M.m → ∀ (cap : Nat → Nat),
    let minCut := fun k => ∀ D, IsCocircuit M D → e0 ∈ D →
      (D.erase e0).foldl (fun acc e => acc + cap e) 0 ≥ k
    ∀ k, minCut k →
      ∃ (pack : List (List Nat)),
        pack.length = k ∧
        (∀ C ∈ pack, IsCircuit M C ∧ e0 ∈ C) ∧
        (∀ e < M.m, e ≠ e0 → (pack.filter fun C => e ∈ C).length ≤ cap e))

/-- **TC1370** (Khanna, Putterman & Song, ICALP 2026, Conjecture 8):
    There exists a universal constant `c >= 1` such that for every max-flow min-cut matroid
    `M` on `m >= 2` elements with minimum circuit length `ell` and every integer `alpha >= 1`,
    the number of distinct circuits of `M` of length at most `alpha * ell` is at most
    `m ^ (c * alpha)`. -/
def TC1370_MFMCSmoothCircuitCounting : Prop :=
  ∃ c : Nat, c ≥ 1 ∧
    ∀ (M : FiniteMatroid) (ell alpha : Nat),
      M.m ≥ 2 → IsMFMCMatroid M → HasMinCircuitLength M ell → alpha ≥ 1 →
      ∀ (L : List (List Nat)),
        L.Nodup →
        (∀ C ∈ L, IsCircuit M C ∧ C.length ≤ alpha * ell ∧ C.Pairwise (· < ·)) →
        L.length ≤ M.m ^ (c * alpha)

private def uniformU12 : FiniteMatroid where
  m := 2
  indep := fun I => I.Nodup ∧ (∀ e ∈ I, e < 2) ∧ I.length ≤ 1
  indep_valid := fun _ h => ⟨h.1, h.2.1⟩
  empty_indep := ⟨List.nodup_nil, by simp, by simp⟩
  hereditary := fun I J hJ hsub hnd => by
    refine ⟨hnd, fun e he => hJ.2.1 e (hsub e he), ?_⟩
    cases hJlen : J with
    | nil =>
      cases I with
      | nil => simp
      | cons a _ =>
        have := hsub a (by simp)
        simp [hJlen] at this
    | cons b rest =>
      cases rest with
      | nil =>
        cases I with
        | nil => simp
        | cons a r =>
          cases r with
          | nil => simp
          | cons a2 _ =>
            have ha : a = b := by simpa [hJlen] using hsub a (by simp)
            have ha2 : a2 = b := by simpa [hJlen] using hsub a2 (by simp)
            subst ha ha2
            exact False.elim ((List.nodup_cons.mp hnd).1 (by simp))
      | cons _ _ =>
        have := hJ.2.2
        simp [hJlen] at this
  augment := fun I J hI hJ hlt => by
    have hI0 : I.length = 0 := by omega
    have hJ1 : J.length = 1 := by omega
    cases J with
    | nil => simp at hJ1
    | cons e rest =>
      cases I with
      | nil =>
        refine ⟨e, by simp, by simp, ?_, ?_, by simp⟩
        · exact List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩
        · intro x hx
          simp at hx
          subst hx
          exact hJ.2.1 x (by simp)
      | cons _ _ => simp at hI0

theorem tc1370_sanity_witness :
    IsCircuit uniformU12 [0, 1] ∧ HasMinCircuitLength uniformU12 2 := by
  have hcirc : IsCircuit uniformU12 [0, 1] := by
    refine ⟨by decide, by decide, ?_, ?_⟩
    · intro h
      have := h.2.2
      simp at this
    · intro e he
      simp at he
      rcases he with rfl | rfl
      · exact ⟨by decide, by decide, by decide⟩
      · exact ⟨by decide, by decide, by decide⟩
  refine ⟨hcirc, by decide, ⟨[0, 1], hcirc, rfl⟩, ?_⟩
  intro C ⟨hnd, hbd, hdep, _⟩
  cases hlen : C.length with
  | zero => exact False.elim (hdep ⟨hnd, hbd, by omega⟩)
  | succ k =>
    cases k with
    | zero => exact False.elim (hdep ⟨hnd, hbd, by omega⟩)
    | succ _ => omega


end Boundless.Problems.Curated.TC1370
