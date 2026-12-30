/-!
Open Problem FM654 (`arXiv:1702.02623v1`, Abstract & Section 1, p. 3):
Does there exist a bobs-only extent (full peal of 5040 distinct rows) of
Erin Triples on seven bells?

Primary Source:
- Michael Haythorpe and Andrew Johnson,
  "Change Ringing and Hamiltonian Cycles: The Search for Erin and Stedman Triples",
  arXiv:1702.02623v1 [math.CO], Feb 2017 (Electronic Journal of Graph Theory
  and Applications 7, 2019, 61-75), Abstract and Introduction.
-/

namespace DriveCurated.Batch229.FM654

/-- A change-ringing row on seven bells (`1..7` in places `1..7`). -/
structure Row7 : Type where
  b1 : Nat
  b2 : Nat
  b3 : Nat
  b4 : Nat
  b5 : Nat
  b6 : Nat
  b7 : Nat
  deriving DecidableEq

/-- The starting row ("rounds"): `1234567`. -/
def rounds : Row7 :=
  ⟨1, 2, 3, 4, 5, 6, 7⟩

/-- Place-notation `1`: 1st place stays, pairs `(2,3), (4,5), (6,7)` swap. -/
def applyP1 (r : Row7) : Row7 :=
  ⟨r.b1, r.b3, r.b2, r.b5, r.b4, r.b7, r.b6⟩

/-- Place-notation `3`: 3rd place stays, pairs `(1,2), (4,5), (6,7)` swap. -/
def applyP3 (r : Row7) : Row7 :=
  ⟨r.b2, r.b1, r.b3, r.b5, r.b4, r.b7, r.b6⟩

/-- Place-notation `5` (bob): 5th place stays, pairs `(1,2), (3,4), (6,7)` swap. -/
def applyP5 (r : Row7) : Row7 :=
  ⟨r.b2, r.b1, r.b4, r.b3, r.b5, r.b7, r.b6⟩

/-- Place-notation `7` (plain): 7th place stays, pairs `(1,2), (3,4), (5,6)` swap. -/
def applyP7 (r : Row7) : Row7 :=
  ⟨r.b2, r.b1, r.b4, r.b3, r.b6, r.b5, r.b7⟩

/-- Single change at 0-indexed step `t` in the `(3.1.3.1.3.(5/7))^840` template
    of bobs-only Erin Triples, where `calls ⟨t / 6, _⟩ = true` denotes a bob (`5`)
    and `false` denotes a plain (`7`) at every sixth change. -/
def erinStep (calls : Fin 840 → Bool) (t : Nat) (r : Row7) : Row7 :=
  match t % 6 with
  | 0 => applyP3 r
  | 1 => applyP1 r
  | 2 => applyP3 r
  | 3 => applyP1 r
  | 4 => applyP3 r
  | _ =>
    if h : t / 6 < 840 then
      if calls ⟨t / 6, h⟩ then applyP5 r else applyP7 r
    else
      r

/-- Row reached after `t` changes from `rounds` under bob-call sequence `calls`. -/
def erinRow (calls : Fin 840 → Bool) : Nat → Row7
  | 0 => rounds
  | t + 1 => erinStep calls t (erinRow calls t)

/-- Open Problem FM654 (Haythorpe & Johnson 2017/2019, `arXiv:1702.02623v1`):
    Existence of a sequence of `840` plain/bob decisions yielding a full extent
    (all `7! = 5040` rows distinct) returning to `rounds` after `5040` changes. -/
def FM654_BobsOnlyErinTriplesExtent : Prop :=
  ∃ calls : Fin 840 → Bool,
    erinRow calls 5040 = rounds ∧
    ∀ i j : Fin 5040, erinRow calls i.val = erinRow calls j.val → i = j

-- =========================================================================
-- Sanity Checks: Generator Involutions & Knuth/Haythorpe-Johnson Row Trace
-- =========================================================================

def exampleCalls : Fin 840 → Bool :=
  fun i => decide (i.val = 1)

theorem fm654_involution_laws (r : Row7) :
    applyP1 (applyP1 r) = r ∧
    applyP3 (applyP3 r) = r ∧
    applyP5 (applyP5 r) = r ∧
    applyP7 (applyP7 r) = r := by
  cases r
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem fm654_trace_sanity :
    erinRow exampleCalls 5 = ⟨1, 3, 2, 5, 4, 7, 6⟩ ∧
    erinRow exampleCalls 6 = ⟨3, 1, 5, 2, 7, 4, 6⟩ ∧
    erinRow exampleCalls 12 = ⟨5, 3, 7, 1, 2, 4, 6⟩ :=
  ⟨rfl, rfl, rfl⟩

end DriveCurated.Batch229.FM654
