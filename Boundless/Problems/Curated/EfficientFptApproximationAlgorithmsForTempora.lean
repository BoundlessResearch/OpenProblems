/-!
Open Problem TC1297 (`arXiv:2612.11340v1`, Section 2.2):
Do there exist efficient (fixed-parameter tractable) approximation algorithms for
temporal cliquewidth, analogous to static cliquewidth?

Primary Source:
- Kitty Meeks,
  "Techniques for Taming Temporal Graphs",
  Surveys in Combinatorics 2026 (Cambridge University Press), arXiv:2612.11340v1 [cs.DS],
  Dec 8, 2026, Section 1.1 and Section 2.2.
-/

namespace DriveCurated.Batch260.TC1297

-- =========================================================================
-- Prefix-Free Binary Encoding & Deterministic Halting Turing Machines
-- =========================================================================

def natToBitsAux : Nat → Nat → List Bool
  | 0, _ => []
  | _ + 1, 0 => []
  | fuel + 1, n => (if n % 2 = 1 then true else false) :: natToBitsAux fuel (n / 2)

def natToBits (n : Nat) : List Bool :=
  natToBitsAux (n + 1) n

def tagBits : List Bool → List Bool
  | [] => [false]
  | b :: bs => true :: b :: tagBits bs

def encodeBoolPF (b : Bool) : List Bool := [b]

def encodeNatPF (n : Nat) : List Bool :=
  tagBits (natToBits n)

def encodeListPF {α : Type} (ea : α → List Bool) : List α → List Bool
  | [] => [false]
  | x :: xs => true :: (ea x ++ encodeListPF ea xs)

inductive Move : Type
  | left | stay | right
  deriving DecidableEq

def moveHead (h : Nat) : Move → Nat
  | .left => h - 1
  | .stay => h
  | .right => h + 1

def readTape : List (Option Bool) → Nat → Option Bool
  | [], _ => none
  | x :: _, 0 => x
  | _ :: xs, k + 1 => readTape xs k

def writeTape : List (Option Bool) → Nat → Option Bool → List (Option Bool)
  | [], 0, v => [v]
  | [], k + 1, v => none :: writeTape [] k v
  | _ :: xs, 0, v => v :: xs
  | x :: xs, k + 1, v => x :: writeTape xs k v

structure DetOutTM : Type where
  numStates : Nat
  start : Fin numStates
  step : Fin numStates → Option Bool → Option (Fin numStates × Option Bool × Move × Option Bool)

def runDetOutLoop (tm : DetOutTM) (q : Fin tm.numStates) (tape : List (Option Bool))
    (head : Nat) (out : List Bool) : Nat → Option (List Bool)
  | 0 => none
  | fuel + 1 =>
    match tm.step q (readTape tape head) with
    | none => some out
    | some (q', w, m, ob) =>
      let out' := match ob with | none => out | some b => out ++ [b]
      runDetOutLoop tm q' (writeTape tape head w) (moveHead head m) out' fuel

def runDetOut (tm : DetOutTM) (inp : List Bool) (fuel : Nat) : Option (List Bool) :=
  runDetOutLoop tm tm.start (inp.map some) 0 [] fuel

structure DetTM : Type where
  numStates : Nat
  start : Fin numStates
  accept : Fin numStates
  step : Fin numStates → Option Bool → Option (Fin numStates × Option Bool × Move)

def runDetLoop (tm : DetTM) (q : Fin tm.numStates) (tape : List (Option Bool))
    (head : Nat) : Nat → Option Bool
  | 0 => none
  | fuel + 1 =>
    match tm.step q (readTape tape head) with
    | none => some (decide (q = tm.accept))
    | some (q', w, m) =>
      runDetLoop tm q' (writeTape tape head w) (moveHead head m) fuel

def runDet (tm : DetTM) (inp : List Bool) (fuel : Nat) : Option Bool :=
  runDetLoop tm tm.start (inp.map some) 0 fuel

def polyBound (c d n : Nat) : Nat := c * (n + 1) ^ d

-- =========================================================================
-- Temporal Graphs & Temporal Cliquewidth (`arXiv:2612.11340v1`, Def. 2)
-- =========================================================================

structure TemporalGraph : Type where
  numVerts : Nat
  lifetime : Nat
  hVerts : 0 < numVerts
  hLife : 0 < lifetime
  snap : Fin lifetime → Fin numVerts → Fin numVerts → Bool
  irrefl : ∀ (t : Fin lifetime) (v : Fin numVerts), snap t v v = false
  symm : ∀ (t : Fin lifetime) (u v : Fin numVerts), snap t u v = snap t v u

/-- Temporal `k`-expression (`arXiv:2612.11340v1`, Section 2.2 Definition 2):
    1) create a vertex with label `lbl`,
    2) disjoint union of two labelled temporal graphs,
    3) add edges between distinct labels `a != b` active at the same set of times `times`,
    4) relabel `src` to `dst`. -/
inductive TempCWExpr (k lifetime : Nat) : Type where
  | create (lbl : Fin k)
  | union (e1 e2 : TempCWExpr k lifetime)
  | join (times : Fin lifetime → Bool) (a b : Fin k) (e : TempCWExpr k lifetime)
  | relabel (src dst : Fin k) (e : TempCWExpr k lifetime)

def TempCWExpr.numVerts {k lifetime : Nat} : TempCWExpr k lifetime → Nat
  | .create _ => 1
  | .union e1 e2 => e1.numVerts + e2.numVerts
  | .join _ _ _ e => e.numVerts
  | .relabel _ _ e => e.numVerts

def TempCWExpr.vertLabel {k lifetime : Nat} : (e : TempCWExpr k lifetime) → Fin e.numVerts → Fin k
  | .create lbl, _ => lbl
  | .union e1 e2, v =>
      if h : v.val < e1.numVerts then e1.vertLabel ⟨v.val, h⟩
      else e2.vertLabel ⟨v.val - e1.numVerts, by have hv := v.isLt; simp only [TempCWExpr.numVerts] at hv; omega⟩
  | .join _ _ _ e, v => e.vertLabel v
  | .relabel src dst e, v =>
      let l := e.vertLabel v
      if l = src then dst else l

def TempCWExpr.adjAt {k lifetime : Nat} :
    (e : TempCWExpr k lifetime) → Fin lifetime → Fin e.numVerts → Fin e.numVerts → Bool
  | .create _, _, _, _ => false
  | .union e1 e2, t, u, v =>
      if hu : u.val < e1.numVerts then
        if hv : v.val < e1.numVerts then e1.adjAt t ⟨u.val, hu⟩ ⟨v.val, hv⟩
        else false
      else
        if hv : v.val < e1.numVerts then false
        else e2.adjAt t
          ⟨u.val - e1.numVerts, by have hu' := u.isLt; simp only [TempCWExpr.numVerts] at hu'; omega⟩
          ⟨v.val - e1.numVerts, by have hv' := v.isLt; simp only [TempCWExpr.numVerts] at hv'; omega⟩
  | .join times a b e, t, u, v =>
      e.adjAt t u v ||
      (decide (a ≠ b) && (times t && decide (u ≠ v) &&
        ((decide (e.vertLabel u = a) && decide (e.vertLabel v = b)) ||
         (decide (e.vertLabel u = b) && decide (e.vertLabel v = a)))))
  | .relabel _ _ e, t, u, v => e.adjAt t u v

def TempCliquewidthLe (G : TemporalGraph) (k : Nat) : Prop :=
  ∃ (e : TempCWExpr k G.lifetime) (iso : Fin G.numVerts → Fin e.numVerts) (inv : Fin e.numVerts → Fin G.numVerts),
    (∀ u : Fin G.numVerts, inv (iso u) = u) ∧
    (∀ v : Fin e.numVerts, iso (inv v) = v) ∧
    ∀ (t : Fin G.lifetime) (u v : Fin G.numVerts),
      G.snap t u v = e.adjAt t (iso u) (iso v)

-- =========================================================================
-- Binary Prefix-Free Encoding & FPT Approximation Statement
-- =========================================================================

def mapFinRangeAux {n : Nat} {α : Type} (f : Fin n → α) : (k : Nat) → k ≤ n → List α
  | 0, _ => []
  | k + 1, hk =>
      mapFinRangeAux f k (Nat.le_of_lt hk) ++ [f ⟨k, hk⟩]

def listOfFin {n : Nat} {α : Type} (f : Fin n → α) : List α :=
  mapFinRangeAux f n (Nat.le_refl n)

def encodeTemporalGraphPF (G : TemporalGraph) (k : Nat) : List Bool :=
  let snapBits := encodeListPF (fun t : Fin G.lifetime =>
    encodeListPF (fun u : Fin G.numVerts =>
      encodeListPF (fun v : Fin G.numVerts => encodeBoolPF (G.snap t u v))
        (listOfFin (fun v : Fin G.numVerts => v)))
      (listOfFin (fun u : Fin G.numVerts => u)))
    (listOfFin (fun t : Fin G.lifetime => t))
  encodeNatPF G.numVerts ++ encodeNatPF G.lifetime ++ encodeNatPF k ++ snapBits

/-- Open Problem TC1297 (`arXiv:2612.11340v1`, Section 2.2):
    Does there exist an FPT approximation algorithm (running in `f(k) * poly(|G|)` time
    for computable `f` and `g`) that, given a temporal graph `G` and parameter `k >= 1`,
    accepts if `tcw(G) <= k` and whenever it accepts guarantees `tcw(G) <= g(k)`? -/
def TC1297_TemporalCliquewidthFPTApprox : Prop :=
  ∃ (tm : DetTM) (fTM gTM : DetOutTM) (f g : Nat → Nat) (c d : Nat),
    (∀ k : Nat, ∃ tf : Nat, runDetOut fTM (encodeNatPF k) tf = some (encodeNatPF (f k))) ∧
    (∀ k : Nat, ∃ tg : Nat, runDetOut gTM (encodeNatPF k) tg = some (encodeNatPF (g k))) ∧
    ∀ (G : TemporalGraph) (k : Nat),
      0 < k →
      let inp := encodeTemporalGraphPF G k
      ∃ b : Bool,
        runDet tm inp (f k * polyBound c d inp.length) = some b ∧
        (TempCliquewidthLe G k → b = true) ∧
        (b = true → TempCliquewidthLe G (g k))

-- =========================================================================
-- Sanity Witness: 2-Vertex Temporal Edge Has `tcw = 2` (and not `<= 1`)
-- =========================================================================

def tc1297WitnessTG : TemporalGraph :=
  { numVerts := 2
    lifetime := 1
    hVerts := Nat.zero_lt_succ 1
    hLife := Nat.zero_lt_one
    snap := fun _ u v => decide (u ≠ v)
    irrefl := by
      intro _t v
      rcases v with ⟨vv, hv⟩
      have h : vv = 0 ∨ vv = 1 := by omega
      rcases h with rfl | rfl <;> rfl
    symm := by
      intro _t u v
      rcases u with ⟨uv, hu⟩
      rcases v with ⟨vv, hv⟩
      have h : (uv = 0 ∨ uv = 1) ∧ (vv = 0 ∨ vv = 1) := by omega
      rcases h with ⟨rfl | rfl, rfl | rfl⟩ <;> rfl }

def tc1297WitnessExpr : TempCWExpr 2 1 :=
  .join (fun _ => true) ⟨0, Nat.zero_lt_succ 1⟩ ⟨1, Nat.succ_lt_succ Nat.zero_lt_one⟩
    (.union (.create ⟨0, Nat.zero_lt_succ 1⟩) (.create ⟨1, Nat.succ_lt_succ Nat.zero_lt_one⟩))

theorem adjAt_one_false (lifetime : Nat) :
    ∀ (e : TempCWExpr 1 lifetime) (t : Fin lifetime) (u v : Fin e.numVerts),
      e.adjAt t u v = false
  | .create _, _, _, _ => rfl
  | .union e1 e2, t, u, v => by
      dsimp [TempCWExpr.adjAt]
      split
      · split
        · exact adjAt_one_false lifetime e1 t _ _
        · rfl
      · split
        · rfl
        · exact adjAt_one_false lifetime e2 t _ _
  | .relabel _ _ e, t, u, v => adjAt_one_false lifetime e t u v
  | .join _ a b e, t, u, v => by
      rcases a with ⟨av, ha⟩
      rcases b with ⟨bv, hb⟩
      have ha0 : av = 0 := by omega
      have hb0 : bv = 0 := by omega
      subst ha0
      subst hb0
      simp [TempCWExpr.adjAt, adjAt_one_false lifetime e t u v]

theorem tc1297_sanity_witness :
    TempCliquewidthLe tc1297WitnessTG 2 ∧ ¬ TempCliquewidthLe tc1297WitnessTG 1 := by
  constructor
  · refine ⟨tc1297WitnessExpr, fun u => u, fun v => v, fun _ => rfl, fun _ => rfl, ?_⟩
    intro t u v
    rcases t with ⟨tv, ht⟩
    rcases u with ⟨uv, hu⟩
    rcases v with ⟨vv, hv⟩
    dsimp [tc1297WitnessTG] at ht hu hv
    have ht0 : tv = 0 := by omega
    have huv : (uv = 0 ∨ uv = 1) ∧ (vv = 0 ∨ vv = 1) := by omega
    subst ht0
    rcases huv with ⟨rfl | rfl, rfl | rfl⟩ <;> rfl
  · rintro ⟨e, iso, _, _, _, heq⟩
    have hsnap : tc1297WitnessTG.snap ⟨0, Nat.zero_lt_one⟩
        ⟨0, Nat.zero_lt_succ 1⟩ ⟨1, Nat.succ_lt_succ Nat.zero_lt_one⟩ = true := rfl
    have hfalse := adjAt_one_false tc1297WitnessTG.lifetime e ⟨0, Nat.zero_lt_one⟩
      (iso ⟨0, Nat.zero_lt_succ 1⟩) (iso ⟨1, Nat.succ_lt_succ Nat.zero_lt_one⟩)
    have hcomb := heq ⟨0, Nat.zero_lt_one⟩ ⟨0, Nat.zero_lt_succ 1⟩ ⟨1, Nat.succ_lt_succ Nat.zero_lt_one⟩
    rw [hsnap, hfalse] at hcomb
    cases hcomb

end DriveCurated.Batch260.TC1297
