/-!
Open Problem TC1274 (arXiv:2612.15100v1, Dec 2026; Sundar 1991):
For longer keys, does there exist a deterministic dynamic dictionary in the cell-probe
model using `O(N^k)` memory words of `w` bits that supports insertions, deletions,
and lookups in constant amortized time?

Primary Source:
- Sorrachai Yingchareonthawornchai and Goran Zuzic,
  "Constant-Time Dynamic Dictionaries Need Randomness",
  arXiv:2612.15100v1 [cs.DS], Dec 2026, Section 2 (Model) and Section 7 (Space: Sundar 1991).
- Rajamani Sundar, "A lower bound for the dictionary problem under a hashing model",
  FOCS 1991, pp. 612-621.
-/

namespace DriveCurated.Batch254.TC1274

/-- Finite cell-probe decision tree over `S` memory cells of word width `w` bits (`2^w` values),
    matching the cell-probe model of Yao (1981) and `arXiv:2612.15100v1` Section 2.1. -/
inductive CellOpTree (S w : Nat) (Ans : Type) : Type
  | ret (a : Ans)
  | read (cell : Fin S) (next : Fin (2 ^ w) → CellOpTree S w Ans)
  | write (cell : Fin S) (val : Fin (2 ^ w)) (next : CellOpTree S w Ans)

def writeMem {S w : Nat} (mem : Fin S → Fin (2 ^ w)) (c : Fin S) (v : Fin (2 ^ w)) :
    Fin S → Fin (2 ^ w) :=
  fun c' => if c' = c then v else mem c'

/-- Execute a finite cell-probe decision tree, returning `(answer, updatedMem, numProbes)`. -/
def runCellOpTree {S w : Nat} {Ans : Type} :
    CellOpTree S w Ans → (Fin S → Fin (2 ^ w)) → Ans × (Fin S → Fin (2 ^ w)) × Nat
  | .ret a, mem => (a, mem, 0)
  | .read c next, mem =>
    let res := runCellOpTree (next (mem c)) mem
    (res.1, res.2.1, res.2.2 + 1)
  | .write c v next, mem =>
    let res := runCellOpTree next (writeMem mem c v)
    (res.1, res.2.1, res.2.2 + 1)

/-- Deterministic dynamic dictionary structure with `S` cells of `w`-bit words. -/
structure CellProbeDict (S w : Nat) : Type where
  initMem : Fin S → Fin (2 ^ w)
  insertTree : Fin (2 ^ w) → CellOpTree S w Unit
  deleteTree : Fin (2 ^ w) → CellOpTree S w Unit
  lookupTree : Fin (2 ^ w) → CellOpTree S w Bool

inductive DictOp (w : Nat) : Type
  | insert (k : Fin (2 ^ w))
  | delete (k : Fin (2 ^ w))
  | lookup (k : Fin (2 ^ w))
  deriving DecidableEq

def memKey {w : Nat} (k : Fin (2 ^ w)) : List (Fin (2 ^ w)) → Bool
  | [] => false
  | x :: xs => decide (x = k) || memKey k xs

def eraseKey {w : Nat} (k : Fin (2 ^ w)) : List (Fin (2 ^ w)) → List (Fin (2 ^ w))
  | [] => []
  | x :: xs => if x = k then eraseKey k xs else x :: eraseKey k xs

/-- Valid dictionary operation sequence maintaining at most `N` active keys at every step
    (distinct non-duplicate inserts and deletions of currently present keys). -/
def ValidDictSeqFrom (N w : Nat) : List (Fin (2 ^ w)) → List (DictOp w) → Prop
  | _, [] => True
  | act, .insert k :: rest =>
    memKey k act = false ∧ act.length < N ∧ ValidDictSeqFrom N w (k :: act) rest
  | act, .delete k :: rest =>
    memKey k act = true ∧ ValidDictSeqFrom N w (eraseKey k act) rest
  | act, .lookup _ :: rest =>
    ValidDictSeqFrom N w act rest

def ValidDictSeq (N w : Nat) (ops : List (DictOp w)) : Prop :=
  ValidDictSeqFrom N w [] ops

/-- Execute an operation sequence, returning `(allLookupsCorrect, totalCellProbes)`. -/
def execTrace {S w : Nat} (D : CellProbeDict S w) (mem : Fin S → Fin (2 ^ w))
    (act : List (Fin (2 ^ w))) : List (DictOp w) → Bool × Nat
  | [] => (true, 0)
  | .insert k :: rest =>
    let r1 := runCellOpTree (D.insertTree k) mem
    let r2 := execTrace D r1.2.1 (k :: act) rest
    (r2.1, r1.2.2 + r2.2)
  | .delete k :: rest =>
    let r1 := runCellOpTree (D.deleteTree k) mem
    let r2 := execTrace D r1.2.1 (eraseKey k act) rest
    (r2.1, r1.2.2 + r2.2)
  | .lookup k :: rest =>
    let r1 := runCellOpTree (D.lookupTree k) mem
    let r2 := execTrace D r1.2.1 act rest
    (decide (r1.1 = memKey k act) && r2.1, r1.2.2 + r2.2)

/--
Open Problem TC1274 (Sundar 1991; `arXiv:2612.15100v1`, Section 7):
Do there exist constants `k, T ≥ 1` such that for every capacity `N ≥ 2` and every
key bit-length `w` with `N ≤ 2 ^ w`, there is a deterministic cell-probe dynamic
dictionary using `S ≤ N ^ k` memory cells of `w` bits supporting insertions,
deletions, and lookups in `T` amortized probes per operation (up to additive
start-up potential `P`)?
-/
def TC1274_SundarPolySpaceConstantAmortized : Prop :=
  ∃ (k T : Nat), 1 ≤ k ∧ 1 ≤ T ∧
    ∀ (N w : Nat), 2 ≤ N → N ≤ 2 ^ w →
      ∃ (S : Nat) (D : CellProbeDict S w) (P : Nat),
        1 ≤ S ∧ S ≤ N ^ k ∧
        ∀ (ops : List (DictOp w)),
          ValidDictSeq N w ops →
          (execTrace D D.initMem [] ops).1 = true ∧
          (execTrace D D.initMem [] ops).2 ≤ T * ops.length + P

-- =========================================================================
-- Non-Vacuity Sanity Checks (`N = 2, w = 2, S = 4` direct-indexed table)
-- =========================================================================

theorem memKey_eraseKey {w : Nat} (c k : Fin (2 ^ w)) :
    ∀ xs : List (Fin (2 ^ w)),
      memKey c (eraseKey k xs) = (if decide (c = k) then false else memKey c xs)
  | [] => by cases decide (c = k) <;> rfl
  | x :: xs => by
    dsimp [eraseKey]
    split
    · rename_i hxk
      rw [memKey_eraseKey c k xs]
      by_cases hck : c = k
      · rw [decide_eq_true hck]; rfl
      · have hxc : x ≠ c := fun h => hck (by rw [← h, hxk])
        dsimp [memKey]
        rw [decide_eq_false hck, decide_eq_false hxc]
        rfl
    · rename_i hxk
      dsimp [memKey]
      rw [memKey_eraseKey c k xs]
      by_cases hck : c = k
      · have hxc : x ≠ c := fun h => hxk (by rw [h, hck])
        rw [decide_eq_true hck, decide_eq_false hxc]
        rfl
      · rw [decide_eq_false hck]; rfl

/-- Direct-indexed `4`-cell table for `N = 2`, `w = 2` (`1` probe per operation). -/
def directDict22 : CellProbeDict (2 ^ 2) 2 where
  initMem := fun _ => ⟨0, by decide⟩
  insertTree k := .write k ⟨1, by decide⟩ (.ret ())
  deleteTree k := .write k ⟨0, by decide⟩ (.ret ())
  lookupTree k := .read k (fun v => .ret (decide (v.val = 1)))

theorem directDict22_inv :
    ∀ (ops : List (DictOp 2)) (mem : Fin (2 ^ 2) → Fin (2 ^ 2)) (act : List (Fin (2 ^ 2))),
      (∀ c : Fin (2 ^ 2), (mem c).val = if memKey c act = true then 1 else 0) →
      ValidDictSeqFrom 2 2 act ops →
      (execTrace directDict22 mem act ops).1 = true ∧
      (execTrace directDict22 mem act ops).2 ≤ ops.length
  | [], _, _, _, _ => ⟨rfl, Nat.le_refl 0⟩
  | .insert k :: rest, mem, act, hInv, hVal => by
    dsimp [execTrace, directDict22, runCellOpTree]
    have hInv' : ∀ c : Fin (2 ^ 2),
        (writeMem mem k ⟨1, by decide⟩ c).val =
        if memKey c (k :: act) = true then 1 else 0 := by
      intro c
      by_cases hck : c = k
      · subst hck
        simp [writeMem, memKey]
      · have hkc : k ≠ c := fun h => hck h.symm
        simp [writeMem, memKey, hck, hkc, hInv c]
    have ih := directDict22_inv rest (writeMem mem k ⟨1, by decide⟩) (k :: act) hInv' hVal.2.2
    dsimp [directDict22] at ih
    exact ⟨ih.1, by rw [Nat.add_comm 1]; exact Nat.succ_le_succ ih.2⟩
  | .delete k :: rest, mem, act, hInv, hVal => by
    dsimp [execTrace, directDict22, runCellOpTree]
    have hInv' : ∀ c : Fin (2 ^ 2),
        (writeMem mem k ⟨0, by decide⟩ c).val =
        if memKey c (eraseKey k act) = true then 1 else 0 := by
      intro c
      dsimp [writeMem]
      rw [memKey_eraseKey c k act]
      by_cases hck : c = k
      · subst hck
        simp
      · simp [hck, hInv c]
    have ih := directDict22_inv rest (writeMem mem k ⟨0, by decide⟩) (eraseKey k act) hInv' hVal.2
    dsimp [directDict22] at ih
    exact ⟨ih.1, by rw [Nat.add_comm 1]; exact Nat.succ_le_succ ih.2⟩
  | .lookup k :: rest, mem, act, hInv, hVal => by
    dsimp [execTrace, directDict22, runCellOpTree]
    have ih := directDict22_inv rest mem act hInv hVal
    dsimp [directDict22] at ih
    have hkVal := hInv k
    have hEqBool : decide ((mem k).val = 1) = memKey k act := by
      cases hmk : memKey k act with
      | false =>
        rw [hmk] at hkVal
        dsimp at hkVal
        rw [hkVal]
        rfl
      | true =>
        rw [hmk] at hkVal
        dsimp at hkVal
        rw [hkVal]
        rfl
    constructor
    · simp [hEqBool]; exact ih.1
    · rw [Nat.add_comm 1]; exact Nat.succ_le_succ ih.2

theorem sanity_directDict22_works :
    ∀ (ops : List (DictOp 2)),
      ValidDictSeq 2 2 ops →
      (execTrace directDict22 directDict22.initMem [] ops).1 = true ∧
      (execTrace directDict22 directDict22.initMem [] ops).2 ≤ ops.length := by
  intro ops hVal
  apply directDict22_inv ops directDict22.initMem [] _ hVal
  intro c
  rfl

end DriveCurated.Batch254.TC1274
