/-!
# SE971: Impossibility of O(1) Dynamic Prefix Maintenance for the Multiplicative Monoid U_1 = {0, 1}

Primary source:
  Antoine Amarilli, Louis Jachiet, and Charles Paperman,
  "Dynamic Membership for Regular Languages",
  ICALP 2021 / arXiv:2102.07728v2 [cs.FL] (04 Jun 2021), Abstract & Section 2 (Conjecture 2.3).
  URL: https://arxiv.org/abs/2102.07728

Follow-up confirming open status (2025):
  Antoine Amarilli, Corentin Barloy, Louis Jachiet, and Charles Paperman,
  "Dynamic Membership for Regular Tree Languages", arXiv:2504.17536v2 (Jul 2025)
  (continues to treat prefix-U_1 non-O(1) maintenance as a computational hypothesis).

Primary-source summary (arXiv:2102.07728v2, Abstract & Conjecture 2.3):
  Languages outside QSG reduce from the cyclic-group prefix problem (requiring
  Ω(log |w| / log log |w|) worst-case time), while QSG languages outside QLZG reduce from
  the prefix problem for the multiplicative monoid U_1 = {0, 1}, which Amarilli, Jachiet,
  and Paperman conjecture cannot be maintained in O(1) time (Conjecture 2.3: "There is no
  structure for prefix-U_1 with complexity O(1).").

Formalization notes:
  - Re-formalized from Batch 226 `Domain4_SoftwarePL.lean` to include the FULL unit-cost
    Word-RAM instruction set (`add`, `sub`, `mul`, `div`, `mod`, bitwise `and`/`or`/`xor`,
    `shiftL`/`shiftR`, `loadMem`/`storeMem`, `jz`, `jlt`, `jmp`, `halt`), fixing Batch 226's
    omission of `mul`, `div`, `mod`, `jlt` which artificially weakened this negative
    (impossibility) conjecture.
  - Word length `W = wordFactor * (Nat.log2 (n + 1) + 1)` (`Θ(log n)` bits, cells storing
    integers up to `poly(n)`), linear preprocessing `O(n)`, worst-case `O(1)` per substitution
    update and prefix-product query.
  - Sanity theorem verifies `prefixProdU1` update semantics on `[true, true, true]`.
-/

namespace DriveCurated.Batch226.SE971

/-- Prefix product of a Boolean word `w` in the multiplicative monoid `U_1 = ({0, 1}, ×)`:
    returns `true` iff every bit in positions `0 .. pos` is `true` (no `0` occurs in the prefix). -/
def prefixProdU1 (w : List Bool) (pos : Nat) : Bool :=
  (w.take (pos + 1)).all id

/-- Single-position letter substitution on a Boolean word. -/
def updateBit (w : List Bool) (idx : Nat) (b : Bool) : List Bool :=
  w.set idx b

/-- A dynamic operation on a word of length `n`: substitute position `idx` with `b`,
    or query the prefix product up to `pos`. -/
inductive DynU1Op where
  | update (idx : Nat) (b : Bool)
  | query (pos : Nat)

/-- Full unit-cost Word-RAM instruction set with word length `W` bits (arithmetic modulo `2^W`),
    including multiplication, division, modulo, bitwise operations, shifts, and comparisons. -/
inductive WordRAMInst where
  | loadConst (dst : Nat) (val : Nat)
  | mov (dst src : Nat)
  | add (dst r1 r2 : Nat)
  | sub (dst r1 r2 : Nat)
  | mul (dst r1 r2 : Nat)
  | div (dst r1 r2 : Nat)
  | mod (dst r1 r2 : Nat)
  | bitAnd (dst r1 r2 : Nat)
  | bitOr (dst r1 r2 : Nat)
  | bitXor (dst r1 r2 : Nat)
  | shiftL (dst r1 r2 : Nat)
  | shiftR (dst r1 r2 : Nat)
  | loadMem (dst addrReg : Nat)
  | storeMem (addrReg valReg : Nat)
  | jz (condReg target : Nat)
  | jlt (r1 r2 target : Nat)
  | jmp (target : Nat)
  | halt (outReg : Nat)

/-- Word-RAM machine state: program counter, register bank, and random-access memory. -/
structure WordRAMState where
  pc : Nat
  regs : Nat → Nat
  mem : Nat → Nat

/-- Execute one unit-cost Word-RAM step with word size `W` bits (values reduced mod `2^W`). -/
def stepWordRAM (prog : List WordRAMInst) (W : Nat) (st : WordRAMState) :
    WordRAMState × Option Nat :=
  let mask := 2 ^ W
  match prog[st.pc]? with
  | none => (st, some 0)
  | some (.loadConst d v) =>
    ({ st with pc := st.pc + 1, regs := fun r => if r = d then v % mask else st.regs r }, none)
  | some (.mov d s) =>
    ({ st with pc := st.pc + 1, regs := fun r => if r = d then st.regs s else st.regs r }, none)
  | some (.add d r1 r2) =>
    ({ st with pc := st.pc + 1, regs := fun r => if r = d then (st.regs r1 + st.regs r2) % mask else st.regs r }, none)
  | some (.sub d r1 r2) =>
    ({ st with pc := st.pc + 1, regs := fun r => if r = d then (st.regs r1 + mask - (st.regs r2 % mask)) % mask else st.regs r }, none)
  | some (.mul d r1 r2) =>
    ({ st with pc := st.pc + 1, regs := fun r => if r = d then (st.regs r1 * st.regs r2) % mask else st.regs r }, none)
  | some (.div d r1 r2) =>
    let q := if st.regs r2 % mask = 0 then 0 else (st.regs r1 % mask) / (st.regs r2 % mask)
    ({ st with pc := st.pc + 1, regs := fun r => if r = d then q % mask else st.regs r }, none)
  | some (.mod d r1 r2) =>
    let rem := if st.regs r2 % mask = 0 then 0 else (st.regs r1 % mask) % (st.regs r2 % mask)
    ({ st with pc := st.pc + 1, regs := fun r => if r = d then rem % mask else st.regs r }, none)
  | some (.bitAnd d r1 r2) =>
    ({ st with pc := st.pc + 1, regs := fun r => if r = d then (st.regs r1 &&& st.regs r2) % mask else st.regs r }, none)
  | some (.bitOr d r1 r2) =>
    ({ st with pc := st.pc + 1, regs := fun r => if r = d then (st.regs r1 ||| st.regs r2) % mask else st.regs r }, none)
  | some (.bitXor d r1 r2) =>
    ({ st with pc := st.pc + 1, regs := fun r => if r = d then (st.regs r1 ^^^ st.regs r2) % mask else st.regs r }, none)
  | some (.shiftL d r1 r2) =>
    ({ st with pc := st.pc + 1, regs := fun r => if r = d then (st.regs r1 <<< (st.regs r2 % (W + 1))) % mask else st.regs r }, none)
  | some (.shiftR d r1 r2) =>
    ({ st with pc := st.pc + 1, regs := fun r => if r = d then (st.regs r1 >>> (st.regs r2 % (W + 1))) % mask else st.regs r }, none)
  | some (.loadMem d a) =>
    ({ st with pc := st.pc + 1, regs := fun r => if r = d then st.mem (st.regs a) % mask else st.regs r }, none)
  | some (.storeMem a v) =>
    ({ st with pc := st.pc + 1, mem := fun m => if m = st.regs a then st.regs v % mask else st.mem m }, none)
  | some (.jz c tgt) =>
    ({ st with pc := if st.regs c = 0 then tgt else st.pc + 1 }, none)
  | some (.jlt r1 r2 tgt) =>
    ({ st with pc := if st.regs r1 % mask < st.regs r2 % mask then tgt else st.pc + 1 }, none)
  | some (.jmp tgt) =>
    ({ st with pc := tgt }, none)
  | some (.halt outR) =>
    (st, some (st.regs outR % mask))

/-- Run a Word-RAM program for at most `steps` instructions. -/
def runWordRAM (prog : List WordRAMInst) (W : Nat) :
    Nat → WordRAMState → WordRAMState × Option Nat
  | 0, st => (st, none)
  | s + 1, st =>
    match stepWordRAM prog W st with
    | (st', some out) => (st', some out)
    | (st', none) => runWordRAM prog W s st'

/-- A dynamic Word-RAM data structure for the prefix problem of `U_1 = ({0, 1}, ×)`. -/
structure DynamicU1WordRAM where
  prepProg : List WordRAMInst
  updateProg : List WordRAMInst
  queryProg : List WordRAMInst
  wordFactor : Nat
  wordFactorPos : wordFactor ≥ 1

/-- Correctness of a dynamic Word-RAM data structure for `prefix-U_1` over arbitrary operation
    sequences on every initial word `w0` of length `n ≥ 1`, within linear preprocessing time
    `T_prep(n)` and worst-case per-operation time `T_op(n)`. -/
def DynamicU1WordRAM.IsCorrectWithin (ds : DynamicU1WordRAM)
    (T_prep T_op : Nat → Nat) : Prop :=
  ∀ (w0 : List Bool), w0.length ≥ 1 →
    let n := w0.length
    let W := ds.wordFactor * (Nat.log2 (n + 1) + 1)
    let initMem : Nat → Nat := fun i =>
      if i = 0 then n
      else if i ≤ n then if w0.getD (i - 1) false then 1 else 0
      else 0
    let initSt : WordRAMState := ⟨0, fun _ => 0, initMem⟩
    match runWordRAM ds.prepProg W (T_prep n) initSt with
    | (_, none) => False
    | (st0, some _) =>
      ∀ (ops : List DynU1Op),
        let rec checkOps (curW : List Bool) (st : WordRAMState) : List DynU1Op → Prop
          | [] => True
          | .update idx b :: rest =>
            idx < n →
            let stIn : WordRAMState :=
              { st with pc := 0, regs := fun r => if r = 0 then idx else if r = 1 then (if b then 1 else 0) else 0 }
            match runWordRAM ds.updateProg W (T_op n) stIn with
            | (_, none) => False
            | (st', some _) => checkOps (updateBit curW idx b) st' rest
          | .query pos :: rest =>
            pos < n →
            let stIn : WordRAMState :=
              { st with pc := 0, regs := fun r => if r = 0 then pos else 0 }
            match runWordRAM ds.queryProg W (T_op n) stIn with
            | (_, none) => False
            | (st', some ans) =>
              (ans ≠ 0 ↔ prefixProdU1 curW pos = true) ∧ checkOps curW st' rest
        checkOps w0 st0 ops

/-- **SE971 (Amarilli, Jachiet & Paperman 2021, Conjecture 2.3)**:
    On the full unit-cost Word-RAM model with logarithmic word length `W = Θ(log n)`, there
    does not exist a dynamic data structure with `O(n)` preprocessing time that maintains the
    prefix problem for the multiplicative monoid `U_1 = ({0, 1}, ×)` in `O(1)` worst-case
    time per substitution update and prefix query. -/
def DynamicU1PrefixNotO1 : Prop :=
  ¬ ∃ (ds : DynamicU1WordRAM) (c_prep c_op : Nat),
      c_prep ≥ 1 ∧ c_op ≥ 1 ∧
      ds.IsCorrectWithin (fun n => c_prep * (n + 1)) (fun _ => c_op)

/-- Sanity theorem: `prefixProdU1` flips from `true` to `false` after setting index 1 to `false`. -/
theorem sanity_prefix_update :
    prefixProdU1 [true, true, true] 2 = true ∧
    prefixProdU1 (updateBit [true, true, true] 1 false) 2 = false := by
  decide

end DriveCurated.Batch226.SE971
