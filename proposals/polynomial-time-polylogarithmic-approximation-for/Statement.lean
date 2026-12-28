/-!
# TC1346 — Polynomial-Time Polylogarithmic Approximation for Robust `s-t` Path

Primary source:
  Shi Li, Chenyang Xu, and Ruilong Zhang,
  "Polylogarithmic Approximations for Robust s-t Path",
  51st International Colloquium on Automata, Languages, and Programming (ICALP 2024),
  LIPIcs Vol. 297, Article 106, pp. 106:1–106:17, Sections 1 & 5 (p. 106:16).
  URL: https://drops.dagstuhl.de/storage/00lipics/lipics-vol297-icalp2024/LIPIcs.ICALP.2024.106/LIPIcs.ICALP.2024.106.pdf
  Full version: https://arxiv.org/abs/2305.16439

Verbatim open quote (`LIPIcs.ICALP.2024.106`, Section 5, p. 106:16):
  "Closing the gap for robust s-t path still remains open."

Immediately following sentence:
  "It is thus interesting to investigate whether there exists a better approximation upper
   bound or a tighter lower bound."

Full-version elaboration (`arXiv:2305.16439v2`, Section 7 "Conclusion and Open Problems"):
  "An immediate direction is to show whether there is a polynomial time algorithm with a
   polylogarithmic approximation ratio for general graphs."

Status confirmation (2024–2026):
  - Li, Xu, and Zhang achieve `O(log n log k)` approximation in quasi-polynomial time on general
    directed graphs (and polynomial time on series-parallel and bounded-treewidth graphs), while
    the best general hardness remains `Omega(log^{1-eps} k)` unless `NP subseteq DTIME(n^{poly log n})`.
    Whether a polynomial-time algorithm (deterministic or randomized) achieves any polylogarithmic
    `O(log^d (n + k))` approximation ratio on general directed graphs remains open.

Formalization notes:
  - Zero-import standalone Lean 4 `v4.36.0` formalization.
  - Fixes Batch `Domain6_TheoryCS.lean`: replaces `WordRAM` / unary-like `List Nat` encoding
    with standalone `DetOutTM` + prefix-free binary `encodeRobustSTPath` (proved `PrefixInj` in
    `prefixInj_encodeRobustSTPath`), enforces simple `s-t` paths (`nodupFin`), removes the
    spurious `+ 1` additive term on `OPT`, and captures **randomized** polynomial-time
    algorithms (`>= 3/4` success over polynomial-length random seeds `seedBits rLen seed`,
    subsuming deterministic algorithms as `c0 = 0`) that output a decoded valid simple `s-t`
    path achieving ratio `c * (log2Floor (n + k + 2) + 1) ^ d`.
  - Sanity proofs verify `prefixInj_encodeRobustSTPath`, round-trip decoding of encoded paths,
    and path costs (`2` vs `3`) on a 3-vertex 2-scenario DAG.
-/

namespace DriveCurated.Batch272.TC1346

/-! ### Prefix-Free Binary Encodings and Structural Logarithm -/

theorem append_assoc_local {α : Type} :
    ∀ (xs ys zs : List α), (xs ++ ys) ++ zs = xs ++ (ys ++ zs)
  | [], _ys, _zs => rfl
  | x :: xs, ys, zs => congrArg (x :: ·) (append_assoc_local xs ys zs)

def PrefixInj {α : Type} (enc : α → List Bool) : Prop :=
  ∀ a b r1 r2, enc a ++ r1 = enc b ++ r2 → a = b ∧ r1 = r2

theorem inj_of_prefixInj {α : Type} {enc : α → List Bool} (hp : PrefixInj enc) :
    ∀ a b, enc a = enc b → a = b := by
  intro a b h
  have h' : enc a ++ [] = enc b ++ [] := by rw [h]
  exact (hp a b [] [] h').1

def bitVal : Bool → Nat
  | false => 0
  | true => 1

def incBits : List Bool → List Bool
  | [] => [true]
  | false :: bs => true :: bs
  | true :: bs => false :: incBits bs

def natToBits : Nat → List Bool
  | 0 => []
  | n + 1 => incBits (natToBits n)

def bitsToNat : List Bool → Nat
  | [] => 0
  | b :: bs => bitVal b + 2 * bitsToNat bs

theorem bitsToNat_incBits : ∀ bs : List Bool, bitsToNat (incBits bs) = bitsToNat bs + 1
  | [] => rfl
  | false :: _ => by dsimp [incBits, bitsToNat, bitVal]; omega
  | true :: bs => by
    dsimp [incBits, bitsToNat, bitVal]
    have ih := bitsToNat_incBits bs
    omega

theorem bitsToNat_natToBits : ∀ n : Nat, bitsToNat (natToBits n) = n
  | 0 => rfl
  | n + 1 => by
    dsimp [natToBits]
    rw [bitsToNat_incBits, bitsToNat_natToBits n]

def tagBits : List Bool → List Bool
  | [] => [false]
  | b :: bs => true :: b :: tagBits bs

theorem prefixInj_tagBits : PrefixInj tagBits := by
  intro a
  induction a with
  | nil =>
    intro b r1 r2 h
    cases b with
    | nil =>
      dsimp [tagBits] at h
      injection h with _ htl
      exact ⟨rfl, htl⟩
    | cons _ _ =>
      dsimp [tagBits] at h
      cases h
  | cons b1 bs1 ih =>
    intro b r1 r2 h
    cases b with
    | nil =>
      dsimp [tagBits] at h
      cases h
    | cons b2 bs2 =>
      dsimp [tagBits] at h
      injection h with _ h1
      injection h1 with hb h2
      have res := ih bs2 r1 r2 h2
      have heq := res.1
      subst hb; subst heq
      exact ⟨rfl, res.2⟩

def encodeNatPF (n : Nat) : List Bool := tagBits (natToBits n)

def decodeNatPF : List Bool → Option (Nat × List Bool)
  | false :: rest => some (0, rest)
  | true :: b :: rest =>
      match decodeNatPF rest with
      | some (q, tail) => some (bitVal b + 2 * q, tail)
      | none => none
  | _ => none

theorem prefixInj_encodeNatPF : PrefixInj encodeNatPF := by
  intro a b r1 r2 h
  have res := prefixInj_tagBits (natToBits a) (natToBits b) r1 r2 h
  have ha := bitsToNat_natToBits a
  have hb := bitsToNat_natToBits b
  have hbits : bitsToNat (natToBits a) = bitsToNat (natToBits b) := congrArg bitsToNat res.1
  rw [ha, hb] at hbits
  exact ⟨hbits, res.2⟩

theorem decodeNatPF_tagBits (bs rest : List Bool) :
    decodeNatPF (tagBits bs ++ rest) = some (bitsToNat bs, rest) := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
      dsimp only [tagBits, List.cons_append, decodeNatPF, bitsToNat]
      rw [ih]

theorem decodeNatPF_encodeNatPF (n : Nat) (rest : List Bool) :
    decodeNatPF (encodeNatPF n ++ rest) = some (n, rest) := by
  dsimp only [encodeNatPF]
  rw [decodeNatPF_tagBits, bitsToNat_natToBits]

def encodeBoolPF (b : Bool) : List Bool := [b]

theorem prefixInj_encodeBoolPF : PrefixInj encodeBoolPF := by
  intro a b r1 r2 h
  dsimp [encodeBoolPF] at h
  injection h with ha hr
  exact ⟨ha, hr⟩

def encodeListPF {α : Type} (ea : α → List Bool) : List α → List Bool
  | [] => [false]
  | x :: xs => true :: (ea x ++ encodeListPF ea xs)

theorem prefixInj_encodeListPF {α : Type} {ea : α → List Bool}
    (ha : PrefixInj ea) : PrefixInj (encodeListPF ea) := by
  intro xs
  induction xs with
  | nil =>
    intro ys r1 r2 h
    cases ys with
    | nil =>
      dsimp [encodeListPF] at h
      injection h with _ hr
      exact ⟨rfl, hr⟩
    | cons _ _ =>
      dsimp [encodeListPF] at h
      cases h
  | cons x xs ih =>
    intro ys r1 r2 h
    cases ys with
    | nil =>
      dsimp [encodeListPF] at h
      cases h
    | cons y ys =>
      dsimp [encodeListPF] at h
      injection h with _ h1
      rw [append_assoc_local, append_assoc_local] at h1
      have rx := ha x y (encodeListPF ea xs ++ r1) (encodeListPF ea ys ++ r2) h1
      have rxs := ih ys r1 r2 rx.2
      have eqX := rx.1; have eqXs := rxs.1
      subst eqX; subst eqXs
      exact ⟨rfl, rxs.2⟩

def decodeListNatPFFuel : Nat → List Bool → Option (List Nat × List Bool)
  | 0, _ => none
  | _ + 1, false :: rest => some ([], rest)
  | fuel + 1, true :: rest =>
      match decodeNatPF rest with
      | some (x, tail1) =>
          match decodeListNatPFFuel fuel tail1 with
          | some (xs, tail2) => some (x :: xs, tail2)
          | none => none
      | none => none
  | _ + 1, [] => none

theorem decodeListNatPFFuel_encode :
    ∀ (xs : List Nat) (fuel : Nat) (rest : List Bool),
      xs.length + 1 ≤ fuel →
      decodeListNatPFFuel fuel (encodeListPF encodeNatPF xs ++ rest) = some (xs, rest)
  | [], 0, _, hf => by dsimp only [List.length] at hf; omega
  | [], _ + 1, _, _ => rfl
  | x :: xs, 0, _, hf => by dsimp only [List.length] at hf; omega
  | x :: xs, f + 1, rest, hf => by
      dsimp only [List.length] at hf
      have hfx : xs.length + 1 ≤ f := by omega
      dsimp only [encodeListPF]
      rw [List.cons_append, append_assoc_local]
      dsimp only [decodeListNatPFFuel]
      rw [decodeNatPF_encodeNatPF]
      dsimp only
      rw [decodeListNatPFFuel_encode xs f rest hfx]

def decodeListNatExact (bs : List Bool) : Option (List Nat) :=
  match decodeListNatPFFuel (bs.length + 1) bs with
  | some (xs, []) => some xs
  | _ => none

def finListFrom {n : Nat} {α : Type} (f : Fin n → α) : (k : Nat) → k ≤ n → List α
  | 0, _ => []
  | k + 1, hk => f ⟨k, hk⟩ :: finListFrom f k (Nat.le_of_lt hk)

theorem finListFrom_inj {n : Nat} {α : Type} (f1 f2 : Fin n → α) :
    ∀ (k : Nat) (hk1 : k ≤ n) (hk2 : k ≤ n),
      finListFrom f1 k hk1 = finListFrom f2 k hk2 →
      ∀ (j : Nat) (hj : j < k),
        f1 ⟨j, Nat.lt_of_lt_of_le hj hk1⟩ = f2 ⟨j, Nat.lt_of_lt_of_le hj hk2⟩
  | 0, _, _, _, _, hj => absurd hj (Nat.not_lt_zero _)
  | k + 1, hk1, hk2, heq, j, hj => by
    dsimp [finListFrom] at heq
    injection heq with hhd htl
    cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with
    | inl hlt => exact finListFrom_inj f1 f2 k (Nat.le_of_lt hk1) (Nat.le_of_lt hk2) htl j hlt
    | inr heqj =>
      subst heqj
      exact hhd

def log2FloorAux : Nat → Nat → Nat
  | 0, _ => 0
  | _, 0 => 0
  | fuel + 1, n + 1 =>
    if n + 1 < 2 then 0 else 1 + log2FloorAux fuel ((n + 1) / 2)

/-- Structural `floor(log_2 n)` for natural numbers. -/
def log2Floor (n : Nat) : Nat :=
  log2FloorAux n n

/-! ### Standalone Deterministic Transducer Model and Randomized Success Counter -/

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

def seedBits : Nat → Nat → List Bool
  | 0, _ => []
  | len + 1, s => (s % 2 == 1) :: seedBits len (s / 2)

def countTrue : (Nat → Bool) → Nat → Nat
  | _, 0 => 0
  | p, m + 1 => countTrue p m + if p m then 1 else 0

/-! ### Robust `s-t` Path on Directed Graphs (`LIPIcs.ICALP.2024.106`) -/

@[reducible]
def memFin {n : Nat} (x : Fin n) : List (Fin n) → Bool
  | [] => false
  | y :: ys => if x.val == y.val then true else memFin x ys

@[reducible]
def nodupFin {n : Nat} : List (Fin n) → Bool
  | [] => true
  | x :: xs => (!memFin x xs) && nodupFin xs

/-- A directed graph instance of Robust `s-t` Path with `numVerts` vertices, source `s`,
    sink `t`, and `numScenarios > 0` nonnegative integer edge-cost scenarios. -/
structure RobustSTPathInstance : Type where
  numVerts     : Nat
  s            : Fin numVerts
  t            : Fin numVerts
  hasEdge      : Fin numVerts → Fin numVerts → Bool
  numScenarios : Nat
  scenariosPos : 0 < numScenarios
  cost         : Fin numScenarios → Fin numVerts → Fin numVerts → Nat

def lastFin {n : Nat} (x : Fin n) : List (Fin n) → Fin n
  | [] => x
  | y :: ys => lastFin y ys

def adjChain (inst : RobustSTPathInstance) : List (Fin inst.numVerts) → Bool
  | [] => true
  | [_] => true
  | u :: v :: rest => inst.hasEdge u v && adjChain inst (v :: rest)

/-- Validity of a vertex list as a simple directed `s-t` path in `inst`. -/
def IsSimpleSTPath (inst : RobustSTPathInstance) (path : List (Fin inst.numVerts)) : Prop :=
  match path with
  | [] => False
  | v0 :: rest =>
      v0 = inst.s ∧
      lastFin v0 rest = inst.t ∧
      adjChain inst (v0 :: rest) = true ∧
      nodupFin (v0 :: rest) = true

/-- Total cost of a path under scenario `sc`. -/
def pathScenarioCost (inst : RobustSTPathInstance) (sc : Fin inst.numScenarios) :
    List (Fin inst.numVerts) → Nat
  | [] => 0
  | [_] => 0
  | u :: v :: rest => inst.cost sc u v + pathScenarioCost inst sc (v :: rest)

def maxScenarioCostAux (inst : RobustSTPathInstance) (path : List (Fin inst.numVerts)) :
    (k : Nat) → k ≤ inst.numScenarios → Nat
  | 0, _ => 0
  | k + 1, hk =>
      Nat.max (pathScenarioCost inst ⟨k, hk⟩ path)
        (maxScenarioCostAux inst path k (Nat.le_of_lt hk))

/-- Worst-case (min-max) cost of `path` across all scenarios. -/
def pathRobustCost (inst : RobustSTPathInstance) (path : List (Fin inst.numVerts)) : Nat :=
  maxScenarioCostAux inst path inst.numScenarios (Nat.le_refl inst.numScenarios)

def toFinList (n : Nat) : List Nat → Option (List (Fin n))
  | [] => some []
  | u :: us =>
      if h : u < n then
        match toFinList n us with
        | some rest => some (⟨u, h⟩ :: rest)
        | none => none
      else none

@[reducible]
def validApproxOutput (inst : RobustSTPathInstance) (bound : Nat) (out : List Bool) : Bool :=
  match decodeListNatExact out with
  | none => false
  | some raw =>
      match toFinList inst.numVerts raw with
      | none => false
      | some path =>
          match path with
          | [] => false
          | v0 :: rest =>
              (v0.val == inst.s.val) &&
              ((lastFin v0 rest).val == inst.t.val) &&
              adjChain inst (v0 :: rest) &&
              nodupFin (v0 :: rest) &&
              decide (pathRobustCost inst (v0 :: rest) ≤ bound)

def edgeMatrix {n : Nat} (hasEdge : Fin n → Fin n → Bool) : List (List Bool) :=
  finListFrom (fun u => finListFrom (fun v => hasEdge u v) n (Nat.le_refl n))
    n (Nat.le_refl n)

def costTensor {k n : Nat} (cost : Fin k → Fin n → Fin n → Nat) : List (List (List Nat)) :=
  finListFrom (fun sc =>
    finListFrom (fun u =>
      finListFrom (fun v => cost sc u v) n (Nat.le_refl n))
      n (Nat.le_refl n))
    k (Nat.le_refl k)

def encodeRobustSTPath (inst : RobustSTPathInstance) : List Bool :=
  encodeNatPF inst.numVerts ++
  (encodeNatPF inst.s.val ++
   (encodeNatPF inst.t.val ++
    (encodeNatPF inst.numScenarios ++
     (encodeListPF (encodeListPF encodeBoolPF) (edgeMatrix inst.hasEdge) ++
      encodeListPF (encodeListPF (encodeListPF encodeNatPF)) (costTensor inst.cost)))))

theorem robustSTPath_eq_of_data :
    ∀ {na nb : Nat} (sa : Fin na) (sb : Fin nb) (ta : Fin na) (tb : Fin nb)
      (ea : Fin na → Fin na → Bool) (eb : Fin nb → Fin nb → Bool)
      {ka kb : Nat} (hka : 0 < ka) (hkb : 0 < kb)
      (ca : Fin ka → Fin na → Fin na → Nat) (cb : Fin kb → Fin nb → Fin nb → Nat),
      na = nb → sa.val = sb.val → ta.val = tb.val → ka = kb →
      edgeMatrix ea = edgeMatrix eb →
      costTensor ca = costTensor cb →
      RobustSTPathInstance.mk na sa ta ea ka hka ca =
      RobustSTPathInstance.mk nb sb tb eb kb hkb cb
  | n, _, sa, sb, ta, tb, ea, eb, k, _, hka, hkb, ca, cb, rfl, hsv, htv, rfl, hedge, hcost => by
    have hs : sa = sb := Fin.ext hsv
    have ht : ta = tb := Fin.ext htv
    subst hs
    subst ht
    have he : ea = eb := by
      funext u; funext v
      have hRow := finListFrom_inj
        (fun u' => finListFrom (fun v' => ea u' v') n (Nat.le_refl n))
        (fun u' => finListFrom (fun v' => eb u' v') n (Nat.le_refl n))
        n (Nat.le_refl n) (Nat.le_refl n) hedge u.val u.isLt
      exact finListFrom_inj (fun v' => ea u v') (fun v' => eb u v')
        n (Nat.le_refl n) (Nat.le_refl n) hRow v.val v.isLt
    have hc : ca = cb := by
      funext sc; funext u; funext v
      have hSc := finListFrom_inj
        (fun s' => finListFrom (fun u' => finListFrom (fun v' => ca s' u' v') n (Nat.le_refl n)) n (Nat.le_refl n))
        (fun s' => finListFrom (fun u' => finListFrom (fun v' => cb s' u' v') n (Nat.le_refl n)) n (Nat.le_refl n))
        k (Nat.le_refl k) (Nat.le_refl k) hcost sc.val sc.isLt
      have hRow := finListFrom_inj
        (fun u' => finListFrom (fun v' => ca sc u' v') n (Nat.le_refl n))
        (fun u' => finListFrom (fun v' => cb sc u' v') n (Nat.le_refl n))
        n (Nat.le_refl n) (Nat.le_refl n) hSc u.val u.isLt
      exact finListFrom_inj (fun v' => ca sc u v') (fun v' => cb sc u v')
        n (Nat.le_refl n) (Nat.le_refl n) hRow v.val v.isLt
    subst he
    subst hc
    rfl

theorem prefixInj_encodeRobustSTPath : PrefixInj encodeRobustSTPath := by
  intro a b r1 r2 h
  cases a with | mk na sa ta ea ka hka ca =>
  cases b with | mk nb sb tb eb kb hkb cb =>
  dsimp [encodeRobustSTPath] at h
  simp only [append_assoc_local] at h
  have rn := prefixInj_encodeNatPF na nb _ _ h
  have rs := prefixInj_encodeNatPF sa.val sb.val _ _ rn.2
  have rt := prefixInj_encodeNatPF ta.val tb.val _ _ rs.2
  have rk := prefixInj_encodeNatPF ka kb _ _ rt.2
  have re := prefixInj_encodeListPF (prefixInj_encodeListPF prefixInj_encodeBoolPF) _ _ _ _ rk.2
  have rc := prefixInj_encodeListPF (prefixInj_encodeListPF (prefixInj_encodeListPF prefixInj_encodeNatPF))
    _ _ r1 r2 re.2
  exact ⟨robustSTPath_eq_of_data sa sb ta tb ea eb hka hkb ca cb rn.1 rs.1 rt.1 rk.1 re.1 rc.1, rc.2⟩

/--
**TC1346 (`LIPIcs.ICALP.2024.106`, Section 5, p. 106:16; `arXiv:2305.16439v2`, Section 7):**
Does there exist a polynomial-time (deterministic or randomized, succeeding with probability
at least `3/4`) algorithm that, given any directed graph with `n` vertices and `k` nonnegative
edge-cost scenarios having at least one `s-t` path, outputs a simple `s-t` path whose robust
cost is within a polylogarithmic factor `c * (floor(log2 (n + k + 2)) + 1)^d` of optimal?
-/
def TC1346_PolyTimePolylogRobustSTPath : Prop :=
  ∃ (tm : DetOutTM) (c0 d0 c1 d1 c d : Nat),
    0 < c1 ∧ 0 < c ∧ 0 < d ∧
    ∀ (inst : RobustSTPathInstance) (optPath : List (Fin inst.numVerts)),
      IsSimpleSTPath inst optPath →
      let inp := encodeRobustSTPath inst
      let rLen := c0 * (inp.length + 2) ^ d0
      let budget := c1 * (inp.length + 2) ^ d1
      let bound := c * (log2Floor (inst.numVerts + inst.numScenarios + 2) + 1) ^ d *
        pathRobustCost inst optPath
      4 * countTrue (fun seed =>
        match runDetOut tm (inp ++ seedBits rLen seed) budget with
        | some out => validApproxOutput inst bound out
        | none => false) (2 ^ rLen) ≥ 3 * 2 ^ rLen

/-! ### Non-Vacuity Sanity Witnesses -/

@[reducible] private def v0 : Fin 3 := ⟨0, by decide⟩
@[reducible] private def v1 : Fin 3 := ⟨1, by decide⟩
@[reducible] private def v2 : Fin 3 := ⟨2, by decide⟩

@[reducible]
private def triInst : RobustSTPathInstance where
  numVerts := 3
  s := v0
  t := v2
  hasEdge u v :=
    (u.val == 0 && v.val == 1) || (u.val == 1 && v.val == 2) || (u.val == 0 && v.val == 2)
  numScenarios := 2
  scenariosPos := Nat.zero_lt_succ 1
  cost sc u v :=
    if u.val == 0 && v.val == 2 then (if sc.val == 0 then 3 else 1)
    else 1

/-- Sanity witness: on the 3-vertex DAG (`0 → 1 → 2` and `0 → 2`), `[0, 1, 2]` is a valid
    simple `s-t` path of robust cost `2`, `[0, 2]` has robust cost `3`, and `[0, 1, 2]`
    decodes and passes `validApproxOutput triInst 2`. -/
theorem tc1346_sanity_witness :
    IsSimpleSTPath triInst [v0, v1, v2] ∧
    pathRobustCost triInst [v0, v1, v2] = 2 ∧
    IsSimpleSTPath triInst [v0, v2] ∧
    pathRobustCost triInst [v0, v2] = 3 ∧
    decodeListNatExact (encodeListPF encodeNatPF [0, 1, 2]) = some [0, 1, 2] ∧
    validApproxOutput triInst 2 (encodeListPF encodeNatPF [0, 1, 2]) = true := by
  exact ⟨⟨rfl, rfl, rfl, rfl⟩, rfl, ⟨rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩

end DriveCurated.Batch272.TC1346
