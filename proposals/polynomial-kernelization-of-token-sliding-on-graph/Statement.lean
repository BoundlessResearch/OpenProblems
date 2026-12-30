namespace DriveCurated.Batch256.TC1284

/-- Prefix-free property for binary encodings. -/
def PrefixInj {α : Type} (enc : α → List Bool) : Prop :=
  ∀ a b r1 r2 : _, enc a ++ r1 = enc b ++ r2 → a = b ∧ r1 = r2

private theorem append_assoc_local {α : Type} :
    ∀ (xs ys zs : List α), (xs ++ ys) ++ zs = xs ++ (ys ++ zs)
  | [], _, _ => rfl
  | x :: xs, ys, zs => congrArg (x :: ·) (append_assoc_local xs ys zs)

def natToBitsAux : Nat → Nat → List Bool
  | 0, _ => []
  | _ + 1, 0 => []
  | fuel + 1, n => (if n % 2 = 1 then true else false) :: natToBitsAux fuel (n / 2)

def natToBits (n : Nat) : List Bool :=
  natToBitsAux (n + 1) n

def bitsToNat : List Bool → Nat
  | [] => 0
  | b :: bs => (if b then 1 else 0) + 2 * bitsToNat bs

private theorem lt_two_pow_succ : ∀ n : Nat, n < 2 ^ (n + 1)
  | 0 => by decide
  | n + 1 => by
    have h := lt_two_pow_succ n
    change n + 1 < (2 ^ (n + 1)) * 2
    omega

private theorem bitsToNat_natToBitsAux :
    ∀ (k n : Nat), n < 2 ^ k → bitsToNat (natToBitsAux k n) = n
  | 0, n, hn => by
    change n < 1 at hn
    have h0 : n = 0 := by omega
    subst h0; rfl
  | _ + 1, 0, _ => rfl
  | k + 1, m + 1, hn => by
    have hdiv : (m + 1) / 2 < 2 ^ k := by
      change m + 1 < (2 ^ k) * 2 at hn
      omega
    have ih := bitsToNat_natToBitsAux k ((m + 1) / 2) hdiv
    simp only [natToBitsAux, bitsToNat]
    rw [ih]
    by_cases h : (m + 1) % 2 = 1 <;> simp [h] <;> omega

private theorem bitsToNat_natToBits (n : Nat) : bitsToNat (natToBits n) = n :=
  bitsToNat_natToBitsAux (n + 1) n (lt_two_pow_succ n)

def tagBits : List Bool → List Bool
  | [] => [false]
  | b :: bs => true :: b :: tagBits bs

private theorem prefixInj_tagBits : PrefixInj tagBits := by
  intro bs1
  induction bs1 with
  | nil =>
    intro bs2 r1 r2 h
    cases bs2 with
    | nil =>
      dsimp [tagBits] at h
      injection h with _ hr
      exact ⟨rfl, hr⟩
    | cons _ _ =>
      dsimp [tagBits] at h
      cases h
  | cons b1 bs1 ih =>
    intro bs2 r1 r2 h
    cases bs2 with
    | nil =>
      dsimp [tagBits] at h
      cases h
    | cons b2 bs2 =>
      dsimp [tagBits] at h
      injection h with _ h1
      injection h1 with hb h2
      have res := ih bs2 r1 r2 h2
      have eq1 := res.1
      subst hb; subst eq1
      exact ⟨rfl, res.2⟩

def encodeNatPF (n : Nat) : List Bool :=
  tagBits (natToBits n)

theorem prefixInj_encodeNatPF : PrefixInj encodeNatPF := by
  intro a b r1 r2 h
  have res := prefixInj_tagBits (natToBits a) (natToBits b) r1 r2 h
  have ha := bitsToNat_natToBits a
  have hb := bitsToNat_natToBits b
  have hbits : bitsToNat (natToBits a) = bitsToNat (natToBits b) := congrArg bitsToNat res.1
  rw [ha, hb] at hbits
  exact ⟨hbits, res.2⟩

def encodePairPF {α β : Type} (ea : α → List Bool) (eb : β → List Bool) : α × β → List Bool
  | (a, b) => ea a ++ eb b

theorem prefixInj_encodePairPF {α β : Type} {ea : α → List Bool} {eb : β → List Bool}
    (ha : PrefixInj ea) (hb : PrefixInj eb) : PrefixInj (encodePairPF ea eb) := by
  intro p1 p2 r1 r2 h
  cases p1 with | mk a1 b1 =>
  cases p2 with | mk a2 b2 =>
  dsimp [encodePairPF] at h
  rw [append_assoc_local, append_assoc_local] at h
  have ra := ha a1 a2 (eb b1 ++ r1) (eb b2 ++ r2) h
  have rb := hb b1 b2 r1 r2 ra.2
  cases ra.1; cases rb.1
  exact ⟨rfl, rb.2⟩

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
      cases rx.1; cases rxs.1
      exact ⟨rfl, rxs.2⟩

/-- Deterministic single-tape Turing transducer. -/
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

/-- Instance `(G, I_s, I_t)` of Token Sliding on `k = iS.length` tokens. -/
structure TSInst where
  numVerts : Nat
  edges : List (Nat × Nat)
  iS : List Nat
  iT : List Nat
  deriving DecidableEq

def encodeTSInstRaw : TSInst → Nat × (List (Nat × Nat) × (List Nat × List Nat))
  | inst => (inst.numVerts, (inst.edges, (inst.iS, inst.iT)))

def encodeTSInstPF (inst : TSInst) : List Bool :=
  encodePairPF encodeNatPF
    (encodePairPF (encodeListPF (encodePairPF encodeNatPF encodeNatPF))
      (encodePairPF (encodeListPF encodeNatPF) (encodeListPF encodeNatPF)))
    (encodeTSInstRaw inst)

theorem prefixInj_encodeTSInstPF : PrefixInj encodeTSInstPF := by
  intro a b r1 r2 h
  have hp :=
    (prefixInj_encodePairPF prefixInj_encodeNatPF
      (prefixInj_encodePairPF
        (prefixInj_encodeListPF (prefixInj_encodePairPF prefixInj_encodeNatPF prefixInj_encodeNatPF))
        (prefixInj_encodePairPF (prefixInj_encodeListPF prefixInj_encodeNatPF)
          (prefixInj_encodeListPF prefixInj_encodeNatPF))))
      (encodeTSInstRaw a) (encodeTSInstRaw b) r1 r2 h
  cases a; cases b
  dsimp [encodeTSInstRaw] at hp
  injection hp.1 with hnv hrest1
  injection hrest1 with hed hrest2
  injection hrest2 with hS hT
  subst hnv; subst hed; subst hS; subst hT
  exact ⟨rfl, hp.2⟩

/-- Computable membership test on `List Nat`. -/
def memNat (x : Nat) : List Nat → Bool
  | [] => false
  | y :: ys => if x = y then true else memNat x ys

/-- Computable duplicate-freeness test on `List Nat`. -/
def noDupNat : List Nat → Bool
  | [] => true
  | x :: xs => if memNat x xs then false else noDupNat xs

/-- Symmetric adjacency lookup for undirected graph `edges`. -/
def adjBool (edges : List (Nat × Nat)) (u v : Nat) : Bool :=
  edges.any (fun e => decide ((e.1 = u ∧ e.2 = v) ∨ (e.1 = v ∧ e.2 = u)))

/-- Check that `S` is an independent set in `edges`. -/
def IsIndepSet (edges : List (Nat × Nat)) (S : List Nat) : Bool :=
  S.all (fun u => S.all (fun v => if adjBool edges u v then false else true))

/-- Graph has girth at least 5 (contains neither a triangle `C_3` nor a 4-cycle `C_4`). -/
def HasGirthAtLeast5 (n : Nat) (edges : List (Nat × Nat)) : Prop :=
  (∀ a b c : Nat, a < n → b < n → c < n →
    ¬ (adjBool edges a b = true ∧ adjBool edges b c = true ∧ adjBool edges c a = true)) ∧
  (∀ a b c d : Nat, a < n → b < n → c < n → d < n → a ≠ c → b ≠ d →
    ¬ (adjBool edges a b = true ∧ adjBool edges b c = true ∧
       adjBool edges c d = true ∧ adjBool edges d a = true))

/-- Valid Token Sliding instance on a simple graph of girth at least 5. -/
def ValidTSInst (inst : TSInst) : Prop :=
  inst.edges.all (fun e => decide (e.1 < inst.numVerts ∧ e.2 < inst.numVerts ∧ e.1 ≠ e.2)) = true ∧
  HasGirthAtLeast5 inst.numVerts inst.edges ∧
  noDupNat inst.iS = true ∧
  noDupNat inst.iT = true ∧
  inst.iS.all (fun x => decide (x < inst.numVerts)) = true ∧
  inst.iT.all (fun x => decide (x < inst.numVerts)) = true ∧
  1 ≤ inst.iS.length ∧
  inst.iS.length = inst.iT.length ∧
  IsIndepSet inst.edges inst.iS = true ∧
  IsIndepSet inst.edges inst.iT = true

/-- One Token Sliding step moves a single token along an edge `{u, v}` while
maintaining an independent set of cardinality `A.length`. -/
def TSSlideStep (inst : TSInst) (A B : List Nat) : Prop :=
  noDupNat B = true ∧
  B.all (fun x => decide (x < inst.numVerts)) = true ∧
  IsIndepSet inst.edges B = true ∧
  B.length = A.length ∧
  ∃ u v : Nat,
    adjBool inst.edges u v = true ∧
    memNat u A = true ∧
    memNat v A = false ∧
    memNat u B = false ∧
    memNat v B = true ∧
    ∀ x : Nat, x ≠ u → x ≠ v → (memNat x B = true ↔ memNat x A = true)

/-- Reachability by a sequence of token slides. -/
inductive TSReachable (inst : TSInst) : List Nat → List Nat → Prop where
  | same (A B : List Nat) :
      (∀ x : Nat, memNat x A = true ↔ memNat x B = true) → TSReachable inst A B
  | step (A B C : List Nat) :
      TSSlideStep inst A B → TSReachable inst B C → TSReachable inst A C

/-- Yes-instances of Token Sliding. -/
def TSYes (inst : TSInst) : Prop :=
  TSReachable inst inst.iS inst.iT

/--
Open problem (`arXiv:2205.01009v1`, Bartier, Bousquet, Hanna, Mouawad, Siebertz, Section 1):
Does `Token Sliding` parameterized by the number of tokens `k = iS.length` possess a
polynomial kernel on graphs of girth at least `5`?
-/
def TC1284_TokenSlidingGirth5PolyKernel : Prop :=
  ∃ (tm : DetOutTM) (ct dt ck dk : Nat),
    1 ≤ ct ∧ 1 ≤ ck ∧
    ∀ inst : TSInst, ValidTSInst inst →
      ∃ inst' : TSInst,
        runDetOut tm (encodeTSInstPF inst) (ct * ((encodeTSInstPF inst).length + 2) ^ dt) =
          some (encodeTSInstPF inst') ∧
        ValidTSInst inst' ∧
        inst'.numVerts ≤ ck * (inst.iS.length + 2) ^ dk ∧
        (encodeTSInstPF inst').length ≤ ck * (inst.iS.length + 2) ^ dk ∧
        (TSYes inst ↔ TSYes inst')

/-! ## Sanity Checks -/

theorem tc1284_sanity_c3_rejected :
    ¬ HasGirthAtLeast5 3 [(0, 1), (1, 2), (2, 0)] := by
  intro h
  exact h.1 0 1 2 (by decide) (by decide) (by decide) ⟨by decide, by decide, by decide⟩

theorem tc1284_sanity_c4_rejected :
    ¬ HasGirthAtLeast5 4 [(0, 1), (1, 2), (2, 3), (3, 0)] := by
  intro h
  exact h.2 0 1 2 3 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) ⟨by decide, by decide, by decide, by decide⟩

private theorem p2_adj_ne (u v : Nat) (h : adjBool [(0, 1)] u v = true) : u ≠ v := by
  by_cases h01 : (0 = u ∧ 1 = v) ∨ (0 = v ∧ 1 = u)
  · omega
  · simp [adjBool, h01] at h

theorem tc1284_sanity_p2_girth5 : HasGirthAtLeast5 2 [(0, 1)] := by
  refine ⟨?_, ?_⟩
  · intro a b c ha hb hc ⟨hab, hbc, hca⟩
    have h1 := p2_adj_ne a b hab
    have h2 := p2_adj_ne b c hbc
    have h3 := p2_adj_ne c a hca
    omega
  · intro a b c d ha hb hc hd hac hbd ⟨hab, hbc, _, _⟩
    have h1 := p2_adj_ne a b hab
    have h2 := p2_adj_ne b c hbc
    omega

private def tsP2 : TSInst :=
  ⟨2, [(0, 1)], [0], [1]⟩

theorem tc1284_sanity_p2_valid : ValidTSInst tsP2 := by
  refine ⟨by decide, tc1284_sanity_p2_girth5, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide⟩

theorem tc1284_sanity_p2_yes : TSYes tsP2 := by
  refine TSReachable.step [0] [1] [1] ?_ (TSReachable.same [1] [1] (fun _ => Iff.rfl))
  refine ⟨by decide, by decide, by decide, by decide, 0, 1, by decide, by decide, by decide,
    by decide, by decide, ?_⟩
  intro x h0 h1
  dsimp [memNat]
  simp [h0, h1]

end DriveCurated.Batch256.TC1284
