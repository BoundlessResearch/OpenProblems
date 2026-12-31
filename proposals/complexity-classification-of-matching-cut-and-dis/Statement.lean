/-!
Open Problem TC1271 (arXiv:2212.12317v5):
Classify the computational complexity (`P` vs `NP`-complete dichotomy) of `Matching Cut`
and `Disconnected Perfect Matching` for `ℋ`-subgraph-free connected graphs, for every finite
set of forbidden subgraphs `ℋ`.

Primary Source:
- Carl Feghali, Felicia Lucke, Daniël Paulusma, and Bernard Ries,
  "Matching Cuts in Graphs of High Girth and H-Free Graphs",
  arXiv:2212.12317v5 [cs.DM], Nov 2023, Section 4 (Conclusion), Open Problem 1.
-/

namespace DriveCurated.Batch253.TC1271

/-- Append associativity proved in core Init. -/
theorem append_assoc_local {α : Type} :
    ∀ (xs ys zs : List α), (xs ++ ys) ++ zs = xs ++ (ys ++ zs)
  | [], _, _ => rfl
  | x :: xs, ys, zs => congrArg (x :: ·) (append_assoc_local xs ys zs)

/-- Prefix-injective binary encoding predicate. -/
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

theorem prefixInj_encodeNatPF : PrefixInj encodeNatPF := by
  intro a b r1 r2 h
  have res := prefixInj_tagBits (natToBits a) (natToBits b) r1 r2 h
  have ha := bitsToNat_natToBits a
  have hb := bitsToNat_natToBits b
  have hbits : bitsToNat (natToBits a) = bitsToNat (natToBits b) := congrArg bitsToNat res.1
  rw [ha, hb] at hbits
  exact ⟨hbits, res.2⟩

def encodeBoolPF (b : Bool) : List Bool := [b]

theorem prefixInj_encodeBoolPF : PrefixInj encodeBoolPF := by
  intro a b r1 r2 h
  dsimp [encodeBoolPF] at h
  injection h with ha hr
  exact ⟨ha, hr⟩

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
  have eqA := ra.1; have eqB := rb.1
  subst eqA; subst eqB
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
      have eqX := rx.1; have eqXs := rxs.1
      subst eqX; subst eqXs
      exact ⟨rfl, rxs.2⟩

/-- Deterministic single-tape Turing deciders and transducers. -/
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

structure DetTM : Type where
  numStates : Nat
  start : Fin numStates
  step : Fin numStates → Option Bool → Sum Bool (Fin numStates × Option Bool × Move)

def runDetTMLoop (tm : DetTM) (q : Fin tm.numStates) (tape : List (Option Bool)) (head : Nat) :
    Nat → Option Bool
  | 0 => none
  | fuel + 1 =>
    match tm.step q (readTape tape head) with
    | .inl ans => some ans
    | .inr (q', w, m) => runDetTMLoop tm q' (writeTape tape head w) (moveHead head m) fuel

def runDetTM (tm : DetTM) (inp : List Bool) (fuel : Nat) : Option Bool :=
  runDetTMLoop tm tm.start (inp.map some) 0 fuel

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

def InP (L : List Bool → Prop) : Prop :=
  ∃ (tm : DetTM) (c d : Nat), ∀ x : List Bool,
    ∃ b : Bool, runDetTM tm x (c * (x.length ^ d + 1)) = some b ∧ (b = true ↔ L x)

def InNP (L : List Bool → Prop) : Prop :=
  ∃ (tm : DetTM) (c d e f : Nat), ∀ x : List Bool,
    L x ↔ ∃ w : List Bool, w.length ≤ c * (x.length ^ d + 1) ∧
      runDetTM tm (encodePairPF (encodeListPF encodeBoolPF) (encodeListPF encodeBoolPF) (x, w))
        (e * (x.length ^ f + 1)) = some true

def KarpReduces (L1 L2 : List Bool → Prop) : Prop :=
  ∃ (tm : DetOutTM) (c d : Nat), ∀ x : List Bool,
    ∃ y : List Bool, runDetOut tm x (c * (x.length ^ d + 1)) = some y ∧ (L1 x ↔ L2 y)

def NPComplete (L : List Bool → Prop) : Prop :=
  InNP L ∧ ∀ L' : List Bool → Prop, InNP L' → KarpReduces L' L

/-- Simple undirected graphs, connectedness, `ℋ`-subgraph-freeness, Matching Cut, and DPM. -/
structure SimpleGraph (n : Nat) : Type where
  adj : Fin n → Fin n → Bool
  symm : ∀ u v, adj u v = adj v u
  irrefl : ∀ u, adj u u = false

inductive Reachable {n : Nat} (g : SimpleGraph n) : Fin n → Fin n → Prop
  | refl (u : Fin n) : Reachable g u u
  | step {u v w : Fin n} : Reachable g u v → g.adj v w = true → Reachable g u w

def IsConnected {n : Nat} (g : SimpleGraph n) : Prop :=
  0 < n ∧ ∀ u v : Fin n, Reachable g u v

def IsSubgraph {h n : Nat} (H : SimpleGraph h) (G : SimpleGraph n) : Prop :=
  ∃ f : Fin h → Fin n,
    (∀ u v, u ≠ v → f u ≠ f v) ∧
    (∀ u v, H.adj u v = true → G.adj (f u) (f v) = true)

def HSubgraphFree (Hs : List (Sigma SimpleGraph)) {n : Nat} (G : SimpleGraph n) : Prop :=
  ∀ item, item ∈ Hs → ¬ IsSubgraph item.2 G

def HasMatchingCut {n : Nat} (g : SimpleGraph n) : Prop :=
  ∃ part : Fin n → Bool,
    (∃ u, part u = false) ∧
    (∃ v, part v = true) ∧
    (∀ u v w, g.adj u v = true → part u ≠ part v →
      g.adj u w = true → part u ≠ part w → v = w)

def HasDisconnectedPerfectMatching {n : Nat} (g : SimpleGraph n) : Prop :=
  ∃ mate : Fin n → Fin n,
    (∀ u, g.adj u (mate u) = true ∧ mate (mate u) = u) ∧
    ∃ part : Fin n → Bool,
      (∃ u, part u = false) ∧
      (∃ v, part v = true) ∧
      (∀ u v, g.adj u v = true → part u ≠ part v → mate u = v)

/-- Canonical prefix-free graph encoding over adjacency matrix entries `(n, adj)`. -/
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

def finMatrix {n : Nat} (g : SimpleGraph n) : List (List Bool) :=
  finListFrom (fun i => finListFrom (fun j => g.adj i j) n (Nat.le_refl n)) n (Nat.le_refl n)

def encodeGraphSigma (sg : Sigma SimpleGraph) : List Bool :=
  encodePairPF encodeNatPF (encodeListPF (encodeListPF encodeBoolPF)) (sg.1, finMatrix sg.2)

theorem sigmaSimpleGraph_eq_of_finMatrix :
    ∀ {n1 n2 : Nat} (g1 : SimpleGraph n1) (g2 : SimpleGraph n2),
      n1 = n2 → finMatrix g1 = finMatrix g2 → (⟨n1, g1⟩ : Sigma SimpleGraph) = ⟨n2, g2⟩
  | n, _, g1, g2, rfl, hmat => by
    have hAdj : g1.adj = g2.adj := by
      funext i; funext j
      have hRow := finListFrom_inj
        (fun r => finListFrom (fun c => g1.adj r c) n (Nat.le_refl n))
        (fun r => finListFrom (fun c => g2.adj r c) n (Nat.le_refl n))
        n (Nat.le_refl n) (Nat.le_refl n) hmat i.val i.isLt
      exact finListFrom_inj (fun c => g1.adj i c) (fun c => g2.adj i c)
        n (Nat.le_refl n) (Nat.le_refl n) hRow j.val j.isLt
    cases g1; cases g2
    dsimp at hAdj
    subst hAdj
    rfl

theorem encodeGraphSigma_injective :
    ∀ s1 s2, encodeGraphSigma s1 = encodeGraphSigma s2 → s1 = s2 := by
  intro s1 s2 h
  rcases s1 with ⟨n1, g1⟩
  rcases s2 with ⟨n2, g2⟩
  have res := inj_of_prefixInj
    (prefixInj_encodePairPF prefixInj_encodeNatPF
      (prefixInj_encodeListPF (prefixInj_encodeListPF prefixInj_encodeBoolPF)))
    _ _ h
  injection res with hn hmat
  exact sigmaSimpleGraph_eq_of_finMatrix g1 g2 hn hmat

def MatchingCutLang (Hs : List (Sigma SimpleGraph)) (x : List Bool) : Prop :=
  ∃ (n : Nat) (g : SimpleGraph n),
    x = encodeGraphSigma ⟨n, g⟩ ∧
    IsConnected g ∧
    HSubgraphFree Hs g ∧
    HasMatchingCut g

def DPMLang (Hs : List (Sigma SimpleGraph)) (x : List Bool) : Prop :=
  ∃ (n : Nat) (g : SimpleGraph n),
    x = encodeGraphSigma ⟨n, g⟩ ∧
    IsConnected g ∧
    HSubgraphFree Hs g ∧
    HasDisconnectedPerfectMatching g

/--
Open Problem TC1271:
For every finite set `ℋ` of forbidden subgraphs, establish the `P` vs `NP`-complete
complexity classification of both `Matching Cut` and `Disconnected Perfect Matching`
on connected `ℋ`-subgraph-free graphs.
-/
def HSubgraphFreeMCAndDPMDichotomy : Prop :=
  ∀ Hs : List (Sigma SimpleGraph),
    (InP (MatchingCutLang Hs) ∨ NPComplete (MatchingCutLang Hs)) ∧
    (InP (DPMLang Hs) ∨ NPComplete (DPMLang Hs))

-- Non-vacuity sanity checks on K_3 (no matching cut) and P_4 (has DPM and matching cut)

def k3Graph : SimpleGraph 3 where
  adj u v := if u.val = v.val then false else true
  symm _ _ := by
    split <;> split <;> first | rfl | omega
  irrefl u := by simp

def p4AdjVal (u v : Nat) : Bool :=
  match u, v with
  | 0, 1 => true | 1, 0 => true
  | 1, 2 => true | 2, 1 => true
  | 2, 3 => true | 3, 2 => true
  | _, _ => false

def p4Graph : SimpleGraph 4 where
  adj u v := p4AdjVal u.val v.val
  symm u v := by
    rcases u with ⟨uv, huv⟩; rcases v with ⟨vv, hvv⟩
    cases uv with
    | zero => cases vv with
      | zero => rfl | succ v1 => cases v1 with
        | zero => rfl | succ v2 => cases v2 with
          | zero => rfl | succ v3 => cases v3 with | zero => rfl | succ _ => omega
    | succ u1 => cases u1 with
      | zero => cases vv with
        | zero => rfl | succ v1 => cases v1 with
          | zero => rfl | succ v2 => cases v2 with
            | zero => rfl | succ v3 => cases v3 with | zero => rfl | succ _ => omega
      | succ u2 => cases u2 with
        | zero => cases vv with
          | zero => rfl | succ v1 => cases v1 with
            | zero => rfl | succ v2 => cases v2 with
              | zero => rfl | succ v3 => cases v3 with | zero => rfl | succ _ => omega
        | succ u3 => cases u3 with
          | zero => cases vv with
            | zero => rfl | succ v1 => cases v1 with
              | zero => rfl | succ v2 => cases v2 with
                | zero => rfl | succ v3 => cases v3 with | zero => rfl | succ _ => omega
          | succ _ => omega
  irrefl u := by
    rcases u with ⟨uv, huv⟩
    cases uv with
    | zero => rfl | succ u1 => cases u1 with
      | zero => rfl | succ u2 => cases u2 with
        | zero => rfl | succ u3 => cases u3 with | zero => rfl | succ _ => omega

theorem sanity_k3_connected_and_no_matchingCut :
    IsConnected k3Graph ∧ ¬ HasMatchingCut k3Graph := by
  constructor
  · constructor
    · omega
    · intro u v
      by_cases huv : u.val = v.val
      · have heq : u = v := Fin.ext huv
        subst heq; exact Reachable.refl u
      · exact Reachable.step (Reachable.refl u) (by dsimp [k3Graph]; simp [huv])
  · intro h
    obtain ⟨part, ⟨u, hu⟩, ⟨v, hv⟩, hmatch⟩ := h
    have h01 : k3Graph.adj ⟨0, by omega⟩ ⟨1, by omega⟩ = true := by decide
    have h02 : k3Graph.adj ⟨0, by omega⟩ ⟨2, by omega⟩ = true := by decide
    have h10 : k3Graph.adj ⟨1, by omega⟩ ⟨0, by omega⟩ = true := by decide
    have h12 : k3Graph.adj ⟨1, by omega⟩ ⟨2, by omega⟩ = true := by decide
    have h20 : k3Graph.adj ⟨2, by omega⟩ ⟨0, by omega⟩ = true := by decide
    have h21 : k3Graph.adj ⟨2, by omega⟩ ⟨1, by omega⟩ = true := by decide
    cases hp0 : part ⟨0, by omega⟩ <;> cases hp1 : part ⟨1, by omega⟩ <;> cases hp2 : part ⟨2, by omega⟩
    · have hc : ∀ w : Fin 3, part w = false := by
        intro w; rcases w with ⟨wv, hw⟩
        cases wv with
        | zero => exact hp0
        | succ w1 => cases w1 with | zero => exact hp1 | succ w2 => cases w2 with | zero => exact hp2 | succ _ => omega
      rw [hc v] at hv; cases hv
    · have := hmatch ⟨2, by omega⟩ ⟨0, by omega⟩ ⟨1, by omega⟩ h20 (by intro e; rw [hp2, hp0] at e; cases e) h21 (by intro e; rw [hp2, hp1] at e; cases e)
      have hv0 : (0 : Nat) = 1 := congrArg Fin.val this; omega
    · have := hmatch ⟨1, by omega⟩ ⟨0, by omega⟩ ⟨2, by omega⟩ h10 (by intro e; rw [hp1, hp0] at e; cases e) h12 (by intro e; rw [hp1, hp2] at e; cases e)
      have hv0 : (0 : Nat) = 2 := congrArg Fin.val this; omega
    · have := hmatch ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩ h01 (by intro e; rw [hp0, hp1] at e; cases e) h02 (by intro e; rw [hp0, hp2] at e; cases e)
      have hv1 : (1 : Nat) = 2 := congrArg Fin.val this; omega
    · have := hmatch ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩ h01 (by intro e; rw [hp0, hp1] at e; cases e) h02 (by intro e; rw [hp0, hp2] at e; cases e)
      have hv1 : (1 : Nat) = 2 := congrArg Fin.val this; omega
    · have := hmatch ⟨1, by omega⟩ ⟨0, by omega⟩ ⟨2, by omega⟩ h10 (by intro e; rw [hp1, hp0] at e; cases e) h12 (by intro e; rw [hp1, hp2] at e; cases e)
      have hv0 : (0 : Nat) = 2 := congrArg Fin.val this; omega
    · have := hmatch ⟨2, by omega⟩ ⟨0, by omega⟩ ⟨1, by omega⟩ h20 (by intro e; rw [hp2, hp0] at e; cases e) h21 (by intro e; rw [hp2, hp1] at e; cases e)
      have hv0 : (0 : Nat) = 1 := congrArg Fin.val this; omega
    · have hc : ∀ w : Fin 3, part w = true := by
        intro w; rcases w with ⟨wv, hw⟩
        cases wv with
        | zero => exact hp0
        | succ w1 => cases w1 with | zero => exact hp1 | succ w2 => cases w2 with | zero => exact hp2 | succ _ => omega
      rw [hc u] at hu; cases hu

theorem sanity_p4_has_dpm : HasDisconnectedPerfectMatching p4Graph := by
  let mate : Fin 4 → Fin 4 := fun u =>
    match u.val with
    | 0 => ⟨1, by omega⟩
    | 1 => ⟨0, by omega⟩
    | 2 => ⟨3, by omega⟩
    | _ => ⟨2, by omega⟩
  let part : Fin 4 → Bool := fun u => !(decide (u.val = 0))
  refine ⟨mate, ?_, part, ⟨⟨0, by omega⟩, rfl⟩, ⟨⟨1, by omega⟩, rfl⟩, ?_⟩
  · intro u; rcases u with ⟨uv, huv⟩
    cases uv with
    | zero => exact ⟨rfl, rfl⟩
    | succ u1 => cases u1 with
      | zero => exact ⟨rfl, rfl⟩
      | succ u2 => cases u2 with
        | zero => exact ⟨rfl, rfl⟩
        | succ u3 => cases u3 with
          | zero => exact ⟨rfl, rfl⟩
          | succ _ => omega
  · intro u v hadj hne
    rcases u with ⟨uv, huv⟩
    rcases v with ⟨vv, hvv⟩
    cases uv with
    | zero =>
      cases vv with
      | zero => exact absurd rfl hne
      | succ v1 => cases v1 with
        | zero => rfl
        | succ v2 => cases v2 with
          | zero => cases hadj
          | succ v3 => cases v3 with | zero => cases hadj | succ _ => omega
    | succ u1 => cases u1 with
      | zero =>
        cases vv with
        | zero => rfl
        | succ v1 => cases v1 with
          | zero => exact absurd rfl hne
          | succ v2 => cases v2 with
            | zero => exact absurd rfl hne
            | succ v3 => cases v3 with | zero => exact absurd rfl hne | succ _ => omega
      | succ u2 => cases u2 with
        | zero =>
          cases vv with
          | zero => cases hadj
          | succ v1 => cases v1 with
            | zero => exact absurd rfl hne
            | succ v2 => cases v2 with
              | zero => exact absurd rfl hne
              | succ v3 => cases v3 with | zero => exact absurd rfl hne | succ _ => omega
        | succ u3 => cases u3 with
          | zero =>
            cases vv with
            | zero => cases hadj
            | succ v1 => cases v1 with
              | zero => exact absurd rfl hne
              | succ v2 => cases v2 with
                | zero => exact absurd rfl hne
                | succ v3 => cases v3 with | zero => exact absurd rfl hne | succ _ => omega
          | succ _ => omega

end DriveCurated.Batch253.TC1271
