/-!
Open Problem CS-F-CPLX-0363:
Is the Schubert vanishing problem (c_{u,v}^w = 0) in deterministic polynomial time?

Primary source:
- Igor Pak and Colleen Robichaux, "Vanishing of Schubert coefficients in probabilistic
  polynomial time" (arXiv:2509.16467, v2 December 3, 2026; FPSAC 2026, SLC 52).

Faithful Lean 4 v4.36.0 formalization of the problem statement using Lean 4 core.
-/

namespace Boundless.Curated.CS_F_CPLX_0363

/-- A permutation in the symmetric group `S_m` represented by a bijection `f` and its inverse `inv`. -/
structure Perm (m : Nat) where
  f : Fin m -> Fin m
  inv : Fin m -> Fin m
  leftInv : ∀ i, inv (f i) = i
  rightInv : ∀ i, f (inv i) = i

/-- Composition `(p * q)(i) = p(q(i))` in `S_m`. -/
def permComp {m : Nat} (p q : Perm m) : Perm m where
  f := fun i => p.f (q.f i)
  inv := fun i => q.inv (p.inv i)
  leftInv := fun i => by simp [p.leftInv, q.leftInv]
  rightInv := fun i => by simp [p.rightInv, q.rightInv]

/-- Longest permutation `w_0 ∈ S_m` sending `i ↦ m - 1 - i`. -/
def w0 (m : Nat) : Perm m where
  f := fun i => ⟨m - 1 - i.val, by omega⟩
  inv := fun i => ⟨m - 1 - i.val, by omega⟩
  leftInv := fun i => by
    apply Fin.ext
    dsimp
    omega
  rightInv := fun i => by
    apply Fin.ext
    dsimp
    omega

/-- Adjacent transposition `s_i ∈ S_m` swapping positions `i` and `i + 1` (`i + 1 < m`). -/
def swapAdj (m i : Nat) (hi : i + 1 < m) : Perm m where
  f := fun k =>
    if k.val = i then ⟨i + 1, hi⟩
    else if k.val = i + 1 then ⟨i, by omega⟩
    else k
  inv := fun k =>
    if k.val = i then ⟨i + 1, hi⟩
    else if k.val = i + 1 then ⟨i, by omega⟩
    else k
  leftInv := fun k => by
    apply Fin.ext
    by_cases h1 : k.val = i
    · simp [h1]
    · by_cases h2 : k.val = i + 1
      · simp [h2]
      · simp [h1, h2]
  rightInv := fun k => by
    apply Fin.ext
    by_cases h1 : k.val = i
    · simp [h1]
    · by_cases h2 : k.val = i + 1
      · simp [h2]
      · simp [h1, h2]

/-- Canonical embedding `S_n ↪ S_{2n}` fixing all indices `k ≥ n`. -/
def embedPerm (n : Nat) (u : Perm n) : Perm (2 * n) where
  f := fun k =>
    if hk : k.val < n then ⟨(u.f ⟨k.val, hk⟩).val, by omega⟩ else k
  inv := fun k =>
    if hk : k.val < n then ⟨(u.inv ⟨k.val, hk⟩).val, by omega⟩ else k
  leftInv := fun k => by
    apply Fin.ext
    by_cases hk : k.val < n
    · have h1 : (u.f ⟨k.val, hk⟩).val < n := (u.f ⟨k.val, hk⟩).isLt
      simp [hk, h1, u.leftInv]
    · simp [hk]
  rightInv := fun k => by
    apply Fin.ext
    by_cases hk : k.val < n
    · have h1 : (u.inv ⟨k.val, hk⟩).val < n := (u.inv ⟨k.val, hk⟩).isLt
      simp [hk, h1, u.rightInv]
    · simp [hk]

/-- Multivariate integer polynomial in `Z[x_0, ..., x_{m-1}]` represented by its coefficient
    function on exponent vectors `Fin m -> Nat`. -/
abbrev Poly (m : Nat) := (Fin m -> Nat) -> Int

/-- Top staircase monomial `x_0^{m-1} x_1^{m-2} ... x_{m-2}^1 x_{m-1}^0`. -/
def staircaseMono (m : Nat) : Poly m :=
  fun e => if ∀ i : Fin m, e i = m - 1 - i.val then 1 else 0

/-- Swap variables `x_i` and `x_{i+1}` in polynomial `P`. -/
def swapVar (m i : Nat) (hi : i + 1 < m) (P : Poly m) : Poly m :=
  fun e => P (fun k =>
    if k.val = i then e ⟨i + 1, hi⟩
    else if k.val = i + 1 then e ⟨i, by omega⟩
    else e k)

/-- Decrement coordinate `idx` of exponent vector `e` by 1. -/
def decExp {m : Nat} (e : Fin m -> Nat) (idx : Fin m) : Fin m -> Nat :=
  fun k => if k = idx then e idx - 1 else e k

/-- Divided-difference relation `Q = ∂_i P`, defined algebraically by the exact identity
    `(x_i - x_{i+1}) * Q = P - s_i P` in `Z[x_0, ..., x_{m-1}]`. -/
def isDividedDiff (m i : Nat) (hi : i + 1 < m) (P Q : Poly m) : Prop :=
  let idx0 : Fin m := ⟨i, by omega⟩
  let idx1 : Fin m := ⟨i + 1, hi⟩
  ∀ e : Fin m -> Nat,
    (if 1 ≤ e idx0 then Q (decExp e idx0) else 0) -
    (if 1 ≤ e idx1 then Q (decExp e idx1) else 0) =
    P e - swapVar m i hi P e

/-- Auxiliary Cauchy product summing `P e1 * Q e2` over all splits `e1 + e2 = e`. -/
def splitSumAux {m : Nat} (P Q : Poly m) (e : Fin m -> Nat) :
    Nat -> (Fin m -> Nat) -> (Fin m -> Nat) -> Int
  | 0, e1, e2 => P e1 * Q e2
  | j + 1, e1, e2 =>
      if hj : j < m then
        let idx : Fin m := ⟨j, hj⟩
        (List.range (e idx + 1)).foldl (fun acc a =>
          let e1' := fun k => if k = idx then a else e1 k
          let e2' := fun k => if k = idx then e idx - a else e2 k
          acc + splitSumAux P Q e j e1' e2') 0
      else
        splitSumAux P Q e j e1 e2

/-- Exact multiplication of multivariate integer polynomials in `Z[x_0, ..., x_{m-1}]`. -/
def polyMul {m : Nat} (P Q : Poly m) : Poly m :=
  fun e => splitSumAux P Q e m (fun _ => 0) (fun _ => 0)

/-- A family `S : Perm m -> Poly m` is the type-A Schubert polynomial family on `S_m` iff
    `S w_0 = x_0^{m-1} ... x_{m-2}` and `S (w s_i) = ∂_i (S w)` whenever `w(i) > w(i+1)`.
    Since every permutation in `S_m` is reached from `w_0` by right adjacent transpositions
    decreasing inversions, these two axioms uniquely determine `S w` for all `w ∈ S_m`. -/
def isSchubertFamily (m : Nat) (S : Perm m -> Poly m) : Prop :=
  (∀ e, S (w0 m) e = staircaseMono m e) ∧
  (∀ (w : Perm m) (i : Nat) (hi : i + 1 < m),
    (w.f ⟨i, by omega⟩).val > (w.f ⟨i + 1, hi⟩).val ->
    isDividedDiff m i hi (S w) (S (permComp w (swapAdj m i hi))))

/-- The type-A Schubert structure constant `c_{u,v}^w` vanishes (`c_{u,v}^w = 0`) for
    `u, v, w ∈ S_n` iff in the Schubert polynomial expansion of `S_u * S_v` in `Z[x_0, ..., x_{2n-1}]`
    (embedded in `S_{2n}`), the coefficient of `S_w` is `0`. -/
def schubertVanishes (n : Nat) (u v w : Perm n) : Prop :=
  ∀ (S : Perm (2 * n) -> Poly (2 * n)),
    isSchubertFamily (2 * n) S ->
    ∀ (terms : List (Perm (2 * n) × Int)),
      (∀ i j (hi : i < terms.length) (hj : j < terms.length),
        i ≠ j -> (terms[i]).1.f ≠ (terms[j]).1.f) ->
      (∀ e, polyMul (S (embedPerm n u)) (S (embedPerm n v)) e =
        terms.foldl (fun acc p => acc + p.2 * S p.1 e) 0) ->
      ∀ p, p ∈ terms -> p.1.f = (embedPerm n w).f -> p.2 = 0

/-- Little-endian binary encoding of a natural number (at least 1 bit). -/
def natToBitsFuel : Nat -> Nat -> List Bool
  | 0, _ => []
  | _ + 1, 0 => []
  | fuel + 1, n => (n % 2 == 1) :: natToBitsFuel fuel (n / 2)

def natToBits (n : Nat) : List Bool :=
  if n = 0 then [false] else natToBitsFuel (n + 1) n

/-- Self-delimiting binary encoding of a list of natural numbers. -/
def encodeNatList (xs : List Nat) : List Bool :=
  xs.flatMap (fun n =>
    (natToBits n).flatMap (fun b => [false, b]) ++ [true, false])

/-- One-line notation list of a permutation `u ∈ S_n`. -/
def oneLine {n : Nat} (u : Perm n) : List Nat :=
  (List.finRange n).map (fun i => (u.f i).val)

/-- Canonical binary encoding of a Schubert vanishing instance `(n, u, v, w)` in one-line notation. -/
def encodeSchubertInstance (n : Nat) (u v w : Perm n) : List Bool :=
  encodeNatList (n :: (oneLine u ++ oneLine v ++ oneLine w))

/-- Tape head movement directions for a deterministic Turing machine. -/
inductive Move where
  | left
  | stay
  | right
  deriving DecidableEq

/-- A standard single-tape deterministic Turing machine over a finite alphabet
    with symbol `0` = blank, `1` = `false`, `2` = `true`. -/
structure DetTM where
  numStates : Nat
  tapeAlpha : Nat
  hAlpha : 3 ≤ tapeAlpha
  startState : Fin numStates
  acceptState : Fin numStates
  rejectState : Fin numStates
  hDistinct : acceptState ≠ rejectState
  delta : Fin numStates -> Fin tapeAlpha -> Fin numStates × Fin tapeAlpha × Move

/-- Configuration of a single-tape deterministic Turing machine. -/
structure TMConfig (M : DetTM) where
  state : Fin M.numStates
  head : Int
  tape : Int -> Fin M.tapeAlpha

/-- Initial configuration of `M` on binary input `x`. -/
def initConfig (M : DetTM) (x : List Bool) : TMConfig M :=
  have _ := M.hAlpha
  { state := M.startState
    head := 0
    tape := fun pos =>
      if h0 : 0 ≤ pos then
        let idx := pos.toNat
        if h1 : idx < x.length then
          if x[idx] then ⟨2, by omega⟩ else ⟨1, by omega⟩
        else
          ⟨0, by omega⟩
      else
        ⟨0, by omega⟩ }

/-- One deterministic execution step of `M`. Halting states are absorbing. -/
def stepTM (M : DetTM) (cfg : TMConfig M) : TMConfig M :=
  if cfg.state = M.acceptState ∨ cfg.state = M.rejectState then
    cfg
  else
    let sym := cfg.tape cfg.head
    let (nextState, writeSym, dir) := M.delta cfg.state sym
    let nextHead := match dir with
      | Move.left => cfg.head - 1
      | Move.stay => cfg.head
      | Move.right => cfg.head + 1
    let nextTape := fun p => if p = cfg.head then writeSym else cfg.tape p
    { state := nextState, head := nextHead, tape := nextTape }

/-- Run `M` for `t` steps starting from `cfg`. -/
def runTM (M : DetTM) : Nat -> TMConfig M -> TMConfig M
  | 0, cfg => cfg
  | t + 1, cfg => runTM M t (stepTM M cfg)

/-- `M` halts on input `x` within `t` steps. -/
def DetTM.haltsIn (M : DetTM) (x : List Bool) (t : Nat) : Prop :=
  let finalCfg := runTM M t (initConfig M x)
  finalCfg.state = M.acceptState ∨ finalCfg.state = M.rejectState

/-- `M` accepts input `x` within `t` steps. -/
def DetTM.acceptsIn (M : DetTM) (x : List Bool) (t : Nat) : Prop :=
  (runTM M t (initConfig M x)).state = M.acceptState

/-- Open Problem CS-F-CPLX-0363:
    The type-A Schubert vanishing decision problem (`c_{u,v}^w = 0` for `u, v, w ∈ S_n`
    encoded in one-line notation) belongs to deterministic polynomial time `P`. -/
def OpenProblem : Prop :=
  ∃ (M : DetTM) (c k : Nat),
    ∀ (n : Nat), 1 ≤ n ->
      ∀ (u v w : Perm n),
        let x := encodeSchubertInstance n u v w
        let budget := c * (x.length + 1) ^ k
        M.haltsIn x budget ∧ (M.acceptsIn x budget ↔ schubertVanishes n u v w)

end Boundless.Curated.CS_F_CPLX_0363
