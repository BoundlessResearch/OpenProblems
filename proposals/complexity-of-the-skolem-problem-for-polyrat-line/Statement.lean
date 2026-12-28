/-!
# SE1128: Complexity of the Skolem Problem for PolyRat Linear Recurrence Sequences

Source: Corentin Barloy, Nathanael Fijalkow, Nathan Lhote, and Filip Mazowiecki,
"A Robust Class of Linear Recurrence Sequences",
28th EACSL Annual Conference on Computer Science Logic (CSL 2020),
LIPIcs Vol. 152, Article 9, pp. 9:1-9:16.

Open question (Section 5, p. 9:14):
"We leave open the precise complexity of the Skolem problem for PolyRat."

An integer linear recurrence sequence (LRS) belongs to `PolyRat` when every root
of its characteristic polynomial is a root of a rational number (equivalently, its
characteristic polynomial divides a finite product of binomials `b * x^k - c` with
`b >= 1` and `k >= 1`). The Skolem problem asks whether the sequence attains zero
at some index `n`. For `PolyRat`, the Skolem problem is known to be decidable and
NP-hard (being NP-complete already for roots-of-unity LRS), while membership in NP
remains open.
-/

namespace Boundless.Problems.Curated.SE1128

/-- Languages over the binary alphabet. -/
abbrev Language := List Bool → Prop

/-- A tape cell; `none` is blank. -/
abbrev Cell := Option Bool

/-- Two-way infinite tape: cells to the left of the head (nearest first) and from the head on. -/
structure Tape where
  left : List Cell
  right : List Cell

/-- Write `write` under the head and move one cell. -/
def move (t : Tape) (write : Cell) (goRight : Bool) : Tape :=
  if goRight then ⟨write :: t.left, t.right.tail⟩
  else ⟨t.left.tail, t.left.head?.join :: write :: t.right.tail⟩

/-- Halt (accept or reject) or write, change state and move. -/
inductive Instruction (q : Nat) where
  | accept
  | reject
  | step (next : Fin (q + 1)) (write : Cell) (goRight : Bool)

/-- Transition table: state, scanned cell, choice bit. -/
abbrev Table (q : Nat) :=
  Fin (q + 1) → Cell → Bool → Instruction q

/-- Run with fuel; the choice bit at a step is `choose` of the remaining fuel. -/
def run {q : Nat} (m : Table q) (choose : Nat → Bool) :
    Nat → Fin (q + 1) → Tape → Bool
  | 0, _, _ => false
  | fuel + 1, state, tape =>
    match m state tape.right.head?.join (choose fuel) with
    | .accept => true
    | .reject => false
    | .step next write dir => run m choose fuel next (move tape write dir)

/-- Initial tape holding the input, head on its first bit. -/
def initTape (x : List Bool) : Tape := ⟨[], x.map some⟩

/-- Recognition within time bound `T` (deterministic when `branching = false`). -/
def TimeRecognized (branching : Bool) (T : Nat → Nat) (L : Language) : Prop :=
  ∃ (q : Nat) (m : Table q), ∀ x,
    L x ↔ ∃ choices : Nat → Bool,
      run m (fun i => branching && choices i) (T x.length) 0 (initTape x) = true

/-- Polynomial bound `c * (n + 1) ^ k`. -/
def polyBound (c k n : Nat) : Nat := c * (n + 1) ^ k

/-- Nondeterministic polynomial time (`NP`). -/
def NP (L : Language) : Prop := ∃ c k, TimeRecognized true (polyBound c k) L

/-- Prefix-free pairing `1^|x| 0 x y`. -/
def pair (x y : List Bool) : List Bool :=
  List.replicate x.length true ++ [false] ++ x ++ y

/-- Little-endian binary encoding of a natural number (no trailing zero). -/
def binary : Nat → List Bool
  | 0 => []
  | n + 1 => ((n + 1) % 2 == 1) :: binary ((n + 1) / 2)
decreasing_by omega

/-- Dense univariate integer polynomial represented by coefficient list `[c0, c1, ..., cd]`. -/
abbrev IntPoly := List Int

/-- Addition of integer polynomials. -/
def polyAdd : IntPoly → IntPoly → IntPoly
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => (a + b) :: polyAdd p q

/-- Scalar multiplication of an integer polynomial. -/
def polyScale (c : Int) (p : IntPoly) : IntPoly :=
  p.map (fun a => c * a)

/-- Multiplication of integer polynomials. -/
def polyMul : IntPoly → IntPoly → IntPoly
  | [], _ => []
  | a :: p, q => polyAdd (polyScale a q) (0 :: polyMul p q)

/-- Strip trailing zero coefficients to obtain a canonical polynomial representation. -/
def polyNormalize (p : IntPoly) : IntPoly :=
  (p.reverse.dropWhile (fun c => c == 0)).reverse

/-- Divisibility of integer polynomials in `Z[x]`. -/
def PolyDivides (p q : IntPoly) : Prop :=
  ∃ r : IntPoly, polyNormalize (polyMul p r) = polyNormalize q

/-- Binomial `b * x^k - c` whose complex roots are `k`-th roots of the rational `c / b`. -/
def ratRootFactor (b : Nat) (k : Nat) (c : Int) : IntPoly :=
  (-c) :: (List.replicate (k - 1) (0 : Int) ++ [(b : Int)])

/-- Product of a list of integer polynomials. -/
def polyProd : List IntPoly → IntPoly
  | [] => [1]
  | p :: ps => polyMul p (polyProd ps)

/-- Integer linear recurrence sequence of order `d >= 1`:
    `u(n + d) = sum_{j=0}^{d-1} coeffs[j] * u(n + j)`. -/
structure LRSInstance where
  order : Nat
  orderPos : order ≥ 1
  coeffs : List Int
  coeffsLen : coeffs.length = order
  initVals : List Int
  initLen : initVals.length = order

/-- Dot product of two integer lists. -/
def intDot : List Int → List Int → Int
  | [], _ => 0
  | _, [] => 0
  | a :: as, b :: bs => a * b + intDot as bs

/-- Advance the sliding window of the last `order` values by one step. -/
def stepLRSWindow (coeffs : List Int) (window : List Int) : List Int :=
  match window with
  | [] => []
  | _ :: rest => rest ++ [intDot coeffs window]

/-- Evaluate the `n`-th term of an integer LRS. -/
def evalLRS (L : LRSInstance) (n : Nat) : Int :=
  if n < L.order then
    L.initVals.getD n 0
  else
    let steps := n - (L.order - 1)
    let rec loop : Nat → List Int → List Int
      | 0, w => w
      | k + 1, w => loop k (stepLRSWindow L.coeffs w)
    (loop steps L.initVals).getLastD 0

/-- Characteristic polynomial `x^d - sum_{j=0}^{d-1} coeffs[j] * x^j` of an LRS. -/
def charPoly (L : LRSInstance) : IntPoly :=
  L.coeffs.map (fun a => -a) ++ [1]

/-- An integer LRS belongs to `PolyRat` iff its characteristic polynomial divides a finite
    product of binomials `b_i * x^{k_i} - c_i` with `b_i >= 1` and `k_i >= 1`. -/
def IsPolyRat (L : LRSInstance) : Prop :=
  ∃ factors : List (Nat × Nat × Int),
    (∀ f ∈ factors, f.1 ≥ 1 ∧ f.2.1 ≥ 1) ∧
    PolyDivides (charPoly L) (polyProd (factors.map (fun f => ratRootFactor f.1 f.2.1 f.2.2)))

/-- Skolem predicate: the LRS attains zero at some index `n`. -/
def HasZero (L : LRSInstance) : Prop :=
  ∃ n : Nat, evalLRS L n = 0

/-- Binary encoding of a signed integer (sign bit followed by little-endian magnitude). -/
def encodeInt (z : Int) : List Bool :=
  if z ≥ 0 then
    false :: binary z.toNat
  else
    true :: binary (-z).toNat

/-- Prefix-free binary encoding of a list of integers, linear in total bit-length. -/
def encodeIntList : List Int → List Bool
  | [] => [false]
  | z :: zs => true :: pair (encodeInt z) (encodeIntList zs)

/-- Binary encoding of an LRS instance, linear in the bit-length of its parameters. -/
def encodeLRS (L : LRSInstance) : List Bool :=
  pair (binary L.order) (pair (encodeIntList L.coeffs) (encodeIntList L.initVals))

/-- Decision language for the Skolem problem restricted to `PolyRat` LRS instances. -/
def PolyRatSkolemLanguage : Language :=
  fun x => ∃ L : LRSInstance, IsPolyRat L ∧ encodeLRS L = x ∧ HasZero L

/-- SE1128 Open Problem (CSL 2020): Does the Skolem problem for `PolyRat` linear
    recurrence sequences belong to `NP`? -/
def se1128_polyrat_skolem_in_np : Prop :=
  NP PolyRatSkolemLanguage

/-- Non-vacuity witness: the order-1 LRS `u_{n+1} = 2 * u_n` with `u_0 = 0`
    is in `PolyRat` and has a zero at index 0. -/
theorem se1128_sanity_witness :
    ∃ L : LRSInstance, IsPolyRat L ∧ HasZero L := by
  let L : LRSInstance := {
    order := 1
    orderPos := Nat.le_refl 1
    coeffs := [2]
    coeffsLen := rfl
    initVals := [0]
    initLen := rfl
  }
  refine ⟨L, ?_, ⟨0, by decide⟩⟩
  refine ⟨[(1, 1, 2)], ?_, ?_⟩
  · intro f hf
    simp at hf
    rcases hf with rfl
    exact ⟨Nat.le_refl 1, Nat.le_refl 1⟩
  · exact ⟨[1], by decide⟩

end Boundless.Problems.Curated.SE1128
