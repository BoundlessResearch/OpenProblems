/-
Boundless Curated (literature; Curated Formal Open Problems (Drive), B136db-SE702): is it decidable
whether a nondeterministic finite tree automaton is polynomially ambiguous in height?

Question: for a nondeterministic bottom-up finite tree automaton `A` and a finite ranked tree `t`,
let `amb_A(t)` be the number of accepting runs of `A` on `t`. Maletti, Nasz, Stier and Ulbricht call
`A` polynomially ambiguous in height if `amb_A(t)` is bounded by a polynomial in the height of `t`.
Gallot, Lhote and Nguyên (The structure of polynomial growth for tree automata/transducers and MSO
set queries, arXiv:2501.10270v5, November 2026, Sec. 6.1) ask: "is this property decidable, and does
it entail that the growth rate of the ambiguity is Θ(h^k) for some computable k?" Only `k = 1`
(linear ambiguity in height) is known to be decidable (their Cor. 6.3).

What `Goal` states: there is a deterministic one-tape Turing machine that halts on every binary
input and accepts exactly the encodings of well-formed tree automata `A` for which there are
`C, d` with `amb_A(t) ≤ C (height(t) + 1)^d` for every tree `t` over `A`'s ranked alphabet.

Formalisation choices:
* Caveat (strength): only the decidability half of the source's question is formalised; whether
  the growth is then `Θ(h^k)` with computable `k` is not part of `Goal`.
* An automaton has states `0, …, numStates - 1`, a ranked alphabet given by its list of arities,
  transitions `(childStates, symbol, parentState)` and accepting states. Transition and accepting
  lists must be duplicate-free, so `runCount` counts each run exactly once.
* Height: leaves have height `0`. Only trees respecting the arities are quantified over.
* Automata are encoded in unary with prefix-free tags; strings that are not encodings of
  well-formed automata are not in the language, and the machine must still halt on them.
-/
import Mathlib.Data.List.Basic

namespace Boundless.Problems.Curated.TreeAutomataHeightPolyAmbiguityDecidable

/-- A tape cell; `none` is blank. -/
abbrev Cell := Option Bool

/-- Two-way infinite tape: cells left of the head (nearest first) and from the head on. -/
structure Tape where
  left : List Cell
  right : List Cell

/-- Write `w` under the head and move one cell. -/
def move (t : Tape) (w : Cell) (goRight : Bool) : Tape :=
  if goRight then ⟨w :: t.left, t.right.tail⟩ else ⟨t.left.tail, t.left.head?.join :: w :: t.right.tail⟩

/-- Halt (accept or reject) or write, change state and move. -/
inductive Instr (q : Nat) where
  | accept | reject
  | step (next : Fin (q + 1)) (write : Cell) (goRight : Bool)

/-- Deterministic transition table: state and scanned cell. -/
abbrev Table (q : Nat) := Fin (q + 1) → Cell → Instr q

/-- Run for at most `fuel` steps: `some true`/`some false` on accept/reject, `none` if out of fuel. -/
def runHalting {q : Nat} (m : Table q) : Nat → Fin (q + 1) → Tape → Option Bool
  | 0, _, _ => none
  | fuel + 1, s, t =>
    match m s t.right.head?.join with
    | .accept => some true
    | .reject => some false
    | .step next w d => runHalting m fuel next (move t w d)

/-- Initial tape holding the input, head on its first bit. -/
def initTape (x : List Bool) : Tape := ⟨[], x.map some⟩

/-- `L` is decided by a deterministic machine that halts on every input. -/
def TotalTMDecides (L : List Bool → Prop) : Prop :=
  ∃ (q : Nat) (m : Table q), ∀ x : List Bool,
    ∃ (fuel : Nat) (res : Bool), runHalting m fuel 0 (initTape x) = some res ∧ (L x ↔ res = true)

/-- Unary, prefix-free: `1^k 0`. -/
def encodeNat (k : Nat) : List Bool := List.replicate k true ++ [false]

/-- Prefix-free encoding of a list of naturals. -/
def encodeNatList (xs : List Nat) : List Bool :=
  encodeNat xs.length ++ xs.flatMap encodeNat

/-- A finite ranked tree whose nodes carry symbol indices `sym : Nat` and a list of subtrees. -/
inductive RankedTree where
  | node (sym : Nat) (children : List RankedTree)
  deriving Repr

/-- Well-formedness of a `RankedTree` with respect to a ranked alphabet specified by its
list of symbol arities `arities : List Nat`. -/
def WellFormedTree (arities : List Nat) : RankedTree → Prop
  | .node sym cs =>
    sym < arities.length ∧
    cs.length = arities.getD sym 0 ∧
    ∀ c ∈ cs, WellFormedTree arities c

/-- Height of a finite ranked tree (leaves have height `0`; internal nodes have height
`1 + max_{c ∈ children} height(c)`). -/
def treeHeight : RankedTree → Nat
  | .node _ [] => 0
  | .node _ (c :: cs) =>
    1 + cs.foldl (fun acc t => max acc (treeHeight t)) (treeHeight c)

/-- A nondeterministic bottom-up finite tree automaton (`NFTA`) over a finite ranked
alphabet `arities`. Each transition `(childStates, sym, parentState)` fires when the
subtrees of a `sym`-labeled node evaluate to `childStates`. -/
structure NFTA where
  numStates : Nat
  arities : List Nat
  transitions : List (List Nat × Nat × Nat)
  accepting : List Nat
  deriving DecidableEq, Repr

/-- Well-formedness of an `NFTA`: nonempty state set, valid symbol indices and arities,
valid state indices, and duplicate-free transition and accepting-state lists (so each
distinct run is counted exactly once). -/
def NFTAWellFormed (A : NFTA) : Prop :=
  0 < A.numStates ∧
  A.transitions.Nodup ∧
  A.accepting.Nodup ∧
  (∀ q ∈ A.accepting, q < A.numStates) ∧
  (∀ tr ∈ A.transitions,
    tr.2.1 < A.arities.length ∧
    tr.1.length = A.arities.getD tr.2.1 0 ∧
    tr.2.2 < A.numStates ∧
    ∀ q' ∈ tr.1, q' < A.numStates)

mutual
/-- Number of distinct bottom-up runs of `A` on `t` ending in state `q`. -/
def runCount (A : NFTA) : RankedTree → Nat → Nat
  | .node sym cs, q =>
    (A.transitions.filter (fun tr => decide (tr.2.1 = sym ∧ tr.2.2 = q))).foldl
      (fun acc tr => acc + runCountList A cs tr.1) 0

/-- Product of run counts across a list of child subtrees and target child states. -/
def runCountList (A : NFTA) : List RankedTree → List Nat → Nat
  | [], [] => 1
  | t :: ts, q :: qs => runCount A t q * runCountList A ts qs
  | _, _ => 0
end

/-- Total number of distinct accepting runs of `A` on tree `t`. -/
def nftaAmbiguity (A : NFTA) (t : RankedTree) : Nat :=
  A.accepting.foldl (fun acc q => acc + runCount A t q) 0

/-- `A` is polynomially ambiguous in height if there exist $C, d \in \mathbb{N}$ such that
every well-formed tree $t \in T_\Sigma$ has at most $C \cdot (\mathrm{height}(t) + 1)^d$
accepting runs. -/
def IsPolyAmbigInHeight (A : NFTA) : Prop :=
  ∃ C d : Nat, ∀ t : RankedTree, WellFormedTree A.arities t →
    nftaAmbiguity A t ≤ C * (treeHeight t + 1) ^ d

/-- Prefix-free binary encoding of an `NFTA`. -/
def encodeNFTA (A : NFTA) : List Bool :=
  encodeNat A.numStates ++
  encodeNatList A.arities ++
  encodeNat A.transitions.length ++
  A.transitions.flatMap (fun tr =>
    encodeNatList tr.1 ++ encodeNat tr.2.1 ++ encodeNat tr.2.2) ++
  encodeNatList A.accepting

/-- The decision language of well-formed `NFTA`s that are polynomially ambiguous in height. -/
def PolyAmbigHeightLanguage : List Bool → Prop :=
  fun x => ∃ A : NFTA, NFTAWellFormed A ∧ x = encodeNFTA A ∧ IsPolyAmbigInHeight A

/-- Polynomial ambiguity in height is decidable for tree automata. -/
def Goal : Prop := TotalTMDecides PolyAmbigHeightLanguage

end Boundless.Problems.Curated.TreeAutomataHeightPolyAmbiguityDecidable
