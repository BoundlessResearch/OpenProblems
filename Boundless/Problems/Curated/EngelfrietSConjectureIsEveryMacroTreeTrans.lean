/-
Boundless Curated (literature; Curated Formal Open Problems (Drive), B145db-SE728): Engelfriet's
conjecture — is every macro tree translation with linear increase of the number of distinct output
subtrees realised by an attributed tree transducer with look-around?

Source: Sebastian Maneth, "Definability Results for Tree Transducers", abstract in Dagstuhl Seminar
23202 "Regular Transformations", Dagstuhl Reports 13(5), 2023, pp. 96–131: "the conjecture (of Joost
Engelfriet), that a macro tree translation can be realised by an attributed transducer (with
look-around) if and only if the translation has linear increase of the number of distinct output
subtrees with respect to the input tree size." Gallot, Maneth, Nakano and Peyrat
(arXiv:2307.16500v4, 2024, conclusion) call it "one major open problem in the field".

What `Goal` states (the open direction only): for every total deterministic macro tree transducer
`M` with regular look-ahead whose translation has linearly many distinct output subtrees (there is
`c` with at most `c · |t|` distinct subtrees in `M(t)` for every input tree `t`), there is a
noncircular deterministic attributed tree transducer with regular look-around computing the same
translation. The converse direction is elementary: every node of an attributed transducer's output
is produced by a right-hand-side position of some rule instance at some input node, so the output
has at most (number of attributes · maximal rule size) · |t| distinct subtrees.

Modelling choices:
* Ranked alphabets `Fin n` with a rank function; trees are `RawTree n`, and only well-ranked input
  trees are considered. The input alphabet has a nullary symbol; a nullary output symbol `sOut0`
  serves as a fallback value that never occurs for well-formed transducers on well-ranked inputs.
* Macro tree transducer with look-ahead: a deterministic bottom-up automaton `laStep` on the input;
  for each state `q` (with parameter rank `stateRank q`), input symbol `s` and the look-ahead states
  of the children, one right-hand side built from output symbols, parameters `yⱼ` and calls
  `q'(xᵢ, …)` on children. The initial state has rank 0.
* Attributed tree transducer with look-around: synthesized and inherited attributes; the rules at a
  node depend on its symbol, its bottom-up look-ahead state and a top-down state computed from the
  parent's top-down state, the parent's symbol, the child index and the look-ahead states of all
  siblings (together these express any regular look-around). Synthesized attributes of a node and
  inherited attributes of its children are defined from inherited attributes of the node and
  synthesized attributes of its children; inherited attributes of the root are defined from
  synthesized attributes of the root. Noncircularity on an input tree is witnessed by a ranking of
  attribute instances that strictly decreases along every dependency; the output is the value of the
  designated synthesized attribute at the root.
-/
namespace Boundless.Problems.Curated.EngelfrietAttLinearSubtrees

/-- A ranked alphabet: `numSyms` symbols with ranks. -/
structure RankedAlphabet where
  numSyms : Nat
  rank : Fin numSyms → Nat

/-- Finite ordered trees labelled by `Fin n`. -/
inductive RawTree (n : Nat) where
  | node (sym : Fin n) (children : List (RawTree n))

/-- Every node has as many children as the rank of its label. -/
def WellRanked (S : RankedAlphabet) : RawTree S.numSyms → Prop
  | .node s cs => cs.length = S.rank s ∧ ∀ c ∈ cs, WellRanked S c

/-- Number of nodes. -/
def treeSize {n : Nat} : RawTree n → Nat
  | .node _ cs => 1 + (cs.map treeSize).sum

/-- All subtrees (with repetitions). -/
def allSubtrees {n : Nat} : RawTree n → List (RawTree n)
  | .node s cs => .node s cs :: cs.flatMap allSubtrees

/-- Linear increase of the number of distinct output subtrees. -/
def LinearDistinctSubtrees {SIn SOut : RankedAlphabet}
    (f : RawTree SIn.numSyms → RawTree SOut.numSyms) : Prop :=
  ∃ c : Nat, ∀ (t : RawTree SIn.numSyms) (subs : List (RawTree SOut.numSyms)),
    WellRanked SIn t → subs.Nodup → (∀ u ∈ subs, u ∈ allSubtrees (f t)) →
      subs.length ≤ c * treeSize t

/-! ### Macro tree transducers with regular look-ahead -/

/-- Right-hand sides: parameter `yⱼ`, output symbol, or call `q(xᵢ, params)`. -/
inductive MttRhs (nOut numStates : Nat) where
  | param (j : Nat)
  | outNode (f : Fin nOut) (args : List (MttRhs nOut numStates))
  | call (q : Fin numStates) (childIdx : Nat) (params : List (MttRhs nOut numStates))

/-- Right-hand sides respect output ranks, input rank `inRank`, parameter count and state ranks. -/
def MttRhs.WellFormed {SOut : RankedAlphabet} {numStates : Nat}
    (stateRank : Fin numStates → Nat) (inRank numParams : Nat) :
    MttRhs SOut.numSyms numStates → Prop
  | .param j => j < numParams
  | .outNode f args =>
      args.length = SOut.rank f ∧ ∀ e ∈ args, e.WellFormed stateRank inRank numParams
  | .call q i params =>
      i < inRank ∧ params.length = stateRank q ∧
        ∀ e ∈ params, e.WellFormed stateRank inRank numParams

/-- Total deterministic macro tree transducer with bottom-up regular look-ahead. -/
structure MTTR (SIn SOut : RankedAlphabet) where
  numStates : Nat
  stateRank : Fin numStates → Nat
  q0 : Fin numStates
  numLA : Nat
  laStep : Fin SIn.numSyms → List (Fin numLA) → Fin numLA
  rule : Fin numStates → Fin SIn.numSyms → List (Fin numLA) → MttRhs SOut.numSyms numStates

/-- The initial state has rank 0 and every rule is well formed. -/
def MTTR.WellFormed {SIn SOut : RankedAlphabet} (M : MTTR SIn SOut) : Prop :=
  M.stateRank M.q0 = 0 ∧
  ∀ (q : Fin M.numStates) (s : Fin SIn.numSyms) (la : List (Fin M.numLA)),
    la.length = SIn.rank s → (M.rule q s la).WellFormed M.stateRank (SIn.rank s) (M.stateRank q)

/-- Look-ahead state of a tree. -/
def evalLA {SIn SOut : RankedAlphabet} (M : MTTR SIn SOut) :
    RawTree SIn.numSyms → Fin M.numLA
  | .node s cs => M.laStep s (cs.map (evalLA M))

/-- Evaluate a right-hand side, given the meaning of calls and the parameter values. -/
def evalMttRhs {nOut numStates : Nat} (dflt : RawTree nOut)
    (callVal : Fin numStates → Nat → List (RawTree nOut) → RawTree nOut)
    (env : List (RawTree nOut)) : MttRhs nOut numStates → RawTree nOut
  | .param j => env.getD j dflt
  | .outNode f args => .node f (args.map (evalMttRhs dflt callVal env))
  | .call q i params => callVal q i (params.map (evalMttRhs dflt callVal env))

/-- Meaning of an input tree: for each state and parameter values, the output tree. -/
def mttSem {SIn SOut : RankedAlphabet} (M : MTTR SIn SOut) (dflt : RawTree SOut.numSyms) :
    RawTree SIn.numSyms → Fin M.numStates → List (RawTree SOut.numSyms) → RawTree SOut.numSyms
  | .node s cs => fun q env =>
      let kids := cs.map (mttSem M dflt)
      evalMttRhs dflt (fun q' i ps => match kids[i]? with
        | some g => g q' ps
        | none => dflt) env (M.rule q s (cs.map (evalLA M)))

/-- The translation of `M` (fallback leaf `sOut0`). -/
def mttTrans {SIn SOut : RankedAlphabet} (M : MTTR SIn SOut) (sOut0 : Fin SOut.numSyms)
    (t : RawTree SIn.numSyms) : RawTree SOut.numSyms :=
  mttSem M (.node sOut0 []) t M.q0 []

/-! ### Attributed tree transducers with regular look-around -/

/-- Node positions: child indices from the root. -/
abbrev TreePath := List Nat

/-- Subtree at a position, if it exists. -/
def subtreeAt? {n : Nat} : RawTree n → TreePath → Option (RawTree n)
  | t, [] => some t
  | .node _ cs, i :: rest =>
      match cs[i]? with
      | some c => subtreeAt? c rest
      | none => none

/-- Attribute occurrences in a rule: inherited `b` of the current node, synthesized `a` of child
`i`, or synthesized `a` of the root (root rules only). -/
inductive AttrRef (numSyn numInh : Nat) where
  | selfInh (b : Fin numInh)
  | childSyn (i : Nat) (a : Fin numSyn)
  | rootSyn (a : Fin numSyn)

/-- Right-hand sides of attribute rules. -/
inductive AttRhs (nOut numSyn numInh : Nat) where
  | ref (r : AttrRef numSyn numInh)
  | outNode (f : Fin nOut) (args : List (AttRhs nOut numSyn numInh))

/-- Well formed at an internal rule of a node of rank `inRank`. -/
def AttRhs.WellFormedNode {SOut : RankedAlphabet} {numSyn numInh : Nat} (inRank : Nat) :
    AttRhs SOut.numSyms numSyn numInh → Prop
  | .ref (.selfInh _) => True
  | .ref (.childSyn i _) => i < inRank
  | .ref (.rootSyn _) => False
  | .outNode f args => args.length = SOut.rank f ∧ ∀ e ∈ args, e.WellFormedNode inRank

/-- Well formed at a root rule (only synthesized attributes of the root). -/
def AttRhs.WellFormedRoot {SOut : RankedAlphabet} {numSyn numInh : Nat} :
    AttRhs SOut.numSyms numSyn numInh → Prop
  | .ref (.rootSyn _) => True
  | .ref (.selfInh _) => False
  | .ref (.childSyn _ _) => False
  | .outNode f args => args.length = SOut.rank f ∧ ∀ e ∈ args, e.WellFormedRoot

/-- Deterministic attributed tree transducer with regular look-around. -/
structure ATT (SIn SOut : RankedAlphabet) where
  numSyn : Nat
  syn0 : Fin numSyn
  numInh : Nat
  numBU : Nat
  buStep : Fin SIn.numSyms → List (Fin numBU) → Fin numBU
  numTD : Nat
  tdInit : Fin numTD
  tdStep : Fin numTD → Fin SIn.numSyms → Nat → List (Fin numBU) → Fin numTD
  rootInhRule : Fin numInh → AttRhs SOut.numSyms numSyn numInh
  synRule : Fin numSyn → Fin SIn.numSyms → Fin numBU → Fin numTD →
    AttRhs SOut.numSyms numSyn numInh
  inhRule : Fin numInh → Fin SIn.numSyms → Fin numBU → Fin numTD → Nat →
    AttRhs SOut.numSyms numSyn numInh

/-- All rules are well formed. -/
def ATT.WellFormed {SIn SOut : RankedAlphabet} (A : ATT SIn SOut) : Prop :=
  (∀ b, (A.rootInhRule b).WellFormedRoot) ∧
  (∀ a s bu td, (A.synRule a s bu td).WellFormedNode (SIn.rank s)) ∧
  (∀ b s bu td i, i < SIn.rank s → (A.inhRule b s bu td i).WellFormedNode (SIn.rank s))

/-- Bottom-up look-around state of a subtree. -/
def evalBU {SIn SOut : RankedAlphabet} (A : ATT SIn SOut) : RawTree SIn.numSyms → Fin A.numBU
  | .node s cs => A.buStep s (cs.map (evalBU A))

/-- Top-down look-around state at a position. -/
def evalTD {SIn SOut : RankedAlphabet} (A : ATT SIn SOut) :
    RawTree SIn.numSyms → TreePath → Fin A.numTD → Fin A.numTD
  | _, [], cur => cur
  | .node s cs, i :: rest, cur =>
      let next := A.tdStep cur s i (cs.map (evalBU A))
      match cs[i]? with
      | some c => evalTD A c rest next
      | none => next

/-- Value of a right-hand side at position `u` under an attribute valuation. -/
def evalAttRhs {nOut numSyn numInh : Nat}
    (val : TreePath → Fin numSyn ⊕ Fin numInh → RawTree nOut)
    (u : TreePath) : AttRhs nOut numSyn numInh → RawTree nOut
  | .ref (.selfInh b) => val u (.inr b)
  | .ref (.childSyn i a) => val (u ++ [i]) (.inl a)
  | .ref (.rootSyn a) => val [] (.inl a)
  | .outNode f args => .node f (args.map (evalAttRhs val u))

/-- Every attribute occurrence of the right-hand side (at `u`) has rank below `bound`. -/
def AttRhs.RankBelow {nOut numSyn numInh : Nat}
    (rk : TreePath → Fin numSyn ⊕ Fin numInh → Nat)
    (u : TreePath) (bound : Nat) : AttRhs nOut numSyn numInh → Prop
  | .ref (.selfInh b) => rk u (.inr b) < bound
  | .ref (.childSyn i a) => rk (u ++ [i]) (.inl a) < bound
  | .ref (.rootSyn a) => rk [] (.inl a) < bound
  | .outNode _ args => ∀ e ∈ args, e.RankBelow rk u bound

/-- On input `t` the transducer is noncircular (strictly decreasing ranking `rk`) and the valuation
`val` satisfying all rule instances gives `out` at the root's attribute `syn0`. -/
def ATTEvalsTo {SIn SOut : RankedAlphabet} (A : ATT SIn SOut)
    (t : RawTree SIn.numSyms) (out : RawTree SOut.numSyms) : Prop :=
  ∃ (rk : TreePath → Fin A.numSyn ⊕ Fin A.numInh → Nat)
    (val : TreePath → Fin A.numSyn ⊕ Fin A.numInh → RawTree SOut.numSyms),
    val [] (.inl A.syn0) = out ∧
    (∀ b : Fin A.numInh,
      (A.rootInhRule b).RankBelow rk [] (rk [] (.inr b)) ∧
      val [] (.inr b) = evalAttRhs val [] (A.rootInhRule b)) ∧
    ∀ (u : TreePath) (s : Fin SIn.numSyms) (cs : List (RawTree SIn.numSyms)),
      subtreeAt? t u = some (.node s cs) →
      (∀ a : Fin A.numSyn,
        (A.synRule a s (evalBU A (.node s cs)) (evalTD A t u A.tdInit)).RankBelow rk u
            (rk u (.inl a)) ∧
        val u (.inl a) =
          evalAttRhs val u (A.synRule a s (evalBU A (.node s cs)) (evalTD A t u A.tdInit))) ∧
      ∀ (i : Nat) (b : Fin A.numInh), i < cs.length →
        (A.inhRule b s (evalBU A (.node s cs)) (evalTD A t u A.tdInit) i).RankBelow rk u
            (rk (u ++ [i]) (.inr b)) ∧
        val (u ++ [i]) (.inr b) =
          evalAttRhs val u (A.inhRule b s (evalBU A (.node s cs)) (evalTD A t u A.tdInit) i)

/-- Engelfriet's conjecture, open direction: a macro tree translation (with look-ahead) with
linear increase of the number of distinct output subtrees is realised by an attributed tree
transducer with look-around. -/
def Goal : Prop :=
  ∀ (SIn SOut : RankedAlphabet), (∃ s : Fin SIn.numSyms, SIn.rank s = 0) →
    ∀ (sOut0 : Fin SOut.numSyms), SOut.rank sOut0 = 0 →
    ∀ M : MTTR SIn SOut, M.WellFormed → LinearDistinctSubtrees (mttTrans M sOut0) →
      ∃ A : ATT SIn SOut, A.WellFormed ∧
        ∀ t : RawTree SIn.numSyms, WellRanked SIn t → ATTEvalsTo A t (mttTrans M sOut0 t)

end Boundless.Problems.Curated.EngelfrietAttLinearSubtrees
