import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Digits.Defs

/-!
# CS-F-INFO-0056 — Can explicit binary codes meet the Gilbert–Varshamov bound?

Is there a constant $\delta \in (0, 1/2)$ and a family of binary codes
$C_n \subseteq \{0, 1\}^n$, for infinitely many block lengths $n$, that can be constructed
deterministically in time polynomial in $n$, with minimum Hamming distance at least
$\delta n$ and rate at least $1 - h(\delta) - o(1)$, where $h$ is the binary entropy
function?

## References
- Gil Cohen, Dean Doron, Noam Goldgraber, and Tomer Manket,
  *Tracing AG Codes: Toward Meeting the Gilbert-Varshamov Bound*,
  arXiv:2511.08788 (2025).
-/

namespace Boundless.Curated.CS_F_INFO_0056

/-- The binary entropy function $h(\delta) = -\delta \log_2 \delta - (1-\delta) \log_2 (1-\delta)$. -/
noncomputable def binaryEntropy (δ : ℝ) : ℝ :=
  -(δ * Real.logb 2 δ + (1 - δ) * Real.logb 2 (1 - δ))

/-- Hamming distance between two binary codewords of length `n`. -/
def hammingDist {n : ℕ} (u v : Fin n → Bool) : ℕ :=
  (Finset.univ.filter fun i : Fin n => u i ≠ v i).card

/-- Binary encoding of a natural number using tape symbols `1` (bit 0) and `2` (bit 1). -/
def encodeNatBin (m : ℕ) : List ℕ :=
  match Nat.digits 2 m with
  | [] => [1]
  | ds => ds.map (fun b => if b = 0 then 1 else 2)

/-- Encode a block length `n` and a message `msg : Fin k → Bool` onto tape `0` using `3`
as the separator (`0` is reserved for blank). -/
def encodeEncoderInput (n k : ℕ) (msg : Fin k → Bool) : List ℕ :=
  encodeNatBin n ++ [3] ++ (List.finRange k).map (fun i => if msg i then 2 else 1)

/-- Tape head movement direction on a deterministic multitape Turing machine. -/
inductive Move where
  | left
  | stay
  | right
  deriving DecidableEq

/-- Integer offset induced by a head movement. -/
def Move.delta : Move → ℤ
  | .left => -1
  | .stay => 0
  | .right => 1

/-- A deterministic multitape Turing machine with tape alphabet `{0, ..., alphabetSize - 1}`,
where `0` is blank, `1`/`2` encode bits `false`/`true`, and `3` is a separator. -/
structure DetTM where
  numTapes : ℕ
  hTapes : 0 < numTapes
  numStates : ℕ
  hStates : 0 < numStates
  alphabetSize : ℕ
  hAlpha : 4 ≤ alphabetSize
  initState : Fin numStates
  isHalt : Fin numStates → Bool
  transition :
    Fin numStates → (Fin numTapes → Fin alphabetSize) →
      Fin numStates × (Fin numTapes → Fin alphabetSize × Move)

/-- Runtime configuration of a deterministic multitape Turing machine. -/
structure Config (M : DetTM) where
  state : Fin M.numStates
  tapes : Fin M.numTapes → ℤ → ℕ
  heads : Fin M.numTapes → ℤ

/-- Initial configuration with `input` written on tape `0` at positions `0, ..., len - 1`
and all other cells blank (`0`). -/
def DetTM.initConfig (M : DetTM) (input : List ℕ) : Config M where
  state := M.initState
  tapes := fun t pos =>
    if t.val = 0 then
      if 0 ≤ pos then
        match input[pos.toNat]? with
        | some sym => sym
        | none => 0
      else 0
    else 0
  heads := fun _ => 0

/-- Single deterministic step of `M` (idempotent once halted). -/
def DetTM.step (M : DetTM) (cfg : Config M) : Config M :=
  if M.isHalt cfg.state then
    cfg
  else
    let readSyms : Fin M.numTapes → Fin M.alphabetSize := fun t =>
      let sym := cfg.tapes t (cfg.heads t)
      if h : sym < M.alphabetSize then ⟨sym, h⟩ else ⟨0, by have := M.hAlpha; omega⟩
    let (nextState, actions) := M.transition cfg.state readSyms
    { state := nextState
      tapes := fun t pos =>
        if pos = cfg.heads t then (actions t).1.val else cfg.tapes t pos
      heads := fun t => cfg.heads t + (actions t).2.delta }

/-- Run `M` for `t` steps from the initial configuration on `input`. -/
def DetTM.run (M : DetTM) (input : List ℕ) : ℕ → Config M
  | 0 => M.initConfig input
  | t + 1 => M.step (M.run input t)

/-- Predicate asserting that tape `0` of `cfg` holds `target` at cells `0, ..., target.length - 1`
followed by blank `0` at cell `target.length`. -/
def tape0OutputEq (M : DetTM) (cfg : Config M) (target : List ℕ) : Prop :=
  (∀ i : Fin target.length, cfg.tapes ⟨0, M.hTapes⟩ (i.val : ℤ) = target[i.val]) ∧
  cfg.tapes ⟨0, M.hTapes⟩ (target.length : ℤ) = 0

/-- Decode a length-`n` binary codeword from cells `0, ..., n - 1` of tape `0`
(`2` represents `true` and `1` represents `false`). -/
def decodeCodeword (M : DetTM) (cfg : Config M) (n : ℕ) : Fin n → Bool :=
  fun i => cfg.tapes ⟨0, M.hTapes⟩ (i.val : ℤ) == 2

/--
Explicit binary codes meeting the Gilbert–Varshamov bound:
There exist a relative distance $\delta \in (0, 1/2)$, a strictly increasing sequence of
positive block lengths $n_j$, message lengths $k_j$, a uniform parameter-generation Turing
machine `M_param` running in time $C_p \cdot (n_j + 1)^{d_p}$, and a uniform encoding
Turing machine `M` running in time $C \cdot (n_j + 1)^d$ such that:
1. for every $j$, `M_param` started on `encodeNatBin j` halts within
   $C_p \cdot (n_j + 1)^{d_p}$ steps with `encodeNatBin (n_seq j) ++ [3] ++ encodeNatBin (k_seq j)`
   followed by blank `0` on tape `0` (preventing non-uniform advice smuggling in `(n_seq, k_seq)`);
2. for every $j$ and every message $m \in \{0, 1\}^{k_j}$, `M` halts within
   $C \cdot (n_j + 1)^d$ steps on $(n_j, m)$ and writes a valid binary codeword
   `codeword j m` (symbols `1`/`2`) in cells `0, ..., n_j - 1` of tape `0`;
3. every pair of distinct messages $m_1 \neq m_2 \in \{0, 1\}^{k_j}$ maps to codewords
   with Hamming distance at least $\delta n_j$ (in particular, the encoder is injective
   and the code has size $2^{k_j}$ and rate $k_j / n_j$);
4. the rate satisfies $k_j / n_j \ge 1 - h(\delta) - o(1)$ as $j \to \infty$.
-/
def OpenProblem : Prop :=
  ∃ (δ : ℝ) (n_seq k_seq : ℕ → ℕ)
    (M_param : DetTM) (C_p d_p : ℕ)
    (M : DetTM) (C d : ℕ),
    0 < δ ∧ δ < 1 / 2 ∧ 0 < C_p ∧ 0 < C ∧
    (∀ j : ℕ, 1 ≤ n_seq j) ∧
    (∀ j : ℕ, n_seq j < n_seq (j + 1)) ∧
    (∀ j : ℕ,
      ∃ t_p ≤ C_p * (n_seq j + 1) ^ d_p,
        let cfg_p := M_param.run (encodeNatBin j) t_p
        M_param.isHalt cfg_p.state = true ∧
        tape0OutputEq M_param cfg_p
          (encodeNatBin (n_seq j) ++ [3] ++ encodeNatBin (k_seq j))) ∧
    (∀ j : ℕ, ∃ codeword : (Fin (k_seq j) → Bool) → (Fin (n_seq j) → Bool),
      (∀ msg : Fin (k_seq j) → Bool,
        ∃ t ≤ C * (n_seq j + 1) ^ d,
          let cfg := M.run (encodeEncoderInput (n_seq j) (k_seq j) msg) t
          M.isHalt cfg.state = true ∧
          (∀ i : Fin (n_seq j),
            cfg.tapes ⟨0, M.hTapes⟩ (i.val : ℤ) = 1 ∨
            cfg.tapes ⟨0, M.hTapes⟩ (i.val : ℤ) = 2) ∧
          decodeCodeword M cfg (n_seq j) = codeword msg) ∧
      (∀ m₁ m₂ : Fin (k_seq j) → Bool, m₁ ≠ m₂ →
        δ * (n_seq j : ℝ) ≤ (hammingDist (codeword m₁) (codeword m₂) : ℝ))) ∧
    (∀ ε : ℝ, 0 < ε → ∃ J : ℕ, ∀ j : ℕ, J ≤ j →
      1 - binaryEntropy δ - ε ≤ (k_seq j : ℝ) / (n_seq j : ℝ))

end Boundless.Curated.CS_F_INFO_0056
