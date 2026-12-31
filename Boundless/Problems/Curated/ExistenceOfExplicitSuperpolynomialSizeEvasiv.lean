/-!
# TC1369: Existence of Explicit Superpolynomial-Size Evasive Sets

Source: Guy Blanc, Caleb Koch, Jane Lange, Carmen Strassle, and Li-Yang Tan,
"Samplability Makes Learning Easier", ITCS 2026, LIPIcs Vol. 362, pp. 20:1-20:16
(Conjecture 11).
-/

namespace Boundless.Problems.Curated.TC1369

/-- Polynomial bound `c * (n + 1) ^ k`. -/
def polyBound (c k n : Nat) : Nat := c * (n + 1) ^ k

/-- Fan-in at most two Boolean gates; arguments are indices of earlier gates. -/
inductive Gate where
  | input (i : Nat)
  | const (b : Bool)
  | not (a : Nat)
  | and (a b : Nat)
  | or (a b : Nat)

/-- Value of a gate given the input and the values of the earlier gates. -/
def Gate.value (x : List Bool) (vals : List Bool) : Gate → Bool
  | .input i => x.getD i false
  | .const b => b
  | .not a => !(vals.getD a false)
  | .and a b => vals.getD a false && vals.getD b false
  | .or a b => vals.getD a false || vals.getD b false

abbrev Circuit := List Gate

/-- Values of all gates, in order. -/
def evalAll (C : Circuit) (x : List Bool) : List Bool :=
  C.foldl (fun vals g => vals ++ [g.value x vals]) []

/-- Output equals the last gate (an empty circuit outputs `false`). -/
def eval (C : Circuit) (x : List Bool) : Bool := ((evalAll C x).getLast?).getD false

/-- Values of the listed output gates. -/
def evalOutputs (C : Circuit) (outs : List Nat) (x : List Bool) : List Bool :=
  outs.map fun o => (evalAll C x).getD o false

/-! ## TC1369: Explicit Superpolynomial-Size Evasive Sets (ITCS 2026, Conjecture 11) -/

/-- A multi-output Boolean circuit pairs a `Circuit` with a list of output gate indices. -/
structure MultiCircuit where
  gates : Circuit
  outputs : List Nat

/-- A multi-output Boolean circuit with `m` random input bits and `n` output bits induces a
    samplable distribution over `{0, 1}^n` by feeding a uniform string `r : List Bool` of
    length `m` into `evalOutputs`. -/
def evalSampler (C : MultiCircuit) (r : List Bool) : List Bool :=
  evalOutputs C.gates C.outputs r

/-- Number of random seeds `r` of length `m` (enumerated via `0 .. 2^m - 1`) whose sampler
    output lands in `H` and is NOT in the avoided subset `S`. -/
def bitsOfNat : Nat → Nat → List Bool
  | 0, _ => []
  | m + 1, k => (k % 2 == 1) :: bitsOfNat m (k / 2)

def hitCountOutside (C : MultiCircuit) (m : Nat) (H : List Bool → Bool)
    (S : List (List Bool)) : Nat :=
  ((List.range (2 ^ m)).filter fun k =>
    let y := evalSampler C (bitsOfNat m k)
    H y && !S.contains y).length

/-- A set `H` on `{0,1}^n` `(1/epsInv, k)`-evades a sampler circuit `C` (with `m` random
    bits) if there exists a subset `S` of size at most `k` such that
    `Pr_r[C(r) in H \ S] <= 1 / epsInv` (written without division). -/
def EvadesSampler (H : List Bool → Bool) (epsInv k : Nat) (C : MultiCircuit) (m : Nat) : Prop :=
  ∃ S : List (List Bool),
    S.length ≤ k ∧
    epsInv * hitCountOutside C m H S ≤ 2 ^ m

/-- Cardinality of `H` on `{0, 1}^n`. -/
def setCardOnLength (H : List Bool → Bool) (n : Nat) : Nat :=
  ((List.range (2 ^ n)).filter fun k => H (bitsOfNat n k)).length

/-- **TC1369** (Blanc, Koch, Lange, Strassle & Tan, ITCS 2026, Conjecture 11):
    There exists a family of sets `H_n subset {0,1}^n` such that:
    1. Explicit: membership in `H_n` is computed by a polynomial-size circuit;
    2. Large: `|H_n|` is superpolynomial in `n`;
    3. Evasive: for all polynomial sampler sizes `s = poly(n)` and `eps = 1/poly(n)`,
       `H_n` `(eps, k)`-evades every size-`s` multi-output sampler circuit with
       `k <= poly(s, 1/eps)`. -/
def TC1369_ExplicitEvasiveSets : Prop :=
  ∃ (H : Nat → List Bool → Bool),
    (∃ (c1 d1 : Nat) (Cmem : Nat → Circuit),
      ∀ n, (Cmem n).length ≤ polyBound c1 d1 n ∧
        ∀ x, x.length = n → H n x = eval (Cmem n) x) ∧
    (∀ (c2 d2 : Nat), ∃ n0, ∀ n ≥ n0, setCardOnLength (H n) n > polyBound c2 d2 n) ∧
    (∃ (ck dk : Nat),
      ∀ (cs ds ce de : Nat), ∃ n0, ∀ n ≥ n0,
        let s := polyBound cs ds n
        let epsInv := polyBound ce de n
        let k := polyBound ck dk (s + epsInv)
        ∀ (C : MultiCircuit) (m : Nat),
          C.gates.length ≤ s → C.outputs.length = n → m ≤ s →
          EvadesSampler (H n) epsInv k C m)

theorem tc1369_sanity_witness :
    let H : List Bool → Bool := fun _ => false
    let C : MultiCircuit := { gates := [Gate.const false], outputs := [0] }
    EvadesSampler H 2 0 C 1 ∧ setCardOnLength H 1 = 0 := by
  refine ⟨⟨[], by simp, ?_⟩, ?_⟩
  · decide
  · decide


end Boundless.Problems.Curated.TC1369
