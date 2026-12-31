/-!
# TC1266: Subexponential-Time (2^{o(n)}) Solvability of k-CNF SAT for All k = o(sqrt(log n))

Koana, Kumabe & Nederlof (Dec 2026, arXiv:2612.05927v2, Sec. 1, p. 2):
"Curiously, it is not yet known whether k-CNF Sat can be solved in 2^{o(n)} for all
k = o(\sqrt{\log n})."
(As of December 2026, a 2^{o(n)}-time algorithm for k-CNF Sat is only claimed for
k = o((\log n)^{1/4} / \sqrt{\log \log n}) via the unrefereed Oct 2026 ETH algorithms.)

Formalized standalone in the deterministic one-tape Turing machine model (equivalent up to squaring
to multi-tape TMs and RAMs, so 2^{o(n)} * poly(|F|) deterministic time is model-invariant without
artificial polynomial-space restrictions).
-/

namespace DriveCurated.Batch252.TC1266

/-- A literal on `n` Boolean variables: variable index `var : Fin n` plus polarity (`true` = positive). -/
structure Literal (n : Nat) where
  var : Fin n
  pos : Bool

/-- A `k`-CNF formula on `n` variables is a finite list of clauses, each of width at most `k`. -/
structure KCNFFormula (n k : Nat) where
  clauses : List (List (Literal n))
  widthBound : ∀ cl ∈ clauses, cl.length ≤ k

/-- Satisfiability of a `k`-CNF formula: there exists an assignment satisfying every clause. -/
def KCNFFormula.Satisfiable {n k : Nat} (F : KCNFFormula n k) : Prop :=
  ∃ assign : Fin n → Bool,
    ∀ cl ∈ F.clauses, ∃ lit ∈ cl, assign lit.var = lit.pos

/-- Fuel-bounded little-endian binary encoding of a natural number (`binary 0 = []`). -/
def binaryAux : Nat → Nat → List Bool
  | 0, _ => []
  | fuel + 1, n =>
      if n = 0 then []
      else (n % 2 == 1) :: binaryAux fuel (n / 2)

/-- Little-endian binary representation (`binary n`). -/
def binary (n : Nat) : List Bool :=
  binaryAux n n

/-- Self-delimiting pairing encoding `1^|x| 0 x y`. -/
def pair (x y : List Bool) : List Bool :=
  List.replicate x.length true ++ [false] ++ x ++ y

/-- Prefix-free polynomial-length binary encoding of a `k`-CNF formula `(n, k, clauses)`
into `List Bool`. -/
def encodeKCNF {n k : Nat} (F : KCNFFormula n k) : List Bool :=
  pair (binary n) (pair (binary k) (pair (binary F.clauses.length)
    (F.clauses.flatMap fun cl =>
      pair (binary cl.length) (cl.flatMap fun lit =>
        pair (binary lit.var.val) [lit.pos]))))

/-- Fuel-bounded floor base-2 logarithm `floor(log_2 n)` (`0` when `n < 2`). -/
def floorLog2Aux : Nat → Nat → Nat
  | _, 0 => 0
  | _, 1 => 0
  | 0, _ + 2 => 0
  | fuel + 1, n + 2 => 1 + floorLog2Aux fuel ((n + 2) / 2)

/-- Floor base-2 logarithm `floor(log_2 n)`. -/
def floorLog2 (n : Nat) : Nat :=
  floorLog2Aux n n

/-- A function `kf : Nat → Nat` satisfies `kf(n) = o(sqrt(log_2 n))` iff for every integer
multiplier `M >= 1`, eventually `M^2 * (kf n)^2 <= floorLog2 n`. -/
def IsLittleOSqrtLog (kf : Nat → Nat) : Prop :=
  ∀ M : Nat, M ≥ 1 → ∃ N0 : Nat, ∀ n ≥ N0, M * M * (kf n) * (kf n) ≤ floorLog2 n

/-- A Turing machine tape cell (`none` denotes blank). -/
abbrev Cell := Option Bool

/-- Two-way infinite tape: cells strictly left of head (nearest first) and from head rightward. -/
structure Tape where
  left : List Cell
  right : List Cell

/-- Read the cell under the tape head. -/
def Tape.head (t : Tape) : Cell :=
  match t.right with
  | [] => none
  | c :: _ => c

/-- Write `write` under the head and move left or right by one cell. -/
def Tape.move (t : Tape) (write : Cell) (goRight : Bool) : Tape :=
  let tailR := match t.right with | [] => [] | _ :: rest => rest
  if goRight then
    ⟨write :: t.left, tailR⟩
  else
    let headL := match t.left with | [] => none | c :: _ => c
    let tailL := match t.left with | [] => [] | _ :: rest => rest
    ⟨tailL, headL :: write :: tailR⟩

/-- Deterministic Turing machine instruction over state set `Fin (q + 1)`. -/
inductive TMInstr (q : Nat) where
  | accept
  | reject
  | step (next : Fin (q + 1)) (write : Cell) (goRight : Bool)

/-- Deterministic single-tape Turing machine transition table. -/
abbrev TMTable (q : Nat) := Fin (q + 1) → Cell → TMInstr q

/-- Execute a deterministic Turing machine for at most `fuel` steps, returning `true` iff it
enters `.accept`. -/
def TMTable.run {q : Nat} (m : TMTable q) : Nat → Fin (q + 1) → Tape → Bool
  | 0, _, _ => false
  | fuel + 1, state, tape =>
      match m state tape.head with
      | .accept => true
      | .reject => false
      | .step next write dir => m.run fuel next (tape.move write dir)

/-- Initial tape carrying input string `x : List Bool` with head at position `0`. -/
def initTape (x : List Bool) : Tape :=
  ⟨[], x.map some⟩

/-- **TC1266 (Koana, Kumabe & Nederlof, arXiv:2612.05927v2, Sec. 1, p. 2)**:
Can `k`-CNF SAT be decided deterministically in `2^{o(n)} * poly(|F|)` time for every clause
width function `k(n) = o(sqrt(log n))`?
Equivalently (in the deterministic one-tape TM model, invariant under squaring for `2^{o(n)} * poly`),
for every `k(n) = o(sqrt(log n))` and every `eps = 1 / q` (`q >= 1`), there exist a deterministic
Turing machine, polynomial degree `cP >= 1`, and threshold `N0` deciding satisfiability of every
`k(n)`-CNF formula `F` on `n >= N0` variables within `(encodeKCNF F).length + n + 2` polynomial
overhead times `2^(n / q)` steps. -/
def KCNFSatSubexpForLittleOSqrtLog : Prop :=
  ∀ kf : Nat → Nat, IsLittleOSqrtLog kf →
    ∀ q : Nat, q ≥ 1 →
      ∃ (cP Q N0 : Nat) (M : TMTable Q),
        cP ≥ 1 ∧
        ∀ (n : Nat) (F : KCNFFormula n (kf n)),
          n ≥ N0 →
          let x := encodeKCNF F
          let steps := (x.length + n + 2) ^ cP * 2 ^ (n / q)
          F.Satisfiable ↔ M.run steps ⟨0, Nat.zero_lt_succ Q⟩ (initTape x) = true

private theorem two_pow_pos : ∀ k : Nat, 2 ^ k ≥ 1
  | 0 => Nat.le_refl 1
  | k + 1 => by
      have ih := two_pow_pos k
      change 2 ^ k * 2 ≥ 1
      omega

private theorem le_two_pow : ∀ k : Nat, k ≤ 2 ^ k
  | 0 => Nat.zero_le (2 ^ 0)
  | k + 1 => by
      have ih1 := le_two_pow k
      have ih2 := two_pow_pos k
      change k + 1 ≤ 2 ^ k * 2
      omega

private theorem floorLog2Aux_ge : ∀ k fuel n : Nat,
    k ≤ fuel → 2 ^ k ≤ n → k ≤ floorLog2Aux fuel n
  | 0, _, _, _, _ => Nat.zero_le _
  | _ + 1, 0, _, hfuel, _ => by omega
  | k + 1, _ + 1, 0, _, hpow => by
      have hkpow : 2 ^ k ≥ 1 := two_pow_pos k
      change 2 ^ k * 2 ≤ 0 at hpow
      omega
  | k + 1, _ + 1, 1, _, hpow => by
      have hkpow : 2 ^ k ≥ 1 := two_pow_pos k
      change 2 ^ k * 2 ≤ 1 at hpow
      omega
  | k + 1, fuel + 1, n + 2, hfuel, hpow => by
      have hkpow : 2 ^ k ≥ 1 := two_pow_pos k
      change 2 ^ k * 2 ≤ n + 2 at hpow
      have ih := floorLog2Aux_ge k fuel ((n + 2) / 2) (by omega) (by omega)
      change k + 1 ≤ 1 + floorLog2Aux fuel ((n + 2) / 2)
      omega

private theorem floorLog2_ge_of_pow_le (k n : Nat) (h : 2 ^ k ≤ n) : k ≤ floorLog2 n := by
  have hk : k ≤ 2 ^ k := le_two_pow k
  exact floorLog2Aux_ge k n n (Nat.le_trans hk h) h

private def witnessF : KCNFFormula 2 3 where
  clauses :=
    [[⟨⟨0, by decide⟩, true⟩, ⟨⟨1, by decide⟩, false⟩],
     [⟨⟨0, by decide⟩, false⟩, ⟨⟨1, by decide⟩, true⟩]]
  widthBound := by
    intro cl hcl
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hcl
    rcases hcl with rfl | rfl <;> decide

/-- Non-vacuity witness: `fun _ => 3` satisfies `IsLittleOSqrtLog`, a concrete 2-variable 3-CNF
formula `(x0 \/ ~x1) /\ (~x0 \/ x1)` is satisfiable with non-empty `encodeKCNF`, and a 1-state
accepting `TMTable` accepts its encoding in 1 step. -/
theorem tc1266_sanity_witness :
    IsLittleOSqrtLog (fun _ => 3) ∧
    ∃ F : KCNFFormula 2 3,
      F.Satisfiable ∧
      (encodeKCNF F).length ≥ 1 ∧
      TMTable.run (q := 0) (fun (_ : Fin (0 + 1)) (_ : Cell) => TMInstr.accept)
        1 ⟨0, Nat.zero_lt_succ 0⟩ (initTape (encodeKCNF F)) = true := by
  refine ⟨?_, ?_⟩
  · intro M _
    refine ⟨2 ^ (M * M * 3 * 3), fun n hn => ?_⟩
    exact floorLog2_ge_of_pow_le (M * M * 3 * 3) n hn
  · refine ⟨witnessF, ?_, by decide, rfl⟩
    refine ⟨fun _ => true, ?_⟩
    intro cl hcl
    dsimp [witnessF] at hcl
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hcl
    rcases hcl with rfl | rfl
    · exact ⟨⟨⟨0, by decide⟩, true⟩, List.mem_cons.mpr (Or.inl rfl), rfl⟩
    · exact ⟨⟨⟨1, by decide⟩, true⟩, List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl))), rfl⟩

end DriveCurated.Batch252.TC1266
