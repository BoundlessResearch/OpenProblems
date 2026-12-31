/-!
# DB1111 — Tight Asymptotic Maximum Number of Maximal 2-String Runs in a Double String

Primary source:
  Amihood Amir, Ayelet Butman, Gad M. Landau, Shoshana Marcus, and Dina Sokol,
  "Double String Tandem Repeats",
  31st Annual Symposium on Combinatorial Pattern Matching (CPM 2020),
  LIPIcs Vol. 161, Article 3, pp. 3:1-3:13 (`10.4230/LIPIcs.CPM.2020.3`),
  Section 2 and Section 2.1 Remark (pp. 3:2-3:4; also Algorithmica 85 (2023)).

Verbatim open quote (Section 2.1 Remark, p. 3:4):
  "Remark: We point out that the gap of log n between the upper and lower bound remains an open problem."

Immediately following sentence (Section 2.2, p. 3:4):
  "A string S is primitive if it cannot be expressed in the form s = u^j, for some integer j > 1 and some prefix u of S."

Formalization notes:
  - Zero-import standalone Lean 4 `v4.36.0` formalization of whether the maximum number
    of maximal 2-string runs in a double string `(S_1, S_2)` of length `n` is bounded
    by `O(n)`, closing the `log n` gap between Lemma 6 (`Omega(n)`) and Lemma 5
    (`O(n log n)`).
  - Follows Section 2 of the paper in counting maximal 2-string runs beginning in `S_1`
    (symmetry between `S_1` and `S_2` alters the total count by at most a factor of `2`).
  - Sanity theorem verifies that `([0, 0], [0, 0])` has exactly one maximal 2-string run
    `(0, 0, 1)`.
-/

namespace DriveCurated.Batch273.DB1111

/-- Extract substring of length `len` starting at 0-based index `pos`. -/
def subStr (s : List Nat) (pos len : Nat) : List Nat :=
  (s.drop pos).take len

/-- A 2-string tandem repeat of period `p >= 1` starting at 0-based position `i` in `s1`:
    `s1[i .. i+p-1] = s2[i+p .. i+2p-1]` with `i + 2*p <= n`. -/
def isTwoStrTR (s1 s2 : List Nat) (i p : Nat) : Bool :=
  decide (p >= 1 /\ i + 2 * p <= s1.length /\ s1.length = s2.length /\
    subStr s1 i p = subStr s2 (i + p) p)

/-- A 2-string run `(i, j, p)` in `(s1, s2)` consists of consecutive 2-string TRs of period `p`
    starting at every `l` with `i <= l <= j`. -/
def isTwoStrRun (s1 s2 : List Nat) (i j p : Nat) : Bool :=
  decide (i <= j /\ p >= 1) &&
  (List.range (j - i + 1)).all (fun off => isTwoStrTR s1 s2 (i + off) p)

/-- Maximality of a 2-string run `(i, j, p)`: cannot be extended left to `i - 1` or right to `j + 1`. -/
def isMaximalTwoStrRun (s1 s2 : List Nat) (i j p : Nat) : Bool :=
  isTwoStrRun s1 s2 i j p &&
  (decide (i == 0) || !isTwoStrTR s1 s2 (i - 1) p) &&
  !isTwoStrTR s1 s2 (j + 1) p

/-- Exact count of maximal 2-string runs `(i, j, p)` beginning in `s1` for a double string
    `(s1, s2)` of length `n`. -/
def countMaximalTwoStrRuns (s1 s2 : List Nat) : Nat :=
  let n := s1.length
  (List.range (n / 2)).foldl (fun acc p0 =>
    let p := p0 + 1
    acc + (List.range n).foldl (fun accI i =>
      accI + (List.range (n - i)).countP (fun off =>
        isMaximalTwoStrRun s1 s2 i (i + off) p)) 0) 0

/-- DB1111 Open Problem (CPM 2020, Section 2.1 Remark, p. 3:4):
    Is the maximum number of maximal 2-string runs in a double string of length `n`
    bounded by `O(n)` (closing the `log n` gap between `Omega(n)` and `O(n log n)`)? -/
def db1111_open_problem : Prop :=
  exists c : Nat, c > 0 /\
    forall (n : Nat) (s1 s2 : List Nat),
      s1.length = n ->
      s2.length = n ->
      countMaximalTwoStrRuns s1 s2 <= c * (n + 1)

/-- Non-vacuity witness for DB1111: the double string `([0, 0], [0, 0])` of length `2`
    has exactly `1` maximal 2-string run `(0, 0, 1)`. -/
theorem db1111_sanity_witness :
    isMaximalTwoStrRun [0, 0] [0, 0] 0 0 1 = true /\
    countMaximalTwoStrRuns [0, 0] [0, 0] = 1 := by
  decide

end DriveCurated.Batch273.DB1111
