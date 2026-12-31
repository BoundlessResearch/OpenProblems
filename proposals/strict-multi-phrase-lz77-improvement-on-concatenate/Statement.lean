/-!
# DB1109 — Strict Multi-Phrase LZ77 Improvement on Concatenated Substring Samples

Primary source:
  Philip Bille, Christian Mikkelsen Fuglsang, and Inge Li Gørtz,
  "Tight Bounds for Compressing Substring Samples",
  35th Annual Symposium on Combinatorial Pattern Matching (CPM 2024),
  LIPIcs Vol. 296, Article 9, pp. 9:1-9:14 (`10.4230/LIPIcs.CPM.2024.9`),
  Section 1.1 (pp. 9:3-9:4) and Section 5 (Concluding Remarks, p. 9:12).

Verbatim open quote (Section 5, p. 9:12):
  "Finally, an interesting question is whether there exists a string where the size of the LZ77 parsing of the concatenated samples improves by more than one phrase, i.e., is the best you can do the equality in Theorem 3, or does there exist an instance where |LZ77(SCS(S,m,d))|<|LZ77(S)|- 1?"

Immediately following sentence:
  [End of Section 5 (Concluding Remarks); immediately followed by References.]

Formalization notes:
  - Zero-import standalone Lean 4 `v4.36.0` formalization matching CPM 2024 Section 1.1:
    greedy Storer-Szymanski LZ77 parsing (`lz77Size`) permitting self-overlapping
    earlier-occurring phrase sources (`j < pos`).
  - `scs S m d` concatenates the `1 + (n - m) / d` length-`m` substrings sampled at
    interval `d` under the paper's full-coverage assumptions `n >= m >= 2 * d > 0` and
    `(n - m) % d = 0` (every letter of `S` belongs to at least one sample).
  - Sanity theorem verifies `scs [0, 1, 0, 1] 4 2 = [0, 1, 0, 1]` and `lz77Size [0, 1, 0, 1] = 3`.
-/

namespace DriveCurated.Batch273.DB1109

/-- Extract substring of length `len` starting at 0-based index `pos`. -/
def subStr (s : List Nat) (pos len : Nat) : List Nat :=
  (s.drop pos).take len

/-- Check whether `subStr s pos len` has an earlier occurrence starting at some `j < pos`. -/
def hasEarlierOcc (s : List Nat) (pos len : Nat) : Bool :=
  (List.range pos).any (fun j => decide (subStr s j len = subStr s pos len))

/-- Longest length `l` (from `1` up to `rem`) such that `subStr s pos l` occurs
    earlier in `s`; returns `0` if the single symbol `s[pos]` is new. -/
def longestEarlierMatch (s : List Nat) (pos : Nat) : Nat -> Nat
  | 0 => 0
  | rem + 1 =>
    if hasEarlierOcc s pos (rem + 1) then rem + 1
    else longestEarlierMatch s pos rem

/-- Greedy LZ77 parsing size `|LZ77(s)|` (allowing self-overlapping sources, matching CPM 2024). -/
def lz77Aux (s : List Nat) (pos : Nat) : Nat -> Nat
  | 0 => 0
  | fuel + 1 =>
    if pos >= s.length then 0
    else
      let rem := s.length - pos
      let l := longestEarlierMatch s pos rem
      let step := if l == 0 then 1 else l
      1 + lz77Aux s (pos + step) fuel

def lz77Size (s : List Nat) : Nat :=
  lz77Aux s 0 s.length

/-- Regular substring sample concatenation `SCS(S, m, d)`: concatenates all length-`m`
    substrings starting at `0, d, 2*d, ...` with `i + m <= S.length`. -/
def scs (s : List Nat) (m d : Nat) : List Nat :=
  if d == 0 || m > s.length then []
  else
    let numSamples := (s.length - m) / d + 1
    (List.range numSamples).flatMap (fun idx => subStr s (idx * d) m)

/-- DB1109 Open Problem (CPM 2024, Section 5, p. 9:12):
    Does there exist a string `S` of length `n` and integers `m, d` with `n >= m >= 2*d > 0`
    and full letter coverage (`(n - m) % d = 0`) such that
    `|LZ77(SCS(S, m, d))| < |LZ77(S)| - 1`? -/
def db1109_open_problem : Prop :=
  exists (S : List Nat) (m d : Nat),
    d > 0 /\
    m >= 2 * d /\
    S.length >= m /\
    (S.length - m) % d = 0 /\
    lz77Size (scs S m d) + 1 < lz77Size S

/-- Non-vacuity witness for DB1109: for `S = [0, 1, 0, 1]` with `m = 4, d = 2`,
    `SCS(S, 4, 2) = S` and `lz77Size S = 3`. -/
theorem db1109_sanity_witness :
    scs [0, 1, 0, 1] 4 2 = [0, 1, 0, 1] /\ lz77Size [0, 1, 0, 1] = 3 := by
  decide

end DriveCurated.Batch273.DB1109
