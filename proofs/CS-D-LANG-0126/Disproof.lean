import Boundless.Problems.Curated.WordSubtractionDfaPolyStates
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
Refutation of the polynomial-size DFA question for word subtraction games, over a binary
alphabet. For `L ≥ 1` let `S_L` be the set of binary words of length `L` whose first letter is
`1`. A move removes the last `L` letters when the first of them is `1`. For a word `x` of length
`L` and `i < L`, the position `x ++ 0^i` is an N-position exactly when `x i = 1`, since after the
only possible move fewer than `L` letters remain. Hence the `2^L` words of length `L` lie in
pairwise different states of any DFA for the N-positions, so such a DFA has at least `2^L`
states, which is more than `c (L+1)^k` for large `L`.
-/

namespace CSDLang0126

open Boundless.Problems.Curated.WordSubtractionDfaPolyStates
open Boundless.Problems.Reserve.MachineModel

/-- All binary words of length `n`. -/
def allWords : ℕ → List (List (Fin 2))
  | 0 => [[]]
  | n + 1 => (allWords n).flatMap (fun u => [0 :: u, 1 :: u])

theorem mem_allWords : ∀ (n : ℕ) (u : List (Fin 2)), u ∈ allWords n ↔ u.length = n
  | 0, u => by cases u <;> simp [allWords]
  | n + 1, u => by
    cases u with
    | nil => simp [allWords]
    | cons a u =>
      simp only [allWords, List.mem_flatMap, List.mem_cons, List.length_cons]
      constructor
      · rintro ⟨v, hv, h⟩
        rcases h with h | h | h
        · simp only [List.cons.injEq] at h
          obtain ⟨-, h2⟩ := h
          have := (mem_allWords n v).1 hv
          rw [h2]
          omega
        · simp only [List.cons.injEq] at h
          obtain ⟨-, h2⟩ := h
          have := (mem_allWords n v).1 hv
          rw [h2]
          omega
        · simp at h
      · intro h
        refine ⟨u, (mem_allWords n u).2 (by omega), ?_⟩
        fin_cases a <;> simp

/-- The subtraction set: words of length `L` starting with `1`. -/
def SS (L : ℕ) : List (List (Fin 2)) :=
  (allWords L).filter (fun s => s.head? == some 1)

theorem mem_SS (L : ℕ) (s : List (Fin 2)) : s ∈ SS L ↔ s.length = L ∧ s.head? = some 1 := by
  simp [SS, List.mem_filter, mem_allWords]

theorem SS_words_ne_nil (L : ℕ) (_hL : 0 < L) : ∀ s ∈ SS L, s ≠ [] := by
  intro s hs h
  rw [mem_SS] at hs
  subst h
  simp at hs

theorem SS_ne_nil (L : ℕ) (hL : 0 < L) : SS L ≠ [] := by
  intro h
  have hmem : (1 :: List.replicate (L - 1) 0 : List (Fin 2)) ∈ SS L := by
    rw [mem_SS]
    simp
    omega
  rw [h] at hmem
  simp at hmem

theorem foldl_le (L : ℕ) : ∀ (S : List (List (Fin 2))) (acc : ℕ), acc ≤ L →
    (∀ s ∈ S, s.length ≤ L) → S.foldl (fun acc s => max acc s.length) acc ≤ L
  | [], acc, h, _ => by simpa using h
  | s :: S, acc, h, hS => by
    simp only [List.foldl_cons]
    apply foldl_le L S
    · exact max_le h (hS s (by simp))
    · intro t ht
      exact hS t (by simp [ht])

theorem maxLen_SS_le (L : ℕ) : maxLen (SS L) ≤ L := by
  unfold maxLen
  apply foldl_le L _ 0 (Nat.zero_le _)
  intro s hs
  exact le_of_eq ((mem_SS L s).1 hs).1

/-- N-positions of the game with subtraction set `SS L`. -/
def win (L : ℕ) (w : List (Fin 2)) : Bool :=
  if _h : 0 < L ∧ L ≤ w.length then
    ((w.drop (w.length - L)).head? == some 1) && !(win L (w.take (w.length - L)))
  else false
termination_by w.length
decreasing_by
  simp only [List.length_take]
  omega

theorem win_spec (L : ℕ) (w : List (Fin 2)) :
    win L w = true ↔ (0 < L ∧ L ≤ w.length) ∧ (w.drop (w.length - L)).head? = some 1 ∧
      win L (w.take (w.length - L)) = false := by
  rw [win]
  split_ifs with h
  · simp [h]
  · simp [h]

theorem isN (L : ℕ) (hL : 0 < L) : IsNPositions (SS L) (fun w => win L w = true) := by
  intro w
  show win L w = true ↔ ∃ w' s, s ∈ SS L ∧ w = w' ++ s ∧ ¬ win L w' = true
  constructor
  · intro hw
    rw [win_spec] at hw
    obtain ⟨⟨-, hle⟩, hhead, hrest⟩ := hw
    refine ⟨w.take (w.length - L), w.drop (w.length - L), ?_, (List.take_append_drop _ _).symm, ?_⟩
    · rw [mem_SS]
      refine ⟨?_, hhead⟩
      simp only [List.length_drop]
      omega
    · simp [hrest]
  · rintro ⟨w', s, hs, rfl, hw'⟩
    rw [mem_SS] at hs
    obtain ⟨hlen, hhead⟩ := hs
    have hsub : (w' ++ s).length - L = w'.length := by
      simp only [List.length_append]
      omega
    rw [win_spec, hsub]
    refine ⟨⟨hL, ?_⟩, ?_, ?_⟩
    · simp only [List.length_append]
      omega
    · simpa using hhead
    · simpa using hw'

theorem win_short (L : ℕ) (w : List (Fin 2)) (h : w.length < L) : win L w = false := by
  cases hw : win L w with
  | false => rfl
  | true =>
    rw [win_spec] at hw
    omega

theorem win_test (L : ℕ) (x : Fin L → Fin 2) (i : ℕ) (hi : i < L) :
    win L (List.ofFn x ++ List.replicate i 0) = true ↔ x ⟨i, hi⟩ = 1 := by
  have hlen : (List.ofFn x ++ List.replicate i (0 : Fin 2)).length - L = i := by
    simp
  rw [win_spec, hlen]
  have htake : (List.ofFn x ++ List.replicate i (0 : Fin 2)).take i = (List.ofFn x).take i := by
    rw [List.take_append_of_le_length (by simp; omega)]
  have hdrop : ((List.ofFn x ++ List.replicate i (0 : Fin 2)).drop i).head? = some (x ⟨i, hi⟩) := by
    rw [List.head?_drop, List.getElem?_append_left (by simp; omega)]
    simp [hi]
  rw [htake, hdrop, win_short L _ (by simp; omega)]
  constructor
  · rintro ⟨-, h, -⟩
    simpa using h
  · intro h
    refine ⟨⟨by omega, by simp⟩, by simp [h], rfl⟩

theorem runFrom_append {m : ℕ} (D : DFA 2 m) :
    ∀ (q : Fin m) (a b : List (Fin 2)), D.runFrom q (a ++ b) = D.runFrom (D.runFrom q a) b
  | q, [], b => by simp [DFA.runFrom]
  | q, c :: a, b => by
    simp only [List.cons_append, DFA.runFrom]
    exact runFrom_append D _ a b

theorem fin2_aux : ∀ a b : Fin 2, a ≠ b → (a = 1 ↔ b = 1) → False := by decide

theorem card_ge (L : ℕ) (m : ℕ) (D : DFA 2 m)
    (hD : ∀ w, win L w = true ↔ D.accepts w = true) : 2 ^ L ≤ m := by
  by_contra hlt
  rw [not_le] at hlt
  let f : (Fin L → Fin 2) → Fin m := fun x => D.runFrom D.init (List.ofFn x)
  have hcard : Fintype.card (Fin m) < Fintype.card (Fin L → Fin 2) := by
    rw [Fintype.card_fun]
    simpa using hlt
  obtain ⟨x, y, hxy, hf⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
  obtain ⟨⟨i, hi⟩, hne⟩ := Function.ne_iff.1 hxy
  have hacc : D.accepts (List.ofFn x ++ List.replicate i 0) =
      D.accepts (List.ofFn y ++ List.replicate i 0) := by
    unfold DFA.accepts
    rw [runFrom_append, runFrom_append]
    exact congrArg (fun q => D.accept (D.runFrom q (List.replicate i 0))) hf
  apply fin2_aux _ _ hne
  rw [← win_test L x i hi, ← win_test L y i hi, hD, hD, hacc]

theorem lt_two_pow' : ∀ n : ℕ, n < 2 ^ n
  | 0 => by norm_num
  | n + 1 => by
    have := lt_two_pow' n
    rw [pow_succ]
    omega

theorem growth (c k : ℕ) : ∃ L, 0 < L ∧ c * (L + 1) ^ k < 2 ^ L := by
  set t := 2 * k + c + 1 with ht
  set M := 2 * t with hMdef
  have h1 : t + 1 ≤ 2 ^ t := lt_two_pow' t
  have hM : M * (k + 1) + 1 ≤ 2 ^ M := by
    have e : 2 ^ M = 2 ^ t * 2 ^ t := by rw [hMdef, two_mul, pow_add]
    rw [e]
    have h2 : (t + 1) * (t + 1) ≤ 2 ^ t * 2 ^ t := Nat.mul_le_mul h1 h1
    have h3 : M * (k + 1) + 1 ≤ (t + 1) * (t + 1) := by
      rw [hMdef]
      nlinarith
    omega
  have hc : c < 2 ^ M := by
    have := lt_two_pow' c
    have : 2 ^ c ≤ 2 ^ M := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  refine ⟨M * (k + 1), by positivity, ?_⟩
  have hpos : 0 < (M * (k + 1) + 1) ^ k := by positivity
  calc c * (M * (k + 1) + 1) ^ k < 2 ^ M * (M * (k + 1) + 1) ^ k :=
        Nat.mul_lt_mul_of_pos_right hc hpos
    _ ≤ 2 ^ M * (2 ^ M) ^ k := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hM k)
    _ = 2 ^ (M * (k + 1)) := by rw [← pow_succ', ← pow_mul]

end CSDLang0126

open Boundless.Problems.Curated.WordSubtractionDfaPolyStates in
open Boundless.Problems.Reserve.MachineModel in
theorem BR.solution : ¬ Goal := by
  intro h
  obtain ⟨c, k, hck⟩ := h 2 (by norm_num)
  obtain ⟨L, hL0, hL⟩ := CSDLang0126.growth c k
  obtain ⟨m, D, hm, hD⟩ := hck (CSDLang0126.SS L) (fun w => CSDLang0126.win L w = true)
    (CSDLang0126.SS_ne_nil L hL0) (CSDLang0126.SS_words_ne_nil L hL0) (CSDLang0126.isN L hL0)
  have h1 := CSDLang0126.card_ge L m D hD
  have h2 := CSDLang0126.maxLen_SS_le L
  have h3 : polyBound c k (maxLen (CSDLang0126.SS L)) ≤ polyBound c k L := by
    unfold polyBound
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
  have h4 : polyBound c k L = c * (L + 1) ^ k := rfl
  omega
