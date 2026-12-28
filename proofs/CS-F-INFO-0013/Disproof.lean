import Boundless.Problems.Curated.BinaryCodeA17Six
import Mathlib.Data.Fintype.Fin

/-!
Refutation of `A(17,6) ≤ 260`: an explicit binary code of length 17, minimum distance 6, with 261 words.
The word encoded by a natural number `n` is `i ↦ Nat.testBit n i`.
-/

namespace A17SixCode261

open Boundless.Problems.Curated.BinaryCodeA17Six

/-- `pc k m`: number of one bits of `m` among its `k` lowest bits. -/
def pc : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, m => m % 2 + pc k (m / 2)

/-- Boolean check that all pairs of a list are at distance at least 6 (as 17-bit words). -/
def chk : List ℕ → Bool
  | [] => true
  | a :: l => (l.all fun b => decide (6 ≤ pc 17 (a ^^^ b))) && chk l

/-- The word of length 17 encoded by `n`. -/
def wd (n : ℕ) : Fin 17 → Bool := fun i => n.testBit i.val

theorem pc_eq : ∀ (k m : ℕ),
    pc k m = (Finset.univ.filter fun i : Fin k => m.testBit i.val = true).card
  | 0, m => by simp [pc]
  | k + 1, m => by
    rw [Fin.card_filter_univ_succ']
    simp only [pc, Fin.val_zero, Fin.val_succ, ← Nat.testBit_div_two, ← pc_eq k (m / 2),
      Nat.testBit_zero]
    rcases Nat.mod_two_eq_zero_or_one m with h | h <;> simp [h]

theorem ham_eq (a b : ℕ) : hamming (wd a) (wd b) = pc 17 (a ^^^ b) := by
  rw [pc_eq]
  unfold hamming wd
  congr 1
  apply Finset.filter_congr
  intro i _
  simp [Nat.testBit_xor]

theorem pw : ∀ L : List ℕ, chk L = true → (L.map wd).Pairwise (fun x y => 6 ≤ hamming x y)
  | [], _ => List.Pairwise.nil
  | a :: l, h => by
    simp only [chk, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
    rw [List.map_cons, List.pairwise_cons]
    refine ⟨?_, pw l h.2⟩
    intro y hy
    rw [List.mem_map] at hy
    obtain ⟨b, hb, rfl⟩ := hy
    rw [ham_eq]
    exact h.1 b hb

theorem lift (L : List ℕ) (h : chk L = true) (m : ℕ) (hlen : L.length = m + 1) :
    ¬ A17SixLE m := by
  intro hA
  have hp := pw L h
  have hnd : (L.map wd).Nodup := hp.imp (fun {a b} h' heq => by subst heq; simp [hamming] at h')
  have hmd : MinDist 6 (L.map wd).toFinset := by
    intro x hx y hy hxy
    rw [List.mem_toFinset] at hx hy
    have : Std.Symm (fun x y : Fin 17 → Bool => 6 ≤ hamming x y) :=
      ⟨fun a b h => by simpa [hamming, ne_comm] using h⟩
    exact hp.forall hx hy hxy
  have := hA _ hmd
  rw [List.toFinset_card_of_nodup hnd, List.length_map, hlen] at this
  omega

/-- The 261 codewords (length 17, minimum distance 6). -/
def code : List ℕ := [
    15, 240, 869, 922, 1334, 1481, 1619, 2476, 2617, 2758, 3178, 3221, 3840, 4095, 4369, 4680, 4791, 
    5245, 5250, 5931, 6100, 6363, 7026, 7495, 7710, 7905, 8571, 8738, 8925, 9240, 9447, 10062, 10161, 
    10305, 11031, 11730, 11892, 11915, 12374, 12457, 13116, 13251, 13664, 13829, 14074, 14602, 14837, 
    14959, 15411, 16217, 16294, 16855, 17022, 17025, 17476, 17595, 18205, 18402, 18450, 19275, 19825, 
    20007, 20184, 20579, 20636, 21254, 21497, 21850, 22064, 22223, 22847, 22976, 23125, 23210, 24428, 
    24467, 24778, 25424, 25519, 25859, 26108, 26217, 26262, 26982, 27148, 27379, 27743, 27808, 28474, 
    29106, 29211, 29412, 29742, 29905, 30583, 30840, 31521, 31710, 32141, 32322, 33090, 33300, 33515, 
    33825, 34014, 34680, 34695, 34935, 35793, 36123, 36429, 36530, 36922, 37727, 37792, 38156, 38387, 
    38502, 38553, 39273, 39427, 39676, 40016, 40111, 40906, 41068, 41107, 41737, 41974, 42325, 42410, 
    42559, 42688, 43312, 43471, 43610, 44899, 44956, 45351, 45528, 45681, 46155, 46866, 47085, 47236, 
    48059, 48510, 48680, 48855, 49241, 49318, 49971, 50124, 50543, 50698, 50933, 51461, 51706, 51808, 
    52419, 53078, 53161, 53643, 53805, 53970, 54295, 54504, 55105, 55374, 56088, 56295, 56756, 56955, 
    57630, 57825, 57927, 58482, 59172, 59355, 59581, 60290, 60744, 60945, 61166, 62314, 62357, 62777, 
    62918, 63068, 63139, 63827, 64054, 64201, 64613, 64666, 67116, 67933, 68067, 70638, 71096, 71780, 
    72585, 74118, 75838, 76792, 77097, 77765, 79052, 79775, 81552, 81973, 82280, 84717, 84918, 85454, 
    87286, 87973, 89161, 92040, 92571, 94208, 95053, 95723, 96903, 97558, 97853, 99261, 99812, 100552, 
    101162, 103109, 104850, 106289, 107769, 109217, 109570, 110818, 111118, 111668, 112001, 112665, 
    113472, 115856, 117279, 117884, 119124, 120638, 121073, 122210, 122372, 122845, 123448, 123917, 
    124343, 125035, 125142, 125813, 127743, 129008, 129454, 130827]

end A17SixCode261

set_option maxRecDepth 100000 in
theorem BR.solution : ¬ Boundless.Problems.Curated.BinaryCodeA17Six.Goal :=
  A17SixCode261.lift A17SixCode261.code (by decide +kernel) 260 rfl
