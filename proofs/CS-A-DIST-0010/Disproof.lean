import Boundless.Problems.ReserveLean.W40OrderedPopulation

namespace BRW40

open Reserve.W40OrderedPopulation

def row : Nat → List Nat
  | 0 => [0, 1, 2, 3, 4, 5]
  | 1 => [1, 1, 1, 3, 4, 5]
  | 2 => [2, 2, 2, 3, 4, 5]
  | 3 => [3, 4, 5, 4, 4, 4]
  | 4 => [4, 4, 4, 4, 4, 4]
  | _ => [5, 5, 5, 4, 4, 4]

def mul0 (a b : Fin 6) : Fin 6 := ⟨(row a.val).getD b.val 0 % 6, Nat.mod_lt _ (by decide)⟩

def M0 : FiniteMonoid 6 where
  one := 0
  mul := mul0
  assoc := by decide
  one_mul := by decide
  mul_one := by decide

def let0 (x : Fin 4) : Fin 6 := ⟨([1, 2, 3, 1].getD x.val 0) % 6, Nat.mod_lt _ (by decide)⟩

def acc0 (s : Fin 6) : Bool := s.val == 5

def L0 (w : List (Fin 4)) : Prop := w ≠ [] ∧ acc0 (evaluate M0 let0 w) = true

def r0 : Rule 4 := ⟨2, 1, 0, 1, false⟩

theorem L0_DA : DARecognizable L0 :=
  ⟨6, M0, 2, let0, acc0, by decide, by decide, by decide, by decide, fun _ => Iff.rfl⟩

theorem foldl_eval {q m : Nat} (M : FiniteMonoid m) (letter : Fin q → Fin m) :
    ∀ (l : List (Fin q)) (s : Fin m),
      l.foldl (fun a b => M.mul a (letter b)) s = M.mul s (evaluate M letter l) := by
  intro l
  induction l with
  | nil => intro s; simp [evaluate, M.mul_one]
  | cons x t ih =>
    intro s
    simp only [evaluate, List.foldl_cons] at *
    rw [ih, ih (M.mul M.one (letter x)), M.one_mul, M.assoc]

theorem eval_append {q m : Nat} (M : FiniteMonoid m) (letter : Fin q → Fin m)
    (l1 l2 : List (Fin q)) :
    evaluate M letter (l1 ++ l2) = M.mul (evaluate M letter l1) (evaluate M letter l2) := by
  show (l1 ++ l2).foldl _ M.one = _
  rw [List.foldl_append, foldl_eval]
  rfl

theorem eval_single {q m : Nat} (M : FiniteMonoid m) (letter : Fin q → Fin m) (x : Fin q) :
    evaluate M letter [x] = letter x := by
  simp [evaluate, M.one_mul]

def pat (k : Nat) : Fin 4 := if k % 3 = 0 then 1 else if k % 3 = 1 then 0 else 3

def rep (n : Nat) : List (Fin 4) := (List.range (3 * n)).map pat

theorem rep_succ (n : Nat) : rep (n + 1) = rep n ++ [1, 0, 3] := by
  have h : 3 * (n + 1) = 3 * n + 1 + 1 + 1 := by omega
  simp only [rep, h, List.range_succ, List.map_append, List.map_cons, List.map_nil,
    List.append_assoc, List.cons_append, List.nil_append]
  have h0 : (3 * n) % 3 = 0 := by omega
  have h1 : (3 * n + 1) % 3 = 1 := by omega
  have h2 : (3 * n + 1 + 1) % 3 = 2 := by omega
  simp [pat, h0, h1, h2]

theorem rep_length (n : Nat) : (rep n).length = 3 * n := by simp [rep]

theorem eval_rep {m : Nat} (M : FiniteMonoid m) (letter : Fin 4 → Fin m) (n : Nat) :
    evaluate M letter (rep n) = power M (evaluate M letter [1, 0, 3]) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [rep_succ, eval_append, ih]; rfl

theorem eval_bad {m : Nat} (M : FiniteMonoid m) (letter : Fin 4 → Fin m) :
    evaluate M letter [1, 0, 3] = M.mul (M.mul (letter 1) (letter 0)) (letter 3) := by
  simp [evaluate, M.one_mul]

theorem eval_ba {m : Nat} (M : FiniteMonoid m) (letter : Fin 4 → Fin m) :
    evaluate M letter [1, 0] = M.mul (letter 1) (letter 0) := by
  simp [evaluate, M.one_mul]

def Inv (v : List (Fin 4)) : Prop :=
  ∃ k, ∃ hk : k + 1 < v.length, (v[k] = 0 ∨ v[k] = 2) ∧ v[k + 1] = 1

theorem not_inv_rep (n : Nat) : ¬ Inv (rep n) := by
  rintro ⟨k, hk, h1, h2⟩
  simp only [rep, List.getElem_map, List.getElem_range, pat] at h1 h2
  have : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
  rcases this with h | h | h
  · have h' : (k + 1) % 3 = 1 := by omega
    simp [h] at h1 h2
  · have h' : (k + 1) % 3 = 2 := by omega
    simp [h, h'] at h1 h2
  · have h' : (k + 1) % 3 = 0 := by omega
    simp [h] at h1 h2

theorem step_inv (u v : List (Fin 4)) (hs : Step [r0] u v) (hu : Inv u) : Inv v := by
  obtain ⟨r, hr, i, j, hi, hj, hij, _, hui, huj, rfl⟩ := hs
  simp only [List.mem_singleton] at hr
  subst hr
  obtain ⟨k, hk, h1, h2⟩ := hu
  refine ⟨k, by simpa using hk, ?_, ?_⟩
  · simp only [List.getElem_set]
    by_cases hjk : j = k
    · subst hjk; simp [r0] at huj; rcases h1 with h1 | h1 <;> simp_all
    · by_cases hik : i = k
      · subst hik; simp [hjk, r0]
      · simp [hjk, hik, h1]
  · simp only [List.getElem_set]
    by_cases hjk : j = k + 1
    · simp [hjk, r0]
    · by_cases hik : i = k + 1
      · subst hik; simp [r0] at hui; simp_all
      · simp [hjk, hik, h2]

theorem reach_inv (u v : List (Fin 4)) (h : Reach [r0] u v) (hu : Inv u) : Inv v := by
  induction h with
  | refl => exact hu
  | tail _ hs ih => exact step_inv _ _ hs ih

theorem trans5 : ∀ s : Fin 6, ∀ x : Fin 4, M0.mul s (let0 x) = 5 → s = 5 ∨ (s = 3 ∧ x = 1) := by
  decide

theorem trans3 : ∀ s : Fin 6, ∀ x : Fin 4, M0.mul s (let0 x) = 3 → x = 2 := by
  decide

def Claim (w : List (Fin 4)) : Prop :=
    (evaluate M0 let0 w = 5 → Inv w) ∧
    (evaluate M0 let0 w = 3 → ∃ k, ∃ hk : k < w.length, k + 1 = w.length ∧ w[k] = 2)

theorem claim_snoc (w : List (Fin 4)) (x : Fin 4) (ih : Claim w) : Claim (w ++ [x]) := by
    unfold Claim
    rw [eval_append, eval_single]
    refine ⟨fun h => ?_, fun h => ?_⟩
    · rcases trans5 _ _ h with h5 | ⟨h3, hx⟩
      · obtain ⟨k, hk, h1, h2⟩ := ih.1 h5
        refine ⟨k, by simp; omega, ?_, ?_⟩
        · rw [List.getElem_append_left (by omega)]; exact h1
        · rw [List.getElem_append_left (by omega)]; exact h2
      · obtain ⟨k, hk, hk1, h1⟩ := ih.2 h3
        refine ⟨k, by simp; omega, ?_, ?_⟩
        · rw [List.getElem_append_left (by omega)]; exact Or.inr h1
        · rw [List.getElem_append_right (by omega)]; simp [hx]
    · have hx := trans3 _ _ h
      refine ⟨w.length, by simp, by simp, ?_⟩
      simp [hx]

theorem claim_app : ∀ (w p : List (Fin 4)), Claim p → Claim (p ++ w) := by
  intro w
  induction w with
  | nil => intro p h; simpa using h
  | cons x t ih =>
    intro p h
    have := ih (p ++ [x]) (claim_snoc p x h)
    simpa using this

theorem L0_inv_aux (w : List (Fin 4)) : Claim w := by
  have := claim_app w [] ⟨fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
  simpa using this

theorem L0_inv (u : List (Fin 4)) (h : L0 u) : Inv u := by
  apply (L0_inv_aux u).1
  have := h.2
  simp only [acc0, beq_iff_eq] at this
  exact Fin.ext this

theorem power_idem {m : Nat} (M : FiniteMonoid m) (g : Fin m) (hg : M.mul g g = g) :
    ∀ n, 0 < n → power M g n = g := by
  intro n hn
  induction n with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero => simp [power, M.one_mul]
    | succ n => rw [power, ih (by omega), hg]

theorem rep_ne (n : Nat) (h : 0 < n) : rep n ≠ [] := by
  intro h'
  have := rep_length n
  rw [h'] at this
  simp at this; omega

theorem refute : ¬ conjecture38 := by
  intro H
  obtain ⟨m, M, e, letter, accept, _, he, _, hda, hiff⟩ :=
    H 4 (by decide) [r0] (by intro r hr; simp at hr; subst hr; exact Or.inr rfl) L0 L0_DA
  let P := rep e
  let W := rep e ++ ([1, 0] ++ rep e)
  let U := rep e ++ ([1, 2] ++ rep e)
  have hval : evaluate M letter W = evaluate M letter P := by
    have := hda (M.mul (letter 1) (letter 0)) (letter 3)
    simp only at this
    simp only [W, P, eval_append, eval_rep, eval_bad, eval_ba]
    rw [← M.assoc, this]
  have hW : ∃ u, L0 u ∧ Reach [r0] u W := by
    refine ⟨U, ⟨by simp [U], ?_⟩, ?_⟩
    · have hg : evaluate M0 let0 (rep e) = 2 := by
        rw [eval_rep]; exact power_idem M0 _ (by decide) e he
      simp only [U, eval_append, hg]
      decide
    · refine Reach.tail (Reach.refl U) ?_
      have hn : (rep e).length = 3 * e := rep_length e
      refine ⟨r0, by simp, (rep e).length + 1, (rep e).length, by simp [U], by simp [U],
        by omega, Or.inl rfl, ?_, ?_, ?_⟩
      · simp [U, r0, List.getElem_append_right]
      · simp [U, r0, List.getElem_append_right]
      · simp [U, W, r0, List.set_append_right]
  have hP : ¬ ∃ u, L0 u ∧ Reach [r0] u P := by
    rintro ⟨u, hu, hr⟩
    exact not_inv_rep e (reach_inv _ _ hr (L0_inv u hu))
  apply hP
  have h1 := (hiff W).1 hW
  apply (hiff P).2
  refine ⟨rep_ne e he, ?_⟩
  rw [← hval]; exact h1.2

end BRW40

theorem BR.solution : ¬ Reserve.W40OrderedPopulation.conjecture38 := BRW40.refute
