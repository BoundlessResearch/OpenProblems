import Boundless.Problems.Curated.DoesTheSmarandachePrimitiveNumberS2KEqual
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

open Boundless.Problems.Curated.SmarandacheFullClauses

namespace CSFCPLX0387Proof

-- Part 1: Binary popcount and Legendre's identity ord2Fact m + popc m = m.

private lemma even_or_odd_nat (n : Nat) : ∃ k, n = 2 * k ∨ n = 2 * k + 1 := ⟨n / 2, by omega⟩

private def popcAux : Nat → Nat → Nat
  | 0, _ => 0
  | _ + 1, 0 => 0
  | fuel + 1, n => n % 2 + popcAux fuel (n / 2)

private def popc (n : Nat) : Nat := popcAux n n

private theorem ord2Aux_congr : ∀ fuel1 fuel2 n : Nat,
    n ≤ fuel1 → n ≤ fuel2 → ord2Aux fuel1 n = ord2Aux fuel2 n
  | 0, fuel2, 0, _, _ => by
    cases fuel2 <;> rfl
  | fuel1 + 1, 0, n, _, h2 => by
    have hn : n = 0 := Nat.eq_zero_of_le_zero h2
    subst hn; rfl
  | 0, _, n + 1, h1, _ => by omega
  | fuel1 + 1, fuel2 + 1, 0, _, _ => rfl
  | fuel1 + 1, fuel2 + 1, n + 1, h1, h2 => by
    simp only [ord2Aux]
    split
    · congr 1
      apply ord2Aux_congr
      · omega
      · omega
    · rfl

private theorem ord2_zero : ord2 0 = 0 := rfl

private theorem ord2_odd (m : Nat) : ord2 (2 * m + 1) = 0 := by
  unfold ord2
  cases hm : 2 * m + 1 with
  | zero => omega
  | succ k =>
    simp only [ord2Aux]
    have hmod : (k + 1) % 2 ≠ 0 := by omega
    simp [hmod]

private theorem ord2_two_mul_succ (m : Nat) : ord2 (2 * (m + 1)) = 1 + ord2 (m + 1) := by
  unfold ord2
  have hstep : ord2Aux (2 * (m + 1)) (2 * (m + 1)) =
      1 + ord2Aux (2 * m + 1) (m + 1) := by
    have h1 : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
    have hmod : (2 * m + 1 + 1) % 2 = 0 := by omega
    have hdiv : (2 * m + 1 + 1) / 2 = m + 1 := by omega
    conv_lhs => rw [h1]; unfold ord2Aux
    simp only [hmod, ↓reduceIte, hdiv]
  rw [hstep]
  congr 1
  exact ord2Aux_congr (2 * m + 1) (m + 1) (m + 1) (by omega) (Nat.le_refl _)

private theorem popcAux_congr : ∀ fuel1 fuel2 n : Nat,
    n ≤ fuel1 → n ≤ fuel2 → popcAux fuel1 n = popcAux fuel2 n
  | 0, fuel2, 0, _, _ => by
    cases fuel2 <;> rfl
  | fuel1 + 1, 0, n, _, h2 => by
    have hn : n = 0 := Nat.eq_zero_of_le_zero h2
    subst hn; rfl
  | 0, _, n + 1, h1, _ => by omega
  | fuel1 + 1, fuel2 + 1, 0, _, _ => rfl
  | fuel1 + 1, fuel2 + 1, n + 1, h1, h2 => by
    simp only [popcAux]
    congr 1
    apply popcAux_congr
    · omega
    · omega

private theorem popc_zero : popc 0 = 0 := rfl

private theorem popc_two_mul (m : Nat) : popc (2 * m) = popc m := by
  cases m with
  | zero => rfl
  | succ q =>
    unfold popc
    have h1 : 2 * (q + 1) = (2 * q + 1) + 1 := by omega
    conv_lhs => rw [h1]
    simp only [popcAux]
    have hmod : (2 * q + 1 + 1) % 2 = 0 := by omega
    have hdiv : (2 * q + 1 + 1) / 2 = q + 1 := by omega
    rw [hmod, hdiv, Nat.zero_add]
    exact popcAux_congr (2 * q + 1) (q + 1) (q + 1) (by omega) (Nat.le_refl _)

private theorem popc_two_mul_add_one (m : Nat) : popc (2 * m + 1) = 1 + popc m := by
  unfold popc
  simp only [popcAux]
  have hmod : (2 * m + 1) % 2 = 1 := by omega
  have hdiv : (2 * m + 1) / 2 = m := by omega
  rw [hmod, hdiv]
  congr 1
  exact popcAux_congr (2 * m) m m (by omega) (Nat.le_refl _)

private theorem popc_succ_add_ord2 : ∀ m : Nat, popc (m + 1) + ord2 (m + 1) = popc m + 1 := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    rcases even_or_odd_nat m with ⟨q, rfl | rfl⟩
    · rw [ord2_odd q, popc_two_mul_add_one q, popc_two_mul q]
      omega
    · have h1 : 2 * q + 1 + 1 = 2 * (q + 1) := by omega
      rw [h1, popc_two_mul (q + 1), ord2_two_mul_succ q, popc_two_mul_add_one q]
      have hih := ih q (by omega)
      omega

private theorem popc_succ_le (m : Nat) : popc (m + 1) ≤ popc m + 1 := by
  have h := popc_succ_add_ord2 m
  omega

private theorem ord2Fact_zero : ord2Fact 0 = 0 := rfl

private theorem ord2Fact_succ (m : Nat) : ord2Fact (m + 1) = ord2Fact m + ord2 (m + 1) := by
  unfold ord2Fact
  rw [List.range_succ, List.foldl_append]
  simp only [List.foldl_cons, List.foldl_nil]

private theorem ord2Fact_mono {a b : Nat} (h : a ≤ b) : ord2Fact a ≤ ord2Fact b := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih =>
    rw [ord2Fact_succ]
    omega

private theorem legendre : ∀ m : Nat, ord2Fact m + popc m = m := by
  intro m
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [ord2Fact_succ]
    have hs := popc_succ_add_ord2 m
    omega

private theorem popc_pow2 : ∀ e : Nat, popc (2 ^ e) = 1
  | 0 => rfl
  | e + 1 => by
    rw [Nat.pow_succ, Nat.mul_comm, popc_two_mul]
    exact popc_pow2 e

private theorem popc_add_le : ∀ s a b : Nat, a + b ≤ s → popc (a + b) ≤ popc a + popc b := by
  intro s
  induction s with
  | zero =>
    intro a b h
    have ha : a = 0 := by omega
    have hb : b = 0 := by omega
    subst ha; subst hb; simp [popc_zero]
  | succ s ih =>
    intro a b h
    rcases even_or_odd_nat a with ⟨a', rfl | rfl⟩ <;>
    rcases even_or_odd_nat b with ⟨b', rfl | rfl⟩
    · have h1 : 2 * a' + 2 * b' = 2 * (a' + b') := by omega
      rw [h1, popc_two_mul, popc_two_mul, popc_two_mul]
      by_cases hab : a' + b' = 0
      · rw [hab, popc_zero]; omega
      · exact ih a' b' (by omega)
    · have h1 : 2 * a' + (2 * b' + 1) = 2 * (a' + b') + 1 := by omega
      rw [h1, popc_two_mul_add_one, popc_two_mul, popc_two_mul_add_one]
      have h2 := ih a' b' (by omega)
      omega
    · have h1 : (2 * a' + 1) + 2 * b' = 2 * (a' + b') + 1 := by omega
      rw [h1, popc_two_mul_add_one, popc_two_mul_add_one, popc_two_mul]
      have h2 := ih a' b' (by omega)
      omega
    · have h1 : (2 * a' + 1) + (2 * b' + 1) = 2 * (a' + b' + 1) := by omega
      rw [h1, popc_two_mul, popc_two_mul_add_one, popc_two_mul_add_one]
      have h2 := popc_succ_le (a' + b')
      have h3 := ih a' b' (by omega)
      omega

private theorem popc_sum_pow2 : ∀ (es : List Nat),
    popc (es.map (fun e => 2 ^ e)).sum ≤ es.length
  | [] => by simp [popc_zero]
  | e :: es => by
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have h1 := popc_add_le (2 ^ e + (es.map (fun x => 2 ^ x)).sum)
      (2 ^ e) (es.map (fun x => 2 ^ x)).sum (Nat.le_refl _)
    have h2 := popc_pow2 e
    have h3 := popc_sum_pow2 es
    omega

private theorem popc_compl : ∀ n x : Nat, x < 2 ^ n → popc (2 ^ n - 1 - x) + popc x = n := by
  intro n
  induction n with
  | zero =>
    intro x hx
    have hx0 : x = 0 := by omega
    subst hx0; rfl
  | succ n ih =>
    intro x hx
    have hpow : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
    rcases even_or_odd_nat x with ⟨q, rfl | rfl⟩
    · have hq : q < 2 ^ n := by omega
      have h1 : 2 ^ (n + 1) - 1 - 2 * q = 2 * (2 ^ n - 1 - q) + 1 := by omega
      rw [h1, popc_two_mul_add_one, popc_two_mul]
      have h2 := ih q hq
      omega
    · have hq : q < 2 ^ n := by omega
      have h1 : 2 ^ (n + 1) - 1 - (2 * q + 1) = 2 * (2 ^ n - 1 - q) := by omega
      rw [h1, popc_two_mul, popc_two_mul_add_one]
      have h2 := ih q hq
      omega

private theorem popc_pow2_add {n x : Nat} (hx : x < 2 ^ n) :
    popc (2 ^ n + x) = 1 + popc x := by
  induction n generalizing x with
  | zero =>
    have hx0 : x = 0 := by omega
    subst hx0; rfl
  | succ n ih =>
    have hpow : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
    rcases even_or_odd_nat x with ⟨q, rfl | rfl⟩
    · have h1 : 2 ^ (n + 1) + 2 * q = 2 * (2 ^ n + q) := by omega
      rw [h1, popc_two_mul, popc_two_mul]
      exact ih (x := q) (by omega)
    · have h1 : 2 ^ (n + 1) + (2 * q + 1) = 2 * (2 ^ n + q) + 1 := by omega
      rw [h1, popc_two_mul_add_one, popc_two_mul_add_one]
      have h2 := ih (x := q) (by omega)
      omega

private theorem popc_pos_of_pos {m : Nat} (hm : 0 < m) : 0 < popc m := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    rcases even_or_odd_nat m with ⟨q, rfl | rfl⟩
    · rw [popc_two_mul]
      exact ih q (by omega) (by omega)
    · rw [popc_two_mul_add_one]
      omega

private theorem pow2_ge_three_mul_sub_two : ∀ m : Nat, 4 ≤ m → 3 * m - 2 ≤ 2 ^ m := by
  intro m hm
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases h4 : m < 4
    · have hm4 : m = 3 := by omega
      subst hm4; decide
    · have hprev := ih (by omega)
      rw [Nat.pow_succ]
      omega

private theorem smarandache_ge_two_and_even {k m : Nat} (hk : 1 ≤ k) (hm : IsSmarandacheS2 k m) :
    2 ≤ m ∧ m % 2 = 0 := by
  have hm2 : 2 ≤ m := by
    by_contra hlt
    have : m = 0 ∨ m = 1 := by omega
    rcases this with rfl | rfl
    · have h1 := hm.1; simp [ord2Fact] at h1; omega
    · have h1 := hm.1; simp [ord2Fact, ord2, ord2Aux] at h1; omega
  have heven : m % 2 = 0 := by
    by_contra hodd
    have hprev := hm.2 (m - 1) (by omega)
    have hstep : m = (m - 1) + 1 := by omega
    have hq : ∃ q, m - 1 = 2 * q := ⟨(m - 1) / 2, by omega⟩
    rcases hq with ⟨q, hq⟩
    have hord : ord2 m = 0 := by
      rw [hstep, hq]
      exact ord2_odd q
    have hfact : ord2Fact m = ord2Fact (m - 1) := by
      conv_lhs => rw [hstep]
      rw [ord2Fact_succ, ← hstep, hord, Nat.add_zero]
    have hkm := hm.1
    omega
  exact ⟨hm2, heven⟩

-- Part 2: Upper bound fullClauseCount F <= m when IsSmarandacheS2 k m.

private def falsSet {n : Nat} (lits : List (Literal n)) : Finset (Fin n → Bool) :=
  Finset.univ.filter (fun a => ∀ p ∈ lits, a p.1 ≠ p.2)

private theorem card_falsSet {n : Nat} : ∀ (lits : List (Literal n)),
    (lits.map Prod.fst).Nodup → (falsSet lits).card = 2 ^ (n - lits.length) := by
  intro lits
  induction lits with
  | nil =>
    intro _
    have hsub : falsSet ([] : List (Literal n)) = Finset.univ := by
      ext a; simp [falsSet]
    rw [hsub, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    simp
  | cons p rest ih =>
    intro hnd
    have hnd_cons := List.nodup_cons.mp hnd
    have hv_not : p.1 ∉ rest.map Prod.fst := hnd_cons.1
    have hnd_rest : (rest.map Prod.fst).Nodup := hnd_cons.2
    have hlen_le : rest.length + 1 ≤ n := by
      have hcard : ((p :: rest).map Prod.fst).toFinset.card ≤ n := by
        calc ((p :: rest).map Prod.fst).toFinset.card
            ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_univ _
          _ = n := Fintype.card_fin n
      have heq : ((p :: rest).map Prod.fst).toFinset.card = ((p :: rest).map Prod.fst).length :=
        List.toFinset_card_of_nodup hnd
      simp only [List.length_map, List.length_cons] at heq
      omega
    let S := falsSet rest
    let S0 := S.filter (fun a => a p.1 ≠ p.2)
    let S1 := S.filter (fun a => a p.1 = p.2)
    have hS0_eq : falsSet (p :: rest) = S0 := by
      ext a
      simp only [falsSet, S0, S, Finset.mem_filter, Finset.mem_univ, true_and,
        List.mem_cons, forall_eq_or_imp, and_comm]
    have hunion : S0 ∪ S1 = S := by
      ext a
      simp only [S0, S1, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro h
        by_cases hEq : a p.1 = p.2
        · exact Or.inr ⟨h, hEq⟩
        · exact Or.inl ⟨h, hEq⟩
    have hdisj : Disjoint S0 S1 := by
      rw [Finset.disjoint_left]
      intro a ha0 ha1
      simp only [S0, S1, Finset.mem_filter] at ha0 ha1
      exact ha0.2 ha1.2
    have hsum : S0.card + S1.card = S.card := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion]
    have hbij : S0.card = S1.card := by
      apply Finset.card_bij (fun a _ => Function.update a p.1 (!a p.1))
      · intro a ha
        simp only [S0, S1, S, falsSet, Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
        refine ⟨?_, ?_⟩
        · intro q hq
          have hne : q.1 ≠ p.1 := fun h => hv_not (h ▸ List.mem_map_of_mem hq)
          rw [Function.update_of_ne hne]
          exact ha.1 q hq
        · rw [Function.update_self]
          cases hap : a p.1 <;> cases hp2 : p.2 <;> simp_all
      · intro a1 _ a2 _ heq
        funext i
        by_cases hi : i = p.1
        · subst hi
          have h1 := congrFun heq p.1
          simp only [Function.update_self] at h1
          cases ha1 : a1 p.1 <;> cases ha2 : a2 p.1 <;> simp_all
        · have h1 := congrFun heq i
          simp only [Function.update_of_ne hi] at h1
          exact h1
      · intro b hb
        refine ⟨Function.update b p.1 (!b p.1), ?_, ?_⟩
        · simp only [S0, S1, S, falsSet, Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
          refine ⟨?_, ?_⟩
          · intro q hq
            have hne : q.1 ≠ p.1 := fun h => hv_not (h ▸ List.mem_map_of_mem hq)
            rw [Function.update_of_ne hne]
            exact hb.1 q hq
          · rw [Function.update_self, hb.2]
            cases p.2 <;> decide
        · funext i
          by_cases hi : i = p.1
          · subst hi; simp [Function.update_self]
          · simp [Function.update_of_ne hi]
    have hS : S.card = 2 ^ (n - rest.length) := ih hnd_rest
    have hexp : 2 ^ (n - rest.length) = 2 * 2 ^ (n - (rest.length + 1)) := by
      have hsub : n - rest.length = (n - (rest.length + 1)) + 1 := by omega
      rw [hsub, Nat.pow_succ, Nat.mul_comm]
    rw [hS0_eq]
    simp only [List.length_cons]
    omega

private theorem falsSet_disjoint_of_clash {n : Nat} {C D : Clause n}
    (hcl : ClausesClash C D) : Disjoint (falsSet C.lits) (falsSet D.lits) := by
  rw [Finset.disjoint_left]
  intro a haC haD
  simp only [falsSet, Finset.mem_filter, Finset.mem_univ, true_and] at haC haD
  rcases hcl with ⟨v, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
  · have hc := haC (v, true) h1
    have hd := haD (v, false) h2
    cases hav : a v <;> simp_all
  · have hc := haC (v, false) h1
    have hd := haD (v, true) h2
    cases hav : a v <;> simp_all

private theorem mem_falsSet_iff_not_sat {n : Nat} (a : Fin n → Bool) (C : Clause n) :
    a ∈ falsSet C.lits ↔ ¬ SatisfiesClause a C := by
  simp only [falsSet, SatisfiesClause, Finset.mem_filter, Finset.mem_univ, true_and, not_exists, not_and]

private theorem sum_pow2_uhit {k : Nat} (F : UHITClauseSet k) :
    (F.clauses.map (fun C => 2 ^ (F.numVars - C.lits.length))).sum = 2 ^ F.numVars := by
  classical
  have hbi : (F.clauses.toFinset.biUnion (fun C => falsSet C.lits)) = Finset.univ := by
    ext a
    simp only [Finset.mem_biUnion, List.mem_toFinset, Finset.mem_univ, iff_true]
    rcases F.unsat a with ⟨C, hC, hns⟩
    exact ⟨C, hC, (mem_falsSet_iff_not_sat a C).mpr hns⟩
  have hpw : Set.PairwiseDisjoint (F.clauses.toFinset : Set (Clause F.numVars))
      (fun C => falsSet C.lits) := by
    intro C hC D hD hne
    exact falsSet_disjoint_of_clash (F.hitting C (List.mem_toFinset.mp hC) D (List.mem_toFinset.mp hD) hne)
  have hcard : (∑ C ∈ F.clauses.toFinset, (falsSet C.lits).card) = 2 ^ F.numVars := by
    rw [← Finset.card_biUnion hpw, hbi, Finset.card_univ, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_fin]
  have hcard_eq : (∑ C ∈ F.clauses.toFinset, (falsSet C.lits).card) =
      ∑ C ∈ F.clauses.toFinset, 2 ^ (F.numVars - C.lits.length) := by
    apply Finset.sum_congr rfl
    intro C _
    exact card_falsSet C.lits C.no_dup_vars
  have hlist : (∑ C ∈ F.clauses.toFinset, 2 ^ (F.numVars - C.lits.length)) =
      (F.clauses.map (fun C => 2 ^ (F.numVars - C.lits.length))).sum := by
    clear hbi hpw hcard hcard_eq
    have hnd := F.nodup_clauses
    generalize F.clauses = ls at hnd ⊢
    induction ls with
    | nil => simp
    | cons C Cs ih =>
      have hndc := List.nodup_cons.mp hnd
      rw [List.toFinset_cons, Finset.sum_insert (by simp [hndc.1]), List.map_cons, List.sum_cons]
      rw [ih hndc.2]
  omega

private theorem list_filter_partition_length {α : Type*} (l : List α) (p : α → Bool) :
    (l.filter p).length + (l.filter (fun x => !p x)).length = l.length := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    cases hpx : p x <;> simp [hpx] <;> omega

private theorem list_filter_partition_sum {α : Type*} (l : List α) (p : α → Bool) (f : α → Nat) :
    ((l.filter p).map f).sum + ((l.filter (fun x => !p x)).map f).sum = (l.map f).sum := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    cases hpx : p x <;> simp [hpx] <;> omega

private theorem sum_ones_of_eq {α : Type*} (l : List α) (f : α → Nat)
    (h : ∀ x ∈ l, f x = 1) : (l.map f).sum = l.length := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    rw [h x (List.mem_cons_self ..), ih (fun y hy => h y (List.mem_cons_of_mem _ hy))]
    omega

private theorem fullClauseCount_le_S2 {k m : Nat} (hm : IsSmarandacheS2 k m)
    (F : UHITClauseSet k) : fullClauseCount F ≤ m := by
  let n := F.numVars
  let p : Clause n → Bool := fun C => decide (C.lits.length = n)
  let fulls := F.clauses.filter p
  let nonfulls := F.clauses.filter (fun C => !p C)
  have hf_def : fullClauseCount F = fulls.length := rfl
  have hlen : fulls.length + nonfulls.length = n + k := by
    rw [list_filter_partition_length F.clauses p, F.deficiency_eq]
  have hsum : (fulls.map (fun C => 2 ^ (n - C.lits.length))).sum +
      (nonfulls.map (fun C => 2 ^ (n - C.lits.length))).sum = 2 ^ n := by
    rw [list_filter_partition_sum F.clauses p (fun C => 2 ^ (n - C.lits.length))]
    exact sum_pow2_uhit F
  have hfull_sum : (fulls.map (fun C => 2 ^ (n - C.lits.length))).sum = fulls.length := by
    apply sum_ones_of_eq
    intro C hC
    have hpC : p C = true := (List.mem_filter.mp hC).2
    have hlenC : C.lits.length = n := of_decide_eq_true hpC
    rw [hlenC, Nat.sub_self, Nat.pow_zero]
  have hnonfull_popc : popc (nonfulls.map (fun C => 2 ^ (n - C.lits.length))).sum ≤ nonfulls.length := by
    have hmap : nonfulls.map (fun C => 2 ^ (n - C.lits.length)) =
        (nonfulls.map (fun C => n - C.lits.length)).map (fun e => 2 ^ e) := by
      rw [List.map_map]; rfl
    rw [hmap]
    have h := popc_sum_pow2 (nonfulls.map (fun C => n - C.lits.length))
    rw [List.length_map] at h
    exact h
  rw [hfull_sum] at hsum
  by_cases hf0 : fulls.length = 0
  · rw [hf_def, hf0]; exact Nat.zero_le m
  · have hpos : 1 ≤ fulls.length := by omega
    have hle2n : fulls.length ≤ 2 ^ n := by omega
    have hX : (nonfulls.map (fun C => 2 ^ (n - C.lits.length))).sum = 2 ^ n - 1 - (fulls.length - 1) := by
      omega
    rw [hX] at hnonfull_popc
    have hcompl := popc_compl n (fulls.length - 1) (by omega)
    have hleg := legendre (fulls.length - 1)
    have hord_lt : ord2Fact (fulls.length - 1) < k := by omega
    by_contra hgt
    have hle : m ≤ fulls.length - 1 := by omega
    have hmono := ord2Fact_mono hle
    have hkm : k ≤ ord2Fact m := hm.1
    omega

-- Part 3: Constructive binary-tree realization of FCH(k) >= S_2(k).

private inductive BTree
  | leaf
  | node (l r : BTree)

private def leafCount : BTree → Nat
  | BTree.leaf => 1
  | BTree.node l r => leafCount l + leafCount r

private def leavesAt : Nat → BTree → Nat
  | 0, BTree.leaf => 1
  | _ + 1, BTree.leaf => 0
  | 0, BTree.node _ _ => 0
  | d + 1, BTree.node l r => leavesAt d l + leavesAt d r

private def treeHeight : BTree → Nat
  | BTree.leaf => 0
  | BTree.node l r => 1 + max (treeHeight l) (treeHeight r)

private def maxLeaves : Nat → BTree → Nat
  | 0, BTree.leaf => 1
  | d + 1, BTree.leaf => 2 ^ d
  | 0, BTree.node _ _ => 0
  | d + 1, BTree.node l r => maxLeaves d l + maxLeaves d r

private theorem leafCount_le_maxLeaves : ∀ (d : Nat) (t : BTree),
    treeHeight t ≤ d → leafCount t ≤ maxLeaves d t
  | 0, BTree.leaf, _ => Nat.le_refl 1
  | d + 1, BTree.leaf, _ => by
    simp only [leafCount, maxLeaves]
    exact Nat.one_le_two_pow
  | 0, BTree.node _ _, h => by simp [treeHeight] at h
  | d + 1, BTree.node l r, h => by
    simp only [treeHeight] at h
    simp only [leafCount, maxLeaves]
    have hl := leafCount_le_maxLeaves d l (by omega)
    have hr := leafCount_le_maxLeaves d r (by omega)
    omega

private theorem two_mul_maxLeaves : ∀ (d : Nat) (t : BTree),
    1 ≤ d → treeHeight t ≤ d → 2 * maxLeaves d t = 2 ^ d + leavesAt d t
  | 0, _, hd, _ => by omega
  | 1, BTree.leaf, _, _ => rfl
  | 1, BTree.node l r, _, h => by
    simp only [treeHeight] at h
    have hl0 : treeHeight l = 0 := by omega
    have hr0 : treeHeight r = 0 := by omega
    cases l with
    | leaf =>
      cases r with
      | leaf => rfl
      | node _ _ => simp [treeHeight] at hr0
    | node _ _ => simp [treeHeight] at hl0
  | d + 2, BTree.leaf, _, _ => by
    simp only [maxLeaves, leavesAt, Nat.add_zero]
    rw [Nat.mul_comm, ← Nat.pow_succ]
  | d + 2, BTree.node l r, _, h => by
    simp only [treeHeight] at h
    simp only [maxLeaves, leavesAt]
    have hl := two_mul_maxLeaves (d + 1) l (by omega) (by omega)
    have hr := two_mul_maxLeaves (d + 1) r (by omega) (by omega)
    rw [Nat.pow_succ]
    omega

private def splitOne : Nat → BTree → BTree
  | 0, t => t
  | 1, t => t
  | _ + 2, BTree.leaf => BTree.node BTree.leaf BTree.leaf
  | d + 2, BTree.node l r =>
    if leafCount l < maxLeaves (d + 1) l then
      BTree.node (splitOne (d + 1) l) r
    else
      BTree.node l (splitOne (d + 1) r)

private theorem splitOne_spec : ∀ (d : Nat) (t : BTree),
    treeHeight t ≤ d → leafCount t < maxLeaves d t →
    treeHeight (splitOne d t) ≤ d ∧
    leafCount (splitOne d t) = leafCount t + 1 ∧
    leavesAt d (splitOne d t) = leavesAt d t ∧
    maxLeaves d (splitOne d t) = maxLeaves d t
  | 0, BTree.leaf, _, hlt => by simp [leafCount, maxLeaves] at hlt
  | 0, BTree.node _ _, h, _ => by simp [treeHeight] at h
  | 1, BTree.leaf, _, hlt => by simp [leafCount, maxLeaves] at hlt
  | 1, BTree.node l r, h, hlt => by
    simp only [treeHeight] at h
    have hl0 : treeHeight l = 0 := by omega
    have hr0 : treeHeight r = 0 := by omega
    cases l with
    | node _ _ => simp [treeHeight] at hl0
    | leaf =>
      cases r with
      | node _ _ => simp [treeHeight] at hr0
      | leaf => simp [leafCount, maxLeaves] at hlt
  | d + 2, BTree.leaf, _, _ => by
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [splitOne, treeHeight]; omega
    · rfl
    · simp only [splitOne, leavesAt]
    · cases d with
      | zero => rfl
      | succ d' =>
        simp only [splitOne, maxLeaves]
        rw [Nat.pow_succ 2 (d' + 1)]
        omega
  | d + 2, BTree.node l r, h, hlt => by
    simp only [treeHeight] at h
    simp only [leafCount, maxLeaves] at hlt
    simp only [splitOne]
    split
    · next hleft =>
      have ih := splitOne_spec (d + 1) l (by omega) hleft
      simp only [treeHeight, leafCount, leavesAt, maxLeaves]
      omega
    · next hnotleft =>
      have hl_le := leafCount_le_maxLeaves (d + 1) l (by omega)
      have hright : leafCount r < maxLeaves (d + 1) r := by omega
      have ih := splitOne_spec (d + 1) r (by omega) hright
      simp only [treeHeight, leafCount, leavesAt, maxLeaves]
      omega

private def splitIter : Nat → Nat → BTree → BTree
  | 0, _, t => t
  | s + 1, d, t => splitIter s d (splitOne d t)

private theorem splitIter_spec : ∀ (s d : Nat) (t : BTree),
    treeHeight t ≤ d → leafCount t + s ≤ maxLeaves d t →
    treeHeight (splitIter s d t) ≤ d ∧
    leafCount (splitIter s d t) = leafCount t + s ∧
    leavesAt d (splitIter s d t) = leavesAt d t
  | 0, _, _, hh, _ => ⟨hh, rfl, rfl⟩
  | s + 1, d, t, hh, hle => by
    have hlt : leafCount t < maxLeaves d t := by omega
    have h1 := splitOne_spec d t hh hlt
    have h2 := splitIter_spec s d (splitOne d t) h1.1 (by omega)
    simp only [splitIter]
    refine ⟨h2.1, ?_, ?_⟩
    · rw [h2.2.1, h1.2.1]; omega
    · rw [h2.2.2, h1.2.2.1]

private def fullTree : Nat → BTree
  | 0 => BTree.leaf
  | d + 1 => BTree.node (fullTree d) (fullTree d)

private theorem fullTree_height : ∀ d : Nat, treeHeight (fullTree d) = d
  | 0 => rfl
  | d + 1 => by simp [fullTree, treeHeight, fullTree_height d]; omega

private theorem fullTree_leafCount : ∀ d : Nat, leafCount (fullTree d) = 2 ^ d
  | 0 => rfl
  | d + 1 => by
    simp only [fullTree, leafCount, fullTree_leafCount d]
    rw [Nat.pow_succ]; omega

private theorem fullTree_leavesAt : ∀ d : Nat, leavesAt d (fullTree d) = 2 ^ d
  | 0 => rfl
  | d + 1 => by
    simp only [fullTree, leavesAt, fullTree_leavesAt d]
    rw [Nat.pow_succ]; omega

private def prefixTree : Nat → Nat → BTree
  | 0, _ => BTree.leaf
  | d + 1, m =>
    if m < 2 ^ d then BTree.node (prefixTree d m) BTree.leaf
    else if m = 2 ^ d then BTree.node (fullTree d) BTree.leaf
    else BTree.node (fullTree d) (prefixTree d (m - 2 ^ d))

private theorem prefixTree_height : ∀ d m : Nat, treeHeight (prefixTree d m) ≤ d
  | 0, _ => Nat.le_refl 0
  | d + 1, m => by
    simp only [prefixTree]
    split
    · simp only [treeHeight]
      have h := prefixTree_height d m
      omega
    · split
      · simp only [treeHeight, fullTree_height]
        omega
      · simp only [treeHeight, fullTree_height]
        have h := prefixTree_height d (m - 2 ^ d)
        omega

private theorem prefixTree_leavesAt : ∀ d m : Nat, 1 ≤ m → m ≤ 2 ^ d → (d = 0 ∨ m % 2 = 0) →
    leavesAt d (prefixTree d m) = m
  | 0, m, hm1, hm2, _ => by
    have : m = 1 := by omega
    subst this; rfl
  | d + 1, m, hm1, hm2, hev => by
    have hm_even : m % 2 = 0 := hev.resolve_left (Nat.succ_ne_zero d)
    have hpow : 2 ^ (d + 1) = 2 * 2 ^ d := by rw [Nat.pow_succ, Nat.mul_comm]
    simp only [prefixTree]
    split
    · next hlt =>
      simp only [leavesAt]
      have ih := prefixTree_leavesAt d m hm1 (by omega) (Or.inr hm_even)
      cases d with
      | zero => simp at hlt; omega
      | succ d' => simp [leavesAt, ih]
    · split
      · next _ heq =>
        simp only [leavesAt, fullTree_leavesAt]
        cases d with
        | zero => simp at heq; omega
        | succ d' => simp [leavesAt, heq]
      · next hge hne =>
        simp only [leavesAt, fullTree_leavesAt]
        have hpar : d = 0 ∨ (m - 2 ^ d) % 2 = 0 := by
          cases d with
          | zero => left; rfl
          | succ d' =>
            right
            have h2d : 2 ^ (d' + 1) % 2 = 0 := by rw [Nat.pow_succ]; omega
            omega
        have ih := prefixTree_leavesAt d (m - 2 ^ d) (by omega) (by omega) hpar
        omega

private theorem prefixTree_leafCount : ∀ d m : Nat, 1 ≤ m → m ≤ 2 ^ d →
    leafCount (prefixTree d m) = m + popc (2 ^ d - m)
  | 0, m, hm1, hm2 => by
    have : m = 1 := by omega
    subst this; rfl
  | d + 1, m, hm1, hm2 => by
    have hpow : 2 ^ (d + 1) = 2 * 2 ^ d := by rw [Nat.pow_succ, Nat.mul_comm]
    simp only [prefixTree]
    split
    · next hlt =>
      simp only [leafCount]
      have ih := prefixTree_leafCount d m hm1 (by omega)
      have hsub : 2 ^ (d + 1) - m = 2 ^ d + (2 ^ d - m) := by omega
      rw [hsub, popc_pow2_add (by omega)]
      omega
    · split
      · next _ heq =>
        simp only [leafCount, fullTree_leafCount]
        have hsub : 2 ^ (d + 1) - m = 2 ^ d := by omega
        rw [hsub, popc_pow2]
        omega
      · next hge hne =>
        simp only [leafCount, fullTree_leafCount]
        have ih := prefixTree_leafCount d (m - 2 ^ d) (by omega) (by omega)
        have hsub : 2 ^ (d + 1) - m = 2 ^ d - (m - 2 ^ d) := by omega
        rw [hsub]
        omega

-- Convert a BTree of height <= n into a list of Clauses on Fin n.

private def treeToClauses (n : Nat) :
    ∀ (d : Nat) (pref : List (Literal n)),
      (∀ p ∈ pref, p.1.val < d) →
      (pref.map Prod.fst).Nodup →
      pref.length = d →
      ∀ (t : BTree), d + treeHeight t ≤ n → List (Clause n)
  | _, pref, _, hnd, _, BTree.leaf, _ =>
    [⟨pref, hnd⟩]
  | d, pref, hlt, hnd, hlen, BTree.node l r, hh =>
    let v : Fin n := ⟨d, by simp [treeHeight] at hh; omega⟩
    have hv_not : v ∉ pref.map Prod.fst := by
      intro hmem
      rcases List.mem_map.mp hmem with ⟨p, hp, hpeq⟩
      have h1 := hlt p hp
      have h2 := congrArg Fin.val hpeq
      dsimp only [v] at h2
      omega
    have hlt_f : ∀ p ∈ ((v, false) :: pref), p.1.val < d + 1 := by
      intro p hp
      rcases List.mem_cons.mp hp with rfl | hp'
      · dsimp only [v]; omega
      · have := hlt p hp'; omega
    have hlt_t : ∀ p ∈ ((v, true) :: pref), p.1.val < d + 1 := by
      intro p hp
      rcases List.mem_cons.mp hp with rfl | hp'
      · dsimp only [v]; omega
      · have := hlt p hp'; omega
    have hnd_f : (((v, false) :: pref).map Prod.fst).Nodup :=
      List.nodup_cons.mpr ⟨hv_not, hnd⟩
    have hnd_t : (((v, true) :: pref).map Prod.fst).Nodup :=
      List.nodup_cons.mpr ⟨hv_not, hnd⟩
    treeToClauses n (d + 1) ((v, false) :: pref) hlt_f hnd_f (by simp [hlen]) l
      (by simp [treeHeight] at hh; omega) ++
    treeToClauses n (d + 1) ((v, true) :: pref) hlt_t hnd_t (by simp [hlen]) r
      (by simp [treeHeight] at hh; omega)

private theorem treeToClauses_length (n d : Nat) (pref : List (Literal n))
    (hlt : ∀ p ∈ pref, p.1.val < d) (hnd : (pref.map Prod.fst).Nodup) (hlen : pref.length = d)
    (t : BTree) (hh : d + treeHeight t ≤ n) :
    (treeToClauses n d pref hlt hnd hlen t hh).length = leafCount t := by
  induction t generalizing d pref with
  | leaf => rfl
  | node l r ihl ihr =>
    simp only [treeToClauses, List.length_append, leafCount]
    rw [ihl, ihr]

private theorem treeToClauses_fullCount (n d : Nat) (pref : List (Literal n))
    (hlt : ∀ p ∈ pref, p.1.val < d) (hnd : (pref.map Prod.fst).Nodup) (hlen : pref.length = d)
    (t : BTree) (hh : d + treeHeight t ≤ n) :
    ((treeToClauses n d pref hlt hnd hlen t hh).filter (fun C => decide (C.lits.length = n))).length =
      leavesAt (n - d) t := by
  induction t generalizing d pref with
  | leaf =>
    simp only [treeToClauses, List.filter_cons, List.filter_nil]
    by_cases hdn : d = n
    · subst hdn
      simp [hlen, leavesAt]
    · have hnd_sub : n - d = (n - d - 1) + 1 := by omega
      have hne : ¬ (pref.length = n) := by omega
      rw [hnd_sub]
      simp [hne, leavesAt]
  | node l r ihl ihr =>
    simp only [treeToClauses, List.filter_append, List.length_append]
    rw [ihl, ihr]
    have hdn : n - d = (n - (d + 1)) + 1 := by simp [treeHeight] at hh; omega
    rw [hdn]
    rfl

private theorem treeToClauses_mem_pref (n d : Nat) (pref : List (Literal n))
    (hlt : ∀ p ∈ pref, p.1.val < d) (hnd : (pref.map Prod.fst).Nodup) (hlen : pref.length = d)
    (t : BTree) (hh : d + treeHeight t ≤ n) :
    ∀ C ∈ treeToClauses n d pref hlt hnd hlen t hh, ∀ lit ∈ pref, lit ∈ C.lits := by
  induction t generalizing d pref with
  | leaf =>
    intro C hC lit hlit
    simp only [treeToClauses, List.mem_singleton] at hC
    subst hC
    exact hlit
  | node l r ihl ihr =>
    intro C hC lit hlit
    simp only [treeToClauses, List.mem_append] at hC
    rcases hC with hCl | hCr
    · exact ihl _ _ _ _ _ _ C hCl lit (List.mem_cons_of_mem _ hlit)
    · exact ihr _ _ _ _ _ _ C hCr lit (List.mem_cons_of_mem _ hlit)

private theorem treeToClauses_nodup_and_hitting (n d : Nat) (pref : List (Literal n))
    (hlt : ∀ p ∈ pref, p.1.val < d) (hnd : (pref.map Prod.fst).Nodup) (hlen : pref.length = d)
    (t : BTree) (hh : d + treeHeight t ≤ n) :
    (treeToClauses n d pref hlt hnd hlen t hh).Nodup ∧
    (∀ C ∈ treeToClauses n d pref hlt hnd hlen t hh,
     ∀ D ∈ treeToClauses n d pref hlt hnd hlen t hh,
     C ≠ D → ClausesClash C D) := by
  induction t generalizing d pref with
  | leaf =>
    refine ⟨List.nodup_singleton _, ?_⟩
    intro C hC D hD hne
    simp only [treeToClauses, List.mem_singleton] at hC hD
    exact absurd (hC.trans hD.symm) hne
  | node l r ihl ihr =>
    have hlt_l : ∀ p ∈ ((⟨d, by simp [treeHeight] at hh; omega⟩, false) :: pref), p.1.val < d + 1 := by
      intro p hp
      rcases List.mem_cons.mp hp with rfl | hp'
      · exact Nat.lt_succ_self d
      · exact Nat.lt_succ_of_lt (hlt p hp')
    have hlt_r : ∀ p ∈ ((⟨d, by simp [treeHeight] at hh; omega⟩, true) :: pref), p.1.val < d + 1 := by
      intro p hp
      rcases List.mem_cons.mp hp with rfl | hp'
      · exact Nat.lt_succ_self d
      · exact Nat.lt_succ_of_lt (hlt p hp')
    have hnd_l : (List.map Prod.fst ((⟨d, by simp [treeHeight] at hh; omega⟩, false) :: pref)).Nodup := by
      rw [List.map_cons, List.nodup_cons]
      refine ⟨?_, hnd⟩
      intro hmem
      rcases List.mem_map.mp hmem with ⟨q, hq, hqv⟩
      have := hlt q hq
      have : q.1.val = d := congrArg Fin.val hqv
      omega
    have hnd_r : (List.map Prod.fst ((⟨d, by simp [treeHeight] at hh; omega⟩, true) :: pref)).Nodup := by
      rw [List.map_cons, List.nodup_cons]
      refine ⟨?_, hnd⟩
      intro hmem
      rcases List.mem_map.mp hmem with ⟨q, hq, hqv⟩
      have := hlt q hq
      have : q.1.val = d := congrArg Fin.val hqv
      omega
    let v : Fin n := ⟨d, by simp [treeHeight] at hh; omega⟩
    have hlen_l : ((v, false) :: pref).length = d + 1 := by simp [hlen]
    have hlen_r : ((v, true) :: pref).length = d + 1 := by simp [hlen]
    have hhl : d + 1 + treeHeight l ≤ n := by simp [treeHeight] at hh; omega
    have hhr : d + 1 + treeHeight r ≤ n := by simp [treeHeight] at hh; omega
    have hl := ihl (d + 1) ((v, false) :: pref) hlt_l hnd_l hlen_l hhl
    have hr := ihr (d + 1) ((v, true) :: pref) hlt_r hnd_r hlen_r hhr
    have hcross : ∀ C ∈ treeToClauses n (d + 1) ((v, false) :: pref) hlt_l hnd_l hlen_l l hhl,
        ∀ D ∈ treeToClauses n (d + 1) ((v, true) :: pref) hlt_r hnd_r hlen_r r hhr,
        ClausesClash C D := by
      intro C hC D hD
      have hCf : (v, false) ∈ C.lits :=
        treeToClauses_mem_pref n (d + 1) ((v, false) :: pref) hlt_l hnd_l hlen_l l hhl C hC (v, false) (List.mem_cons_self ..)
      have hDt : (v, true) ∈ D.lits :=
        treeToClauses_mem_pref n (d + 1) ((v, true) :: pref) hlt_r hnd_r hlen_r r hhr D hD (v, true) (List.mem_cons_self ..)
      exact ⟨v, Or.inr ⟨hCf, hDt⟩⟩
    have hdisj : ∀ C ∈ treeToClauses n (d + 1) ((v, false) :: pref) hlt_l hnd_l hlen_l l hhl,
        C ∉ treeToClauses n (d + 1) ((v, true) :: pref) hlt_r hnd_r hlen_r r hhr := by
      intro C hCl hCr
      have hCf : (v, false) ∈ C.lits :=
        treeToClauses_mem_pref n (d + 1) ((v, false) :: pref) hlt_l hnd_l hlen_l l hhl C hCl (v, false) (List.mem_cons_self ..)
      have hCt : (v, true) ∈ C.lits :=
        treeToClauses_mem_pref n (d + 1) ((v, true) :: pref) hlt_r hnd_r hlen_r r hhr C hCr (v, true) (List.mem_cons_self ..)
      -- Both (v, false) and (v, true) in C.lits contradicts C.no_dup_vars!
      have hndC := C.no_dup_vars
      have hne_lit : (v, false) ≠ (v, true) := by simp
      have : ∀ (ls : List (Literal n)), (ls.map Prod.fst).Nodup →
          (v, false) ∈ ls → (v, true) ∈ ls → False := by
        intro ls
        induction ls with
        | nil => intro _ h; cases h
        | cons x xs ihs =>
          intro hnx hf ht
          have hnc := List.nodup_cons.mp hnx
          rcases List.mem_cons.mp hf with rfl | hf'
          · rcases List.mem_cons.mp ht with hEq | ht'
            · exact hne_lit hEq.symm
            · exact hnc.1 (List.mem_map.mpr ⟨(v, true), ht', rfl⟩)
          · rcases List.mem_cons.mp ht with rfl | ht'
            · exact hnc.1 (List.mem_map.mpr ⟨(v, false), hf', rfl⟩)
            · exact ihs hnc.2 hf' ht'
      exact this C.lits hndC hCf hCt
    refine ⟨?_, ?_⟩
    · simp only [treeToClauses]
      exact List.nodup_append.mpr ⟨hl.1, hr.1, fun C hCl D hDr hEq => hdisj C hCl (hEq ▸ hDr)⟩
    · intro C hC D hD hne
      simp only [treeToClauses, List.mem_append] at hC hD
      rcases hC with hCl | hCr <;> rcases hD with hDl | hDr
      · exact hl.2 C hCl D hDl hne
      · exact hcross C hCl D hDr
      · rcases hcross D hDl C hCr with ⟨u, h1 | h2⟩
        · exact ⟨u, Or.inr ⟨h1.2, h1.1⟩⟩
        · exact ⟨u, Or.inl ⟨h2.2, h2.1⟩⟩
      · exact hr.2 C hCr D hDr hne

private theorem treeToClauses_unsat (n d : Nat) (pref : List (Literal n))
    (hlt : ∀ p ∈ pref, p.1.val < d) (hnd : (pref.map Prod.fst).Nodup) (hlen : pref.length = d)
    (t : BTree) (hh : d + treeHeight t ≤ n) (a : Fin n → Bool)
    (hpref : ∀ lit ∈ pref, a lit.1 ≠ lit.2) :
    ∃ C ∈ treeToClauses n d pref hlt hnd hlen t hh, ¬ SatisfiesClause a C := by
  induction t generalizing d pref with
  | leaf =>
    refine ⟨⟨pref, hnd⟩, by simp [treeToClauses], ?_⟩
    rintro ⟨lit, hlit, hsat⟩
    exact hpref lit hlit hsat
  | node l r ihl ihr =>
    let v : Fin n := ⟨d, by simp [treeHeight] at hh; omega⟩
    cases hav : a v with
    | true =>
      have hpf : ∀ lit ∈ ((v, false) :: pref), a lit.1 ≠ lit.2 := by
        intro lit hlit
        rcases List.mem_cons.mp hlit with rfl | hlit'
        · simp [hav]
        · exact hpref lit hlit'
      rcases ihl (d + 1) ((v, false) :: pref)
        (by
          intro p hp
          rcases List.mem_cons.mp hp with rfl | hp'
          · exact Nat.lt_succ_self d
          · exact Nat.lt_succ_of_lt (hlt p hp'))
        (by
          rw [List.map_cons, List.nodup_cons]
          refine ⟨?_, hnd⟩
          intro hmem
          rcases List.mem_map.mp hmem with ⟨q, hq, hqv⟩
          have := hlt q hq
          have : q.1.val = d := congrArg Fin.val hqv
          omega)
        (by simp [hlen])
        (by simp [treeHeight] at hh; omega) hpf with ⟨C, hC, hns⟩
      exact ⟨C, List.mem_append.mpr (Or.inl hC), hns⟩
    | false =>
      have hpt : ∀ lit ∈ ((v, true) :: pref), a lit.1 ≠ lit.2 := by
        intro lit hlit
        rcases List.mem_cons.mp hlit with rfl | hlit'
        · simp [hav]
        · exact hpref lit hlit'
      rcases ihr (d + 1) ((v, true) :: pref)
        (by
          intro p hp
          rcases List.mem_cons.mp hp with rfl | hp'
          · exact Nat.lt_succ_self d
          · exact Nat.lt_succ_of_lt (hlt p hp'))
        (by
          rw [List.map_cons, List.nodup_cons]
          refine ⟨?_, hnd⟩
          intro hmem
          rcases List.mem_map.mp hmem with ⟨q, hq, hqv⟩
          have := hlt q hq
          have : q.1.val = d := congrArg Fin.val hqv
          omega)
        (by simp [hlen])
        (by simp [treeHeight] at hh; omega) hpt with ⟨C, hC, hns⟩
      exact ⟨C, List.mem_append.mpr (Or.inr hC), hns⟩

private theorem full_clause_uses_all_vars {n : Nat} (C : Clause n) (hlen : C.lits.length = n) :
    ∀ v : Fin n, ∃ b : Bool, (v, b) ∈ C.lits := by
  intro v
  have hcard : (C.lits.map Prod.fst).toFinset.card = n := by
    rw [List.toFinset_card_of_nodup C.no_dup_vars, List.length_map, hlen]
  have huniv : (C.lits.map Prod.fst).toFinset = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [hcard, Fintype.card_fin]
  have hv_mem : v ∈ C.lits.map Prod.fst := by
    rw [← List.mem_toFinset, huniv]
    exact Finset.mem_univ v
  rcases List.mem_map.mp hv_mem with ⟨⟨u, b⟩, hmem, heq⟩
  dsimp only at heq
  subst heq
  exact ⟨b, hmem⟩

private theorem exists_uhit_eq_S2 {k m : Nat} (hk : 1 ≤ k) (hm : IsSmarandacheS2 k m) :
    ∃ F : UHITClauseSet k, fullClauseCount F = m := by
  have ⟨hm2, _⟩ := smarandache_ge_two_and_even hk hm
  -- Choose n = 1 when m = 2 (then k = 1), and n = m when m >= 4.
  by_cases hm_eq2 : m = 2
  · subst hm_eq2
    have hk1 : k = 1 := by
      have h1 : k ≤ ord2Fact 2 := hm.1
      have h2 : ord2Fact 2 = 1 := rfl
      omega
    subst hk1
    let t := fullTree 1
    have hh : 0 + treeHeight t ≤ 1 := by simp [t, fullTree_height]
    let cs := treeToClauses 1 0 [] (by intro p hp; cases hp) List.nodup_nil rfl t hh
    have hnd_hit := treeToClauses_nodup_and_hitting 1 0 [] (by intro p hp; cases hp) List.nodup_nil rfl t hh
    have hlen : cs.length = 1 + 1 := by
      rw [treeToClauses_length]; rfl
    have hfull : (cs.filter (fun C => decide (C.lits.length = 1))).length = 2 := by
      rw [treeToClauses_fullCount]; rfl
    have hall : ∀ v : Fin 1, ∃ C ∈ cs, ∃ b : Bool, (v, b) ∈ C.lits := by
      intro v
      have hne : (cs.filter (fun C => decide (C.lits.length = 1))).length ≠ 0 := by omega
      rcases List.exists_mem_of_length_pos (by omega : 0 < (cs.filter (fun C => decide (C.lits.length = 1))).length) with ⟨C, hC⟩
      have hC1 := List.mem_filter.mp hC
      exact ⟨C, hC1.1, full_clause_uses_all_vars C (of_decide_eq_true hC1.2) v⟩
    refine ⟨⟨1, cs, hnd_hit.1, hlen, ?_, hnd_hit.2, hall⟩, hfull⟩
    intro a
    exact treeToClauses_unsat 1 0 [] (by intro p hp; cases hp) List.nodup_nil rfl t hh a (by intro l hl; cases hl)
  · have hm4 : 4 ≤ m := by omega
    have hpow_ge : 3 * m - 2 ≤ 2 ^ m := pow2_ge_three_mul_sub_two m hm4
    let t0 := prefixTree m m
    have ht0_h : treeHeight t0 ≤ m := prefixTree_height m m
    have ht0_at : leavesAt m t0 = m := prefixTree_leavesAt m m (by omega) (by omega) (Or.inr (by omega))
    have ht0_lc : leafCount t0 = m + popc (2 ^ m - m) := prefixTree_leafCount m m (by omega) (by omega)
    have hcompl := popc_compl m (m - 1) (by omega)
    have hsub_eq : 2 ^ m - m = 2 ^ m - 1 - (m - 1) := by omega
    have hleg_prev := legendre (m - 1)
    have hord_prev : ord2Fact (m - 1) < k := hm.2 (m - 1) (by omega)
    have hlc_le : leafCount t0 ≤ m + k := by
      rw [ht0_lc, hsub_eq]
      omega
    have hleg_m := legendre m
    have hpop_pos : 1 ≤ popc m := popc_pos_of_pos (by omega)
    have hkm_le : k ≤ m - 1 := by
      have h1 := hm.1
      -- Wait: k could be <= ord2Fact m = m - popc m <= m - 1!
      omega
    have h2max := two_mul_maxLeaves m t0 (by omega) ht0_h
    rw [ht0_at] at h2max
    have hmk_le_max : m + k ≤ maxLeaves m t0 := by omega
    let s := m + k - leafCount t0
    let t := splitIter s m t0
    have hspec := splitIter_spec s m t0 ht0_h (by omega)
    have hh : 0 + treeHeight t ≤ m := by
      rw [Nat.zero_add]
      exact hspec.1
    let cs := treeToClauses m 0 [] (by intro p hp; cases hp) List.nodup_nil rfl t hh
    have hnd_hit := treeToClauses_nodup_and_hitting m 0 [] (by intro p hp; cases hp) List.nodup_nil rfl t hh
    have hlen : cs.length = m + k := by
      rw [treeToClauses_length, hspec.2.1]; omega
    have hfull : (cs.filter (fun C => decide (C.lits.length = m))).length = m := by
      rw [treeToClauses_fullCount, Nat.sub_zero, hspec.2.2, ht0_at]
    have hall : ∀ v : Fin m, ∃ C ∈ cs, ∃ b : Bool, (v, b) ∈ C.lits := by
      intro v
      rcases List.exists_mem_of_length_pos (by omega : 0 < (cs.filter (fun C => decide (C.lits.length = m))).length) with ⟨C, hC⟩
      have hC1 := List.mem_filter.mp hC
      exact ⟨C, hC1.1, full_clause_uses_all_vars C (of_decide_eq_true hC1.2) v⟩
    refine ⟨⟨m, cs, hnd_hit.1, hlen, ?_, hnd_hit.2, hall⟩, hfull⟩
    intro a
    exact treeToClauses_unsat m 0 [] (by intro p hp; cases hp) List.nodup_nil rfl t hh a (by intro l hl; cases hl)

end CSFCPLX0387Proof

theorem BR.solution : Boundless.Problems.Curated.SmarandacheFullClauses.Goal := by
  intro k hk m hm
  exact ⟨CSFCPLX0387Proof.exists_uhit_eq_S2 hk hm,
    fun F => CSFCPLX0387Proof.fullClauseCount_le_S2 hm F⟩
