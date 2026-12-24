import Boundless.Problems.Curated.GrytczukPawlikPleszczySkiConjectureDoesEvery

/-!
# CS-H-NLP-0032: a 4-ary tangram that needs five cuts

We refute `Boundless.Problems.Curated.TangramShuffleSquareCut.Goal`, the
Grytczuk-Pawlik-Pleszczynski conjecture that every `k`-ary tangram can be cut into `k + 1`
factors some reordering of which is a shuffle square. The counterexample is the 4-ary tangram

    W = 2 3 3 3 2 0 0 0 0 2 1 1 1 0 2 2 2 2 2 0 3 1

of length 22, with letter counts 6, 4, 8 and 4. No cut of `W` into 5 factors (empty factors
allowed) has a reordering that is a shuffle square, so `Goal` fails at `k = 4`.

## Proof outline

1. **Polymorphic FIFO automaton.** `Run q V` is the FIFO-queue automaton for shuffle squares:
   the queue `q` holds letters read by the leading copy and not yet matched by the trailing copy.
   Every shuffle square is accepted from the empty queue (`run_of_extract`, `run_of_shuffle`),
   reversing a shuffle square yields a shuffle square (`run_of_shuffle_rev`), and filtering to
   any sub-alphabet preserves acceptance (`run_filterMap`).
2. **Certified binary-projection DFAs and 4-ary queue trie (`QTrie`).** Projecting a 4-ary
   shuffle square onto each of the 6 symbol pairs `{1,3}`, `{0,1}`, `{0,3}`, `{1,2}`, `{2,3}`,
   `{0,2}` yields binary shuffle squares of lengths 8, 10, 10, 12, 12, and 14. Four minimal
   binary DFAs (`S44`, `S64`, `S48`, `D24 × D16`) are certified against the binary queue trie
   `BTrie` (`dfa44_ok`, `dfa64_ok`, `dfa48_ok`, `dfa68_ok`). Only 480 candidate leaves survive
   all six binary projections, and each is refuted by an exact 4-ary queue trie `QTrie`
   (`runQT_sound`) with O(1) bulk pop and single-pass bounded push.
3. **Non-adjacent interval-streaming search.** Any cut of `W` into at most 5 factors whose
   reordering is a shuffle square reduces (by dropping empty factors and merging factors that
   remain adjacent in the reordering) to a non-adjacent interval cover `CanCover 5 [(true, Ws)] V`.
   The 22 kernel-checked theorems `t_0`..`t_21` (`decide +kernel`) refute all
   starting positions.
-/

open Boundless.Problems.Curated.TangramShuffleSquareCut

namespace TangramCut

/-! ## Alphabet and polymorphic FIFO shuffle-square automaton -/

inductive Sym : Type
  | s0 | s1 | s2 | s3
  deriving DecidableEq

def finToSym : Fin 4 → Sym
  | ⟨0, _⟩ => .s0
  | ⟨1, _⟩ => .s1
  | ⟨2, _⟩ => .s2
  | ⟨3, _⟩ => .s3

def Ws : List Sym :=
  [.s2, .s3, .s3, .s3, .s2, .s0, .s0, .s0, .s0, .s2, .s1, .s1, .s1, .s0,
   .s2, .s2, .s2, .s2, .s2, .s0, .s3, .s1]

/-- `Run q V`: reading `V` from pending queue `q` (letters of the leading copy not yet matched by
the trailing copy) can end with an empty queue. -/
inductive Run {α : Type} : List α → List α → Prop
  | nil : Run [] []
  | pop {c : α} {q V : List α} : Run q V → Run (c :: q) (c :: V)
  | push {c : α} {q V : List α} : Run (q ++ [c]) V → Run q (c :: V)

theorem run_sublist {α : Type} {q V : List α} (h : Run q V) : q.Sublist V := by
  induction h with
  | nil => exact List.Sublist.slnil
  | pop _ ih => exact ih.cons_cons _
  | push _ ih => exact ((List.sublist_append_left _ _).trans ih).cons _

theorem run_nil_right {α : Type} {q : List α} (h : Run q []) : q = [] := by
  cases h; rfl

theorem run_map {α β : Type} (f : α → β) {q V : List α} (h : Run q V) :
    Run (q.map f) (V.map f) := by
  induction h with
  | nil => exact Run.nil
  | pop _ ih => exact Run.pop ih
  | push _ ih => exact Run.push (by simpa using ih)

theorem run_filterMap {α β : Type} (f : α → Option β) {q V : List α} (h : Run q V) :
    Run (q.filterMap f) (V.filterMap f) := by
  induction h with
  | nil => exact Run.nil
  | @pop c q V _ ih =>
    cases hf : f c with
    | none => simpa [List.filterMap_cons, hf] using ih
    | some b => simpa [List.filterMap_cons, hf] using Run.pop ih
  | @push c q V _ ih =>
    cases hf : f c with
    | none =>
      simp only [List.filterMap_cons, List.filterMap_append, List.filterMap_nil, hf, List.append_nil] at ih ⊢
      exact ih
    | some b =>
      simp only [List.filterMap_cons, List.filterMap_append, hf] at ih ⊢
      exact Run.push ih

/-! ## Binary queue trie (`BTrie`) for certifying the six binary-projection DFAs -/

inductive BTrie : Type
  | e : BTrie
  | n (h : Bool) (t0 t1 : BTrie) : BTrie

def BTrie.u : BTrie := .n true .e .e

def BTrie.setHere : BTrie → BTrie
  | .e => .u
  | .n _ t0 t1 => .n true t0 t1

def BTrie.mkF : BTrie → BTrie → BTrie
  | .e, .e => .e
  | t0, t1 => .n false t0 t1

def BTrie.union : BTrie → BTrie → BTrie
  | .e, b => b
  | a, .e => a
  | .n ha a0 a1, .n hb b0 b1 => .n (ha || hb) (union a0 b0) (union a1 b1)

def BTrie.pop0 : BTrie → BTrie
  | .e => .e
  | .n _ t0 _ => t0

def BTrie.pop1 : BTrie → BTrie
  | .e => .e
  | .n _ _ t1 => t1

def BTrie.push0 : Nat → BTrie → BTrie
  | 0, _ => .e
  | _, .e => .e
  | b + 1, .n true t0 t1 => .n false (setHere (push0 b t0)) (push0 (b + 1) t1)
  | b + 1, .n false t0 t1 => mkF (push0 b t0) (push0 (b + 1) t1)

def BTrie.push1 : Nat → BTrie → BTrie
  | 0, _ => .e
  | _, .e => .e
  | b + 1, .n true t0 t1 => .n false (push1 (b + 1) t0) (setHere (push1 b t1))
  | b + 1, .n false t0 t1 => mkF (push1 (b + 1) t0) (push1 b t1)

def BTrie.step0 (rem0 : Nat) (t : BTrie) : BTrie :=
  match rem0 with
  | 0 => t.pop0
  | b + 1 => t.pop0.union (t.push0 (b + 1))

def BTrie.step1 (rem1 : Nat) (t : BTrie) : BTrie :=
  match rem1 with
  | 0 => t.pop1
  | b + 1 => t.pop1.union (t.push1 (b + 1))

def BTrie.isEmpty : BTrie → Bool
  | .e => true
  | .n _ _ _ => false

def BTrie.subset : BTrie → BTrie → Bool
  | .e, _ => true
  | .n _ _ _, .e => false
  | .n ha a0 a1, .n hb b0 b1 => (!ha || hb) && subset a0 b0 && subset a1 b1

def BTrie.Mem (q : List Bool) : BTrie → Prop
  | .e => False
  | .n h t0 t1 =>
      match q with
      | [] => h = true
      | false :: q' => Mem q' t0
      | true :: q' => Mem q' t1

theorem BTrie.mem_setHere_nil (t : BTrie) : (t.setHere).Mem [] := by
  cases t <;> rfl

theorem BTrie.mem_setHere {q : List Bool} {t : BTrie} (h : t.Mem q) : (t.setHere).Mem q := by
  cases t with
  | e => simp [Mem] at h
  | n _ t0 t1 => cases q with | nil => rfl | cons b q' => cases b <;> exact h

theorem BTrie.mem_mkF_false {q : List Bool} {t0 t1 : BTrie} (h : t0.Mem q) :
    (BTrie.mkF t0 t1).Mem (false :: q) := by
  cases t0 with
  | e => simp [Mem] at h
  | n _ _ _ => exact h

theorem BTrie.mem_mkF_true {q : List Bool} {t0 t1 : BTrie} (h : t1.Mem q) :
    (BTrie.mkF t0 t1).Mem (true :: q) := by
  cases t1 with
  | e => simp [Mem] at h
  | n _ _ _ => cases t0 <;> exact h

theorem BTrie.mem_union_left {q : List Bool} {a b : BTrie} (h : a.Mem q) :
    (a.union b).Mem q := by
  induction a generalizing q b with
  | e => simp [Mem] at h
  | n ha a0 a1 ih0 ih1 =>
    cases b with
    | e => exact h
    | n hb b0 b1 =>
      cases q with
      | nil => simp [Mem, union] at h ⊢; exact Or.inl h
      | cons c q' => cases c with | false => exact ih0 h | true => exact ih1 h

theorem BTrie.mem_union_right {q : List Bool} {a b : BTrie} (h : b.Mem q) :
    (a.union b).Mem q := by
  induction a generalizing q b with
  | e => exact h
  | n ha a0 a1 ih0 ih1 =>
    cases b with
    | e => simp [Mem] at h
    | n hb b0 b1 =>
      cases q with
      | nil => simp [Mem, union] at h ⊢; exact Or.inr h
      | cons c q' => cases c with | false => exact ih0 h | true => exact ih1 h

theorem BTrie.mem_pop0 {q : List Bool} {t : BTrie} (h : t.Mem (false :: q)) :
    t.pop0.Mem q := by
  cases t with | e => simp [Mem] at h | n _ _ _ => exact h

theorem BTrie.mem_pop1 {q : List Bool} {t : BTrie} (h : t.Mem (true :: q)) :
    t.pop1.Mem q := by
  cases t with | e => simp [Mem] at h | n _ _ _ => exact h

theorem BTrie.mem_push0 {t : BTrie} : ∀ {b : Nat} {q : List Bool},
    t.Mem q → q.count false < b → (t.push0 b).Mem (q ++ [false]) := by
  induction t with
  | e => intro _ _ h; simp [Mem] at h
  | n here t0 t1 ih0 ih1 =>
    intro b q h hc
    cases b with
    | zero => omega
    | succ b' =>
      cases q with
      | nil =>
        have htrue : here = true := h
        subst htrue
        exact BTrie.mem_setHere_nil _
      | cons c q' =>
        cases c with
        | false =>
          have hc' : q'.count false < b' := by simp at hc; omega
          have h0 := ih0 h hc'
          cases here with
          | true => exact BTrie.mem_setHere h0
          | false => exact BTrie.mem_mkF_false h0
        | true =>
          have hc' : q'.count false < b' + 1 := by simpa using hc
          have h1 := ih1 h hc'
          cases here with
          | true => exact h1
          | false => exact BTrie.mem_mkF_true h1

theorem BTrie.mem_push1 {t : BTrie} : ∀ {b : Nat} {q : List Bool},
    t.Mem q → q.count true < b → (t.push1 b).Mem (q ++ [true]) := by
  induction t with
  | e => intro _ _ h; simp [Mem] at h
  | n here t0 t1 ih0 ih1 =>
    intro b q h hc
    cases b with
    | zero => omega
    | succ b' =>
      cases q with
      | nil =>
        have htrue : here = true := h
        subst htrue
        exact BTrie.mem_setHere_nil _
      | cons c q' =>
        cases c with
        | false =>
          have hc' : q'.count true < b' + 1 := by simpa using hc
          have h0 := ih0 h hc'
          cases here with
          | true => exact h0
          | false => exact BTrie.mem_mkF_false h0
        | true =>
          have hc' : q'.count true < b' := by simp at hc; omega
          have h1 := ih1 h hc'
          cases here with
          | true => exact BTrie.mem_setHere h1
          | false => exact BTrie.mem_mkF_true h1

theorem BTrie.mem_of_subset {a b : BTrie} :
    a.subset b = true → ∀ {q : List Bool}, a.Mem q → b.Mem q := by
  induction a generalizing b with
  | e => intro _ _ h; simp [Mem] at h
  | n ha a0 a1 ih0 ih1 =>
    intro hs q hq
    cases b with
    | e => simp [subset] at hs
    | n hb b0 b1 =>
      simp only [subset, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hs
      cases q with
      | nil =>
        have hha : ha = true := hq
        rcases hs.1.1 with hf | hhb
        · exact absurd hha (by simp [hf])
        · exact hhb
      | cons c q' =>
        cases c with
        | false => exact ih0 hs.1.2 hq
        | true => exact ih1 hs.2 hq

theorem BTrie.not_isEmpty_of_mem {t : BTrie} {q : List Bool} (h : t.Mem q) :
    t.isEmpty = false := by
  cases t with | e => simp [Mem] at h | n _ _ _ => rfl

theorem BTrie.step0_sound {t : BTrie} {r0' : Nat} {q V : List Bool}
    (hc : V.count false ≤ r0') (hm : t.Mem q) (hr : Run q (false :: V)) :
    ∃ q', (t.step0 r0').Mem q' ∧ Run q' V := by
  cases hr with
  | pop hr' =>
    refine ⟨_, ?_, hr'⟩
    cases r0' with
    | zero => exact BTrie.mem_pop0 hm
    | succ b => exact BTrie.mem_union_left (BTrie.mem_pop0 hm)
  | push hr' =>
    have hsub := (run_sublist hr').count_le false
    simp [List.count_append] at hsub
    cases r0' with
    | zero => omega
    | succ b =>
      exact ⟨_, BTrie.mem_union_right (BTrie.mem_push0 hm (by omega)), hr'⟩

theorem BTrie.step1_sound {t : BTrie} {r1' : Nat} {q V : List Bool}
    (hc : V.count true ≤ r1') (hm : t.Mem q) (hr : Run q (true :: V)) :
    ∃ q', (t.step1 r1').Mem q' ∧ Run q' V := by
  cases hr with
  | pop hr' =>
    refine ⟨_, ?_, hr'⟩
    cases r1' with
    | zero => exact BTrie.mem_pop1 hm
    | succ b => exact BTrie.mem_union_left (BTrie.mem_pop1 hm)
  | push hr' =>
    have hsub := (run_sublist hr').count_le true
    simp [List.count_append] at hsub
    cases r1' with
    | zero => omega
    | succ b =>
      exact ⟨_, BTrie.mem_union_right (BTrie.mem_push1 hm (by omega)), hr'⟩

/-! ## Precomputed minimal binary-projection DFAs and their kernel-checked soundness -/

inductive D16 : Type
  | d0 | d1 | d2 | d3 | d4 | d5 | d6 | d7 | d8 | d9 | d10 | d11 | d12 | d13 | d14 | d15

inductive D24 : Type
  | d0 | d1 | d2 | d3 | d4 | d5 | d6 | d7 | d8 | d9 | d10 | d11
  | d12 | d13 | d14 | d15 | d16 | d17 | d18 | d19 | d20 | d21 | d22 | d23

inductive R24x16 : Type
  | dead
  | live (hi : D24) (lo : D16)

inductive S44 : Type
  | q0 | q1 | q2 | q3 | q4 | q5 | q6 | q7 | q8 | q9 | q10 | q11 | q12 | q13 | q14
  | q15 | q16 | q17 | q18 | q19 | q20 | q21 | q22 | q23 | q24 | q25 | q26 | q27 | q28 | q29
  | q30 | q31 | q32 | q33 | q34 | q35 | q36 | q37 | q38 | q39 | q40 | q41 | q42 | q43 | q44

inductive O44 : Type
  | dead
  | live (s : S44)

def dfa44_0 : S44 → O44
  | .q0 => .dead | .q1 => .live .q0 | .q2 => .dead | .q3 => .dead | .q4 => .live .q1 | .q5 => .live .q2
  | .q6 => .dead | .q7 => .live .q2 | .q8 => .live .q3 | .q9 => .dead | .q10 => .live .q4 | .q11 => .live .q7
  | .q12 => .live .q5 | .q13 => .live .q6 | .q14 => .dead | .q15 => .live .q3 | .q16 => .dead | .q17 => .live .q3
  | .q18 => .dead | .q19 => .live .q15 | .q20 => .live .q14 | .q21 => .live .q16 | .q22 => .live .q9 | .q23 => .live .q17
  | .q24 => .live .q13 | .q25 => .dead | .q26 => .live .q15 | .q27 => .live .q10 | .q28 => .live .q13 | .q29 => .live .q14
  | .q30 => .live .q26 | .q31 => .live .q26 | .q32 => .live .q21 | .q33 => .live .q20 | .q34 => .live .q18 | .q35 => .live .q25
  | .q36 => .live .q22 | .q37 => .dead | .q38 => .live .q37 | .q39 => .live .q34 | .q40 => .live .q35 | .q41 => .live .q31
  | .q42 => .live .q38 | .q43 => .live .q39 | .q44 => .live .q43

def dfa44_1 : S44 → O44
  | .q0 => .dead | .q1 => .dead | .q2 => .live .q0 | .q3 => .live .q2 | .q4 => .dead | .q5 => .live .q1
  | .q6 => .live .q1 | .q7 => .dead | .q8 => .dead | .q9 => .live .q6 | .q10 => .dead | .q11 => .dead
  | .q12 => .live .q4 | .q13 => .live .q4 | .q14 => .live .q3 | .q15 => .live .q7 | .q16 => .live .q4 | .q17 => .live .q5
  | .q18 => .live .q14 | .q19 => .live .q11 | .q20 => .live .q15 | .q21 => .live .q10 | .q22 => .live .q13 | .q23 => .live .q13
  | .q24 => .dead | .q25 => .live .q15 | .q26 => .live .q12 | .q27 => .dead | .q28 => .live .q10 | .q29 => .live .q8
  | .q30 => .live .q24 | .q31 => .live .q28 | .q32 => .live .q27 | .q33 => .live .q23 | .q34 => .live .q29 | .q35 => .live .q23
  | .q36 => .dead | .q37 => .live .q19 | .q38 => .live .q30 | .q39 => .live .q33 | .q40 => .live .q36 | .q41 => .live .q32
  | .q42 => .live .q41 | .q43 => .live .q40 | .q44 => .live .q42

def dfa44_init : S44 := .q44

def dfa44_r0 : S44 → Nat
  | .q0 => 0 | .q1 => 1 | .q2 => 0 | .q3 => 0 | .q4 => 2 | .q5 => 1 | .q6 => 1 | .q7 => 1 | .q8 => 1 | .q9 => 1
  | .q10 => 3 | .q11 => 2 | .q12 => 2 | .q13 => 2 | .q14 => 0 | .q15 => 1 | .q16 => 2 | .q17 => 1 | .q18 => 0 | .q19 => 2
  | .q20 => 1 | .q21 => 3 | .q22 => 2 | .q23 => 2 | .q24 => 3 | .q25 => 1 | .q26 => 2 | .q27 => 4 | .q28 => 3 | .q29 => 1
  | .q30 => 3 | .q31 => 3 | .q32 => 4 | .q33 => 2 | .q34 => 1 | .q35 => 2 | .q36 => 3 | .q37 => 2 | .q38 => 3 | .q39 => 2
  | .q40 => 3 | .q41 => 4 | .q42 => 4 | .q43 => 3 | .q44 => 4

def dfa44_r1 : S44 → Nat
  | .q0 => 0 | .q1 => 0 | .q2 => 1 | .q3 => 2 | .q4 => 0 | .q5 => 1 | .q6 => 1 | .q7 => 1 | .q8 => 2 | .q9 => 2
  | .q10 => 0 | .q11 => 1 | .q12 => 1 | .q13 => 1 | .q14 => 3 | .q15 => 2 | .q16 => 1 | .q17 => 2 | .q18 => 4 | .q19 => 2
  | .q20 => 3 | .q21 => 1 | .q22 => 2 | .q23 => 2 | .q24 => 1 | .q25 => 3 | .q26 => 2 | .q27 => 0 | .q28 => 1 | .q29 => 3
  | .q30 => 2 | .q31 => 2 | .q32 => 1 | .q33 => 3 | .q34 => 4 | .q35 => 3 | .q36 => 2 | .q37 => 3 | .q38 => 3 | .q39 => 4
  | .q40 => 3 | .q41 => 2 | .q42 => 3 | .q43 => 4 | .q44 => 4

def dfa44_bt : S44 → BTrie
  | .q0 => .u
  | .q1 => (.n false .u .e)
  | .q2 => (.n false .e .u)
  | .q3 => (.n true .e (.n false .e .u))
  | .q4 => (.n true (.n false .u .e) .e)
  | .q5 => (.n false (.n false .e .u) (.n false .u .e))
  | .q6 => (.n false .e (.n false .u .e))
  | .q7 => (.n false (.n false .e .u) .e)
  | .q8 => (.n false (.n false .e (.n false .e .u)) .e)
  | .q9 => (.n false .e (.n false .e (.n false .u .e)))
  | .q10 => (.n false .u .e)
  | .q11 => (.n false (.n false (.n false .e .u) .e) .e)
  | .q12 => (.n false (.n false (.n false .e .u) (.n false .u .e)) (.n true (.n false .u .e) .e))
  | .q13 => (.n false (.n false .e (.n false .u .e)) (.n true (.n false .u .e) .e))
  | .q14 => (.n false .e .u)
  | .q15 => (.n false (.n true .e (.n false .e .u)) (.n false (.n false .e .u) .e))
  | .q16 => (.n false .e (.n false (.n false .u .e) .e))
  | .q17 => (.n false (.n true .e (.n false .e .u)) (.n false (.n false .e .u) (.n false .u .e)))
  | .q18 => .u
  | .q19 => (.n false (.n false .u .e) (.n false (.n false (.n false .e .u) .e) .e))
  | .q20 => (.n false (.n false .e .u) (.n false .u .e))
  | .q21 => (.n false .e (.n false .u .e))
  | .q22 => (.n false (.n false .e (.n false .e (.n false .u .e))) (.n false .e .u))
  | .q23 => (.n true (.n false (.n false .e (.n false .e .u)) (.n false (.n false .e .u) .e)) (.n false .e .u))
  | .q24 => (.n false (.n false .e .u) .e)
  | .q25 => (.n false .e (.n false .u .e))
  | .q26 => (.n true (.n false .u .e) (.n false (.n false .e (.n false .u .e)) (.n false (.n false .u .e) .e)))
  | .q27 => .u
  | .q28 => (.n false (.n false .e .u) (.n false .u .e))
  | .q29 => (.n false (.n false .e .u) .e)
  | .q30 => (.n false .u (.n false (.n false .e .u) .e))
  | .q31 => (.n false .u (.n false .e (.n false .u .e)))
  | .q32 => (.n false .e .u)
  | .q33 => (.n false (.n false (.n false .e .u) .e) .u)
  | .q34 => (.n false .u .e)
  | .q35 => (.n false (.n false .e (.n false .u .e)) .u)
  | .q36 => (.n false (.n false .e (.n false .e .u)) .e)
  | .q37 => (.n false .e (.n false (.n false .u .e) .e))
  | .q38 => (.n false .e (.n false .u .e))
  | .q39 => (.n true (.n false .u .e) .e)
  | .q40 => (.n false (.n false .e .u) .e)
  | .q41 => (.n true .e (.n false .e .u))
  | .q42 => (.n false .e .u)
  | .q43 => (.n false .u .e)
  | .q44 => .u

def dfa44_check (s : S44) : Bool :=
  (match dfa44_r0 s with
   | 0 => true
   | r0' + 1 =>
       match dfa44_0 s with
       | .dead => ((dfa44_bt s).step0 r0').isEmpty
       | .live s' => (dfa44_r0 s' == r0') && (dfa44_r1 s' == dfa44_r1 s) &&
                     ((dfa44_bt s).step0 r0').subset (dfa44_bt s')) &&
  (match dfa44_r1 s with
   | 0 => true
   | r1' + 1 =>
       match dfa44_1 s with
       | .dead => ((dfa44_bt s).step1 r1').isEmpty
       | .live s' => (dfa44_r0 s' == dfa44_r0 s) && (dfa44_r1 s' == r1') &&
                     ((dfa44_bt s).step1 r1').subset (dfa44_bt s'))

theorem dfa44_ok : ∀ s : S44, dfa44_check s = true := by
  intro s; cases s <;> rfl

inductive S64 : Type
  | q0 | q1 | q2 | q3 | q4 | q5 | q6 | q7 | q8 | q9 | q10 | q11 | q12 | q13 | q14
  | q15 | q16 | q17 | q18 | q19 | q20 | q21 | q22 | q23 | q24 | q25 | q26 | q27 | q28 | q29
  | q30 | q31 | q32 | q33 | q34 | q35 | q36 | q37 | q38 | q39 | q40 | q41 | q42 | q43 | q44
  | q45 | q46 | q47 | q48 | q49 | q50 | q51 | q52 | q53 | q54 | q55 | q56 | q57 | q58 | q59
  | q60 | q61 | q62 | q63 | q64 | q65 | q66 | q67 | q68 | q69 | q70 | q71 | q72 | q73 | q74
  | q75 | q76 | q77 | q78 | q79 | q80 | q81 | q82 | q83

inductive O64 : Type
  | dead
  | live (s : S64)

def dfa64_0 : S64 → O64
  | .q0 => .dead | .q1 => .live .q0 | .q2 => .dead | .q3 => .dead | .q4 => .dead | .q5 => .live .q1
  | .q6 => .live .q2 | .q7 => .live .q2 | .q8 => .live .q3 | .q9 => .live .q5 | .q10 => .live .q7 | .q11 => .live .q4
  | .q12 => .live .q3 | .q13 => .live .q3 | .q14 => .live .q6 | .q15 => .live .q3 | .q16 => .dead | .q17 => .dead
  | .q18 => .dead | .q19 => .live .q11 | .q20 => .live .q13 | .q21 => .live .q13 | .q22 => .live .q9 | .q23 => .live .q12
  | .q24 => .live .q10 | .q25 => .live .q12 | .q26 => .live .q14 | .q27 => .live .q14 | .q28 => .dead | .q29 => .dead
  | .q30 => .live .q11 | .q31 => .live .q16 | .q32 => .live .q17 | .q33 => .dead | .q34 => .live .q8 | .q35 => .live .q16
  | .q36 => .live .q23 | .q37 => .live .q33 | .q38 => .live .q19 | .q39 => .live .q32 | .q40 => .live .q29 | .q41 => .live .q23
  | .q42 => .live .q30 | .q43 => .live .q22 | .q44 => .live .q20 | .q45 => .live .q31 | .q46 => .live .q23 | .q47 => .live .q20
  | .q48 => .live .q28 | .q49 => .live .q23 | .q50 => .live .q25 | .q51 => .live .q34 | .q52 => .live .q18 | .q53 => .dead
  | .q54 => .live .q43 | .q55 => .live .q46 | .q56 => .live .q36 | .q57 => .dead | .q58 => .live .q36 | .q59 => .live .q39
  | .q60 => .live .q39 | .q61 => .live .q37 | .q62 => .live .q52 | .q63 => .live .q41 | .q64 => .live .q53 | .q65 => .live .q47
  | .q66 => .live .q40 | .q67 => .live .q48 | .q68 => .live .q45 | .q69 => .live .q61 | .q70 => .live .q67 | .q71 => .live .q63
  | .q72 => .live .q62 | .q73 => .live .q66 | .q74 => .live .q56 | .q75 => .live .q64 | .q76 => .live .q57 | .q77 => .live .q75
  | .q78 => .live .q76 | .q79 => .live .q71 | .q80 => .live .q72 | .q81 => .live .q78 | .q82 => .live .q80 | .q83 => .live .q82

def dfa64_1 : S64 → O64
  | .q0 => .dead | .q1 => .dead | .q2 => .live .q0 | .q3 => .live .q2 | .q4 => .live .q1 | .q5 => .dead
  | .q6 => .live .q1 | .q7 => .dead | .q8 => .live .q4 | .q9 => .dead | .q10 => .dead | .q11 => .live .q5
  | .q12 => .live .q7 | .q13 => .live .q6 | .q14 => .live .q5 | .q15 => .dead | .q16 => .live .q3 | .q17 => .live .q5
  | .q18 => .live .q16 | .q19 => .live .q9 | .q20 => .live .q14 | .q21 => .live .q11 | .q22 => .dead | .q23 => .live .q14
  | .q24 => .dead | .q25 => .live .q10 | .q26 => .dead | .q27 => .live .q9 | .q28 => .live .q12 | .q29 => .live .q9
  | .q30 => .dead | .q31 => .live .q12 | .q32 => .live .q9 | .q33 => .live .q17 | .q34 => .live .q11 | .q35 => .live .q15
  | .q36 => .live .q26 | .q37 => .live .q32 | .q38 => .live .q22 | .q39 => .live .q22 | .q40 => .live .q22 | .q41 => .live .q27
  | .q42 => .dead | .q43 => .dead | .q44 => .live .q30 | .q45 => .live .q21 | .q46 => .live .q19 | .q47 => .live .q19
  | .q48 => .live .q20 | .q49 => .live .q30 | .q50 => .live .q24 | .q51 => .dead | .q52 => .live .q35 | .q53 => .live .q25
  | .q54 => .dead | .q55 => .live .q39 | .q56 => .live .q38 | .q57 => .live .q50 | .q58 => .live .q42 | .q59 => .live .q43
  | .q60 => .dead | .q61 => .live .q39 | .q62 => .live .q45 | .q63 => .live .q38 | .q64 => .live .q49 | .q65 => .live .q39
  | .q66 => .live .q43 | .q67 => .live .q44 | .q68 => .live .q51 | .q69 => .dead | .q70 => .live .q65 | .q71 => .live .q59
  | .q72 => .live .q68 | .q73 => .live .q54 | .q74 => .live .q60 | .q75 => .live .q55 | .q76 => .live .q58 | .q77 => .live .q69
  | .q78 => .live .q74 | .q79 => .live .q73 | .q80 => .live .q70 | .q81 => .live .q79 | .q82 => .live .q77 | .q83 => .live .q81

def dfa64_init : S64 := .q83

def dfa64_r0 : S64 → Nat
  | .q0 => 0 | .q1 => 1 | .q2 => 0 | .q3 => 0 | .q4 => 1 | .q5 => 2 | .q6 => 1 | .q7 => 1 | .q8 => 1 | .q9 => 3
  | .q10 => 2 | .q11 => 2 | .q12 => 1 | .q13 => 1 | .q14 => 2 | .q15 => 1 | .q16 => 0 | .q17 => 2 | .q18 => 0 | .q19 => 3
  | .q20 => 2 | .q21 => 2 | .q22 => 4 | .q23 => 2 | .q24 => 3 | .q25 => 2 | .q26 => 3 | .q27 => 3 | .q28 => 1 | .q29 => 3
  | .q30 => 3 | .q31 => 1 | .q32 => 3 | .q33 => 2 | .q34 => 2 | .q35 => 1 | .q36 => 3 | .q37 => 3 | .q38 => 4 | .q39 => 4
  | .q40 => 4 | .q41 => 3 | .q42 => 4 | .q43 => 5 | .q44 => 3 | .q45 => 2 | .q46 => 3 | .q47 => 3 | .q48 => 2 | .q49 => 3
  | .q50 => 3 | .q51 => 3 | .q52 => 1 | .q53 => 2 | .q54 => 6 | .q55 => 4 | .q56 => 4 | .q57 => 3 | .q58 => 4 | .q59 => 5
  | .q60 => 5 | .q61 => 4 | .q62 => 2 | .q63 => 4 | .q64 => 3 | .q65 => 4 | .q66 => 5 | .q67 => 3 | .q68 => 3 | .q69 => 5
  | .q70 => 4 | .q71 => 5 | .q72 => 3 | .q73 => 6 | .q74 => 5 | .q75 => 4 | .q76 => 4 | .q77 => 5 | .q78 => 5 | .q79 => 6
  | .q80 => 4 | .q81 => 6 | .q82 => 5 | .q83 => 6

def dfa64_r1 : S64 → Nat
  | .q0 => 0 | .q1 => 0 | .q2 => 1 | .q3 => 2 | .q4 => 1 | .q5 => 0 | .q6 => 1 | .q7 => 1 | .q8 => 2 | .q9 => 0
  | .q10 => 1 | .q11 => 1 | .q12 => 2 | .q13 => 2 | .q14 => 1 | .q15 => 2 | .q16 => 3 | .q17 => 1 | .q18 => 4 | .q19 => 1
  | .q20 => 2 | .q21 => 2 | .q22 => 0 | .q23 => 2 | .q24 => 1 | .q25 => 2 | .q26 => 1 | .q27 => 1 | .q28 => 3 | .q29 => 1
  | .q30 => 1 | .q31 => 3 | .q32 => 1 | .q33 => 2 | .q34 => 2 | .q35 => 3 | .q36 => 2 | .q37 => 2 | .q38 => 1 | .q39 => 1
  | .q40 => 1 | .q41 => 2 | .q42 => 1 | .q43 => 0 | .q44 => 2 | .q45 => 3 | .q46 => 2 | .q47 => 2 | .q48 => 3 | .q49 => 2
  | .q50 => 2 | .q51 => 2 | .q52 => 4 | .q53 => 3 | .q54 => 0 | .q55 => 2 | .q56 => 2 | .q57 => 3 | .q58 => 2 | .q59 => 1
  | .q60 => 1 | .q61 => 2 | .q62 => 4 | .q63 => 2 | .q64 => 3 | .q65 => 2 | .q66 => 1 | .q67 => 3 | .q68 => 3 | .q69 => 2
  | .q70 => 3 | .q71 => 2 | .q72 => 4 | .q73 => 1 | .q74 => 2 | .q75 => 3 | .q76 => 3 | .q77 => 3 | .q78 => 3 | .q79 => 2
  | .q80 => 4 | .q81 => 3 | .q82 => 4 | .q83 => 4

def dfa64_bt : S64 → BTrie
  | .q0 => .u
  | .q1 => (.n false .u .e)
  | .q2 => (.n false .e .u)
  | .q3 => (.n true .e (.n false .e .u))
  | .q4 => (.n false .e (.n false .u .e))
  | .q5 => (.n true (.n false .u .e) .e)
  | .q6 => (.n false (.n false .e .u) (.n false .u .e))
  | .q7 => (.n false (.n false .e .u) .e)
  | .q8 => (.n false (.n false .e (.n false .e .u)) (.n false .e (.n false .u .e)))
  | .q9 => (.n false (.n true (.n false .u .e) .e) .e)
  | .q10 => (.n false (.n false (.n false .e .u) .e) .e)
  | .q11 => (.n false (.n false .e (.n false .u .e)) (.n true (.n false .u .e) .e))
  | .q12 => (.n false (.n true .e (.n false .e .u)) (.n false (.n false .e .u) .e))
  | .q13 => (.n false (.n true .e (.n false .e .u)) (.n false (.n false .e .u) (.n false .u .e)))
  | .q14 => (.n false (.n false (.n false .e .u) (.n false .u .e)) (.n true (.n false .u .e) .e))
  | .q15 => (.n false (.n false .e (.n false .e .u)) .e)
  | .q16 => (.n false .e .u)
  | .q17 => (.n false .e (.n false (.n false .u .e) .e))
  | .q18 => .u
  | .q19 => (.n false (.n false (.n false .e (.n false .u .e)) (.n true (.n false .u .e) .e)) (.n false (.n true (.n false .u .e) .e) .e))
  | .q20 => (.n true (.n false .u (.n false (.n false .e .u) (.n false .u .e))) (.n false (.n false (.n false .e .u) (.n false .u .e)) (.n true (.n false .u .e) .e)))
  | .q21 => (.n true (.n false (.n false .e (.n false .e .u)) (.n false (.n false .e .u) .e)) (.n false .e .u))
  | .q22 => (.n true (.n false .u .e) .e)
  | .q23 => (.n true (.n false .u .e) (.n false (.n false (.n false .e .u) (.n false .u .e)) (.n false (.n false .u .e) .e)))
  | .q24 => (.n false (.n false (.n false (.n false .e .u) .e) .e) .e)
  | .q25 => (.n false (.n false .u .e) (.n false (.n false (.n false .e .u) .e) .e))
  | .q26 => (.n false (.n false (.n false (.n false .e .u) (.n false .u .e)) (.n true (.n false .u .e) .e)) .e)
  | .q27 => (.n false (.n false (.n false (.n false .e .u) .e) .u) (.n false (.n false (.n false .u .e) .e) .e))
  | .q28 => (.n false .e (.n false .u .e))
  | .q29 => (.n false .e (.n false (.n false (.n false .u .e) .e) .e))
  | .q30 => (.n false (.n false (.n false .e (.n false .u .e)) .u) .e)
  | .q31 => (.n false (.n false .e .u) (.n false .u .e))
  | .q32 => (.n false (.n false .e (.n false (.n false .u .e) .e)) (.n false (.n true (.n false .u .e) .e) .e))
  | .q33 => (.n false .e (.n false .e (.n false (.n false .u .e) .e)))
  | .q34 => (.n false (.n false (.n false .e (.n false .e .u)) (.n false .e (.n false .u .e))) (.n false .e .u))
  | .q35 => (.n false (.n false .e .u) .e)
  | .q36 => (.n false (.n true (.n false .u .e) .e) (.n false (.n false (.n false .e (.n false .u .e)) (.n false (.n false .u .e) .e)) .e))
  | .q37 => (.n false (.n false .e (.n false .e (.n false (.n false .u .e) .e))) (.n false .e (.n false .u .e)))
  | .q38 => (.n false (.n false (.n false .e .u) (.n false .u .e)) (.n true (.n false .u .e) .e))
  | .q39 => (.n false (.n false .e (.n false .u .e)) (.n true (.n false .u .e) .e))
  | .q40 => (.n false .e (.n false (.n false .u .e) .e))
  | .q41 => (.n false (.n true (.n false .u .e) .e) (.n false .e (.n false (.n false (.n false .u .e) .e) .e)))
  | .q42 => (.n false (.n false (.n false .e .u) .e) .e)
  | .q43 => (.n false .u .e)
  | .q44 => (.n false (.n true (.n false .e (.n false (.n false .e .u) .e)) (.n false .e .u)) (.n false (.n false .e .u) .e))
  | .q45 => (.n false (.n false (.n false .e .u) (.n false .u .e)) .u)
  | .q46 => (.n false (.n true .e (.n false (.n false .e (.n false .u .e)) .e)) (.n false (.n false .e .u) (.n false .u .e)))
  | .q47 => (.n false (.n true (.n false .e (.n false .e (.n false .u .e))) (.n false .e .u)) (.n false .e (.n false .u .e)))
  | .q48 => (.n false (.n false .e (.n false .u .e)) (.n true (.n false .u .e) .e))
  | .q49 => (.n false (.n true .e (.n false (.n false (.n false .e .u) .e) .e)) (.n false (.n false .e .u) .e))
  | .q50 => (.n false (.n false (.n false .u .e) .e) (.n false (.n false (.n false (.n false .e .u) .e) .e) .e))
  | .q51 => (.n false (.n false (.n false (.n false .e (.n false .e .u)) .e) (.n false .e .u)) .e)
  | .q52 => (.n false .u .e)
  | .q53 => (.n false .e (.n false (.n false .u .e) .e))
  | .q54 => .u
  | .q55 => (.n true (.n false .e (.n false (.n false .e .u) .e)) (.n false .e .u))
  | .q56 => (.n true (.n false .u .e) (.n false (.n false .e (.n false .u .e)) .e))
  | .q57 => (.n false .e (.n false (.n false (.n false .u .e) .e) .e))
  | .q58 => (.n false (.n false .u .e) (.n false (.n false (.n false .e .u) .e) .e))
  | .q59 => (.n false (.n false .e .u) (.n false .u .e))
  | .q60 => (.n false (.n false .e .u) .e)
  | .q61 => (.n false (.n false .e (.n false .e (.n false .u .e))) (.n false .e .u))
  | .q62 => (.n true (.n false .u .e) .e)
  | .q63 => (.n true (.n false .u .e) (.n false .e (.n false (.n false .u .e) .e)))
  | .q64 => (.n false (.n false .e (.n false (.n false .u .e) .e)) (.n false .u .e))
  | .q65 => (.n true (.n false (.n false .e (.n false .e .u)) .e) (.n false .e .u))
  | .q66 => (.n false .e (.n false .u .e))
  | .q67 => (.n false (.n false (.n false .e (.n false .u .e)) .u) (.n false .u .e))
  | .q68 => (.n false (.n false (.n false (.n false .e .u) .e) .u) .e)
  | .q69 => (.n false (.n false .e (.n false .e .u)) .e)
  | .q70 => (.n false (.n false (.n false .e .u) .e) .u)
  | .q71 => (.n false .u (.n false .e (.n false .u .e)))
  | .q72 => (.n false (.n true (.n false .u .e) .e) .e)
  | .q73 => (.n false .e .u)
  | .q74 => (.n false .u (.n false (.n false .e .u) .e))
  | .q75 => (.n false (.n false .e (.n false .u .e)) .u)
  | .q76 => (.n false .e (.n false (.n false .u .e) .e))
  | .q77 => (.n false (.n false .e .u) .e)
  | .q78 => (.n false .e (.n false .u .e))
  | .q79 => (.n true .e (.n false .e .u))
  | .q80 => (.n true (.n false .u .e) .e)
  | .q81 => (.n false .e .u)
  | .q82 => (.n false .u .e)
  | .q83 => .u

def dfa64_check (s : S64) : Bool :=
  (match dfa64_r0 s with
   | 0 => true
   | r0' + 1 =>
       match dfa64_0 s with
       | .dead => ((dfa64_bt s).step0 r0').isEmpty
       | .live s' => (dfa64_r0 s' == r0') && (dfa64_r1 s' == dfa64_r1 s) &&
                     ((dfa64_bt s).step0 r0').subset (dfa64_bt s')) &&
  (match dfa64_r1 s with
   | 0 => true
   | r1' + 1 =>
       match dfa64_1 s with
       | .dead => ((dfa64_bt s).step1 r1').isEmpty
       | .live s' => (dfa64_r0 s' == dfa64_r0 s) && (dfa64_r1 s' == r1') &&
                     ((dfa64_bt s).step1 r1').subset (dfa64_bt s'))

theorem dfa64_ok : ∀ s : S64, dfa64_check s = true := by
  intro s; cases s <;> rfl

inductive S48 : Type
  | q0 | q1 | q2 | q3 | q4 | q5 | q6 | q7 | q8 | q9 | q10 | q11 | q12 | q13 | q14
  | q15 | q16 | q17 | q18 | q19 | q20 | q21 | q22 | q23 | q24 | q25 | q26 | q27 | q28 | q29
  | q30 | q31 | q32 | q33 | q34 | q35 | q36 | q37 | q38 | q39 | q40 | q41 | q42 | q43 | q44
  | q45 | q46 | q47 | q48 | q49 | q50 | q51 | q52 | q53 | q54 | q55 | q56 | q57 | q58 | q59
  | q60 | q61 | q62 | q63 | q64 | q65 | q66 | q67 | q68 | q69 | q70 | q71 | q72 | q73 | q74
  | q75 | q76 | q77 | q78 | q79 | q80 | q81 | q82 | q83 | q84 | q85 | q86 | q87 | q88 | q89
  | q90 | q91 | q92 | q93 | q94 | q95 | q96 | q97 | q98 | q99 | q100 | q101 | q102 | q103 | q104
  | q105 | q106 | q107 | q108 | q109 | q110 | q111 | q112 | q113 | q114 | q115 | q116 | q117 | q118 | q119
  | q120 | q121 | q122 | q123 | q124 | q125 | q126 | q127 | q128 | q129

inductive O48 : Type
  | dead
  | live (s : S48)

def dfa48_0 : S48 → O48
  | .q0 => .dead | .q1 => .live .q0 | .q2 => .dead | .q3 => .dead | .q4 => .dead | .q5 => .live .q1
  | .q6 => .live .q2 | .q7 => .live .q2 | .q8 => .live .q5 | .q9 => .live .q7 | .q10 => .live .q7 | .q11 => .live .q4
  | .q12 => .live .q3 | .q13 => .live .q3 | .q14 => .live .q6 | .q15 => .live .q3 | .q16 => .dead | .q17 => .dead
  | .q18 => .dead | .q19 => .dead | .q20 => .dead | .q21 => .live .q17 | .q22 => .live .q13 | .q23 => .live .q13
  | .q24 => .live .q17 | .q25 => .live .q17 | .q26 => .dead | .q27 => .live .q12 | .q28 => .live .q8 | .q29 => .live .q16
  | .q30 => .live .q18 | .q31 => .live .q17 | .q32 => .dead | .q33 => .live .q12 | .q34 => .live .q11 | .q35 => .live .q12
  | .q36 => .live .q11 | .q37 => .live .q32 | .q38 => .live .q19 | .q39 => .dead | .q40 => .live .q24 | .q41 => .live .q25
  | .q42 => .live .q20 | .q43 => .live .q19 | .q44 => .live .q26 | .q45 => .live .q21 | .q46 => .live .q27 | .q47 => .live .q30
  | .q48 => .live .q19 | .q49 => .dead | .q50 => .live .q31 | .q51 => .dead | .q52 => .live .q23 | .q53 => .live .q19
  | .q54 => .live .q23 | .q55 => .dead | .q56 => .live .q19 | .q57 => .dead | .q58 => .live .q29 | .q59 => .live .q53
  | .q60 => .dead | .q61 => .live .q43 | .q62 => .live .q43 | .q63 => .live .q51 | .q64 => .live .q37 | .q65 => .live .q49
  | .q66 => .live .q44 | .q67 => .live .q48 | .q68 => .live .q44 | .q69 => .live .q51 | .q70 => .live .q38 | .q71 => .dead
  | .q72 => .live .q57 | .q73 => .live .q51 | .q74 => .live .q42 | .q75 => .live .q39 | .q76 => .dead | .q77 => .dead
  | .q78 => .live .q46 | .q79 => .live .q51 | .q80 => .live .q48 | .q81 => .live .q55 | .q82 => .live .q81 | .q83 => .live .q75
  | .q84 => .live .q60 | .q85 => .dead | .q86 => .live .q76 | .q87 => .live .q73 | .q88 => .live .q67 | .q89 => .live .q71
  | .q90 => .live .q77 | .q91 => .live .q79 | .q92 => .live .q60 | .q93 => .live .q62 | .q94 => .dead | .q95 => .dead
  | .q96 => .live .q60 | .q97 => .live .q63 | .q98 => .live .q67 | .q99 => .live .q72 | .q100 => .live .q71 | .q101 => .dead
  | .q102 => .dead | .q103 => .live .q96 | .q104 => .live .q92 | .q105 => .live .q92 | .q106 => .live .q90 | .q107 => .live .q95
  | .q108 => .live .q89 | .q109 => .live .q85 | .q110 => .live .q100 | .q111 => .live .q98 | .q112 => .live .q95 | .q113 => .live .q96
  | .q114 => .live .q94 | .q115 => .live .q114 | .q116 => .live .q104 | .q117 => .live .q107 | .q118 => .live .q102 | .q119 => .dead
  | .q120 => .live .q104 | .q121 => .live .q101 | .q122 => .live .q109 | .q123 => .live .q119 | .q124 => .live .q118 | .q125 => .live .q121
  | .q126 => .live .q116 | .q127 => .live .q125 | .q128 => .live .q123 | .q129 => .live .q127

def dfa48_1 : S48 → O48
  | .q0 => .dead | .q1 => .dead | .q2 => .live .q0 | .q3 => .live .q2 | .q4 => .live .q1 | .q5 => .dead
  | .q6 => .live .q1 | .q7 => .dead | .q8 => .dead | .q9 => .dead | .q10 => .live .q5 | .q11 => .live .q5
  | .q12 => .live .q7 | .q13 => .live .q6 | .q14 => .live .q5 | .q15 => .dead | .q16 => .live .q4 | .q17 => .live .q3
  | .q18 => .live .q5 | .q19 => .live .q17 | .q20 => .live .q13 | .q21 => .live .q13 | .q22 => .live .q11 | .q23 => .live .q14
  | .q24 => .live .q12 | .q25 => .dead | .q26 => .live .q12 | .q27 => .live .q14 | .q28 => .dead | .q29 => .live .q11
  | .q30 => .live .q8 | .q31 => .live .q15 | .q32 => .live .q16 | .q33 => .live .q9 | .q34 => .live .q8 | .q35 => .live .q10
  | .q36 => .dead | .q37 => .live .q29 | .q38 => .live .q25 | .q39 => .live .q26 | .q40 => .live .q23 | .q41 => .dead
  | .q42 => .live .q22 | .q43 => .live .q24 | .q44 => .live .q23 | .q45 => .live .q22 | .q46 => .live .q34 | .q47 => .live .q28
  | .q48 => .live .q31 | .q49 => .live .q20 | .q50 => .live .q33 | .q51 => .live .q19 | .q52 => .live .q36 | .q53 => .live .q21
  | .q54 => .live .q34 | .q55 => .live .q35 | .q56 => .dead | .q57 => .live .q32 | .q58 => .dead | .q59 => .live .q42
  | .q60 => .live .q51 | .q61 => .live .q42 | .q62 => .live .q45 | .q63 => .live .q38 | .q64 => .dead | .q65 => .live .q42
  | .q66 => .live .q54 | .q67 => .live .q40 | .q68 => .live .q52 | .q69 => .live .q56 | .q70 => .live .q41 | .q71 => .live .q48
  | .q72 => .live .q37 | .q73 => .live .q48 | .q74 => .live .q58 | .q75 => .live .q42 | .q76 => .live .q43 | .q77 => .live .q39
  | .q78 => .live .q47 | .q79 => .live .q43 | .q80 => .live .q50 | .q81 => .live .q46 | .q82 => .live .q78 | .q83 => .live .q64
  | .q84 => .live .q69 | .q85 => .live .q71 | .q86 => .live .q59 | .q87 => .live .q62 | .q88 => .live .q68 | .q89 => .live .q62
  | .q90 => .live .q65 | .q91 => .live .q59 | .q92 => .live .q63 | .q93 => .live .q74 | .q94 => .live .q80 | .q95 => .live .q60
  | .q96 => .live .q73 | .q97 => .live .q70 | .q98 => .live .q66 | .q99 => .dead | .q100 => .live .q61 | .q101 => .live .q95
  | .q102 => .live .q92 | .q103 => .live .q86 | .q104 => .live .q87 | .q105 => .live .q97 | .q106 => .live .q99 | .q107 => .live .q92
  | .q108 => .live .q93 | .q109 => .live .q86 | .q110 => .live .q83 | .q111 => .live .q82 | .q112 => .live .q84 | .q113 => .live .q91
  | .q114 => .live .q88 | .q115 => .live .q111 | .q116 => .live .q108 | .q117 => .live .q113 | .q118 => .live .q103 | .q119 => .live .q105
  | .q120 => .live .q110 | .q121 => .live .q112 | .q122 => .live .q106 | .q123 => .live .q120 | .q124 => .live .q122 | .q125 => .live .q117
  | .q126 => .live .q115 | .q127 => .live .q124 | .q128 => .live .q126 | .q129 => .live .q128

def dfa48_init : S48 := .q129

def dfa48_r0 : S48 → Nat
  | .q0 => 0 | .q1 => 1 | .q2 => 0 | .q3 => 0 | .q4 => 1 | .q5 => 2 | .q6 => 1 | .q7 => 1 | .q8 => 3 | .q9 => 2
  | .q10 => 2 | .q11 => 2 | .q12 => 1 | .q13 => 1 | .q14 => 2 | .q15 => 1 | .q16 => 1 | .q17 => 0 | .q18 => 2 | .q19 => 0
  | .q20 => 1 | .q21 => 1 | .q22 => 2 | .q23 => 2 | .q24 => 1 | .q25 => 1 | .q26 => 1 | .q27 => 2 | .q28 => 4 | .q29 => 2
  | .q30 => 3 | .q31 => 1 | .q32 => 1 | .q33 => 2 | .q34 => 3 | .q35 => 2 | .q36 => 3 | .q37 => 2 | .q38 => 1 | .q39 => 1
  | .q40 => 2 | .q41 => 2 | .q42 => 2 | .q43 => 1 | .q44 => 2 | .q45 => 2 | .q46 => 3 | .q47 => 4 | .q48 => 1 | .q49 => 1
  | .q50 => 2 | .q51 => 0 | .q52 => 3 | .q53 => 1 | .q54 => 3 | .q55 => 2 | .q56 => 1 | .q57 => 1 | .q58 => 3 | .q59 => 2
  | .q60 => 0 | .q61 => 2 | .q62 => 2 | .q63 => 1 | .q64 => 3 | .q65 => 2 | .q66 => 3 | .q67 => 2 | .q68 => 3 | .q69 => 1
  | .q70 => 2 | .q71 => 1 | .q72 => 2 | .q73 => 1 | .q74 => 3 | .q75 => 2 | .q76 => 1 | .q77 => 1 | .q78 => 4 | .q79 => 1
  | .q80 => 2 | .q81 => 3 | .q82 => 4 | .q83 => 3 | .q84 => 1 | .q85 => 1 | .q86 => 2 | .q87 => 2 | .q88 => 3 | .q89 => 2
  | .q90 => 2 | .q91 => 2 | .q92 => 1 | .q93 => 3 | .q94 => 2 | .q95 => 0 | .q96 => 1 | .q97 => 2 | .q98 => 3 | .q99 => 3
  | .q100 => 2 | .q101 => 0 | .q102 => 1 | .q103 => 2 | .q104 => 2 | .q105 => 2 | .q106 => 3 | .q107 => 1 | .q108 => 3 | .q109 => 2
  | .q110 => 3 | .q111 => 4 | .q112 => 1 | .q113 => 2 | .q114 => 3 | .q115 => 4 | .q116 => 3 | .q117 => 2 | .q118 => 2 | .q119 => 2
  | .q120 => 3 | .q121 => 1 | .q122 => 3 | .q123 => 3 | .q124 => 3 | .q125 => 2 | .q126 => 4 | .q127 => 3 | .q128 => 4 | .q129 => 4

def dfa48_r1 : S48 → Nat
  | .q0 => 0 | .q1 => 0 | .q2 => 1 | .q3 => 2 | .q4 => 1 | .q5 => 0 | .q6 => 1 | .q7 => 1 | .q8 => 0 | .q9 => 1
  | .q10 => 1 | .q11 => 1 | .q12 => 2 | .q13 => 2 | .q14 => 1 | .q15 => 2 | .q16 => 2 | .q17 => 3 | .q18 => 1 | .q19 => 4
  | .q20 => 3 | .q21 => 3 | .q22 => 2 | .q23 => 2 | .q24 => 3 | .q25 => 3 | .q26 => 3 | .q27 => 2 | .q28 => 0 | .q29 => 2
  | .q30 => 1 | .q31 => 3 | .q32 => 3 | .q33 => 2 | .q34 => 1 | .q35 => 2 | .q36 => 1 | .q37 => 3 | .q38 => 4 | .q39 => 4
  | .q40 => 3 | .q41 => 3 | .q42 => 3 | .q43 => 4 | .q44 => 3 | .q45 => 3 | .q46 => 2 | .q47 => 1 | .q48 => 4 | .q49 => 4
  | .q50 => 3 | .q51 => 5 | .q52 => 2 | .q53 => 4 | .q54 => 2 | .q55 => 3 | .q56 => 4 | .q57 => 4 | .q58 => 2 | .q59 => 4
  | .q60 => 6 | .q61 => 4 | .q62 => 4 | .q63 => 5 | .q64 => 3 | .q65 => 4 | .q66 => 3 | .q67 => 4 | .q68 => 3 | .q69 => 5
  | .q70 => 4 | .q71 => 5 | .q72 => 4 | .q73 => 5 | .q74 => 3 | .q75 => 4 | .q76 => 5 | .q77 => 5 | .q78 => 2 | .q79 => 5
  | .q80 => 4 | .q81 => 3 | .q82 => 3 | .q83 => 4 | .q84 => 6 | .q85 => 6 | .q86 => 5 | .q87 => 5 | .q88 => 4 | .q89 => 5
  | .q90 => 5 | .q91 => 5 | .q92 => 6 | .q93 => 4 | .q94 => 5 | .q95 => 7 | .q96 => 6 | .q97 => 5 | .q98 => 4 | .q99 => 4
  | .q100 => 5 | .q101 => 8 | .q102 => 7 | .q103 => 6 | .q104 => 6 | .q105 => 6 | .q106 => 5 | .q107 => 7 | .q108 => 5 | .q109 => 6
  | .q110 => 5 | .q111 => 4 | .q112 => 7 | .q113 => 6 | .q114 => 5 | .q115 => 5 | .q116 => 6 | .q117 => 7 | .q118 => 7 | .q119 => 7
  | .q120 => 6 | .q121 => 8 | .q122 => 6 | .q123 => 7 | .q124 => 7 | .q125 => 8 | .q126 => 6 | .q127 => 8 | .q128 => 7 | .q129 => 8

def dfa48_bt : S48 → BTrie
  | .q0 => .u
  | .q1 => (.n false .u .e)
  | .q2 => (.n false .e .u)
  | .q3 => (.n true .e (.n false .e .u))
  | .q4 => (.n false .e (.n false .u .e))
  | .q5 => (.n true (.n false .u .e) .e)
  | .q6 => (.n false (.n false .e .u) (.n false .u .e))
  | .q7 => (.n false (.n false .e .u) .e)
  | .q8 => (.n false .u .e)
  | .q9 => (.n false (.n false (.n false .e .u) .e) .e)
  | .q10 => (.n false (.n false (.n false .e .u) .e) (.n false (.n false .u .e) .e))
  | .q11 => (.n false (.n false .e (.n false .u .e)) (.n true (.n false .u .e) .e))
  | .q12 => (.n false (.n true .e (.n false .e .u)) (.n false (.n false .e .u) .e))
  | .q13 => (.n false (.n true .e (.n false .e .u)) (.n false (.n false .e .u) (.n false .u .e)))
  | .q14 => (.n false (.n false (.n false .e .u) (.n false .u .e)) (.n true (.n false .u .e) .e))
  | .q15 => (.n false (.n false .e (.n false .e .u)) .e)
  | .q16 => (.n false .e (.n false .e (.n false .u .e)))
  | .q17 => (.n false .e (.n true .e (.n false .e .u)))
  | .q18 => (.n false .e (.n false (.n false .u .e) .e))
  | .q19 => (.n true .e (.n false .e (.n true .e (.n false .e .u))))
  | .q20 => (.n false .e (.n false (.n true .e (.n false .e .u)) (.n false (.n false .e .u) (.n false .u .e))))
  | .q21 => (.n false (.n false .e (.n true .e (.n false .e .u))) (.n false (.n true .e (.n false .e .u)) (.n false (.n false .e .u) (.n false .u .e))))
  | .q22 => (.n true (.n false (.n false .e (.n false .e .u)) (.n false (.n false .e .u) (.n false .u .e))) (.n false .e .u))
  | .q23 => (.n true (.n false (.n true .e (.n false .e .u)) (.n false (.n false .e .u) (.n false .u .e))) (.n false (.n false (.n false .e .u) (.n false .u .e)) (.n true (.n false .u .e) .e)))
  | .q24 => (.n false (.n false .e (.n true .e (.n false .e .u))) (.n false (.n true .e (.n false .e .u)) (.n false (.n false .e .u) .e)))
  | .q25 => (.n false (.n false .e (.n false .e (.n false .e .u))) .e)
  | .q26 => (.n false .e (.n false .u (.n false (.n false .e .u) .e)))
  | .q27 => (.n true (.n false .u .e) (.n false (.n false .e (.n false .u .e)) (.n false (.n false .u .e) .e)))
  | .q28 => .u
  | .q29 => (.n false (.n false .e (.n false .e (.n false .u .e))) (.n false .e .u))
  | .q30 => (.n false .e (.n false .u .e))
  | .q31 => (.n false (.n false .e (.n true .e (.n false .e .u))) (.n false (.n false .e (.n false .e .u)) .e))
  | .q32 => (.n false .e (.n false .e (.n false .e (.n false .u .e))))
  | .q33 => (.n false (.n false (.n true .e (.n false .e .u)) .e) (.n false (.n false (.n false .e .u) .e) .e))
  | .q34 => (.n false (.n false .e .u) (.n false .u .e))
  | .q35 => (.n false (.n false .u .e) (.n false (.n false (.n false .e .u) .e) (.n false (.n false .u .e) .e)))
  | .q36 => (.n false (.n false .e .u) .e)
  | .q37 => (.n false (.n false .e (.n false .e (.n false .e (.n false .u .e)))) (.n false .e (.n false .e .u)))
  | .q38 => (.n false (.n false .e (.n false .e (.n true .e (.n false .e .u)))) (.n false (.n false .e (.n false .e (.n false .e .u))) .e))
  | .q39 => (.n false .e (.n false .e (.n false .u (.n false (.n false .e .u) .e))))
  | .q40 => (.n false (.n false (.n false .e .u) (.n false .u .e)) (.n true (.n false .u (.n false (.n false .e .u) .e)) (.n false (.n false (.n false .e .u) (.n false .u .e)) (.n false (.n false .u .e) .e))))
  | .q41 => (.n false (.n false (.n false .e (.n false .e (.n false .e .u))) .e) .e)
  | .q42 => (.n false (.n false .e (.n false (.n true .e (.n false .e .u)) (.n false (.n false .e .u) (.n false .u .e)))) (.n true (.n false .e (.n false .e (.n false .u .e))) (.n false .e .u)))
  | .q43 => (.n false (.n true .e (.n false .e (.n true .e (.n false .e .u)))) (.n false (.n false .e (.n true .e (.n false .e .u))) (.n false (.n true .e (.n false .e .u)) (.n false (.n false .e .u) .e))))
  | .q44 => (.n false (.n false .e (.n false .u .e)) (.n true (.n false .u (.n false .e (.n false .u .e))) (.n false (.n false .e (.n false .u .e)) (.n false (.n false .u .e) .e))))
  | .q45 => (.n false (.n false (.n false .e (.n true .e (.n false .e .u))) (.n false (.n true .e (.n false .e .u)) (.n false (.n false .e .u) .e))) (.n true (.n false (.n false .e (.n false .e .u)) (.n false (.n false .e .u) (.n false .u .e))) (.n false .e .u)))
  | .q46 => (.n false .u (.n false (.n false .e .u) (.n false .u .e)))
  | .q47 => (.n false .e .u)
  | .q48 => (.n false (.n true .e (.n false .e (.n true .e (.n false .e .u)))) (.n false (.n false .e (.n true .e (.n false .e .u))) (.n false (.n false .e (.n false .e .u)) .e)))
  | .q49 => (.n false .e (.n false .e (.n false .u (.n false (.n false .e .u) (.n false .u .e)))))
  | .q50 => (.n false (.n false (.n false .e .u) .e) (.n false (.n false (.n true .e (.n false .e .u)) .e) (.n false (.n false (.n false .e .u) .e) .e)))
  | .q51 => (.n false .e (.n true .e (.n false .e .u)))
  | .q52 => (.n false (.n true .e (.n false .e .u)) (.n false (.n false .e .u) .e))
  | .q53 => (.n false (.n true .e (.n false .e (.n false .e (.n false .e .u)))) (.n false (.n false .e (.n false .e (.n false .e .u))) (.n false (.n true .e (.n false .e .u)) (.n false .e (.n false .u .e)))))
  | .q54 => (.n false (.n true .e (.n false .e .u)) (.n false (.n false .e .u) (.n false .u .e)))
  | .q55 => (.n false .e (.n false (.n false .u .e) (.n false .e (.n false (.n false .u .e) .e))))
  | .q56 => (.n false (.n false .e (.n false .e (.n false .e (.n false .e .u)))) .e)
  | .q57 => (.n false .e (.n false .e (.n false .e (.n false .e (.n false .u .e)))))
  | .q58 => (.n false (.n false .e (.n false .e .u)) .e)
  | .q59 => (.n true (.n false (.n false .e (.n false .e (.n false .e (.n false .e .u)))) (.n false (.n false .e (.n false .e (.n false .e .u))) (.n false (.n false .e (.n false .e .u)) .e))) (.n false .e (.n true .e (.n false .e .u))))
  | .q60 => (.n true .e (.n false .e .u))
  | .q61 => (.n true (.n false .e (.n false (.n false .e .u) (.n false .u .e))) (.n false (.n false .e (.n false .e (.n false (.n false .e .u) .e))) .u))
  | .q62 => (.n true (.n false (.n true .e (.n false .e .u)) (.n false (.n false .e .u) (.n false .u .e))) (.n false (.n false (.n false .e .u) (.n false (.n true .e (.n false .e .u)) .e)) (.n true (.n false (.n false .e (.n false .e .u)) (.n false (.n false .e .u) (.n false .u .e))) .e)))
  | .q63 => (.n false (.n false .e (.n true .e (.n false .e .u))) (.n false (.n false .e (.n false .e .u)) .e))
  | .q64 => (.n false (.n false .e (.n false .e (.n false .e .u))) .e)
  | .q65 => (.n false (.n false .e (.n false .e (.n false .e (.n false (.n false .e .u) .e)))) (.n false .e (.n true .e (.n false .e .u))))
  | .q66 => (.n false (.n false .e .u) (.n false .u (.n false (.n false .e .u) (.n false .u .e))))
  | .q67 => (.n true (.n false .u .e) (.n false (.n false .e (.n false .u .e)) (.n false (.n false .u .e) (.n false (.n false .e (.n false .u .e)) (.n false (.n false .u .e) .e)))))
  | .q68 => (.n false (.n false .e .u) (.n false (.n true .e (.n false .e .u)) (.n false (.n false .e .u) .e)))
  | .q69 => (.n false (.n false .e (.n false .e (.n false .e .u))) .e)
  | .q70 => (.n false (.n false (.n false .e (.n false .e .u)) .e) (.n false (.n false (.n false .e (.n false .e (.n false .e .u))) .e) .e))
  | .q71 => (.n false .e (.n false .u (.n false (.n false .e .u) .e)))
  | .q72 => (.n false (.n false .e (.n false .e (.n false .e (.n false .e (.n false .u .e))))) (.n false .e (.n false .e (.n false .e .u))))
  | .q73 => (.n false (.n false .e (.n true .e (.n false .e .u))) (.n false (.n true .e (.n false .e .u)) (.n false (.n false .e .u) .e)))
  | .q74 => (.n false (.n false .e (.n true .e (.n false .e .u))) (.n false (.n false .e (.n false .e .u)) .e))
  | .q75 => (.n false (.n false .e (.n false .e (.n false .u .e))) (.n false (.n false .e (.n false .e (.n false .e (.n false .u .e)))) .u))
  | .q76 => (.n false .e (.n false (.n true .e (.n false .e .u)) (.n false (.n false .e .u) (.n false .u .e))))
  | .q77 => (.n false .e (.n false .e (.n false .e (.n false .u .e))))
  | .q78 => (.n true .e (.n false .e .u))
  | .q79 => (.n false (.n false .e (.n false .e (.n false .e .u))) (.n false .u (.n false .e (.n false .u .e))))
  | .q80 => (.n false (.n false .u .e) (.n false (.n false (.n false .e .u) .e) (.n false (.n false .u .e) (.n false (.n false (.n false .e .u) .e) .e))))
  | .q81 => (.n false .e (.n false .u (.n false .e (.n false .u .e))))
  | .q82 => (.n false .e (.n true .e (.n false .e .u)))
  | .q83 => (.n false (.n false .e (.n false .e .u)) (.n false (.n false .e (.n false .e (.n false .e .u))) .e))
  | .q84 => (.n false (.n false .e (.n false .e .u)) .e)
  | .q85 => (.n false .e (.n false .e (.n false .u .e)))
  | .q86 => (.n false (.n false .e (.n false (.n false .e (.n false .e .u)) (.n false (.n false .e .u) .e))) (.n true .e (.n false .e .u)))
  | .q87 => (.n false (.n false (.n false .e .u) (.n false .u .e)) (.n true (.n false .u (.n false (.n false .e .u) .e)) (.n false (.n false (.n false .e .u) .e) .e)))
  | .q88 => (.n false .u (.n false (.n false .e .u) (.n false .u (.n false (.n false .e .u) .e))))
  | .q89 => (.n false (.n false .e (.n false .u .e)) (.n true (.n false .u .e) (.n false (.n false .e (.n false .u .e)) .e)))
  | .q90 => (.n false (.n false .e (.n false .e (.n false .e (.n false .u .e)))) (.n false .e (.n false .e .u)))
  | .q91 => (.n false (.n false (.n false .e (.n false .e (.n false .e .u))) .e) (.n true .e (.n false .e .u)))
  | .q92 => (.n false (.n true .e (.n false .e .u)) (.n false (.n false .e .u) .e))
  | .q93 => (.n false (.n true .e (.n false .e .u)) (.n false (.n false .e .u) (.n false (.n false .e (.n false .e .u)) .e)))
  | .q94 => (.n false .e (.n false (.n false .u .e) (.n false .e (.n false (.n false .u .e) .e))))
  | .q95 => (.n false .e .u)
  | .q96 => (.n false (.n true .e (.n false .e .u)) (.n false (.n false .e .u) (.n false .u .e)))
  | .q97 => (.n false (.n false (.n false .e .u) .e) (.n false (.n false (.n false .e (.n false .e .u)) .e) .e))
  | .q98 => (.n false .u (.n false .e (.n false .u (.n false .e (.n false .u .e)))))
  | .q99 => (.n false (.n false .e (.n false .e (.n false .e (.n false .e .u)))) .e)
  | .q100 => (.n false (.n false .e (.n false .u .e)) (.n true (.n false .e (.n false .e (.n false .u .e))) .e))
  | .q101 => .u
  | .q102 => (.n false .e (.n false .u .e))
  | .q103 => (.n true (.n false .e (.n false (.n false .e .u) .e)) (.n false .e .u))
  | .q104 => (.n true (.n false .u .e) (.n false (.n false .e (.n false .u .e)) (.n false (.n false .u .e) .e)))
  | .q105 => (.n false (.n false .u .e) (.n false (.n false (.n false .e .u) .e) .e))
  | .q106 => (.n false (.n false .e (.n false .e (.n false .e .u))) .e)
  | .q107 => (.n false (.n false .e .u) (.n false .u .e))
  | .q108 => (.n false (.n false .e .u) (.n false .u (.n false (.n false .e .u) .e)))
  | .q109 => (.n false (.n false .e (.n false .e (.n false .u .e))) (.n false .e .u))
  | .q110 => (.n false (.n false .e .u) (.n false (.n false .e (.n false .e .u)) .e))
  | .q111 => (.n true .e (.n false .e (.n true .e (.n false .e .u))))
  | .q112 => (.n false (.n false .e .u) .e)
  | .q113 => (.n true (.n false (.n false .e (.n false .e .u)) .e) (.n false .e .u))
  | .q114 => (.n false .e (.n false .u (.n false .e (.n false .u .e))))
  | .q115 => (.n false .e (.n true .e (.n false .e .u)))
  | .q116 => (.n false .u (.n false .e (.n false .u .e)))
  | .q117 => (.n false (.n false (.n false .e .u) .e) .u)
  | .q118 => (.n false (.n false .e (.n false .u .e)) .u)
  | .q119 => (.n false .e (.n false (.n false .u .e) .e))
  | .q120 => (.n false .u (.n false (.n false .e .u) .e))
  | .q121 => (.n false .u .e)
  | .q122 => (.n false (.n false .e (.n false .e .u)) .e)
  | .q123 => (.n false .e (.n false .u .e))
  | .q124 => (.n false (.n false .e .u) .e)
  | .q125 => (.n true (.n false .u .e) .e)
  | .q126 => (.n true .e (.n false .e .u))
  | .q127 => (.n false .u .e)
  | .q128 => (.n false .e .u)
  | .q129 => .u

def dfa48_check (s : S48) : Bool :=
  (match dfa48_r0 s with
   | 0 => true
   | r0' + 1 =>
       match dfa48_0 s with
       | .dead => ((dfa48_bt s).step0 r0').isEmpty
       | .live s' => (dfa48_r0 s' == r0') && (dfa48_r1 s' == dfa48_r1 s) &&
                     ((dfa48_bt s).step0 r0').subset (dfa48_bt s')) &&
  (match dfa48_r1 s with
   | 0 => true
   | r1' + 1 =>
       match dfa48_1 s with
       | .dead => ((dfa48_bt s).step1 r1').isEmpty
       | .live s' => (dfa48_r0 s' == dfa48_r0 s) && (dfa48_r1 s' == r1') &&
                     ((dfa48_bt s).step1 r1').subset (dfa48_bt s'))

theorem dfa48_ok : ∀ s : S48, dfa48_check s = true := by
  intro s; cases s <;> rfl

def dfa68_0 (h : D24) (l : D16) : R24x16 :=
  match h with
  | .d0 => match l with | .d0 => .dead | .d1 => .dead | .d2 => .live .d0 .d0 | .d3 => .dead | .d4 => .dead | .d5 => .live .d0 .d2 | .d6 => .live .d0 .d1 | .d7 => .live .d0 .d1 | .d8 => .live .d0 .d3 | .d9 => .live .d0 .d6 | .d10 => .dead | .d11 => .live .d0 .d5 | .d12 => .live .d0 .d3 | .d13 => .live .d0 .d7 | .d14 => .live .d0 .d7 | .d15 => .live .d0 .d3
  | .d1 => match l with | .d0 => .dead | .d1 => .live .d0 .d6 | .d2 => .dead | .d3 => .live .d0 .d4 | .d4 => .live .d0 .d3 | .d5 => .dead | .d6 => .live .d0 .d9 | .d7 => .live .d0 .d15 | .d8 => .live .d1 .d0 | .d9 => .live .d0 .d8 | .d10 => .live .d0 .d13 | .d11 => .live .d0 .d9 | .d12 => .dead | .d13 => .live .d0 .d14 | .d14 => .live .d1 .d0 | .d15 => .live .d1 .d3
  | .d2 => match l with | .d0 => .live .d1 .d3 | .d1 => .dead | .d2 => .live .d1 .d2 | .d3 => .dead | .d4 => .live .d0 .d8 | .d5 => .live .d0 .d15 | .d6 => .live .d0 .d13 | .d7 => .live .d1 .d1 | .d8 => .live .d0 .d10 | .d9 => .live .d1 .d0 | .d10 => .live .d0 .d11 | .d11 => .live .d1 .d0 | .d12 => .live .d0 .d15 | .d13 => .live .d0 .d15 | .d14 => .live .d1 .d4 | .d15 => .live .d1 .d0
  | .d3 => match l with | .d0 => .live .d0 .d15 | .d1 => .dead | .d2 => .live .d0 .d12 | .d3 => .live .d1 .d0 | .d4 => .dead | .d5 => .dead | .d6 => .live .d0 .d12 | .d7 => .dead | .d8 => .live .d2 .d3 | .d9 => .live .d3 .d7 | .d10 => .live .d1 .d8 | .d11 => .live .d3 .d3 | .d12 => .live .d2 .d9 | .d13 => .live .d1 .d12 | .d14 => .dead | .d15 => .live .d1 .d8
  | .d4 => match l with | .d0 => .live .d2 .d3 | .d1 => .live .d2 .d3 | .d2 => .live .d2 .d10 | .d3 => .live .d1 .d9 | .d4 => .live .d2 .d3 | .d5 => .live .d1 .d9 | .d6 => .live .d2 .d3 | .d7 => .live .d2 .d11 | .d8 => .live .d1 .d9 | .d9 => .live .d1 .d14 | .d10 => .live .d1 .d15 | .d11 => .dead | .d12 => .live .d2 .d5 | .d13 => .live .d3 .d4 | .d14 => .live .d1 .d14 | .d15 => .live .d1 .d7
  | .d5 => match l with | .d0 => .dead | .d1 => .live .d2 .d3 | .d2 => .live .d1 .d7 | .d3 => .live .d1 .d9 | .d4 => .live .d2 .d1 | .d5 => .live .d1 .d12 | .d6 => .live .d1 .d14 | .d7 => .live .d3 .d5 | .d8 => .live .d2 .d5 | .d9 => .live .d2 .d3 | .d10 => .live .d1 .d9 | .d11 => .live .d2 .d2 | .d12 => .live .d1 .d7 | .d13 => .live .d3 .d6 | .d14 => .dead | .d15 => .live .d1 .d9
  | .d6 => match l with | .d0 => .dead | .d1 => .live .d2 .d11 | .d2 => .dead | .d3 => .live .d1 .d14 | .d4 => .live .d3 .d1 | .d5 => .dead | .d6 => .dead | .d7 => .live .d2 .d3 | .d8 => .live .d1 .d12 | .d9 => .live .d3 .d4 | .d10 => .dead | .d11 => .live .d2 .d15 | .d12 => .live .d2 .d14 | .d13 => .live .d1 .d9 | .d14 => .live .d2 .d0 | .d15 => .dead
  | .d7 => match l with | .d0 => .live .d3 .d7 | .d1 => .live .d2 .d3 | .d2 => .live .d2 .d4 | .d3 => .live .d1 .d7 | .d4 => .live .d2 .d8 | .d5 => .live .d3 .d9 | .d6 => .live .d4 .d5 | .d7 => .live .d4 .d1 | .d8 => .live .d3 .d13 | .d9 => .live .d4 .d14 | .d10 => .live .d4 .d0 | .d11 => .live .d4 .d1 | .d12 => .live .d5 .d2 | .d13 => .live .d4 .d4 | .d14 => .live .d4 .d4 | .d15 => .live .d3 .d11
  | .d8 => match l with | .d0 => .live .d6 .d7 | .d1 => .live .d4 .d13 | .d2 => .live .d5 .d14 | .d3 => .live .d4 .d13 | .d4 => .live .d4 .d6 | .d5 => .live .d5 .d5 | .d6 => .live .d4 .d0 | .d7 => .live .d3 .d12 | .d8 => .live .d4 .d13 | .d9 => .live .d5 .d0 | .d10 => .dead | .d11 => .live .d4 .d8 | .d12 => .live .d6 .d0 | .d13 => .live .d5 .d0 | .d14 => .live .d7 .d1 | .d15 => .dead
  | .d9 => match l with | .d0 => .live .d5 .d6 | .d1 => .live .d6 .d15 | .d2 => .live .d5 .d0 | .d3 => .live .d4 .d1 | .d4 => .live .d6 .d5 | .d5 => .live .d5 .d6 | .d6 => .live .d4 .d3 | .d7 => .live .d3 .d15 | .d8 => .live .d6 .d2 | .d9 => .live .d5 .d11 | .d10 => .live .d4 .d7 | .d11 => .live .d5 .d11 | .d12 => .live .d3 .d14 | .d13 => .live .d5 .d4 | .d14 => .dead | .d15 => .live .d4 .d11
  | .d10 => match l with | .d0 => .live .d4 .d0 | .d1 => .live .d4 .d4 | .d2 => .live .d4 .d15 | .d3 => .live .d6 .d10 | .d4 => .live .d5 .d14 | .d5 => .live .d5 .d7 | .d6 => .dead | .d7 => .dead | .d8 => .live .d6 .d1 | .d9 => .live .d6 .d6 | .d10 => .live .d4 .d2 | .d11 => .live .d4 .d13 | .d12 => .live .d6 .d0 | .d13 => .live .d4 .d13 | .d14 => .live .d6 .d9 | .d15 => .live .d5 .d0
  | .d11 => match l with | .d0 => .live .d3 .d8 | .d1 => .live .d4 .d4 | .d2 => .dead | .d3 => .live .d4 .d4 | .d4 => .live .d6 .d9 | .d5 => .live .d4 .d0 | .d6 => .live .d7 .d0 | .d7 => .dead | .d8 => .live .d3 .d10 | .d9 => .live .d5 .d0 | .d10 => .live .d6 .d8 | .d11 => .live .d3 .d13 | .d12 => .live .d4 .d11 | .d13 => .live .d6 .d4 | .d14 => .dead | .d15 => .live .d6 .d11
  | .d12 => match l with | .d0 => .live .d4 .d14 | .d1 => .live .d4 .d14 | .d2 => .dead | .d3 => .live .d4 .d4 | .d4 => .live .d9 .d3 | .d5 => .live .d10 .d1 | .d6 => .live .d9 .d2 | .d7 => .live .d9 .d13 | .d8 => .live .d7 .d10 | .d9 => .live .d8 .d1 | .d10 => .live .d7 .d13 | .d11 => .live .d8 .d6 | .d12 => .live .d8 .d15 | .d13 => .live .d10 .d6 | .d14 => .live .d11 .d6 | .d15 => .live .d7 .d11
  | .d13 => match l with | .d0 => .live .d9 .d14 | .d1 => .live .d8 .d9 | .d2 => .live .d9 .d4 | .d3 => .dead | .d4 => .live .d7 .d5 | .d5 => .live .d11 .d2 | .d6 => .live .d10 .d5 | .d7 => .live .d11 .d12 | .d8 => .live .d7 .d10 | .d9 => .live .d7 .d14 | .d10 => .dead | .d11 => .live .d8 .d15 | .d12 => .live .d7 .d12 | .d13 => .live .d8 .d4 | .d14 => .live .d10 .d7 | .d15 => .live .d11 .d9
  | .d14 => match l with | .d0 => .live .d7 .d10 | .d1 => .live .d8 .d2 | .d2 => .live .d7 .d10 | .d3 => .live .d9 .d1 | .d4 => .dead | .d5 => .dead | .d6 => .live .d10 .d12 | .d7 => .live .d9 .d2 | .d8 => .live .d11 .d11 | .d9 => .live .d8 .d10 | .d10 => .live .d7 .d14 | .d11 => .live .d10 .d1 | .d12 => .live .d8 .d13 | .d13 => .live .d12 .d2 | .d14 => .live .d9 .d8 | .d15 => .live .d11 .d2
  | .d15 => match l with | .d0 => .live .d7 .d14 | .d1 => .live .d8 .d10 | .d2 => .live .d11 .d7 | .d3 => .live .d7 .d14 | .d4 => .live .d8 .d6 | .d5 => .live .d11 .d4 | .d6 => .live .d10 .d1 | .d7 => .live .d7 .d12 | .d8 => .live .d12 .d3 | .d9 => .live .d10 .d4 | .d10 => .live .d10 .d1 | .d11 => .live .d11 .d0 | .d12 => .dead | .d13 => .live .d8 .d12 | .d14 => .live .d10 .d9 | .d15 => .dead
  | .d16 => match l with | .d0 => .live .d10 .d1 | .d1 => .live .d10 .d13 | .d2 => .live .d8 .d14 | .d3 => .live .d10 .d3 | .d4 => .live .d8 .d15 | .d5 => .live .d11 .d14 | .d6 => .live .d7 .d10 | .d7 => .live .d10 .d11 | .d8 => .live .d12 .d12 | .d9 => .live .d14 .d4 | .d10 => .live .d13 .d1 | .d11 => .live .d13 .d10 | .d12 => .live .d13 .d5 | .d13 => .live .d15 .d6 | .d14 => .live .d13 .d15 | .d15 => .live .d12 .d5
  | .d17 => match l with | .d0 => .live .d12 .d13 | .d1 => .live .d16 .d4 | .d2 => .live .d14 .d14 | .d3 => .live .d12 .d12 | .d4 => .live .d14 .d15 | .d5 => .live .d15 .d0 | .d6 => .live .d13 .d3 | .d7 => .live .d15 .d12 | .d8 => .live .d13 .d1 | .d9 => .live .d14 .d10 | .d10 => .dead | .d11 => .live .d15 .d14 | .d12 => .dead | .d13 => .live .d14 .d5 | .d14 => .dead | .d15 => .live .d14 .d1
  | .d18 => match l with | .d0 => .live .d13 .d12 | .d1 => .live .d13 .d1 | .d2 => .live .d16 .d4 | .d3 => .live .d13 .d5 | .d4 => .live .d14 .d12 | .d5 => .live .d15 .d15 | .d6 => .live .d15 .d1 | .d7 => .live .d15 .d4 | .d8 => .live .d16 .d5 | .d9 => .live .d15 .d13 | .d10 => .dead | .d11 => .live .d15 .d9 | .d12 => .live .d16 .d2 | .d13 => .live .d13 .d14 | .d14 => .live .d15 .d2 | .d15 => .live .d16 .d0
  | .d19 => match l with | .d0 => .live .d15 .d3 | .d1 => .live .d12 .d11 | .d2 => .live .d13 .d3 | .d3 => .live .d15 .d8 | .d4 => .live .d13 .d10 | .d5 => .live .d13 .d0 | .d6 => .live .d13 .d5 | .d7 => .live .d14 .d9 | .d8 => .live .d18 .d14 | .d9 => .live .d17 .d14 | .d10 => .live .d17 .d1 | .d11 => .live .d18 .d8 | .d12 => .live .d17 .d13 | .d13 => .live .d16 .d8 | .d14 => .live .d19 .d2 | .d15 => .live .d19 .d4
  | .d20 => match l with | .d0 => .live .d17 .d3 | .d1 => .live .d17 .d5 | .d2 => .live .d16 .d11 | .d3 => .live .d16 .d9 | .d4 => .live .d16 .d8 | .d5 => .live .d18 .d2 | .d6 => .live .d17 .d1 | .d7 => .live .d17 .d7 | .d8 => .live .d19 .d5 | .d9 => .live .d17 .d4 | .d10 => .live .d17 .d1 | .d11 => .live .d16 .d13 | .d12 => .live .d17 .d1 | .d13 => .live .d17 .d12 | .d14 => .live .d17 .d0 | .d15 => .live .d18 .d10
  | .d21 => match l with | .d0 => .live .d16 .d12 | .d1 => .live .d16 .d15 | .d2 => .live .d17 .d1 | .d3 => .live .d17 .d10 | .d4 => .dead | .d5 => .live .d18 .d3 | .d6 => .live .d20 .d10 | .d7 => .live .d21 .d1 | .d8 => .live .d20 .d6 | .d9 => .live .d20 .d15 | .d10 => .live .d19 .d15 | .d11 => .live .d21 .d4 | .d12 => .live .d20 .d12 | .d13 => .live .d20 .d2 | .d14 => .live .d21 .d3 | .d15 => .live .d20 .d13
  | .d22 => match l with | .d0 => .live .d20 .d3 | .d1 => .live .d21 .d2 | .d2 => .live .d19 .d9 | .d3 => .live .d19 .d14 | .d4 => .live .d19 .d13 | .d5 => .dead | .d6 => .live .d21 .d12 | .d7 => .live .d21 .d15 | .d8 => .live .d22 .d2 | .d9 => .live .d22 .d5 | .d10 => .live .d21 .d14 | .d11 => .live .d21 .d9 | .d12 => .live .d21 .d11 | .d13 => .live .d22 .d1 | .d14 => .live .d22 .d7 | .d15 => .live .d22 .d12
  | .d23 => match l with | .d0 => .live .d22 .d9 | .d1 => .live .d22 .d13 | .d2 => .live .d22 .d14 | .d3 => .live .d23 .d0 | .d4 => .live .d23 .d2 | .d5 => .dead | .d6 => .dead | .d7 => .dead | .d8 => .dead | .d9 => .dead | .d10 => .dead | .d11 => .dead | .d12 => .dead | .d13 => .dead | .d14 => .dead | .d15 => .dead

def dfa68_1 (h : D24) (l : D16) : R24x16 :=
  match h with
  | .d0 => match l with | .d0 => .dead | .d1 => .live .d0 .d0 | .d2 => .dead | .d3 => .live .d0 .d1 | .d4 => .live .d0 .d2 | .d5 => .dead | .d6 => .live .d0 .d2 | .d7 => .dead | .d8 => .live .d0 .d6 | .d9 => .live .d0 .d5 | .d10 => .live .d0 .d4 | .d11 => .dead | .d12 => .live .d0 .d4 | .d13 => .dead | .d14 => .live .d0 .d5 | .d15 => .live .d0 .d7
  | .d1 => match l with | .d0 => .live .d0 .d3 | .d1 => .dead | .d2 => .live .d0 .d5 | .d3 => .live .d0 .d5 | .d4 => .dead | .d5 => .live .d0 .d6 | .d6 => .live .d0 .d11 | .d7 => .live .d0 .d9 | .d8 => .live .d0 .d8 | .d9 => .live .d0 .d9 | .d10 => .dead | .d11 => .dead | .d12 => .live .d0 .d8 | .d13 => .dead | .d14 => .live .d0 .d15 | .d15 => .live .d0 .d11
  | .d2 => match l with | .d0 => .dead | .d1 => .live .d1 .d2 | .d2 => .live .d0 .d11 | .d3 => .live .d1 .d0 | .d4 => .live .d1 .d3 | .d5 => .live .d0 .d13 | .d6 => .live .d0 .d11 | .d7 => .dead | .d8 => .live .d1 .d3 | .d9 => .live .d1 .d4 | .d10 => .dead | .d11 => .live .d0 .d12 | .d12 => .live .d1 .d1 | .d13 => .dead | .d14 => .dead | .d15 => .live .d0 .d10
  | .d3 => match l with | .d0 => .live .d0 .d14 | .d1 => .live .d1 .d5 | .d2 => .live .d1 .d3 | .d3 => .dead | .d4 => .live .d0 .d15 | .d5 => .live .d0 .d11 | .d6 => .live .d0 .d9 | .d7 => .live .d0 .d10 | .d8 => .live .d3 .d7 | .d9 => .live .d2 .d8 | .d10 => .live .d1 .d9 | .d11 => .dead | .d12 => .live .d2 .d14 | .d13 => .live .d1 .d9 | .d14 => .live .d2 .d12 | .d15 => .live .d2 .d4
  | .d4 => match l with | .d0 => .live .d1 .d14 | .d1 => .live .d1 .d8 | .d2 => .dead | .d3 => .live .d1 .d6 | .d4 => .live .d2 .d9 | .d5 => .live .d1 .d15 | .d6 => .live .d3 .d3 | .d7 => .live .d3 .d2 | .d8 => .live .d1 .d11 | .d9 => .live .d2 .d5 | .d10 => .live .d2 .d10 | .d11 => .live .d1 .d7 | .d12 => .live .d2 .d6 | .d13 => .live .d1 .d9 | .d14 => .live .d1 .d9 | .d15 => .live .d1 .d15
  | .d5 => match l with | .d0 => .live .d2 .d3 | .d1 => .dead | .d2 => .live .d1 .d6 | .d3 => .live .d2 .d0 | .d4 => .live .d2 .d2 | .d5 => .live .d2 .d4 | .d6 => .live .d2 .d4 | .d7 => .live .d2 .d10 | .d8 => .live .d1 .d10 | .d9 => .live .d3 .d4 | .d10 => .live .d2 .d7 | .d11 => .live .d2 .d10 | .d12 => .live .d1 .d11 | .d13 => .dead | .d14 => .live .d2 .d5 | .d15 => .live .d2 .d6
  | .d6 => match l with | .d0 => .live .d3 .d4 | .d1 => .live .d2 .d8 | .d2 => .live .d2 .d1 | .d3 => .live .d2 .d13 | .d4 => .live .d2 .d8 | .d5 => .live .d1 .d14 | .d6 => .live .d3 .d0 | .d7 => .live .d1 .d12 | .d8 => .live .d2 .d8 | .d9 => .live .d2 .d4 | .d10 => .live .d1 .d9 | .d11 => .live .d3 .d2 | .d12 => .dead | .d13 => .live .d1 .d13 | .d14 => .dead | .d15 => .live .d1 .d8
  | .d7 => match l with | .d0 => .live .d1 .d9 | .d1 => .live .d2 .d11 | .d2 => .dead | .d3 => .live .d2 .d0 | .d4 => .dead | .d5 => .dead | .d6 => .live .d5 .d11 | .d7 => .live .d5 .d5 | .d8 => .live .d5 .d3 | .d9 => .live .d5 .d3 | .d10 => .live .d3 .d15 | .d11 => .live .d3 .d15 | .d12 => .live .d4 .d10 | .d13 => .live .d3 .d12 | .d14 => .live .d4 .d14 | .d15 => .dead
  | .d8 => match l with | .d0 => .live .d5 .d5 | .d1 => .live .d4 .d5 | .d2 => .live .d5 .d2 | .d3 => .live .d5 .d3 | .d4 => .live .d3 .d11 | .d5 => .live .d7 .d4 | .d6 => .live .d3 .d10 | .d7 => .live .d5 .d8 | .d8 => .live .d7 .d4 | .d9 => .live .d4 .d4 | .d10 => .live .d4 .d0 | .d11 => .live .d6 .d14 | .d12 => .live .d5 .d5 | .d13 => .live .d4 .d6 | .d14 => .live .d3 .d10 | .d15 => .live .d5 .d0
  | .d9 => match l with | .d0 => .live .d5 .d15 | .d1 => .live .d5 .d5 | .d2 => .live .d4 .d0 | .d3 => .live .d3 .d10 | .d4 => .live .d5 .d5 | .d5 => .live .d5 .d10 | .d6 => .live .d4 .d10 | .d7 => .live .d7 .d2 | .d8 => .live .d5 .d4 | .d9 => .live .d4 .d2 | .d10 => .live .d6 .d12 | .d11 => .dead | .d12 => .live .d7 .d3 | .d13 => .live .d5 .d11 | .d14 => .live .d6 .d2 | .d15 => .live .d7 .d3
  | .d10 => match l with | .d0 => .live .d5 .d5 | .d1 => .live .d5 .d6 | .d2 => .live .d5 .d11 | .d3 => .live .d4 .d5 | .d4 => .live .d5 .d12 | .d5 => .live .d4 .d2 | .d6 => .live .d4 .d12 | .d7 => .live .d4 .d11 | .d8 => .dead | .d9 => .live .d4 .d15 | .d10 => .dead | .d11 => .live .d4 .d3 | .d12 => .live .d3 .d15 | .d13 => .live .d4 .d8 | .d14 => .live .d7 .d4 | .d15 => .live .d5 .d1
  | .d11 => match l with | .d0 => .live .d3 .d9 | .d1 => .live .d6 .d3 | .d2 => .live .d4 .d4 | .d3 => .live .d4 .d9 | .d4 => .live .d5 .d10 | .d5 => .live .d4 .d9 | .d6 => .live .d4 .d5 | .d7 => .live .d6 .d0 | .d8 => .live .d5 .d3 | .d9 => .live .d5 .d9 | .d10 => .dead | .d11 => .live .d4 .d5 | .d12 => .live .d4 .d15 | .d13 => .dead | .d14 => .live .d5 .d14 | .d15 => .dead
  | .d12 => match l with | .d0 => .live .d5 .d13 | .d1 => .live .d6 .d13 | .d2 => .live .d3 .d14 | .d3 => .live .d3 .d10 | .d4 => .live .d8 .d3 | .d5 => .live .d9 .d0 | .d6 => .live .d7 .d11 | .d7 => .dead | .d8 => .live .d11 .d15 | .d9 => .live .d7 .d6 | .d10 => .live .d8 .d7 | .d11 => .live .d7 .d8 | .d12 => .live .d8 .d9 | .d13 => .live .d7 .d12 | .d14 => .live .d10 .d2 | .d15 => .live .d8 .d5
  | .d13 => match l with | .d0 => .live .d9 .d8 | .d1 => .live .d7 .d10 | .d2 => .live .d11 .d10 | .d3 => .live .d8 .d15 | .d4 => .dead | .d5 => .live .d7 .d10 | .d6 => .live .d10 .d10 | .d7 => .live .d10 .d2 | .d8 => .live .d9 .d10 | .d9 => .live .d8 .d8 | .d10 => .live .d7 .d13 | .d11 => .live .d10 .d15 | .d12 => .live .d9 .d9 | .d13 => .live .d7 .d15 | .d14 => .live .d11 .d12 | .d15 => .live .d8 .d0
  | .d14 => match l with | .d0 => .live .d8 .d5 | .d1 => .live .d7 .d12 | .d2 => .live .d9 .d7 | .d3 => .live .d7 .d5 | .d4 => .live .d11 .d14 | .d5 => .live .d11 .d3 | .d6 => .live .d7 .d5 | .d7 => .live .d7 .d7 | .d8 => .live .d7 .d6 | .d9 => .live .d7 .d11 | .d10 => .live .d8 .d1 | .d11 => .live .d12 .d0 | .d12 => .live .d8 .d4 | .d13 => .live .d9 .d12 | .d14 => .live .d9 .d13 | .d15 => .live .d10 .d0
  | .d15 => match l with | .d0 => .live .d7 .d9 | .d1 => .live .d7 .d7 | .d2 => .live .d9 .d3 | .d3 => .live .d8 .d3 | .d4 => .live .d11 .d8 | .d5 => .live .d8 .d11 | .d6 => .live .d12 .d1 | .d7 => .live .d9 .d11 | .d8 => .live .d11 .d11 | .d9 => .live .d7 .d12 | .d10 => .live .d10 .d14 | .d11 => .dead | .d12 => .live .d11 .d5 | .d13 => .live .d11 .d13 | .d14 => .live .d10 .d2 | .d15 => .live .d11 .d1
  | .d16 => match l with | .d0 => .live .d9 .d5 | .d1 => .live .d9 .d6 | .d2 => .live .d8 .d1 | .d3 => .live .d10 .d2 | .d4 => .live .d8 .d13 | .d5 => .live .d9 .d15 | .d6 => .live .d10 .d8 | .d7 => .live .d9 .d6 | .d8 => .live .d12 .d6 | .d9 => .live .d14 .d13 | .d10 => .live .d13 .d8 | .d11 => .live .d14 .d11 | .d12 => .live .d14 .d0 | .d13 => .live .d16 .d1 | .d14 => .live .d15 .d11 | .d15 => .live .d16 .d7
  | .d17 => match l with | .d0 => .live .d13 .d12 | .d1 => .live .d13 .d1 | .d2 => .dead | .d3 => .live .d14 .d7 | .d4 => .live .d13 .d2 | .d5 => .live .d12 .d9 | .d6 => .live .d13 .d11 | .d7 => .live .d12 .d11 | .d8 => .live .d16 .d6 | .d9 => .live .d15 .d14 | .d10 => .live .d12 .d10 | .d11 => .live .d12 .d7 | .d12 => .live .d13 .d3 | .d13 => .live .d15 .d3 | .d14 => .live .d16 .d4 | .d15 => .live .d13 .d12
  | .d18 => match l with | .d0 => .live .d13 .d6 | .d1 => .live .d12 .d8 | .d2 => .live .d14 .d12 | .d3 => .live .d14 .d2 | .d4 => .live .d13 .d13 | .d5 => .live .d15 .d10 | .d6 => .live .d14 .d3 | .d7 => .live .d14 .d8 | .d8 => .live .d13 .d7 | .d9 => .live .d13 .d4 | .d10 => .live .d13 .d10 | .d11 => .live .d15 .d7 | .d12 => .live .d15 .d14 | .d13 => .live .d15 .d14 | .d14 => .live .d12 .d4 | .d15 => .live .d15 .d5
  | .d19 => match l with | .d0 => .live .d16 .d3 | .d1 => .live .d12 .d14 | .d2 => .live .d16 .d4 | .d3 => .live .d15 .d14 | .d4 => .live .d13 .d9 | .d5 => .live .d14 .d14 | .d6 => .live .d14 .d6 | .d7 => .live .d12 .d15 | .d8 => .live .d18 .d12 | .d9 => .live .d16 .d8 | .d10 => .live .d19 .d6 | .d11 => .live .d17 .d2 | .d12 => .live .d17 .d9 | .d13 => .live .d19 .d7 | .d14 => .live .d17 .d3 | .d15 => .live .d19 .d0
  | .d20 => match l with | .d0 => .live .d16 .d14 | .d1 => .live .d17 .d11 | .d2 => .live .d17 .d5 | .d3 => .live .d18 .d13 | .d4 => .live .d18 .d6 | .d5 => .live .d18 .d4 | .d6 => .live .d17 .d8 | .d7 => .live .d19 .d3 | .d8 => .dead | .d9 => .live .d18 .d9 | .d10 => .live .d16 .d12 | .d11 => .live .d18 .d11 | .d12 => .live .d18 .d1 | .d13 => .live .d17 .d6 | .d14 => .live .d18 .d0 | .d15 => .live .d18 .d5
  | .d21 => match l with | .d0 => .live .d19 .d1 | .d1 => .live .d17 .d15 | .d2 => .live .d16 .d10 | .d3 => .live .d18 .d15 | .d4 => .live .d18 .d2 | .d5 => .live .d18 .d7 | .d6 => .live .d20 .d7 | .d7 => .live .d20 .d14 | .d8 => .live .d20 .d9 | .d9 => .live .d19 .d12 | .d10 => .live .d19 .d11 | .d11 => .live .d19 .d10 | .d12 => .live .d21 .d0 | .d13 => .live .d20 .d1 | .d14 => .live .d20 .d11 | .d15 => .live .d19 .d14
  | .d22 => match l with | .d0 => .live .d20 .d8 | .d1 => .live .d21 .d5 | .d2 => .live .d20 .d4 | .d3 => .live .d20 .d0 | .d4 => .live .d19 .d8 | .d5 => .live .d20 .d5 | .d6 => .live .d21 .d10 | .d7 => .live .d22 .d3 | .d8 => .live .d22 .d4 | .d9 => .live .d21 .d8 | .d10 => .live .d21 .d7 | .d11 => .live .d22 .d0 | .d12 => .live .d21 .d6 | .d13 => .live .d21 .d13 | .d14 => .live .d22 .d8 | .d15 => .live .d22 .d11
  | .d23 => match l with | .d0 => .live .d22 .d6 | .d1 => .live .d22 .d10 | .d2 => .live .d22 .d15 | .d3 => .live .d23 .d1 | .d4 => .live .d23 .d3 | .d5 => .dead | .d6 => .dead | .d7 => .dead | .d8 => .dead | .d9 => .dead | .d10 => .dead | .d11 => .dead | .d12 => .dead | .d13 => .dead | .d14 => .dead | .d15 => .dead

def dfa68_h : D24 := .d23
def dfa68_l : D16 := .d4

def dfa68_r0 (h : D24) (l : D16) : Nat :=
  match h with
  | .d0 => match l with | .d0 => 0 | .d1 => 0 | .d2 => 1 | .d3 => 0 | .d4 => 1 | .d5 => 2 | .d6 => 1 | .d7 => 1 | .d8 => 1 | .d9 => 2 | .d10 => 1 | .d11 => 3 | .d12 => 1 | .d13 => 2 | .d14 => 2 | .d15 => 1
  | .d1 => match l with | .d0 => 0 | .d1 => 2 | .d2 => 2 | .d3 => 2 | .d4 => 1 | .d5 => 1 | .d6 => 3 | .d7 => 2 | .d8 => 1 | .d9 => 2 | .d10 => 3 | .d11 => 3 | .d12 => 1 | .d13 => 3 | .d14 => 1 | .d15 => 3
  | .d2 => match l with | .d0 => 3 | .d1 => 2 | .d2 => 3 | .d3 => 0 | .d4 => 2 | .d5 => 2 | .d6 => 3 | .d7 => 3 | .d8 => 2 | .d9 => 1 | .d10 => 4 | .d11 => 1 | .d12 => 2 | .d13 => 2 | .d14 => 2 | .d15 => 1
  | .d3 => match l with | .d0 => 2 | .d1 => 1 | .d2 => 2 | .d3 => 1 | .d4 => 1 | .d5 => 3 | .d6 => 2 | .d7 => 1 | .d8 => 1 | .d9 => 2 | .d10 => 2 | .d11 => 2 | .d12 => 2 | .d13 => 2 | .d14 => 2 | .d15 => 2
  | .d4 => match l with | .d0 => 1 | .d1 => 1 | .d2 => 5 | .d3 => 3 | .d4 => 1 | .d5 => 3 | .d6 => 1 | .d7 => 2 | .d8 => 3 | .d9 => 2 | .d10 => 4 | .d11 => 2 | .d12 => 3 | .d13 => 2 | .d14 => 2 | .d15 => 3
  | .d5 => match l with | .d0 => 0 | .d1 => 1 | .d2 => 3 | .d3 => 3 | .d4 => 3 | .d5 => 2 | .d6 => 2 | .d7 => 4 | .d8 => 3 | .d9 => 1 | .d10 => 3 | .d11 => 4 | .d12 => 3 | .d13 => 3 | .d14 => 2 | .d15 => 3
  | .d6 => match l with | .d0 => 1 | .d1 => 2 | .d2 => 2 | .d3 => 2 | .d4 => 2 | .d5 => 1 | .d6 => 2 | .d7 => 1 | .d8 => 2 | .d9 => 2 | .d10 => 2 | .d11 => 2 | .d12 => 3 | .d13 => 3 | .d14 => 4 | .d15 => 1
  | .d7 => match l with | .d0 => 2 | .d1 => 1 | .d2 => 3 | .d3 => 3 | .d4 => 3 | .d5 => 3 | .d6 => 4 | .d7 => 2 | .d8 => 3 | .d9 => 3 | .d10 => 2 | .d11 => 2 | .d12 => 4 | .d13 => 2 | .d14 => 2 | .d15 => 3
  | .d8 => match l with | .d0 => 2 | .d1 => 3 | .d2 => 3 | .d3 => 3 | .d4 => 2 | .d5 => 3 | .d6 => 2 | .d7 => 3 | .d8 => 3 | .d9 => 1 | .d10 => 1 | .d11 => 4 | .d12 => 2 | .d13 => 1 | .d14 => 2 | .d15 => 0
  | .d9 => match l with | .d0 => 3 | .d1 => 2 | .d2 => 1 | .d3 => 2 | .d4 => 2 | .d5 => 3 | .d6 => 4 | .d7 => 3 | .d8 => 3 | .d9 => 5 | .d10 => 3 | .d11 => 5 | .d12 => 3 | .d13 => 4 | .d14 => 2 | .d15 => 3
  | .d10 => match l with | .d0 => 2 | .d1 => 2 | .d2 => 4 | .d3 => 3 | .d4 => 3 | .d5 => 5 | .d6 => 3 | .d7 => 2 | .d8 => 3 | .d9 => 3 | .d10 => 6 | .d11 => 3 | .d12 => 2 | .d13 => 3 | .d14 => 3 | .d15 => 1
  | .d11 => match l with | .d0 => 2 | .d1 => 2 | .d2 => 1 | .d3 => 2 | .d4 => 3 | .d5 => 2 | .d6 => 3 | .d7 => 1 | .d8 => 3 | .d9 => 1 | .d10 => 3 | .d11 => 3 | .d12 => 3 | .d13 => 3 | .d14 => 2 | .d15 => 3
  | .d12 => match l with | .d0 => 3 | .d1 => 3 | .d2 => 2 | .d3 => 2 | .d4 => 3 | .d5 => 3 | .d6 => 2 | .d7 => 5 | .d8 => 3 | .d9 => 4 | .d10 => 3 | .d11 => 3 | .d12 => 1 | .d13 => 4 | .d14 => 4 | .d15 => 3
  | .d13 => match l with | .d0 => 3 | .d1 => 2 | .d2 => 3 | .d3 => 0 | .d4 => 4 | .d5 => 2 | .d6 => 6 | .d7 => 4 | .d8 => 3 | .d9 => 3 | .d10 => 2 | .d11 => 1 | .d12 => 5 | .d13 => 3 | .d14 => 3 | .d15 => 2
  | .d14 => match l with | .d0 => 3 | .d1 => 4 | .d2 => 3 | .d3 => 3 | .d4 => 2 | .d5 => 2 | .d6 => 3 | .d7 => 2 | .d8 => 4 | .d9 => 2 | .d10 => 3 | .d11 => 3 | .d12 => 2 | .d13 => 3 | .d14 => 4 | .d15 => 2
  | .d15 => match l with | .d0 => 3 | .d1 => 2 | .d2 => 2 | .d3 => 3 | .d4 => 3 | .d5 => 4 | .d6 => 3 | .d7 => 5 | .d8 => 3 | .d9 => 4 | .d10 => 3 | .d11 => 3 | .d12 => 2 | .d13 => 3 | .d14 => 4 | .d15 => 2
  | .d16 => match l with | .d0 => 3 | .d1 => 4 | .d2 => 3 | .d3 => 4 | .d4 => 1 | .d5 => 3 | .d6 => 3 | .d7 => 4 | .d8 => 2 | .d9 => 3 | .d10 => 3 | .d11 => 3 | .d12 => 3 | .d13 => 4 | .d14 => 3 | .d15 => 4
  | .d17 => match l with | .d0 => 5 | .d1 => 2 | .d2 => 5 | .d3 => 2 | .d4 => 3 | .d5 => 4 | .d6 => 1 | .d7 => 3 | .d8 => 3 | .d9 => 4 | .d10 => 3 | .d11 => 5 | .d12 => 0 | .d13 => 3 | .d14 => 1 | .d15 => 5
  | .d18 => match l with | .d0 => 6 | .d1 => 3 | .d2 => 2 | .d3 => 3 | .d4 => 3 | .d5 => 3 | .d6 => 3 | .d7 => 4 | .d8 => 4 | .d9 => 4 | .d10 => 2 | .d11 => 5 | .d12 => 4 | .d13 => 4 | .d14 => 3 | .d15 => 4
  | .d19 => match l with | .d0 => 4 | .d1 => 4 | .d2 => 1 | .d3 => 4 | .d4 => 3 | .d5 => 4 | .d6 => 3 | .d7 => 3 | .d8 => 4 | .d9 => 2 | .d10 => 3 | .d11 => 5 | .d12 => 4 | .d13 => 3 | .d14 => 2 | .d15 => 4
  | .d20 => match l with | .d0 => 3 | .d1 => 5 | .d2 => 4 | .d3 => 4 | .d4 => 3 | .d5 => 3 | .d6 => 3 | .d7 => 4 | .d8 => 5 | .d9 => 4 | .d10 => 3 | .d11 => 5 | .d12 => 3 | .d13 => 1 | .d14 => 6 | .d15 => 3
  | .d21 => match l with | .d0 => 4 | .d1 => 5 | .d2 => 3 | .d3 => 4 | .d4 => 2 | .d5 => 4 | .d6 => 4 | .d7 => 6 | .d8 => 4 | .d9 => 4 | .d10 => 5 | .d11 => 3 | .d12 => 4 | .d13 => 5 | .d14 => 5 | .d15 => 2
  | .d22 => match l with | .d0 => 5 | .d1 => 4 | .d2 => 3 | .d3 => 3 | .d4 => 4 | .d5 => 3 | .d6 => 5 | .d7 => 3 | .d8 => 4 | .d9 => 4 | .d10 => 6 | .d11 => 5 | .d12 => 4 | .d13 => 5 | .d14 => 4 | .d15 => 5
  | .d23 => match l with | .d0 => 5 | .d1 => 6 | .d2 => 5 | .d3 => 6 | .d4 => 6 | .d5 => 0 | .d6 => 0 | .d7 => 0 | .d8 => 0 | .d9 => 0 | .d10 => 0 | .d11 => 0 | .d12 => 0 | .d13 => 0 | .d14 => 0 | .d15 => 0

def dfa68_r1 (h : D24) (l : D16) : Nat :=
  match h with
  | .d0 => match l with | .d0 => 0 | .d1 => 1 | .d2 => 0 | .d3 => 2 | .d4 => 1 | .d5 => 0 | .d6 => 1 | .d7 => 1 | .d8 => 2 | .d9 => 1 | .d10 => 2 | .d11 => 0 | .d12 => 2 | .d13 => 1 | .d14 => 1 | .d15 => 2
  | .d1 => match l with | .d0 => 3 | .d1 => 1 | .d2 => 1 | .d3 => 1 | .d4 => 2 | .d5 => 2 | .d6 => 1 | .d7 => 2 | .d8 => 3 | .d9 => 2 | .d10 => 1 | .d11 => 1 | .d12 => 3 | .d13 => 1 | .d14 => 3 | .d15 => 1
  | .d2 => match l with | .d0 => 1 | .d1 => 2 | .d2 => 1 | .d3 => 4 | .d4 => 2 | .d5 => 2 | .d6 => 1 | .d7 => 1 | .d8 => 2 | .d9 => 3 | .d10 => 0 | .d11 => 3 | .d12 => 2 | .d13 => 2 | .d14 => 2 | .d15 => 3
  | .d3 => match l with | .d0 => 2 | .d1 => 3 | .d2 => 2 | .d3 => 3 | .d4 => 3 | .d5 => 1 | .d6 => 2 | .d7 => 3 | .d8 => 4 | .d9 => 3 | .d10 => 3 | .d11 => 3 | .d12 => 3 | .d13 => 3 | .d14 => 3 | .d15 => 3
  | .d4 => match l with | .d0 => 4 | .d1 => 4 | .d2 => 0 | .d3 => 2 | .d4 => 4 | .d5 => 2 | .d6 => 4 | .d7 => 3 | .d8 => 2 | .d9 => 3 | .d10 => 1 | .d11 => 3 | .d12 => 2 | .d13 => 3 | .d14 => 3 | .d15 => 2
  | .d5 => match l with | .d0 => 5 | .d1 => 4 | .d2 => 2 | .d3 => 2 | .d4 => 2 | .d5 => 3 | .d6 => 3 | .d7 => 1 | .d8 => 2 | .d9 => 4 | .d10 => 2 | .d11 => 1 | .d12 => 2 | .d13 => 2 | .d14 => 3 | .d15 => 2
  | .d6 => match l with | .d0 => 4 | .d1 => 3 | .d2 => 3 | .d3 => 3 | .d4 => 3 | .d5 => 4 | .d6 => 3 | .d7 => 4 | .d8 => 3 | .d9 => 3 | .d10 => 3 | .d11 => 3 | .d12 => 2 | .d13 => 2 | .d14 => 1 | .d15 => 4
  | .d7 => match l with | .d0 => 3 | .d1 => 4 | .d2 => 2 | .d3 => 2 | .d4 => 2 | .d5 => 3 | .d6 => 2 | .d7 => 4 | .d8 => 3 | .d9 => 3 | .d10 => 4 | .d11 => 4 | .d12 => 2 | .d13 => 4 | .d14 => 4 | .d15 => 3
  | .d8 => match l with | .d0 => 4 | .d1 => 3 | .d2 => 3 | .d3 => 3 | .d4 => 4 | .d5 => 3 | .d6 => 4 | .d7 => 3 | .d8 => 3 | .d9 => 5 | .d10 => 5 | .d11 => 2 | .d12 => 4 | .d13 => 5 | .d14 => 4 | .d15 => 6
  | .d9 => match l with | .d0 => 3 | .d1 => 4 | .d2 => 5 | .d3 => 4 | .d4 => 4 | .d5 => 3 | .d6 => 2 | .d7 => 3 | .d8 => 3 | .d9 => 1 | .d10 => 3 | .d11 => 1 | .d12 => 3 | .d13 => 2 | .d14 => 4 | .d15 => 3
  | .d10 => match l with | .d0 => 4 | .d1 => 4 | .d2 => 2 | .d3 => 3 | .d4 => 3 | .d5 => 1 | .d6 => 3 | .d7 => 4 | .d8 => 3 | .d9 => 3 | .d10 => 0 | .d11 => 3 | .d12 => 4 | .d13 => 3 | .d14 => 3 | .d15 => 5
  | .d11 => match l with | .d0 => 4 | .d1 => 4 | .d2 => 5 | .d3 => 4 | .d4 => 3 | .d5 => 4 | .d6 => 3 | .d7 => 5 | .d8 => 3 | .d9 => 5 | .d10 => 3 | .d11 => 3 | .d12 => 3 | .d13 => 3 | .d14 => 4 | .d15 => 3
  | .d12 => match l with | .d0 => 3 | .d1 => 3 | .d2 => 4 | .d3 => 4 | .d4 => 4 | .d5 => 4 | .d6 => 5 | .d7 => 2 | .d8 => 4 | .d9 => 3 | .d10 => 4 | .d11 => 4 | .d12 => 6 | .d13 => 3 | .d14 => 3 | .d15 => 4
  | .d13 => match l with | .d0 => 4 | .d1 => 5 | .d2 => 4 | .d3 => 7 | .d4 => 3 | .d5 => 5 | .d6 => 1 | .d7 => 3 | .d8 => 4 | .d9 => 4 | .d10 => 5 | .d11 => 6 | .d12 => 2 | .d13 => 4 | .d14 => 4 | .d15 => 5
  | .d14 => match l with | .d0 => 4 | .d1 => 3 | .d2 => 4 | .d3 => 4 | .d4 => 5 | .d5 => 5 | .d6 => 4 | .d7 => 5 | .d8 => 3 | .d9 => 5 | .d10 => 4 | .d11 => 4 | .d12 => 5 | .d13 => 4 | .d14 => 3 | .d15 => 5
  | .d15 => match l with | .d0 => 4 | .d1 => 5 | .d2 => 5 | .d3 => 4 | .d4 => 4 | .d5 => 3 | .d6 => 4 | .d7 => 2 | .d8 => 4 | .d9 => 3 | .d10 => 4 | .d11 => 4 | .d12 => 5 | .d13 => 4 | .d14 => 3 | .d15 => 5
  | .d16 => match l with | .d0 => 4 | .d1 => 3 | .d2 => 4 | .d3 => 3 | .d4 => 6 | .d5 => 4 | .d6 => 4 | .d7 => 3 | .d8 => 6 | .d9 => 5 | .d10 => 5 | .d11 => 5 | .d12 => 5 | .d13 => 4 | .d14 => 5 | .d15 => 4
  | .d17 => match l with | .d0 => 3 | .d1 => 6 | .d2 => 3 | .d3 => 6 | .d4 => 5 | .d5 => 4 | .d6 => 7 | .d7 => 5 | .d8 => 5 | .d9 => 4 | .d10 => 5 | .d11 => 3 | .d12 => 8 | .d13 => 5 | .d14 => 7 | .d15 => 3
  | .d18 => match l with | .d0 => 2 | .d1 => 5 | .d2 => 6 | .d3 => 5 | .d4 => 5 | .d5 => 5 | .d6 => 5 | .d7 => 4 | .d8 => 4 | .d9 => 4 | .d10 => 6 | .d11 => 3 | .d12 => 4 | .d13 => 4 | .d14 => 5 | .d15 => 4
  | .d19 => match l with | .d0 => 4 | .d1 => 4 | .d2 => 7 | .d3 => 4 | .d4 => 5 | .d5 => 4 | .d6 => 5 | .d7 => 5 | .d8 => 5 | .d9 => 7 | .d10 => 6 | .d11 => 4 | .d12 => 5 | .d13 => 6 | .d14 => 7 | .d15 => 5
  | .d20 => match l with | .d0 => 6 | .d1 => 4 | .d2 => 5 | .d3 => 5 | .d4 => 6 | .d5 => 6 | .d6 => 6 | .d7 => 5 | .d8 => 4 | .d9 => 5 | .d10 => 6 | .d11 => 4 | .d12 => 6 | .d13 => 8 | .d14 => 3 | .d15 => 6
  | .d21 => match l with | .d0 => 5 | .d1 => 4 | .d2 => 6 | .d3 => 5 | .d4 => 7 | .d5 => 5 | .d6 => 6 | .d7 => 4 | .d8 => 6 | .d9 => 6 | .d10 => 5 | .d11 => 7 | .d12 => 6 | .d13 => 5 | .d14 => 5 | .d15 => 8
  | .d22 => match l with | .d0 => 5 | .d1 => 6 | .d2 => 7 | .d3 => 7 | .d4 => 6 | .d5 => 7 | .d6 => 6 | .d7 => 8 | .d8 => 7 | .d9 => 7 | .d10 => 5 | .d11 => 6 | .d12 => 7 | .d13 => 6 | .d14 => 8 | .d15 => 7
  | .d23 => match l with | .d0 => 7 | .d1 => 6 | .d2 => 8 | .d3 => 7 | .d4 => 8 | .d5 => 0 | .d6 => 0 | .d7 => 0 | .d8 => 0 | .d9 => 0 | .d10 => 0 | .d11 => 0 | .d12 => 0 | .d13 => 0 | .d14 => 0 | .d15 => 0

def dfa68_bt (h : D24) (l : D16) : BTrie :=
  match h with
  | .d0 => match l with | .d0 => .u | .d1 => (.n false .e .u) | .d2 => (.n false .u .e) | .d3 => (.n true .e (.n false .e .u)) | .d4 => (.n false .e (.n false .u .e)) | .d5 => (.n true (.n false .u .e) .e) | .d6 => (.n false (.n false .e .u) (.n false .u .e)) | .d7 => (.n false (.n false .e .u) .e) | .d8 => (.n false (.n true .e (.n false .e .u)) (.n false (.n false .e .u) (.n false .u .e))) | .d9 => (.n false (.n false (.n false .e .u) (.n false .u .e)) (.n true (.n false .u .e) .e)) | .d10 => (.n false .e (.n false .e (.n false .u .e))) | .d11 => (.n false (.n true (.n false .u .e) .e) .e) | .d12 => (.n false (.n false .e (.n false .e .u)) (.n false .e (.n false .u .e))) | .d13 => (.n false (.n false (.n false .e .u) .e) .e) | .d14 => (.n false (.n false (.n false .e .u) .e) (.n false (.n false .u .e) .e)) | .d15 => (.n false (.n true .e (.n false .e .u)) (.n false (.n false .e .u) .e))
  | .d1 => match l with | .d0 => (.n false .e (.n true .e (.n false .e .u))) | .d1 => (.n false (.n false (.n false .e .u) (.n false .u .e)) .e) | .d2 => (.n false .e (.n false (.n false .u .e) .e)) | .d3 => (.n false (.n false .e (.n false .u .e)) (.n true (.n false .u .e) .e)) | .d4 => (.n false (.n false .e (.n false .e .u)) .e) | .d5 => (.n false .e (.n false (.n false .e .u) (.n false .u .e))) | .d6 => (.n false (.n false (.n false (.n false .e .u) (.n false .u .e)) (.n true (.n false .u .e) .e)) (.n false (.n true (.n false .u .e) .e) .e)) | .d7 => (.n true (.n false .u .e) (.n false (.n false (.n false .e .u) (.n false .u .e)) (.n false (.n false .u .e) .e))) | .d8 => (.n false (.n false .e (.n true .e (.n false .e .u))) (.n false (.n true .e (.n false .e .u)) (.n false (.n false .e .u) (.n false .u .e)))) | .d9 => (.n true (.n false (.n true .e (.n false .e .u)) (.n false (.n false .e .u) (.n false .u .e))) (.n false (.n false (.n false .e .u) (.n false .u .e)) (.n true (.n false .u .e) .e))) | .d10 => (.n false (.n false (.n false (.n false .e .u) .e) .e) .e) | .d11 => (.n false (.n false (.n false (.n false .e .u) (.n false .u .e)) (.n true (.n false .u .e) .e)) .e) | .d12 => (.n false .e (.n false (.n true .e (.n false .e .u)) (.n false (.n false .e .u) (.n false .u .e)))) | .d13 => (.n false (.n false (.n false (.n false .e .u) .e) (.n false (.n false .u .e) .e)) .e) | .d14 => (.n false (.n false .e (.n true .e (.n false .e .u))) (.n false (.n true .e (.n false .e .u)) (.n false (.n false .e .u) .e))) | .d15 => (.n false (.n false (.n false .e (.n false .u .e)) (.n true (.n false .u .e) .e)) (.n false (.n true (.n false .u .e) .e) .e))
  | .d2 => match l with | .d0 => (.n false (.n false (.n false .e (.n false .u .e)) .u) .e) | .d1 => (.n false .e (.n false .e (.n false (.n false .u .e) .e))) | .d2 => (.n false (.n false .e (.n false (.n false .u .e) .e)) (.n false (.n true (.n false .u .e) .e) .e)) | .d3 => (.n true .e (.n false .e (.n true .e (.n false .e .u)))) | .d4 => (.n true (.n false (.n false .e (.n false .e .u)) (.n false (.n false .e .u) (.n false .u .e))) (.n false .e .u)) | .d5 => (.n false (.n false (.n true .e (.n false .e .u)) (.n false (.n false .e .u) .e)) (.n false (.n false (.n false .e .u) .e) .e)) | .d6 => (.n false (.n false (.n false (.n false .e .u) .e) .e) (.n false (.n false (.n false .u .e) .e) .e)) | .d7 => (.n false (.n false (.n false (.n false .e .u) (.n false .u .e)) .e) .e) | .d8 => (.n false (.n false .e (.n false .e (.n false .u .e))) (.n false .e .u)) | .d9 => (.n false (.n false .e (.n true .e (.n false .e .u))) (.n false (.n false .e (.n false .e .u)) .e)) | .d10 => (.n true (.n false .u .e) .e) | .d11 => (.n false (.n false .e (.n true .e (.n false .e .u))) (.n false (.n false .e (.n false .e .u)) (.n false .e (.n false .u .e)))) | .d12 => (.n false (.n false .u .e) (.n false (.n false (.n false .e .u) (.n false .u .e)) .e)) | .d13 => (.n false (.n false (.n false .e (.n false .e .u)) (.n false (.n false .e .u) .e)) .e) | .d14 => (.n false (.n false (.n false .e (.n false .e .u)) .e) .e) | .d15 => (.n false (.n false .e (.n false .e (.n false .e .u))) (.n false .e (.n false .e (.n false .u .e))))
  | .d3 => match l with | .d0 => (.n false (.n false .u .e) (.n false (.n false (.n false .e .u) .e) (.n false (.n false .u .e) .e))) | .d1 => (.n false .e (.n false .e (.n false (.n false .e .u) (.n false .u .e)))) | .d2 => (.n false (.n false (.n false .e (.n false .e .u)) .e) (.n false .e .u)) | .d3 => (.n false (.n false .e (.n false .e (.n false .e .u))) .e) | .d4 => (.n false .e (.n false .u (.n false (.n false .e .u) .e))) | .d5 => (.n false .e (.n false (.n false (.n false .u .e) .e) .e)) | .d6 => (.n false (.n false (.n false .e (.n false .e .u)) (.n false .e (.n false .u .e))) (.n false (.n false (.n false .e .u) .e) .u)) | .d7 => (.n false .e (.n false .e (.n false .e (.n false .u .e)))) | .d8 => (.n false (.n false .e (.n false .e (.n false .e (.n false .e .u)))) (.n false .e (.n false .e (.n false .e (.n false .u .e))))) | .d9 => (.n false (.n false .e (.n false .e (.n false .e (.n false .u .e)))) (.n false .e (.n false .e .u))) | .d10 => (.n false (.n false (.n false .e .u) (.n false .u (.n false (.n false .e .u) (.n false .u .e)))) (.n true (.n false (.n true .e (.n false .e .u)) (.n false (.n false .e .u) .e)) (.n false (.n false (.n false .e .u) (.n false .u .e)) (.n true (.n false .u .e) .e)))) | .d11 => (.n false (.n false (.n false .e (.n false .e (.n false .e .u))) .e) .e) | .d12 => (.n false (.n false (.n false .e .u) .e) (.n false (.n false (.n false .e (.n false .e .u)) .e) .e)) | .d13 => (.n false (.n false .e (.n false .u (.n false (.n false .e .u) (.n false .u .e)))) (.n true (.n false .u (.n false (.n false .e .u) (.n false .u .e))) (.n false (.n false .e (.n false .u .e)) (.n true (.n false .u .e) .e)))) | .d14 => (.n false .e (.n false (.n false .u .e) (.n false (.n false (.n false .e .u) (.n false .u .e)) .e))) | .d15 => (.n false (.n false (.n false .e (.n true .e (.n false .e .u))) (.n false (.n true .e (.n false .e .u)) (.n false (.n false .e .u) (.n false .u .e)))) (.n true (.n false (.n false .e (.n false .e .u)) (.n false (.n false .e .u) (.n false .u .e))) (.n false .e .u)))
  | .d4 => match l with | .d0 => (.n false (.n true .e (.n false .e (.n true .e (.n false .e .u)))) (.n false (.n false .e (.n true .e (.n false .e .u))) (.n false (.n true .e (.n false .e .u)) (.n false (.n false .e .u) .e)))) | .d1 => (.n false (.n true .e (.n false .e (.n true .e (.n false .e .u)))) (.n false (.n false .e (.n true .e (.n false .e .u))) (.n false (.n true .e (.n false .e .u)) (.n false (.n false .e .u) (.n false .u .e))))) | .d2 => (.n false .u .e) | .d3 => (.n false (.n true (.n false .u (.n false (.n false .e .u) (.n false .u .e))) (.n false (.n false .e (.n false .u .e)) .u)) (.n false (.n false (.n false (.n false .e .u) (.n false .u .e)) (.n true (.n false .u .e) .e)) (.n false (.n true (.n false .u .e) .e) .e))) | .d4 => (.n false (.n true .e (.n false .e (.n true .e (.n false .e .u)))) (.n false (.n false .e (.n true .e (.n false .e .u))) (.n false (.n false .e (.n false .e .u)) .e))) | .d5 => (.n false (.n true (.n false .e (.n false (.n false .e .u) (.n false .u .e))) (.n false (.n false (.n false .e .u) (.n false .u .e)) (.n true (.n false .u .e) .e))) (.n false (.n false .e .u) (.n false .u .e))) | .d6 => (.n false (.n false .e (.n false .e (.n true .e (.n false .e .u)))) (.n false (.n false .e (.n false .e (.n false .e .u))) .e)) | .d7 => (.n false (.n false (.n false .e (.n true .e (.n false .e .u))) (.n false .e (.n false .e (.n false .u .e)))) (.n false .e (.n false .e .u))) | .d8 => (.n false (.n true (.n false .u (.n false (.n false .e .u) (.n false .u .e))) (.n false (.n false (.n false .e .u) (.n false .u .e)) .u)) (.n false (.n false (.n false (.n false .e .u) (.n false .u .e)) (.n true (.n false .u .e) .e)) .e)) | .d9 => (.n false (.n false (.n false .e .u) (.n false .u (.n false (.n false .e .u) .e))) (.n false (.n false (.n true .e (.n false .e .u)) (.n false (.n false .e .u) .e)) (.n false (.n false (.n false .e .u) .e) .e))) | .d10 => (.n false (.n false (.n false .e .u) (.n false .u .e)) (.n true (.n false .u .e) .e)) | .d11 => (.n false .e (.n false (.n false .u .e) (.n false (.n false (.n false .e .u) (.n false .u .e)) (.n false (.n false .u .e) .e)))) | .d12 => (.n false (.n false (.n false .u .e) .e) (.n false (.n false (.n false (.n false .e .u) .e) .e) (.n false (.n false (.n false .u .e) .e) .e))) | .d13 => (.n false (.n false .e (.n false .u .e)) (.n true (.n false (.n true .e (.n false .e .u)) (.n false (.n false .e .u) (.n false .u .e))) (.n false (.n false (.n false .e .u) (.n false .u .e)) (.n false (.n false .u .e) .e)))) | .d14 => (.n false (.n false (.n false .e .u) (.n false .u .e)) (.n true (.n false (.n true .e (.n false .e .u)) (.n false (.n false .e .u) (.n false .u .e))) (.n false (.n false (.n false .e .u) (.n false .u .e)) (.n false (.n false .u .e) .e)))) | .d15 => (.n false (.n true .e (.n false (.n false (.n false .e .u) (.n false .u .e)) (.n false (.n false .u .e) .e))) (.n false (.n false .e .u) (.n false .u .e)))
  | .d5 => match l with | .d0 => (.n false .e (.n true .e (.n false .e .u))) | .d1 => (.n false (.n false .e (.n false .e (.n false .e (.n false .e .u)))) .e) | .d2 => (.n false (.n true (.n false .u .e) (.n false (.n false (.n false .e .u) (.n false .u .e)) (.n false (.n false .u .e) .e))) (.n false (.n false (.n false (.n false .e .u) (.n false .u .e)) (.n true (.n false .u .e) .e)) (.n false (.n true (.n false .u .e) .e) .e))) | .d3 => (.n false (.n true (.n false (.n false .e (.n false .e .u)) (.n false (.n false .e .u) (.n false .u .e))) (.n false (.n false (.n false .e .u) (.n false .u .e)) (.n true (.n false .u .e) .e))) (.n false (.n false .e .u) .e)) | .d4 => (.n false (.n false .e (.n false .e (.n false (.n false .u .e) .e))) (.n false .e (.n false .u .e))) | .d5 => (.n false (.n false .e (.n false (.n true .e (.n false .e .u)) (.n false (.n false .e .u) (.n false .u .e)))) (.n true (.n false (.n false .e (.n false .e .u)) (.n false (.n false .e .u) (.n false .u .e))) (.n false .e .u))) | .d6 => (.n false (.n false (.n false .e .u) (.n false .u .e)) (.n true (.n false (.n false .e (.n false .e .u)) (.n false (.n false .e .u) (.n false .u .e))) .e)) | .d7 => (.n false .e (.n false (.n false .u .e) .e)) | .d8 => (.n false (.n false (.n false (.n true .e (.n false .e .u)) .e) .e) (.n false (.n false (.n false (.n false .e .u) .e) .e) .e)) | .d9 => (.n false (.n false .e (.n false .e (.n false .e (.n false .e .u)))) (.n false .e (.n false .u (.n false (.n false .e .u) .e)))) | .d10 => (.n false (.n false (.n false (.n true .e (.n false .e .u)) (.n false (.n false .e .u) (.n false .u .e))) (.n false .e .u)) (.n false (.n false (.n false (.n false .e .u) (.n false .u .e)) .e) .e)) | .d11 => (.n false (.n false .e (.n false .u .e)) (.n true (.n false .u .e) .e)) | .d12 => (.n false (.n true (.n false .u .e) (.n false (.n false (.n false .e .u) .e) (.n false (.n false .u .e) .e))) (.n false (.n false (.n false (.n false .e .u) .e) (.n true (.n false .u .e) .e)) .e)) | .d13 => (.n false (.n false (.n false (.n false .e (.n false .e .u)) .e) (.n false (.n false (.n false .e .u) .e) .u)) .e) | .d14 => (.n false .e (.n false (.n false .u .e) (.n false (.n false (.n false .e .u) .e) .e))) | .d15 => (.n false (.n false (.n false (.n true .e (.n false .e .u)) .e) (.n false .e .u)) (.n false (.n false (.n false (.n false .e .u) .e) .e) (.n false (.n false (.n false .u .e) .e) .e)))
  | .d6 => match l with | .d0 => (.n false .e (.n false .e (.n false .u (.n false (.n false .e .u) .e)))) | .d1 => (.n false (.n false (.n false .e (.n false .e (.n false .e .u))) (.n false (.n false .e (.n false .e .u)) (.n false .e (.n false .u .e)))) (.n false .e (.n false .e .u))) | .d2 => (.n false .e (.n false .e (.n false .e (.n false (.n false .u .e) .e)))) | .d3 => (.n false (.n false (.n false .e .u) (.n false .u .e)) (.n false (.n false (.n false .e (.n false .e .u)) (.n false (.n false .e .u) .e)) .e)) | .d4 => (.n false (.n false .e (.n false .e (.n false (.n false .e .u) (.n false .u .e)))) (.n false .e (.n false .e .u))) | .d5 => (.n false .e (.n false (.n false .e .u) (.n false .u .e))) | .d6 => (.n false .e (.n false (.n false .u .e) (.n false .e (.n false (.n false .u .e) .e)))) | .d7 => (.n false (.n false .e (.n false .e (.n false .e (.n false .e .u)))) (.n false .e (.n false .u (.n false (.n false .e .u) (.n false .u .e))))) | .d8 => (.n false (.n false .e (.n false (.n false .e (.n false .e .u)) (.n false (.n false .e .u) (.n false .u .e)))) (.n false .e (.n false .e .u))) | .d9 => (.n false (.n false .e (.n false .u .e)) (.n true (.n false .e (.n false .e (.n false .u .e))) .e)) | .d10 => (.n false .e (.n false (.n false .u (.n false .e (.n false .u .e))) (.n false (.n false .e (.n false .u .e)) (.n false (.n false .u .e) .e)))) | .d11 => (.n false (.n false (.n false .e (.n false .e (.n false .e .u))) (.n false .e (.n false .e (.n false .u .e)))) (.n false (.n false (.n false .e (.n false .e .u)) .e) (.n false .e .u))) | .d12 => (.n false (.n false (.n false (.n false .e (.n false .e .u)) .e) .e) .e) | .d13 => (.n false (.n false (.n false (.n true .e (.n false .e .u)) .e) (.n false (.n false (.n false .e .u) .e) .u)) (.n false (.n false (.n false (.n false .e .u) .e) (.n false (.n false .u .e) .e)) .e)) | .d14 => (.n false (.n false (.n false .e .u) .e) .e) | .d15 => (.n false .e (.n false (.n false .e (.n false .e (.n false .e .u))) (.n false .u (.n false .e (.n false .u .e)))))
  | .d7 => match l with | .d0 => (.n false (.n false .e (.n false .e (.n false .e (.n false .u .e)))) (.n false (.n false .u (.n false .e (.n false .u .e))) (.n false .e (.n true (.n false .u .e) .e)))) | .d1 => (.n false .u (.n false .e (.n false .e (.n false .e (.n false .u .e))))) | .d2 => (.n false (.n false (.n false (.n false .e (.n false .e .u)) (.n false (.n false .e .u) .e)) (.n false .e .u)) .e) | .d3 => (.n false .u (.n false (.n false .e .u) .e)) | .d4 => (.n false (.n false .e (.n false .e .u)) .e) | .d5 => (.n false (.n false (.n false .e (.n false .e (.n false .e (.n false .u .e)))) (.n false .e (.n false .e .u))) .e) | .d6 => (.n true (.n false (.n false .e (.n false .e .u)) (.n false (.n false .e .u) (.n false .u .e))) (.n false .e .u)) | .d7 => (.n true (.n false (.n false .e (.n false .e (.n false .e (.n false .e .u)))) (.n false (.n false .e (.n true .e (.n false .e .u))) (.n false (.n true .e (.n false .e .u)) (.n false (.n false .e .u) .e)))) (.n false (.n false .e (.n false .e (.n false (.n false .e .u) .e))) (.n true .e (.n false .e .u)))) | .d8 => (.n false (.n false (.n false .e (.n false .e (.n false (.n false .e .u) .e))) (.n true (.n false .e (.n false (.n false .e .u) (.n false .u .e))) (.n false .e .u))) (.n false (.n true .e (.n false .e .u)) (.n false (.n false .e .u) .e))) | .d9 => (.n false (.n false (.n false (.n false .e .u) (.n false .u .e)) (.n true (.n false .u (.n false (.n false .e .u) .e)) (.n false (.n false (.n false .e .u) .e) .e))) (.n false (.n true (.n false .e (.n false (.n false .e .u) .e)) (.n false (.n false (.n false .e .u) (.n false .u .e)) (.n true (.n false .u .e) .e))) (.n false (.n false .e .u) .e))) | .d10 => (.n true (.n false (.n true .e (.n false .e .u)) (.n false (.n false .e .u) (.n false .u .e))) (.n false (.n false (.n false .e (.n true .e (.n false .e .u))) (.n false (.n true .e (.n false .e .u)) (.n false (.n false .e .u) (.n false .u .e)))) (.n true (.n false (.n false .e (.n false .e .u)) (.n false (.n false .e .u) (.n false .u .e))) .e))) | .d11 => (.n true (.n false (.n true .e (.n false .e .u)) (.n false (.n false .e (.n true .e (.n false .e .u))) (.n false (.n true .e (.n false .e .u)) (.n false (.n false .e .u) (.n false .u .e))))) (.n false (.n false (.n false .e (.n true .e (.n false .e .u))) (.n false (.n true .e (.n false .e .u)) .e)) (.n true (.n false (.n false .e (.n false .e .u)) (.n false (.n false .e .u) (.n false .u .e))) (.n false .e .u)))) | .d12 => (.n true (.n false .u (.n false (.n false .e .u) (.n false .u .e))) (.n false (.n false (.n false .e .u) (.n false .u .e)) (.n true (.n false .u .e) .e))) | .d13 => (.n false (.n false .u .e) (.n false (.n false (.n false .e .u) .e) (.n false (.n false (.n false .e (.n false .e .u)) .e) .e))) | .d14 => (.n true (.n false .u .e) (.n false (.n false (.n false .e .u) (.n false .u .e)) (.n false (.n false .u (.n false (.n false .e .u) (.n false .u .e))) (.n false (.n false .e (.n false .u .e)) (.n false (.n false .u .e) .e))))) | .d15 => (.n false (.n false (.n false (.n false .e (.n false .e (.n false .e .u))) .e) .e) .e)
  | .d8 => match l with | .d0 => (.n false (.n false (.n false .e (.n false .e (.n false .e (.n false .e .u)))) (.n false .e (.n false .e (.n false (.n false .e .u) .e)))) (.n false .e (.n true .e (.n false .e .u)))) | .d1 => (.n false (.n false (.n false .e (.n false .u .e)) (.n true (.n false .u (.n false .e (.n false .u .e))) (.n false (.n false .e (.n false .u .e)) .e))) (.n false (.n true (.n false .e (.n false .e (.n false .u .e))) (.n false (.n false .e (.n false .u .e)) (.n true (.n false .u .e) .e))) (.n false (.n false .e .u) (.n false .u .e)))) | .d2 => (.n false (.n false .e (.n false (.n false .u .e) .e)) (.n false (.n true (.n false .u .e) .e) (.n false (.n false .e (.n false (.n false .u .e) .e)) (.n false (.n false (.n false .u .e) .e) .e)))) | .d3 => (.n false (.n false .e (.n true (.n false .e (.n false (.n false .e .u) .e)) (.n false (.n false (.n false .e .u) (.n false .u .e)) .e))) (.n false (.n true .e (.n false .e .u)) (.n false (.n false .e .u) .e))) | .d4 => (.n false (.n false (.n false .e (.n false .e .u)) .e) (.n false (.n false (.n false .e (.n false .e (.n false .e .u))) .e) .e)) | .d5 => (.n false (.n false (.n false .e (.n false (.n false .e (.n false .e .u)) .e)) (.n true (.n false (.n false .e (.n false .e .u)) (.n false (.n false .e .u) .e)) (.n false .e .u))) (.n false (.n false .e (.n false .e .u)) .e)) | .d6 => (.n true (.n false .u (.n false .e (.n false .u .e))) (.n false (.n false .e (.n false .u (.n false (.n false .e .u) (.n false .u .e)))) (.n true (.n false .u .e) (.n false (.n false .e (.n false .u .e)) .e)))) | .d7 => (.n false (.n false (.n false (.n false .e .u) .e) .e) (.n false (.n false (.n false (.n true .e (.n false .e .u)) .e) .e) (.n false (.n false (.n false (.n false .e .u) .e) .e) .e))) | .d8 => (.n false (.n false .e (.n true (.n false (.n false .e (.n false .e .u)) .e) (.n false (.n false (.n false .e .u) .e) .e))) (.n false (.n false .e (.n false .e .u)) .e)) | .d9 => (.n false (.n false .e (.n true .e (.n false .e .u))) (.n false (.n true .e (.n false .e .u)) (.n false (.n false .e .u) .e))) | .d10 => (.n false .e (.n false (.n true .e (.n false .e .u)) (.n false (.n false .e .u) (.n false .u .e)))) | .d11 => (.n false (.n false (.n true .e (.n false .e .u)) .e) (.n false (.n false (.n false .e .u) .e) .e)) | .d12 => (.n false (.n false .e (.n false .e (.n false .u .e))) (.n false .e .u)) | .d13 => (.n false (.n false .e (.n true .e (.n false .e .u))) (.n false (.n false .e (.n false .e .u)) .e)) | .d14 => (.n true (.n false .u (.n false .e (.n false .e (.n false .e (.n false .u .e))))) (.n false .e (.n false (.n false .u .e) (.n false .e (.n true (.n false .u .e) .e))))) | .d15 => (.n true .e (.n false .e .u))
  | .d9 => match l with | .d0 => (.n false (.n false (.n false (.n false .e .u) .e) .u) (.n false (.n false (.n false .u .e) .e) (.n false (.n false (.n false (.n false .e .u) .e) .e) (.n false (.n false (.n false .u .e) .e) .e)))) | .d1 => (.n false (.n false .e (.n false (.n false .e (.n false .e (.n false .e .u))) (.n false .u (.n false .e (.n false .u .e))))) (.n false (.n false .e (.n false .e (.n false .e (.n false .u .e)))) (.n true .e (.n false .e .u)))) | .d2 => (.n false (.n false .e (.n true .e (.n false .e .u))) (.n false (.n true .e (.n false .e .u)) (.n false (.n false .e .u) (.n false .u .e)))) | .d3 => (.n true (.n false .u (.n false .e (.n false .e (.n false (.n false .e .u) (.n false .u .e))))) (.n false (.n false (.n false .e .u) (.n false .u .e)) (.n true (.n false .u .e) (.n false (.n false (.n false .e .u) (.n false .u .e)) .u)))) | .d4 => (.n false (.n false .e (.n false (.n false .e .u) (.n false .u .e))) (.n false .e .u)) | .d5 => (.n false (.n false (.n false (.n false .e .u) (.n false .u .e)) .u) (.n false (.n false (.n false .u (.n false (.n false .e .u) .e)) .e) (.n false (.n false (.n false (.n false .e .u) (.n false .u .e)) .e) .e))) | .d6 => (.n true (.n false (.n true .e (.n false .e .u)) (.n false (.n false .e .u) .e)) (.n false (.n false (.n false .e .u) (.n false .u .e)) (.n true (.n false .u .e) .e))) | .d7 => (.n false (.n false (.n false (.n false .e .u) (.n false (.n true .e (.n false .e .u)) .e)) (.n true .e (.n false .e .u))) (.n false (.n false (.n false (.n false .e (.n false .e .u)) (.n false (.n false .e .u) .e)) (.n false .e .u)) .e)) | .d8 => (.n false (.n false .e (.n false .e (.n false .e (.n false (.n false .u .e) .e)))) (.n false .e (.n false .e (.n false .u .e)))) | .d9 => (.n false (.n false .e .u) (.n false .u .e)) | .d10 => (.n false (.n false (.n false (.n false .e (.n true .e (.n false .e .u))) .e) (.n false .e (.n false .e .u))) (.n false (.n false (.n false (.n false .e (.n false .e .u)) .e) .e) .e)) | .d11 => (.n false (.n false .e .u) .e) | .d12 => (.n false .e (.n false .u (.n false (.n false .e .u) .e))) | .d13 => (.n false (.n false .e (.n false .e (.n false .u .e))) (.n false .e .u)) | .d14 => (.n false .e (.n false .e (.n false .e (.n false .e (.n false (.n false .u .e) .e))))) | .d15 => (.n false (.n false .e (.n false .e (.n false (.n false (.n false .e .u) .e) (.n false (.n false .u .e) .e)))) (.n false .u (.n false (.n false .e .u) .e)))
  | .d10 => match l with | .d0 => (.n true (.n false .e (.n false (.n false .e .u) .e)) (.n false .e .u)) | .d1 => (.n true (.n false .u .e) (.n false (.n false (.n false .e .u) (.n false .u .e)) (.n false (.n false (.n false .e (.n false .e .u)) (.n false .e (.n false .u .e))) .e))) | .d2 => (.n true (.n false .e (.n false (.n false .e .u) (.n false .u .e))) (.n false .e .u)) | .d3 => (.n false (.n false .e (.n false (.n false .e (.n false .e (.n false .u .e))) (.n false (.n false .e (.n false .u .e)) .e))) (.n false (.n true .e (.n false .e .u)) (.n false (.n false .e .u) (.n false .u .e)))) | .d4 => (.n false (.n false .e (.n false (.n false .u .e) .e)) (.n false (.n true (.n false .u .e) (.n false .e (.n false (.n false .u .e) .e))) (.n false (.n false .e (.n false (.n false .u .e) .e)) .e))) | .d5 => (.n false .e (.n false .u .e)) | .d6 => (.n false .e (.n false (.n false (.n false .u .e) .e) (.n false .e (.n false (.n false (.n false .u .e) .e) .e)))) | .d7 => (.n false .e (.n false .e (.n false (.n false .u .e) (.n false (.n false .e (.n false .u .e)) (.n false (.n false .u .e) .e))))) | .d8 => (.n false (.n false (.n false (.n false .e (.n false .e (.n false .e .u))) (.n false (.n false .e (.n false .e .u)) .e)) (.n false .e (.n false .e .u))) .e) | .d9 => (.n false (.n false .e (.n false (.n false .u .e) (.n false .e (.n false (.n false .u .e) .e)))) (.n false (.n true .e (.n false .e (.n false (.n false .u .e) .e))) (.n false .e (.n false .u .e)))) | .d10 => .u | .d11 => (.n false (.n false (.n false .e (.n false .u .e)) .u) (.n false (.n true (.n false .u .e) .e) (.n false (.n false (.n false .e (.n false .u .e)) .e) (.n false (.n false (.n false .u .e) .e) .e)))) | .d12 => (.n false (.n false .e (.n false .e (.n false .u .e))) (.n false (.n false (.n false .e (.n false .e (.n false .e .u))) (.n false .e (.n false .e (.n false .u .e)))) .u)) | .d13 => (.n false (.n false (.n false .e (.n false .u .e)) (.n true (.n false .u .e) .e)) (.n false (.n true (.n false .u .e) (.n false (.n false .e (.n false .u .e)) .e)) (.n false (.n false (.n false .e (.n false .u .e)) (.n false (.n false .u .e) .e)) .e))) | .d14 => (.n false (.n false .e .u) (.n false (.n false .e (.n false .e .u)) .e)) | .d15 => (.n false (.n false .e (.n false .e (.n false .e .u))) .e)
  | .d11 => match l with | .d0 => (.n false (.n false (.n false .e (.n false .e (.n false .e (.n false .e .u)))) (.n false .e (.n false .e (.n false .e (.n false .u .e))))) (.n false .e (.n false .e (.n false .e .u)))) | .d1 => (.n false (.n false .u .e) (.n false (.n false (.n false .e .u) (.n false .u .e)) (.n false (.n false (.n false .e (.n false .e .u)) (.n false (.n false .e .u) .e)) .e))) | .d2 => (.n false .e (.n false .u .e)) | .d3 => (.n false (.n false .u .e) (.n false (.n false (.n false .e .u) (.n false .u .e)) (.n false (.n false .u (.n false (.n false .e .u) .e)) (.n false (.n false (.n false .e .u) .e) .e)))) | .d4 => (.n false (.n false (.n false .e (.n false .u .e)) .u) (.n false (.n false (.n false .u (.n false .e (.n false .u .e))) .e) (.n false (.n false (.n false .e (.n false .u .e)) .e) .e))) | .d5 => (.n false (.n false .u (.n false .e (.n false .u .e))) (.n false (.n false (.n false .e .u) (.n false .e (.n false (.n false .e .u) .e))) (.n false (.n false .u .e) (.n false (.n false (.n false .e .u) .e) .e)))) | .d6 => (.n false (.n false (.n false .e (.n false .e (.n false .e (.n false .u .e)))) (.n false (.n false .e (.n false .e (.n false .u .e))) (.n false .e .u))) (.n false (.n true .e (.n false .e .u)) (.n false .e (.n false .u .e)))) | .d7 => (.n false .e (.n false .e (.n false .e (.n false .u .e)))) | .d8 => (.n false (.n false (.n false (.n false .e .u) (.n false .u (.n false (.n false .e .u) .e))) (.n true .e (.n false .e .u))) (.n false (.n true (.n false .e (.n false (.n false .e .u) (.n false .u .e))) .e) (.n false (.n false .e .u) .e))) | .d9 => (.n false (.n false .e (.n false .e (.n false .e .u))) (.n false .e (.n false .e (.n false .u .e)))) | .d10 => (.n false (.n false (.n false .e (.n false (.n false .e (.n false .e .u)) (.n false (.n false .e .u) .e))) (.n false .e (.n false .e .u))) .e) | .d11 => (.n false (.n false (.n false .e (.n false .u (.n false .e (.n false .u .e)))) (.n true .e (.n false .e .u))) (.n false (.n true (.n false .e (.n false .e (.n false .u .e))) .e) (.n false (.n false .e .u) (.n false .u .e)))) | .d12 => (.n false (.n false .e (.n false .e (.n false (.n false .e (.n false .u .e)) (.n false (.n false .u .e) .e)))) (.n false .u (.n false (.n false .e .u) (.n false .u .e)))) | .d13 => (.n false (.n false (.n false .e (.n false .e (.n false (.n false .e .u) (.n false .u .e)))) (.n false .e (.n false .e .u))) .e) | .d14 => (.n false .e (.n false .e (.n false (.n false .u .e) (.n false (.n false (.n false .e .u) .e) .e)))) | .d15 => (.n false (.n false (.n false (.n false .e (.n false .e (.n false .e .u))) .e) (.n false (.n false (.n false .e (.n false .e .u)) .e) (.n false .e .u))) .e)
  | .d12 => match l with | .d0 => (.n false (.n false (.n false (.n false .e .u) .e) (.n true (.n false (.n true .e (.n false .e .u)) .e) .e)) (.n false (.n false (.n false (.n false .e (.n false .e .u)) .e) (.n false (.n false (.n false .e .u) .e) .u)) .e)) | .d1 => (.n false (.n false (.n false (.n false .e .u) .e) (.n true (.n false .u .e) .e)) (.n false (.n false (.n false .u .e) (.n false (.n false (.n false .e .u) .e) .e)) (.n false (.n false (.n false (.n false .e .u) .e) (.n false (.n false .u .e) .e)) .e))) | .d2 => (.n false .e (.n false .e (.n false (.n false .u .e) (.n false (.n false (.n false .e .u) (.n false .u .e)) .e)))) | .d3 => (.n true (.n false .u .e) (.n false (.n false .e (.n false .e (.n false .e (.n false .u .e)))) (.n false (.n false .u .e) (.n false .e (.n false (.n false .u .e) .e))))) | .d4 => (.n false (.n true (.n false .e (.n false .e (.n false .e (.n false (.n false .e .u) .e)))) (.n false .e (.n false .e (.n false .e .u)))) (.n false (.n false .e .u) (.n false .u (.n false (.n false .e .u) .e)))) | .d5 => (.n false (.n true (.n false .u .e) .e) (.n false .e (.n false (.n false (.n false .u .e) .e) (.n false .e (.n false (.n false (.n false .u .e) .e) .e))))) | .d6 => (.n false (.n false (.n false .e .u) (.n false (.n true .e (.n false .e .u)) (.n false (.n false .e .u) .e))) (.n true (.n false (.n true .e (.n false .e .u)) (.n false (.n false .e .u) .e)) (.n false (.n false (.n false .e .u) .e) .u))) | .d7 => (.n false (.n false .e (.n false .e .u)) .e) | .d8 => (.n false (.n false (.n false (.n false .e (.n false .e .u)) .e) (.n false (.n false (.n false .e .u) .e) .u)) (.n false (.n false .e (.n false (.n false (.n false .e (.n false .e .u)) .e) .e)) .e)) | .d9 => (.n false (.n false (.n false .e .u) (.n false (.n true .e (.n false .e .u)) (.n false (.n false .e .u) .e))) (.n true (.n false (.n false .e (.n false .e .u)) (.n false (.n false .e .u) (.n false .u .e))) (.n false .e .u))) | .d10 => (.n false (.n false (.n false .u .e) .e) (.n false (.n false (.n false (.n false .e .u) .e) .e) (.n false (.n false (.n false .u .e) .e) (.n false (.n false (.n false (.n false .e .u) .e) .e) .e)))) | .d11 => (.n false (.n true (.n false .e (.n false .e (.n false .u .e))) (.n false (.n false .e (.n false .u (.n false (.n false .e .u) .e))) .u)) (.n false (.n false .e (.n true (.n false .e (.n false .e (.n false .u .e))) (.n false .e .u))) (.n false .u (.n false (.n false .e .u) .e)))) | .d12 => (.n false (.n true .e (.n false .e .u)) (.n false (.n false .e .u) (.n false .u .e))) | .d13 => (.n false .e (.n false (.n false .u .e) (.n false .e (.n false (.n false .u .e) .e)))) | .d14 => (.n false (.n false (.n false .e (.n false .e (.n false .e .u))) (.n false (.n false .e (.n false .e .u)) .e)) (.n true .e (.n false .e .u))) | .d15 => (.n false (.n true (.n false .e (.n false .e (.n false (.n false .e (.n false .e .u)) .e))) (.n false .e (.n true .e (.n false .e .u)))) (.n false (.n false .e .u) (.n false (.n false .e (.n false .e .u)) .e)))
  | .d13 => match l with | .d0 => (.n false (.n false .e (.n false .e (.n false .e (.n false .e (.n false (.n false .u .e) .e))))) (.n false .e (.n false .e (.n false .e (.n false .u .e))))) | .d1 => (.n false (.n false (.n false .e .u) (.n false .u .e)) (.n true (.n false (.n true .e (.n false .e .u)) (.n false (.n false .e .u) .e)) (.n false (.n false (.n false .e .u) .e) .e))) | .d2 => (.n false (.n false (.n false .e (.n false (.n false .e .u) (.n false .u .e))) (.n false .e .u)) (.n false (.n false (.n false .e (.n false .e (.n false (.n false .e .u) .e))) .e) .e)) | .d3 => (.n false .e .u) | .d4 => (.n false (.n false (.n false .e (.n false .e (.n false .e .u))) .e) .e) | .d5 => (.n false (.n false .e (.n false .u .e)) (.n true (.n false (.n true .e (.n false .e .u)) (.n false (.n false .e .u) (.n false .u .e))) (.n false (.n false .e (.n false .u .e)) .e))) | .d6 => (.n false .e .u) | .d7 => (.n false (.n false .e (.n false .e (.n false (.n false .e .u) (.n false .u .e)))) (.n true .e (.n false .e .u))) | .d8 => (.n false (.n false (.n false (.n true .e (.n false .e .u)) .e) (.n false .e .u)) (.n false (.n false (.n false (.n false .e .u) .e) .e) (.n false (.n false (.n false (.n false .e (.n false .e .u)) .e) .e) .e))) | .d9 => (.n false (.n true .e (.n false (.n false (.n false .e .u) .e) (.n false (.n false .u .e) .e))) (.n false (.n false .e (.n true .e (.n false (.n false (.n false .e .u) .e) .e))) .e)) | .d10 => (.n false .e (.n false (.n false .u .e) (.n false (.n false (.n false .e .u) .e) .e))) | .d11 => (.n false (.n false .e (.n false .e .u)) .e) | .d12 => (.n false (.n true .e (.n false .e .u)) (.n false (.n false .e .u) (.n false .u .e))) | .d13 => (.n false (.n false (.n false (.n false .e (.n false .e .u)) .e) .e) (.n false (.n false (.n false (.n false .e (.n false .e (.n false .e .u))) .e) .e) .e)) | .d14 => (.n false (.n false .e (.n false .e (.n false .e (.n false (.n false .e (.n false .u .e)) .e)))) (.n false .e (.n false .u (.n false (.n false .e .u) (.n false .u .e))))) | .d15 => (.n false (.n false (.n false .e (.n false .e (.n false .e .u))) (.n false .e (.n false .e (.n false .u .e)))) (.n false .e (.n false .e .u)))
  | .d14 => match l with | .d0 => (.n false (.n true (.n false .e (.n false (.n false .e .u) .e)) (.n false (.n false (.n false .e .u) (.n false (.n true .e (.n false .e .u)) .e)) .u)) (.n false (.n false .e (.n true (.n false .e (.n false (.n false .e .u) .e)) (.n false .e .u))) (.n false (.n false .e (.n false .e .u)) .e))) | .d1 => (.n false (.n false .e (.n false .u .e)) (.n true (.n false .u .e) (.n false (.n false .e (.n false .u .e)) (.n false (.n false .u .e) .e)))) | .d2 => (.n false (.n true (.n false .u (.n false (.n false .e .u) .e)) (.n false .e .u)) (.n false (.n false (.n false (.n false .e .u) (.n false .u .e)) .u) (.n false (.n false (.n false .e (.n false (.n false .e .u) .e)) .e) .e))) | .d3 => (.n false (.n false (.n false .e (.n false (.n false .e (.n false .e (.n false .e .u))) .e)) (.n false .e (.n true .e (.n false .e .u)))) (.n false (.n false .e (.n false .e (.n false .e .u))) .e)) | .d4 => (.n false .e (.n false .e (.n false .e (.n false (.n false .u .e) .e)))) | .d5 => (.n false .e (.n false (.n false .u .e) (.n false (.n false .e (.n false .u .e)) (.n false (.n false .u .e) .e)))) | .d6 => (.n false (.n false .e (.n false (.n false (.n false .e (.n false .e (.n false .e .u))) .e) .u)) (.n false (.n false .e (.n false .e (.n false .e .u))) .e)) | .d7 => (.n false (.n false (.n false .e (.n false .e (.n false .e .u))) (.n false (.n false .e (.n false .e .u)) (.n false (.n false .e .u) .e))) (.n true .e (.n false .e .u))) | .d8 => (.n false (.n false (.n false .e (.n true .e (.n false .e .u))) .e) (.n true (.n false (.n false .e (.n false .e .u)) .e) (.n false .e .u))) | .d9 => (.n false (.n false .e (.n false .u (.n false (.n false .e .u) (.n false .u .e)))) (.n true (.n false .u .e) (.n false (.n false .e (.n false .u .e)) .u))) | .d10 => (.n false (.n true .e (.n false .e (.n false (.n false .e (.n false .e (.n false .u .e))) .e))) (.n false .e (.n false (.n true .e (.n false .e .u)) (.n false .e (.n false .u .e))))) | .d11 => (.n false (.n true (.n false .u .e) (.n false (.n false (.n false .e .u) .e) .e)) (.n false (.n false (.n false (.n false .e .u) .e) (.n true (.n false .u .e) .e)) (.n false (.n false .e (.n false (.n false (.n false .e .u) .e) .e)) .e))) | .d12 => (.n false (.n false (.n false .e .u) .e) (.n false (.n false (.n false .e (.n false .e .u)) .e) .e)) | .d13 => (.n false (.n false .e (.n false .e (.n false .e (.n false (.n false (.n false .e .u) .e) .e)))) (.n false .e (.n false .u (.n false (.n false .e .u) .e)))) | .d14 => (.n false (.n false .e (.n false .e (.n false .e (.n false .u .e)))) (.n false .e (.n false .e .u))) | .d15 => (.n false (.n false .e (.n false .u .e)) .u)
  | .d15 => match l with | .d0 => (.n false (.n true (.n false .u .e) (.n false (.n false .e (.n false .u .e)) (.n false (.n false .u .e) .e))) (.n false (.n false (.n false .e (.n false .u .e)) (.n true (.n false .u .e) .e)) (.n false (.n true .e (.n false (.n false .e (.n false .u .e)) (.n false (.n false .u .e) .e))) .e))) | .d1 => (.n false (.n false .e (.n false (.n true .e (.n false .e .u)) (.n false .e (.n false .u .e)))) (.n true (.n false .e (.n false .e (.n false .u .e))) (.n false .e .u))) | .d2 => (.n false (.n false .e (.n false .e (.n false .e (.n false .u .e)))) (.n false (.n false .u .e) (.n false .e (.n true (.n false .u .e) .e)))) | .d3 => (.n false (.n true .e (.n false (.n false .e (.n false .u .e)) (.n false (.n false .u (.n false (.n false .e .u) .e)) .e))) (.n false (.n false .e (.n true .e (.n false (.n false .e (.n false .u .e)) .e))) (.n false (.n true .e (.n false .e .u)) (.n false (.n false .e .u) .e)))) | .d4 => (.n false (.n true (.n false .u (.n false .e (.n false .u .e))) (.n false .e .u)) (.n false (.n false (.n false .e (.n false .u .e)) .e) (.n false (.n true (.n false .e (.n false .e (.n false .u .e))) .e) .e))) | .d5 => (.n false (.n false (.n false .e .u) .e) (.n false (.n false (.n true .e (.n false .e .u)) .e) (.n false (.n false (.n false .e .u) .e) .e))) | .d6 => (.n false (.n true (.n false .u .e) .e) (.n false (.n false .e (.n false (.n false .u .e) .e)) (.n false (.n false (.n false .u .e) .e) (.n false (.n false .e (.n false (.n false .u .e) .e)) .e)))) | .d7 => (.n false (.n true .e (.n false .e .u)) (.n false (.n false .e .u) .e)) | .d8 => (.n false (.n true .e (.n false (.n false .e (.n false .e (.n false .e (.n false .u .e)))) .e)) (.n false (.n false .e (.n false .e (.n false .e .u))) (.n false .u (.n false .e (.n false .u .e))))) | .d9 => (.n false (.n false .e (.n false .u .e)) (.n true (.n false .u (.n false .e (.n false .u .e))) (.n false (.n false .e (.n false .u .e)) .e))) | .d10 => (.n false (.n true .e (.n false .e (.n false (.n false (.n false .e (.n false .e .u)) .e) .e))) (.n false (.n false .e .u) (.n false (.n false .e (.n false .e .u)) .e))) | .d11 => (.n false (.n false (.n false (.n false .e (.n false .e (.n false .e (.n false .e .u)))) .e) (.n false .e (.n false .e (.n false .e .u)))) .e) | .d12 => (.n false .e (.n false (.n false .u (.n false .e (.n false .u .e))) (.n false .e (.n false (.n false .u .e) .e)))) | .d13 => (.n false (.n false (.n false .e (.n false .e (.n false .u .e))) (.n false .e .u)) (.n false (.n false (.n false .e (.n false .e (.n false .e (.n false .u .e)))) .e) .e)) | .d14 => (.n false (.n false .e (.n false .u (.n false .e (.n false .u .e)))) (.n true (.n false .e (.n false .e (.n false .u .e))) (.n false .e .u))) | .d15 => (.n false .e (.n false (.n false .u .e) (.n false (.n false (.n false .e .u) (.n false .u .e)) .e)))
  | .d16 => match l with | .d0 => (.n false (.n true (.n false .u .e) .e) (.n false (.n false (.n false .e (.n false .u .e)) .e) (.n false (.n false (.n false .u .e) .e) (.n false (.n false (.n false .e (.n false .u .e)) .e) .e)))) | .d1 => (.n false (.n false (.n false .e .u) (.n false .u .e)) (.n true (.n false .u (.n false (.n false .e .u) .e)) (.n false (.n false (.n false .e .u) (.n false .u .e)) .e))) | .d2 => (.n false (.n true (.n false .e (.n false .e (.n false .e (.n false .e (.n false .u .e))))) (.n false .e (.n false .e (.n false .e .u)))) (.n false .e (.n false .u (.n false .e (.n false .u .e))))) | .d3 => (.n false (.n false .e (.n false (.n false .e (.n false .e .u)) (.n false (.n false .e .u) .e))) (.n true .e (.n false .e .u))) | .d4 => (.n false (.n true .e (.n false .e .u)) (.n false (.n false .e .u) .e)) | .d5 => (.n false (.n false .e (.n false .e (.n false (.n false .u .e) .e))) (.n false (.n false .e (.n false .e (.n false .e (.n false (.n false .u .e) .e)))) (.n false .u .e))) | .d6 => (.n false (.n false (.n false (.n false .e (.n false .e .u)) (.n false (.n false .e .u) .e)) (.n false .e .u)) (.n false (.n false (.n false .e (.n false (.n false .e (.n false .e .u)) .e)) .e) .e)) | .d7 => (.n false (.n false (.n false .e .u) .e) (.n true (.n false .u .e) (.n false (.n false (.n false .e .u) .e) (.n false (.n false .u .e) .e)))) | .d8 => (.n true (.n false .u (.n false (.n false .e .u) (.n false .u .e))) (.n false (.n false (.n false .e .u) (.n false .u .e)) (.n true (.n false .u .e) .e))) | .d9 => (.n false (.n false .e (.n false .e (.n false .e (.n false (.n false .u .e) .e)))) (.n false .e (.n false .e (.n false .u .e)))) | .d10 => (.n false (.n false (.n false (.n false .e .u) .e) .u) (.n false (.n false (.n false .u .e) .e) (.n false (.n false (.n false (.n false .e .u) .e) .e) .e))) | .d11 => (.n false (.n false .e (.n false (.n false .u .e) .e)) (.n false (.n true (.n false .u .e) .e) (.n false (.n false .e (.n false (.n false .u .e) .e)) .e))) | .d12 => (.n false (.n false (.n false .e (.n false .u .e)) (.n true (.n false .u (.n false (.n false .e .u) .e)) .e)) (.n false (.n true .e (.n false (.n false .e (.n false .u .e)) .u)) (.n false (.n false .e .u) .e))) | .d13 => (.n true (.n false .u .e) (.n false (.n false .e (.n false .u .e)) (.n false (.n false .u .e) (.n false (.n false .e (.n false .u .e)) .e)))) | .d14 => (.n false (.n false (.n false (.n false .e (.n false .e (.n false .e .u))) .e) (.n false .e (.n false .e .u))) .e) | .d15 => (.n true (.n false .u .e) (.n false .e (.n false (.n false .u .e) (.n false .e (.n false (.n false .u .e) .e)))))
  | .d17 => match l with | .d0 => (.n false .e (.n false .u (.n false .e (.n false .u .e)))) | .d1 => (.n true (.n false .u .e) (.n false (.n false (.n false .e .u) (.n false .u .e)) (.n false (.n false .u .e) .e))) | .d2 => (.n false (.n false .e (.n false .e (.n false .e .u))) .e) | .d3 => (.n true (.n false (.n false .e (.n false .e .u)) (.n false (.n false .e .u) (.n false .u .e))) (.n false .e .u)) | .d4 => (.n false (.n false (.n false .e (.n false .u .e)) .u) (.n false (.n false (.n false .e (.n false .e (.n false .u .e))) .e) .e)) | .d5 => (.n true (.n false .u (.n false (.n false .e .u) (.n false .u .e))) (.n false (.n false (.n false .e .u) (.n false .u .e)) (.n true (.n false .e (.n false (.n false .e .u) (.n false .u .e))) .e))) | .d6 => (.n false (.n false .e .u) .e) | .d7 => (.n false (.n false .e (.n false (.n false .e (.n false .e (.n false .u .e))) .e)) (.n false (.n true .e (.n false .e .u)) (.n false .e (.n false .u .e)))) | .d8 => (.n false (.n false (.n false (.n false .e .u) (.n false .u .e)) .u) (.n false (.n false (.n false .e (.n false (.n false .e .u) .e)) .e) .e)) | .d9 => (.n true (.n false .e (.n false .e (.n false (.n false .e (.n false .e .u)) .e))) (.n false .e (.n true .e (.n false .e .u)))) | .d10 => (.n false .e (.n false (.n false (.n false .u .e) .e) (.n false .e (.n false (.n false (.n false .u .e) .e) .e)))) | .d11 => (.n false (.n false .e (.n true .e (.n false .e .u))) (.n false (.n false .e (.n false .e .u)) .e)) | .d12 => .u | .d13 => (.n false (.n false .e (.n false .e (.n false (.n false .e (.n false .u .e)) .e))) (.n false .u (.n false (.n false .e .u) (.n false .u .e)))) | .d14 => (.n false .e (.n false .u .e)) | .d15 => (.n false (.n false .e .u) (.n false .u (.n false (.n false .e .u) (.n false .u .e))))
  | .d18 => match l with | .d0 => (.n true .e (.n false .e .u)) | .d1 => (.n false (.n false (.n false (.n false .e .u) .e) (.n true (.n false .u .e) .e)) (.n false (.n false .e (.n false (.n false (.n false .e .u) .e) .e)) .e)) | .d2 => (.n false (.n false .u .e) (.n false (.n false (.n false .e .u) .e) .e)) | .d3 => (.n false (.n false (.n false .e (.n false .u .e)) .u) (.n false (.n true (.n false .u .e) .e) (.n false (.n false (.n false .e (.n false .u .e)) .e) .e))) | .d4 => (.n false (.n false (.n false (.n false .e .u) .e) .e) (.n false (.n false (.n false (.n false .e (.n false .e .u)) .e) .e) .e)) | .d5 => (.n false (.n false .e (.n false .e (.n false (.n false (.n false .e .u) .e) .e))) (.n false .u (.n false (.n false .e .u) .e))) | .d6 => (.n false (.n false (.n false .e (.n false (.n false .e (.n false .e .u)) .e)) (.n true .e (.n false .e .u))) (.n false (.n false .e (.n false .e .u)) .e)) | .d7 => (.n true (.n false (.n true .e (.n false .e .u)) .e) (.n false (.n false (.n false .e .u) .e) (.n true (.n false (.n false .e (.n false .e .u)) .e) .e))) | .d8 => (.n false (.n false .e (.n false .e (.n false .u .e))) (.n false (.n false .e (.n false .e (.n false .e (.n false .u .e)))) .u)) | .d9 => (.n false (.n false (.n false .e (.n false .e .u)) .e) (.n false (.n false (.n false .e (.n false .e (.n false .e .u))) .e) .e)) | .d10 => (.n false .e (.n false .e (.n false (.n false .u .e) .e))) | .d11 => (.n false (.n false .e .u) (.n false (.n true .e (.n false .e .u)) (.n false (.n false .e .u) .e))) | .d12 => (.n true (.n false (.n false .e (.n false .e (.n false .e (.n false .e .u)))) .e) (.n false .e (.n true .e (.n false .e .u)))) | .d13 => (.n false (.n false .e (.n false .e (.n false .e (.n false (.n false .e .u) .e)))) (.n false .e (.n true .e (.n false .e .u)))) | .d14 => (.n false (.n false (.n false .e (.n false .e (.n false .e (.n false .u .e)))) (.n false .e (.n false .e .u))) (.n false .u (.n false .e (.n false .u .e)))) | .d15 => (.n false (.n false .u .e) (.n false (.n false (.n false .e .u) .e) (.n false (.n false .u .e) (.n false (.n false (.n false .e .u) .e) .e))))
  | .d19 => match l with | .d0 => (.n true (.n false .e (.n false (.n false .e .u) (.n false .u .e))) (.n false (.n false .e (.n false .e (.n false (.n false .e .u) .e))) .u)) | .d1 => (.n true (.n false (.n false .e (.n false .e .u)) (.n false (.n false .e .u) .e)) (.n false (.n false .e (.n false (.n false .e (.n false .e .u)) .e)) .u)) | .d2 => (.n false (.n false .e .u) (.n false .u .e)) | .d3 => (.n true (.n false .e (.n false (.n false .e (.n false .e (.n false .e .u))) .e)) (.n false .e (.n true .e (.n false .e .u)))) | .d4 => (.n false (.n false .e (.n false (.n false .u .e) .e)) (.n false (.n true .e (.n false .e (.n false (.n false .u .e) .e))) .e)) | .d5 => (.n false (.n false .e (.n false .e (.n false .e (.n false .e (.n false .u .e))))) (.n false .e (.n false .e (.n false .e .u)))) | .d6 => (.n false (.n false .e (.n true (.n false (.n false .e (.n false .e .u)) .e) .e)) (.n false (.n false .e (.n false .e .u)) .e)) | .d7 => (.n false (.n false (.n false .e (.n false .e (.n false (.n false .e .u) .e))) (.n true .e (.n false .e .u))) (.n false .u (.n false (.n false .e .u) .e))) | .d8 => (.n false (.n false (.n false .e (.n false .e (.n false .e .u))) .e) (.n true .e (.n false .e .u))) | .d9 => (.n false (.n false .e (.n false .u .e)) (.n true (.n false .u .e) .e)) | .d10 => (.n false (.n true .e (.n false (.n false (.n false .e .u) .e) .e)) (.n false (.n false .e .u) .e)) | .d11 => (.n false (.n false .e (.n false .e .u)) (.n false (.n false .e (.n false .e (.n false .e .u))) .e)) | .d12 => (.n false (.n false .e (.n false .e (.n false (.n false .e .u) .e))) (.n true .e (.n false .e .u))) | .d13 => (.n false (.n true (.n false .e (.n false .e (.n false .u .e))) (.n false .e .u)) (.n false .e (.n false .u .e))) | .d14 => (.n false (.n false (.n false .e .u) (.n false .u .e)) .u) | .d15 => (.n false (.n false .e (.n false .u .e)) (.n true (.n false .e (.n false .e (.n false .u .e))) .e))
  | .d20 => match l with | .d0 => (.n false (.n false (.n false (.n false .e (.n false .e .u)) .e) (.n false .e .u)) .e) | .d1 => (.n false (.n true .e (.n false .e .u)) (.n false (.n false .e .u) (.n false (.n false .e (.n false .e .u)) .e))) | .d2 => (.n false (.n false .e (.n false .u .e)) (.n true (.n false .u .e) (.n false (.n false .e (.n false .u .e)) .e))) | .d3 => (.n false (.n false .e (.n false .e (.n false .e (.n false .u .e)))) (.n false .e (.n false .e .u))) | .d4 => (.n false (.n true (.n false .e (.n false (.n false .e .u) .e)) (.n false .e .u)) (.n false (.n false .e .u) .e)) | .d5 => (.n false (.n false (.n false .u .e) .e) (.n false (.n false (.n false (.n false .e .u) .e) .e) .e)) | .d6 => (.n false (.n true (.n false .u .e) .e) (.n false (.n false (.n false .e (.n false .u .e)) .e) .e)) | .d7 => (.n false (.n false .e (.n false (.n false .e (.n false .e .u)) .e)) (.n true .e (.n false .e .u))) | .d8 => (.n false (.n false .e (.n false .e (.n false .e (.n false .e .u)))) .e) | .d9 => (.n false (.n false (.n false .e .u) .e) (.n false (.n false (.n false .e (.n false .e .u)) .e) .e)) | .d10 => (.n false (.n true .e (.n false (.n false .e (.n false .u .e)) .e)) (.n false (.n false .e .u) (.n false .u .e))) | .d11 => (.n false .u (.n false (.n false .e .u) (.n false .u (.n false (.n false .e .u) .e)))) | .d12 => (.n false (.n true (.n false .u .e) .e) (.n false (.n false .e (.n false (.n false .u .e) .e)) .e)) | .d13 => (.n false .u .e) | .d14 => (.n false .e (.n true .e (.n false .e .u))) | .d15 => (.n false (.n false .e (.n false .e (.n false (.n false .u .e) .e))) (.n false .e (.n false .u .e)))
  | .d21 => match l with | .d0 => (.n false (.n false (.n false .e .u) (.n false .u .e)) (.n true (.n false .e (.n false (.n false .e .u) .e)) .e)) | .d1 => (.n false .u (.n false .e (.n false .u (.n false .e (.n false .u .e))))) | .d2 => (.n false (.n true (.n false .u .e) .e) (.n false .e (.n false (.n false (.n false .u .e) .e) .e))) | .d3 => (.n false .e (.n false (.n false .u .e) (.n false .e (.n false (.n false .u .e) .e)))) | .d4 => (.n false .e (.n false (.n false .u .e) .e)) | .d5 => (.n false (.n false (.n false .e .u) .e) (.n true (.n false .u .e) (.n false (.n false (.n false .e .u) .e) .e))) | .d6 => (.n true (.n false .e (.n false (.n false .e .u) .e)) (.n false .e .u)) | .d7 => (.n true .e (.n false .e (.n true .e (.n false .e .u)))) | .d8 => (.n false (.n false .u .e) (.n false (.n false (.n false .e .u) .e) .e)) | .d9 => (.n false (.n false .e (.n false .e (.n false .u .e))) (.n false .e .u)) | .d10 => (.n false (.n false .e .u) (.n false (.n false .e (.n false .e .u)) .e)) | .d11 => (.n false (.n false .e (.n false (.n false .u .e) .e)) (.n false .u .e)) | .d12 => (.n true (.n false .u .e) (.n false (.n false .e (.n false .u .e)) .e)) | .d13 => (.n false (.n false .e .u) (.n false .u (.n false (.n false .e .u) .e))) | .d14 => (.n false .e (.n false .u (.n false .e (.n false .u .e)))) | .d15 => (.n true (.n false .u .e) .e)
  | .d22 => match l with | .d0 => (.n false (.n false .e (.n false .e (.n false .e .u))) .e) | .d1 => (.n true (.n false .u .e) (.n false .e (.n false (.n false .u .e) .e))) | .d2 => (.n false (.n false (.n false .e (.n false .u .e)) .u) (.n false .u .e)) | .d3 => (.n false (.n false (.n false (.n false .e .u) .e) .u) .e) | .d4 => (.n true (.n false (.n false .e (.n false .e .u)) .e) (.n false .e .u)) | .d5 => (.n false .e (.n false (.n false (.n false .u .e) .e) .e)) | .d6 => (.n false .u (.n false (.n false .e .u) .e)) | .d7 => (.n false (.n true (.n false .u .e) .e) .e) | .d8 => (.n false (.n false (.n false .e .u) .e) .u) | .d9 => (.n false .e (.n false (.n false .u .e) .e)) | .d10 => (.n false .e (.n true .e (.n false .e .u))) | .d11 => (.n false (.n false .e (.n false .e .u)) .e) | .d12 => (.n false (.n false .e (.n false .u .e)) .u) | .d13 => (.n false .u (.n false .e (.n false .u .e))) | .d14 => (.n true (.n false .u .e) .e) | .d15 => (.n false (.n false .e .u) .e)
  | .d23 => match l with | .d0 => (.n false .e (.n false .u .e)) | .d1 => (.n true .e (.n false .e .u)) | .d2 => (.n false .u .e) | .d3 => (.n false .e .u) | .d4 => .u | .d5 => .e | .d6 => .e | .d7 => .e | .d8 => .e | .d9 => .e | .d10 => .e | .d11 => .e | .d12 => .e | .d13 => .e | .d14 => .e | .d15 => .e

def dfa68_check (h : D24) (l : D16) : Bool :=
  (match dfa68_r0 h l with
   | 0 => true
   | r0' + 1 =>
       match dfa68_0 h l with
       | .dead => ((dfa68_bt h l).step0 r0').isEmpty
       | .live h' l' => (dfa68_r0 h' l' == r0') && (dfa68_r1 h' l' == dfa68_r1 h l) &&
                        ((dfa68_bt h l).step0 r0').subset (dfa68_bt h' l')) &&
  (match dfa68_r1 h l with
   | 0 => true
   | r1' + 1 =>
       match dfa68_1 h l with
       | .dead => ((dfa68_bt h l).step1 r1').isEmpty
       | .live h' l' => (dfa68_r0 h' l' == dfa68_r0 h l) && (dfa68_r1 h' l' == r1') &&
                        ((dfa68_bt h l).step1 r1').subset (dfa68_bt h' l'))

theorem dfa68_ok : ∀ (h : D24) (l : D16), dfa68_check h l = true := by
  intro h l; cases h <;> cases l <;> rfl

/-! ## Exact 4-ary queue trie (`QTrie`) for the 480 leaf survivors -/

inductive QTrie : Type
  | empty : QTrie
  | node (here : Bool) (t0 t1 t2 t3 : QTrie) : QTrie

def QTrie.unit : QTrie := .node true .empty .empty .empty .empty

def QTrie.hasEmpty : QTrie → Bool
  | .empty => false
  | .node h _ _ _ _ => h

def QTrie.setHere : QTrie → QTrie
  | .empty => .node true .empty .empty .empty .empty
  | .node _ t0 t1 t2 t3 => .node true t0 t1 t2 t3

def QTrie.mkF : QTrie → QTrie → QTrie → QTrie → QTrie
  | .empty, .empty, .empty, .empty => .empty
  | t0, t1, t2, t3 => .node false t0 t1 t2 t3

def QTrie.union : QTrie → QTrie → QTrie
  | .empty, b => b
  | a, .empty => a
  | .node ha a0 a1 a2 a3, .node hb b0 b1 b2 b3 =>
      .node (ha || hb) (union a0 b0) (union a1 b1) (union a2 b2) (union a3 b3)

def QTrie.pop0 : QTrie → QTrie
  | .empty => .empty
  | .node _ t0 _ _ _ => t0

def QTrie.pop1 : QTrie → QTrie
  | .empty => .empty
  | .node _ _ t1 _ _ => t1

def QTrie.pop2 : QTrie → QTrie
  | .empty => .empty
  | .node _ _ _ t2 _ => t2

def QTrie.pop3 : QTrie → QTrie
  | .empty => .empty
  | .node _ _ _ _ t3 => t3

def QTrie.push0 : Nat → QTrie → QTrie
  | 0, _ => .empty
  | _, .empty => .empty
  | b + 1, .node true t0 t1 t2 t3 =>
      .node false (setHere (push0 b t0)) (push0 (b + 1) t1) (push0 (b + 1) t2) (push0 (b + 1) t3)
  | b + 1, .node false t0 t1 t2 t3 =>
      mkF (push0 b t0) (push0 (b + 1) t1) (push0 (b + 1) t2) (push0 (b + 1) t3)

def QTrie.push1 : Nat → QTrie → QTrie
  | 0, _ => .empty
  | _, .empty => .empty
  | b + 1, .node true t0 t1 t2 t3 =>
      .node false (push1 (b + 1) t0) (setHere (push1 b t1)) (push1 (b + 1) t2) (push1 (b + 1) t3)
  | b + 1, .node false t0 t1 t2 t3 =>
      mkF (push1 (b + 1) t0) (push1 b t1) (push1 (b + 1) t2) (push1 (b + 1) t3)

def QTrie.push2 : Nat → QTrie → QTrie
  | 0, _ => .empty
  | _, .empty => .empty
  | b + 1, .node true t0 t1 t2 t3 =>
      .node false (push2 (b + 1) t0) (push2 (b + 1) t1) (setHere (push2 b t2)) (push2 (b + 1) t3)
  | b + 1, .node false t0 t1 t2 t3 =>
      mkF (push2 (b + 1) t0) (push2 (b + 1) t1) (push2 b t2) (push2 (b + 1) t3)

def QTrie.push3 : Nat → QTrie → QTrie
  | 0, _ => .empty
  | _, .empty => .empty
  | b + 1, .node true t0 t1 t2 t3 =>
      .node false (push3 (b + 1) t0) (push3 (b + 1) t1) (push3 (b + 1) t2) (setHere (push3 b t3))
  | b + 1, .node false t0 t1 t2 t3 =>
      mkF (push3 (b + 1) t0) (push3 (b + 1) t1) (push3 (b + 1) t2) (push3 b t3)

def runQT : List Sym → Nat → Nat → Nat → Nat → QTrie → Bool
  | [], _, _, _, _, t => t.hasEmpty
  | c :: cs, r0, r1, r2, r3, t =>
      match c with
      | .s0 => match r0 with
        | 0 => false
        | 1 => match t.pop0 with
          | .empty => false
          | .node h a0 a1 a2 a3 => runQT cs 0 r1 r2 r3 (.node h a0 a1 a2 a3)
        | b + 2 => match t.pop0.union (t.push0 (b + 1)) with
          | .empty => false
          | .node h a0 a1 a2 a3 => runQT cs (b + 1) r1 r2 r3 (.node h a0 a1 a2 a3)
      | .s1 => match r1 with
        | 0 => false
        | 1 => match t.pop1 with
          | .empty => false
          | .node h a0 a1 a2 a3 => runQT cs r0 0 r2 r3 (.node h a0 a1 a2 a3)
        | b + 2 => match t.pop1.union (t.push1 (b + 1)) with
          | .empty => false
          | .node h a0 a1 a2 a3 => runQT cs r0 (b + 1) r2 r3 (.node h a0 a1 a2 a3)
      | .s2 => match r2 with
        | 0 => false
        | 1 => match t.pop2 with
          | .empty => false
          | .node h a0 a1 a2 a3 => runQT cs r0 r1 0 r3 (.node h a0 a1 a2 a3)
        | b + 2 => match t.pop2.union (t.push2 (b + 1)) with
          | .empty => false
          | .node h a0 a1 a2 a3 => runQT cs r0 r1 (b + 1) r3 (.node h a0 a1 a2 a3)
      | .s3 => match r3 with
        | 0 => false
        | 1 => match t.pop3 with
          | .empty => false
          | .node h a0 a1 a2 a3 => runQT cs r0 r1 r2 0 (.node h a0 a1 a2 a3)
        | b + 2 => match t.pop3.union (t.push3 (b + 1)) with
          | .empty => false
          | .node h a0 a1 a2 a3 => runQT cs r0 r1 r2 (b + 1) (.node h a0 a1 a2 a3)

def checkLeaf (revWord : List Sym) : Bool :=
  runQT revWord 6 4 8 4 .unit

def QTrie.Mem (q : List Sym) : QTrie → Prop
  | .empty => False
  | .node h t0 t1 t2 t3 =>
      match q with
      | [] => h = true
      | .s0 :: q' => Mem q' t0
      | .s1 :: q' => Mem q' t1
      | .s2 :: q' => Mem q' t2
      | .s3 :: q' => Mem q' t3

theorem QTrie.mem_setHere_nil (t : QTrie) : (t.setHere).Mem [] := by
  cases t <;> rfl

theorem QTrie.mem_setHere {q : List Sym} {t : QTrie} (h : t.Mem q) : (t.setHere).Mem q := by
  cases t with
  | empty => simp [Mem] at h
  | node _ _ _ _ _ => cases q with | nil => rfl | cons c _ => cases c <;> exact h

theorem QTrie.mem_mkF0 {q : List Sym} {t0 t1 t2 t3 : QTrie} (h : t0.Mem q) :
    (QTrie.mkF t0 t1 t2 t3).Mem (.s0 :: q) := by
  cases t0 with | empty => simp [Mem] at h | node _ _ _ _ _ => exact h

theorem QTrie.mem_mkF1 {q : List Sym} {t0 t1 t2 t3 : QTrie} (h : t1.Mem q) :
    (QTrie.mkF t0 t1 t2 t3).Mem (.s1 :: q) := by
  cases t1 with | empty => simp [Mem] at h | node _ _ _ _ _ => cases t0 <;> exact h

theorem QTrie.mem_mkF2 {q : List Sym} {t0 t1 t2 t3 : QTrie} (h : t2.Mem q) :
    (QTrie.mkF t0 t1 t2 t3).Mem (.s2 :: q) := by
  cases t2 with | empty => simp [Mem] at h | node _ _ _ _ _ => cases t0 <;> cases t1 <;> exact h

theorem QTrie.mem_mkF3 {q : List Sym} {t0 t1 t2 t3 : QTrie} (h : t3.Mem q) :
    (QTrie.mkF t0 t1 t2 t3).Mem (.s3 :: q) := by
  cases t3 with
  | empty => simp [Mem] at h
  | node _ _ _ _ _ => cases t0 <;> cases t1 <;> cases t2 <;> exact h

theorem QTrie.mem_union_left {q : List Sym} {a b : QTrie} (h : a.Mem q) :
    (a.union b).Mem q := by
  induction a generalizing q b with
  | empty => simp [Mem] at h
  | node ha a0 a1 a2 a3 ih0 ih1 ih2 ih3 =>
    cases b with
    | empty => exact h
    | node hb b0 b1 b2 b3 =>
      cases q with
      | nil => simp [Mem, union] at h ⊢; exact Or.inl h
      | cons c q' => cases c with
        | s0 => exact ih0 h | s1 => exact ih1 h | s2 => exact ih2 h | s3 => exact ih3 h

theorem QTrie.mem_union_right {q : List Sym} {a b : QTrie} (h : b.Mem q) :
    (a.union b).Mem q := by
  induction a generalizing q b with
  | empty => exact h
  | node ha a0 a1 a2 a3 ih0 ih1 ih2 ih3 =>
    cases b with
    | empty => simp [Mem] at h
    | node hb b0 b1 b2 b3 =>
      cases q with
      | nil => simp [Mem, union] at h ⊢; exact Or.inr h
      | cons c q' => cases c with
        | s0 => exact ih0 h | s1 => exact ih1 h | s2 => exact ih2 h | s3 => exact ih3 h

theorem QTrie.mem_push0 {t : QTrie} : ∀ {b : Nat} {q : List Sym},
    t.Mem q → q.count .s0 < b → (t.push0 b).Mem (q ++ [.s0]) := by
  induction t with
  | empty => intro _ _ h; simp [Mem] at h
  | node here t0 t1 t2 t3 ih0 ih1 ih2 ih3 =>
    intro b q h hc
    cases b with
    | zero => omega
    | succ b' =>
      cases q with
      | nil => have h1 : here = true := h; subst h1; exact QTrie.mem_setHere_nil _
      | cons c q' =>
        cases c with
        | s0 =>
          have h0 := ih0 h (by simp at hc; omega)
          cases here with | true => exact QTrie.mem_setHere h0 | false => exact QTrie.mem_mkF0 h0
        | s1 =>
          have h1 := ih1 h (by simpa using hc)
          cases here with | true => exact h1 | false => exact QTrie.mem_mkF1 h1
        | s2 =>
          have h2 := ih2 h (by simpa using hc)
          cases here with | true => exact h2 | false => exact QTrie.mem_mkF2 h2
        | s3 =>
          have h3 := ih3 h (by simpa using hc)
          cases here with | true => exact h3 | false => exact QTrie.mem_mkF3 h3

theorem QTrie.mem_push1 {t : QTrie} : ∀ {b : Nat} {q : List Sym},
    t.Mem q → q.count .s1 < b → (t.push1 b).Mem (q ++ [.s1]) := by
  induction t with
  | empty => intro _ _ h; simp [Mem] at h
  | node here t0 t1 t2 t3 ih0 ih1 ih2 ih3 =>
    intro b q h hc
    cases b with
    | zero => omega
    | succ b' =>
      cases q with
      | nil => have h1 : here = true := h; subst h1; exact QTrie.mem_setHere_nil _
      | cons c q' =>
        cases c with
        | s0 =>
          have h0 := ih0 h (by simpa using hc)
          cases here with | true => exact h0 | false => exact QTrie.mem_mkF0 h0
        | s1 =>
          have h1 := ih1 h (by simp at hc; omega)
          cases here with | true => exact QTrie.mem_setHere h1 | false => exact QTrie.mem_mkF1 h1
        | s2 =>
          have h2 := ih2 h (by simpa using hc)
          cases here with | true => exact h2 | false => exact QTrie.mem_mkF2 h2
        | s3 =>
          have h3 := ih3 h (by simpa using hc)
          cases here with | true => exact h3 | false => exact QTrie.mem_mkF3 h3

theorem QTrie.mem_push2 {t : QTrie} : ∀ {b : Nat} {q : List Sym},
    t.Mem q → q.count .s2 < b → (t.push2 b).Mem (q ++ [.s2]) := by
  induction t with
  | empty => intro _ _ h; simp [Mem] at h
  | node here t0 t1 t2 t3 ih0 ih1 ih2 ih3 =>
    intro b q h hc
    cases b with
    | zero => omega
    | succ b' =>
      cases q with
      | nil => have h1 : here = true := h; subst h1; exact QTrie.mem_setHere_nil _
      | cons c q' =>
        cases c with
        | s0 =>
          have h0 := ih0 h (by simpa using hc)
          cases here with | true => exact h0 | false => exact QTrie.mem_mkF0 h0
        | s1 =>
          have h1 := ih1 h (by simpa using hc)
          cases here with | true => exact h1 | false => exact QTrie.mem_mkF1 h1
        | s2 =>
          have h2 := ih2 h (by simp at hc; omega)
          cases here with | true => exact QTrie.mem_setHere h2 | false => exact QTrie.mem_mkF2 h2
        | s3 =>
          have h3 := ih3 h (by simpa using hc)
          cases here with | true => exact h3 | false => exact QTrie.mem_mkF3 h3

theorem QTrie.mem_push3 {t : QTrie} : ∀ {b : Nat} {q : List Sym},
    t.Mem q → q.count .s3 < b → (t.push3 b).Mem (q ++ [.s3]) := by
  induction t with
  | empty => intro _ _ h; simp [Mem] at h
  | node here t0 t1 t2 t3 ih0 ih1 ih2 ih3 =>
    intro b q h hc
    cases b with
    | zero => omega
    | succ b' =>
      cases q with
      | nil => have h1 : here = true := h; subst h1; exact QTrie.mem_setHere_nil _
      | cons c q' =>
        cases c with
        | s0 =>
          have h0 := ih0 h (by simpa using hc)
          cases here with | true => exact h0 | false => exact QTrie.mem_mkF0 h0
        | s1 =>
          have h1 := ih1 h (by simpa using hc)
          cases here with | true => exact h1 | false => exact QTrie.mem_mkF1 h1
        | s2 =>
          have h2 := ih2 h (by simpa using hc)
          cases here with | true => exact h2 | false => exact QTrie.mem_mkF2 h2
        | s3 =>
          have h3 := ih3 h (by simp at hc; omega)
          cases here with | true => exact QTrie.mem_setHere h3 | false => exact QTrie.mem_mkF3 h3

theorem runQT_sound : ∀ (V : List Sym) (r0 r1 r2 r3 : Nat) (t : QTrie),
    V.count .s0 ≤ r0 → V.count .s1 ≤ r1 → V.count .s2 ≤ r2 → V.count .s3 ≤ r3 →
    (∃ q, t.Mem q ∧ Run q V) → runQT V r0 r1 r2 r3 t = true := by
  intro V
  induction V with
  | nil =>
    intro r0 r1 r2 r3 t _ _ _ _ ⟨q, hq, hr⟩
    have := run_nil_right hr; subst this
    cases t with | empty => simp [QTrie.Mem] at hq | node _ _ _ _ _ => exact hq
  | cons c cs ih =>
    intro r0 r1 r2 r3 t h0 h1 h2 h3 ⟨q, hq, hr⟩
    cases c with
    | s0 =>
      simp only [List.count_cons, beq_self_eq_true, reduceCtorEq, beq_iff_eq, ite_true, ite_false, Nat.add_zero] at h0 h1 h2 h3
      cases r0 with
      | zero => omega
      | succ r0' =>
        cases r0' with
        | zero =>
          have hmem : ∃ q', t.pop0.Mem q' ∧ Run q' cs := by
            cases hr with
            | pop hr' => exact ⟨_, by cases t with | empty => simp [QTrie.Mem] at hq | node _ _ _ _ _ => exact hq, hr'⟩
            | push hr' =>
              have hs := (run_sublist hr').count_le .s0
              simp [List.count_append] at hs; omega
          obtain ⟨q', hq', hr'⟩ := hmem
          cases ht : t.pop0 with
          | empty => rw [ht] at hq'; simp [QTrie.Mem] at hq'
          | node h a0 a1 a2 a3 =>
            rw [ht] at hq'
            simpa [runQT, ht] using ih 0 r1 r2 r3 (.node h a0 a1 a2 a3) (by omega) h1 h2 h3 ⟨q', hq', hr'⟩
        | succ b =>
          have hmem : ∃ q', (t.pop0.union (t.push0 (b + 1))).Mem q' ∧ Run q' cs := by
            cases hr with
            | pop hr' => exact ⟨_, QTrie.mem_union_left (by cases t with | empty => simp [QTrie.Mem] at hq | node _ _ _ _ _ => exact hq), hr'⟩
            | push hr' =>
              have hs := (run_sublist hr').count_le .s0
              simp [List.count_append] at hs
              exact ⟨_, QTrie.mem_union_right (QTrie.mem_push0 hq (by omega)), hr'⟩
          obtain ⟨q', hq', hr'⟩ := hmem
          cases ht : t.pop0.union (t.push0 (b + 1)) with
          | empty => rw [ht] at hq'; simp [QTrie.Mem] at hq'
          | node h a0 a1 a2 a3 =>
            rw [ht] at hq'
            simpa [runQT, ht] using ih (b + 1) r1 r2 r3 (.node h a0 a1 a2 a3) (by omega) h1 h2 h3 ⟨q', hq', hr'⟩
    | s1 =>
      simp only [List.count_cons, beq_self_eq_true, reduceCtorEq, beq_iff_eq, ite_true, ite_false, Nat.add_zero] at h0 h1 h2 h3
      cases r1 with
      | zero => omega
      | succ r1' =>
        cases r1' with
        | zero =>
          have hmem : ∃ q', t.pop1.Mem q' ∧ Run q' cs := by
            cases hr with
            | pop hr' => exact ⟨_, by cases t with | empty => simp [QTrie.Mem] at hq | node _ _ _ _ _ => exact hq, hr'⟩
            | push hr' =>
              have hs := (run_sublist hr').count_le .s1
              simp [List.count_append] at hs; omega
          obtain ⟨q', hq', hr'⟩ := hmem
          cases ht : t.pop1 with
          | empty => rw [ht] at hq'; simp [QTrie.Mem] at hq'
          | node h a0 a1 a2 a3 =>
            rw [ht] at hq'
            simpa [runQT, ht] using ih r0 0 r2 r3 (.node h a0 a1 a2 a3) h0 (by omega) h2 h3 ⟨q', hq', hr'⟩
        | succ b =>
          have hmem : ∃ q', (t.pop1.union (t.push1 (b + 1))).Mem q' ∧ Run q' cs := by
            cases hr with
            | pop hr' => exact ⟨_, QTrie.mem_union_left (by cases t with | empty => simp [QTrie.Mem] at hq | node _ _ _ _ _ => exact hq), hr'⟩
            | push hr' =>
              have hs := (run_sublist hr').count_le .s1
              simp [List.count_append] at hs
              exact ⟨_, QTrie.mem_union_right (QTrie.mem_push1 hq (by omega)), hr'⟩
          obtain ⟨q', hq', hr'⟩ := hmem
          cases ht : t.pop1.union (t.push1 (b + 1)) with
          | empty => rw [ht] at hq'; simp [QTrie.Mem] at hq'
          | node h a0 a1 a2 a3 =>
            rw [ht] at hq'
            simpa [runQT, ht] using ih r0 (b + 1) r2 r3 (.node h a0 a1 a2 a3) h0 (by omega) h2 h3 ⟨q', hq', hr'⟩
    | s2 =>
      simp only [List.count_cons, beq_self_eq_true, reduceCtorEq, beq_iff_eq, ite_true, ite_false, Nat.add_zero] at h0 h1 h2 h3
      cases r2 with
      | zero => omega
      | succ r2' =>
        cases r2' with
        | zero =>
          have hmem : ∃ q', t.pop2.Mem q' ∧ Run q' cs := by
            cases hr with
            | pop hr' => exact ⟨_, by cases t with | empty => simp [QTrie.Mem] at hq | node _ _ _ _ _ => exact hq, hr'⟩
            | push hr' =>
              have hs := (run_sublist hr').count_le .s2
              simp [List.count_append] at hs; omega
          obtain ⟨q', hq', hr'⟩ := hmem
          cases ht : t.pop2 with
          | empty => rw [ht] at hq'; simp [QTrie.Mem] at hq'
          | node h a0 a1 a2 a3 =>
            rw [ht] at hq'
            simpa [runQT, ht] using ih r0 r1 0 r3 (.node h a0 a1 a2 a3) h0 h1 (by omega) h3 ⟨q', hq', hr'⟩
        | succ b =>
          have hmem : ∃ q', (t.pop2.union (t.push2 (b + 1))).Mem q' ∧ Run q' cs := by
            cases hr with
            | pop hr' => exact ⟨_, QTrie.mem_union_left (by cases t with | empty => simp [QTrie.Mem] at hq | node _ _ _ _ _ => exact hq), hr'⟩
            | push hr' =>
              have hs := (run_sublist hr').count_le .s2
              simp [List.count_append] at hs
              exact ⟨_, QTrie.mem_union_right (QTrie.mem_push2 hq (by omega)), hr'⟩
          obtain ⟨q', hq', hr'⟩ := hmem
          cases ht : t.pop2.union (t.push2 (b + 1)) with
          | empty => rw [ht] at hq'; simp [QTrie.Mem] at hq'
          | node h a0 a1 a2 a3 =>
            rw [ht] at hq'
            simpa [runQT, ht] using ih r0 r1 (b + 1) r3 (.node h a0 a1 a2 a3) h0 h1 (by omega) h3 ⟨q', hq', hr'⟩
    | s3 =>
      simp only [List.count_cons, beq_self_eq_true, reduceCtorEq, beq_iff_eq, ite_true, ite_false, Nat.add_zero] at h0 h1 h2 h3
      cases r3 with
      | zero => omega
      | succ r3' =>
        cases r3' with
        | zero =>
          have hmem : ∃ q', t.pop3.Mem q' ∧ Run q' cs := by
            cases hr with
            | pop hr' => exact ⟨_, by cases t with | empty => simp [QTrie.Mem] at hq | node _ _ _ _ _ => exact hq, hr'⟩
            | push hr' =>
              have hs := (run_sublist hr').count_le .s3
              simp [List.count_append] at hs; omega
          obtain ⟨q', hq', hr'⟩ := hmem
          cases ht : t.pop3 with
          | empty => rw [ht] at hq'; simp [QTrie.Mem] at hq'
          | node h a0 a1 a2 a3 =>
            rw [ht] at hq'
            simpa [runQT, ht] using ih r0 r1 r2 0 (.node h a0 a1 a2 a3) h0 h1 h2 (by omega) ⟨q', hq', hr'⟩
        | succ b =>
          have hmem : ∃ q', (t.pop3.union (t.push3 (b + 1))).Mem q' ∧ Run q' cs := by
            cases hr with
            | pop hr' => exact ⟨_, QTrie.mem_union_left (by cases t with | empty => simp [QTrie.Mem] at hq | node _ _ _ _ _ => exact hq), hr'⟩
            | push hr' =>
              have hs := (run_sublist hr').count_le .s3
              simp [List.count_append] at hs
              exact ⟨_, QTrie.mem_union_right (QTrie.mem_push3 hq (by omega)), hr'⟩
          obtain ⟨q', hq', hr'⟩ := hmem
          cases ht : t.pop3.union (t.push3 (b + 1)) with
          | empty => rw [ht] at hq'; simp [QTrie.Mem] at hq'
          | node h a0 a1 a2 a3 =>
            rw [ht] at hq'
            simpa [runQT, ht] using ih r0 r1 r2 (b + 1) (.node h a0 a1 a2 a3) h0 h1 h2 (by omega) ⟨q', hq', hr'⟩

/-! ## Six-DFA product state and soundness of `stepSt` -/

def proj13 : Sym → Option Bool | .s1 => some false | .s3 => some true | _ => none
def proj01 : Sym → Option Bool | .s0 => some false | .s1 => some true | _ => none
def proj03 : Sym → Option Bool | .s0 => some false | .s3 => some true | _ => none
def proj12 : Sym → Option Bool | .s1 => some false | .s2 => some true | _ => none
def proj23 : Sym → Option Bool | .s3 => some false | .s2 => some true | _ => none
def proj02 : Sym → Option Bool | .s0 => some false | .s2 => some true | _ => none

inductive St : Type
  | mk (a13 : S44) (a01 a03 : S64) (a12 a23 : S48) (h02 : D24) (l02 : D16)

def initSt : St :=
  .mk dfa44_init dfa64_init dfa64_init dfa48_init dfa48_init dfa68_h dfa68_l

inductive OptSt : Type
  | none
  | some (st : St)

def stepSt (c : Sym) (st : St) : OptSt :=
  match st with
  | .mk a13 a01 a03 a12 a23 h02 l02 =>
      match c with
      | .s0 =>
        match dfa64_0 a03 with
        | .dead => .none
        | .live a03' =>
          match dfa64_0 a01 with
          | .dead => .none
          | .live a01' =>
            match dfa68_0 h02 l02 with
            | .dead => .none
            | .live h02' l02' => .some (.mk a13 a01' a03' a12 a23 h02' l02')
      | .s1 =>
        match dfa44_0 a13 with
        | .dead => .none
        | .live a13' =>
          match dfa64_1 a01 with
          | .dead => .none
          | .live a01' =>
            match dfa48_0 a12 with
            | .dead => .none
            | .live a12' => .some (.mk a13' a01' a03 a12' a23 h02 l02)
      | .s2 =>
        match dfa48_1 a23 with
        | .dead => .none
        | .live a23' =>
          match dfa48_1 a12 with
          | .dead => .none
          | .live a12' =>
            match dfa68_1 h02 l02 with
            | .dead => .none
            | .live h02' l02' => .some (.mk a13 a01 a03 a12' a23' h02' l02')
      | .s3 =>
        match dfa44_1 a13 with
        | .dead => .none
        | .live a13' =>
          match dfa64_1 a03 with
          | .dead => .none
          | .live a03' =>
            match dfa48_0 a23 with
            | .dead => .none
            | .live a23' => .some (.mk a13' a01 a03' a12 a23' h02 l02)

theorem dfa44_step0_sound {s : S44} {V : List Bool}
    (hc0 : (false :: V).count false = dfa44_r0 s) (hc1 : (false :: V).count true = dfa44_r1 s)
    (hrun : ∃ q, (dfa44_bt s).Mem q ∧ Run q (false :: V)) :
    ∃ s', dfa44_0 s = .live s' ∧ V.count false = dfa44_r0 s' ∧ V.count true = dfa44_r1 s' ∧
      ∃ q', (dfa44_bt s').Mem q' ∧ Run q' V := by
  have hok := dfa44_ok s
  unfold dfa44_check at hok
  simp only [Bool.and_eq_true] at hok
  have h0 := hok.1
  have hr0 : dfa44_r0 s = V.count false + 1 := by simpa using hc0.symm
  have hr1 : dfa44_r1 s = V.count true := by simpa using hc1.symm
  rw [hr0] at h0
  obtain ⟨q, hq, hr⟩ := hrun
  obtain ⟨q', hq', hr'⟩ := BTrie.step0_sound (r0' := V.count false) (Nat.le_refl _) hq hr
  cases hd : dfa44_0 s with
  | dead =>
    rw [hd] at h0
    exact absurd (BTrie.not_isEmpty_of_mem hq') (by simp [h0])
  | live s' =>
    rw [hd] at h0
    simp only [Bool.and_eq_true, beq_iff_eq] at h0
    exact ⟨s', rfl, h0.1.1.symm, hr1 ▸ h0.1.2.symm, q', BTrie.mem_of_subset h0.2 hq', hr'⟩

theorem dfa44_step1_sound {s : S44} {V : List Bool}
    (hc0 : (true :: V).count false = dfa44_r0 s) (hc1 : (true :: V).count true = dfa44_r1 s)
    (hrun : ∃ q, (dfa44_bt s).Mem q ∧ Run q (true :: V)) :
    ∃ s', dfa44_1 s = .live s' ∧ V.count false = dfa44_r0 s' ∧ V.count true = dfa44_r1 s' ∧
      ∃ q', (dfa44_bt s').Mem q' ∧ Run q' V := by
  have hok := dfa44_ok s
  unfold dfa44_check at hok
  simp only [Bool.and_eq_true] at hok
  have h1 := hok.2
  have hr0 : dfa44_r0 s = V.count false := by simpa using hc0.symm
  have hr1 : dfa44_r1 s = V.count true + 1 := by simpa using hc1.symm
  rw [hr1] at h1
  obtain ⟨q, hq, hr⟩ := hrun
  obtain ⟨q', hq', hr'⟩ := BTrie.step1_sound (r1' := V.count true) (Nat.le_refl _) hq hr
  cases hd : dfa44_1 s with
  | dead =>
    rw [hd] at h1
    exact absurd (BTrie.not_isEmpty_of_mem hq') (by simp [h1])
  | live s' =>
    rw [hd] at h1
    simp only [Bool.and_eq_true, beq_iff_eq] at h1
    exact ⟨s', rfl, hr0 ▸ h1.1.1.symm, h1.1.2.symm, q', BTrie.mem_of_subset h1.2 hq', hr'⟩

theorem dfa64_step0_sound {s : S64} {V : List Bool}
    (hc0 : (false :: V).count false = dfa64_r0 s) (hc1 : (false :: V).count true = dfa64_r1 s)
    (hrun : ∃ q, (dfa64_bt s).Mem q ∧ Run q (false :: V)) :
    ∃ s', dfa64_0 s = .live s' ∧ V.count false = dfa64_r0 s' ∧ V.count true = dfa64_r1 s' ∧
      ∃ q', (dfa64_bt s').Mem q' ∧ Run q' V := by
  have hok := dfa64_ok s
  unfold dfa64_check at hok
  simp only [Bool.and_eq_true] at hok
  have h0 := hok.1
  have hr0 : dfa64_r0 s = V.count false + 1 := by simpa using hc0.symm
  have hr1 : dfa64_r1 s = V.count true := by simpa using hc1.symm
  rw [hr0] at h0
  obtain ⟨q, hq, hr⟩ := hrun
  obtain ⟨q', hq', hr'⟩ := BTrie.step0_sound (r0' := V.count false) (Nat.le_refl _) hq hr
  cases hd : dfa64_0 s with
  | dead =>
    rw [hd] at h0
    exact absurd (BTrie.not_isEmpty_of_mem hq') (by simp [h0])
  | live s' =>
    rw [hd] at h0
    simp only [Bool.and_eq_true, beq_iff_eq] at h0
    exact ⟨s', rfl, h0.1.1.symm, hr1 ▸ h0.1.2.symm, q', BTrie.mem_of_subset h0.2 hq', hr'⟩

theorem dfa64_step1_sound {s : S64} {V : List Bool}
    (hc0 : (true :: V).count false = dfa64_r0 s) (hc1 : (true :: V).count true = dfa64_r1 s)
    (hrun : ∃ q, (dfa64_bt s).Mem q ∧ Run q (true :: V)) :
    ∃ s', dfa64_1 s = .live s' ∧ V.count false = dfa64_r0 s' ∧ V.count true = dfa64_r1 s' ∧
      ∃ q', (dfa64_bt s').Mem q' ∧ Run q' V := by
  have hok := dfa64_ok s
  unfold dfa64_check at hok
  simp only [Bool.and_eq_true] at hok
  have h1 := hok.2
  have hr0 : dfa64_r0 s = V.count false := by simpa using hc0.symm
  have hr1 : dfa64_r1 s = V.count true + 1 := by simpa using hc1.symm
  rw [hr1] at h1
  obtain ⟨q, hq, hr⟩ := hrun
  obtain ⟨q', hq', hr'⟩ := BTrie.step1_sound (r1' := V.count true) (Nat.le_refl _) hq hr
  cases hd : dfa64_1 s with
  | dead =>
    rw [hd] at h1
    exact absurd (BTrie.not_isEmpty_of_mem hq') (by simp [h1])
  | live s' =>
    rw [hd] at h1
    simp only [Bool.and_eq_true, beq_iff_eq] at h1
    exact ⟨s', rfl, hr0 ▸ h1.1.1.symm, h1.1.2.symm, q', BTrie.mem_of_subset h1.2 hq', hr'⟩

theorem dfa48_step0_sound {s : S48} {V : List Bool}
    (hc0 : (false :: V).count false = dfa48_r0 s) (hc1 : (false :: V).count true = dfa48_r1 s)
    (hrun : ∃ q, (dfa48_bt s).Mem q ∧ Run q (false :: V)) :
    ∃ s', dfa48_0 s = .live s' ∧ V.count false = dfa48_r0 s' ∧ V.count true = dfa48_r1 s' ∧
      ∃ q', (dfa48_bt s').Mem q' ∧ Run q' V := by
  have hok := dfa48_ok s
  unfold dfa48_check at hok
  simp only [Bool.and_eq_true] at hok
  have h0 := hok.1
  have hr0 : dfa48_r0 s = V.count false + 1 := by simpa using hc0.symm
  have hr1 : dfa48_r1 s = V.count true := by simpa using hc1.symm
  rw [hr0] at h0
  obtain ⟨q, hq, hr⟩ := hrun
  obtain ⟨q', hq', hr'⟩ := BTrie.step0_sound (r0' := V.count false) (Nat.le_refl _) hq hr
  cases hd : dfa48_0 s with
  | dead =>
    rw [hd] at h0
    exact absurd (BTrie.not_isEmpty_of_mem hq') (by simp [h0])
  | live s' =>
    rw [hd] at h0
    simp only [Bool.and_eq_true, beq_iff_eq] at h0
    exact ⟨s', rfl, h0.1.1.symm, hr1 ▸ h0.1.2.symm, q', BTrie.mem_of_subset h0.2 hq', hr'⟩

theorem dfa48_step1_sound {s : S48} {V : List Bool}
    (hc0 : (true :: V).count false = dfa48_r0 s) (hc1 : (true :: V).count true = dfa48_r1 s)
    (hrun : ∃ q, (dfa48_bt s).Mem q ∧ Run q (true :: V)) :
    ∃ s', dfa48_1 s = .live s' ∧ V.count false = dfa48_r0 s' ∧ V.count true = dfa48_r1 s' ∧
      ∃ q', (dfa48_bt s').Mem q' ∧ Run q' V := by
  have hok := dfa48_ok s
  unfold dfa48_check at hok
  simp only [Bool.and_eq_true] at hok
  have h1 := hok.2
  have hr0 : dfa48_r0 s = V.count false := by simpa using hc0.symm
  have hr1 : dfa48_r1 s = V.count true + 1 := by simpa using hc1.symm
  rw [hr1] at h1
  obtain ⟨q, hq, hr⟩ := hrun
  obtain ⟨q', hq', hr'⟩ := BTrie.step1_sound (r1' := V.count true) (Nat.le_refl _) hq hr
  cases hd : dfa48_1 s with
  | dead =>
    rw [hd] at h1
    exact absurd (BTrie.not_isEmpty_of_mem hq') (by simp [h1])
  | live s' =>
    rw [hd] at h1
    simp only [Bool.and_eq_true, beq_iff_eq] at h1
    exact ⟨s', rfl, hr0 ▸ h1.1.1.symm, h1.1.2.symm, q', BTrie.mem_of_subset h1.2 hq', hr'⟩

theorem dfa68_step0_sound {h : D24} {l : D16} {V : List Bool}
    (hc0 : (false :: V).count false = dfa68_r0 h l) (hc1 : (false :: V).count true = dfa68_r1 h l)
    (hrun : ∃ q, (dfa68_bt h l).Mem q ∧ Run q (false :: V)) :
    ∃ h' l', dfa68_0 h l = .live h' l' ∧ V.count false = dfa68_r0 h' l' ∧ V.count true = dfa68_r1 h' l' ∧
      ∃ q', (dfa68_bt h' l').Mem q' ∧ Run q' V := by
  have hok := dfa68_ok h l
  unfold dfa68_check at hok
  simp only [Bool.and_eq_true] at hok
  have h0 := hok.1
  have hr0 : dfa68_r0 h l = V.count false + 1 := by simpa using hc0.symm
  have hr1 : dfa68_r1 h l = V.count true := by simpa using hc1.symm
  rw [hr0] at h0
  obtain ⟨q, hq, hr⟩ := hrun
  obtain ⟨q', hq', hr'⟩ := BTrie.step0_sound (r0' := V.count false) (Nat.le_refl _) hq hr
  cases hd : dfa68_0 h l with
  | dead =>
    rw [hd] at h0
    exact absurd (BTrie.not_isEmpty_of_mem hq') (by simp [h0])
  | live h' l' =>
    rw [hd] at h0
    simp only [Bool.and_eq_true, beq_iff_eq] at h0
    exact ⟨h', l', rfl, h0.1.1.symm, hr1 ▸ h0.1.2.symm, q', BTrie.mem_of_subset h0.2 hq', hr'⟩

theorem dfa68_step1_sound {h : D24} {l : D16} {V : List Bool}
    (hc0 : (true :: V).count false = dfa68_r0 h l) (hc1 : (true :: V).count true = dfa68_r1 h l)
    (hrun : ∃ q, (dfa68_bt h l).Mem q ∧ Run q (true :: V)) :
    ∃ h' l', dfa68_1 h l = .live h' l' ∧ V.count false = dfa68_r0 h' l' ∧ V.count true = dfa68_r1 h' l' ∧
      ∃ q', (dfa68_bt h' l').Mem q' ∧ Run q' V := by
  have hok := dfa68_ok h l
  unfold dfa68_check at hok
  simp only [Bool.and_eq_true] at hok
  have h1 := hok.2
  have hr0 : dfa68_r0 h l = V.count false := by simpa using hc0.symm
  have hr1 : dfa68_r1 h l = V.count true + 1 := by simpa using hc1.symm
  rw [hr1] at h1
  obtain ⟨q, hq, hr⟩ := hrun
  obtain ⟨q', hq', hr'⟩ := BTrie.step1_sound (r1' := V.count true) (Nat.le_refl _) hq hr
  cases hd : dfa68_1 h l with
  | dead =>
    rw [hd] at h1
    exact absurd (BTrie.not_isEmpty_of_mem hq') (by simp [h1])
  | live h' l' =>
    rw [hd] at h1
    simp only [Bool.and_eq_true, beq_iff_eq] at h1
    exact ⟨h', l', rfl, hr0 ▸ h1.1.1.symm, h1.1.2.symm, q', BTrie.mem_of_subset h1.2 hq', hr'⟩

def StOK (st : St) (V : List Sym) : Prop :=
  match st with
  | .mk a13 a01 a03 a12 a23 h02 l02 =>
      ((V.filterMap proj13).count false = dfa44_r0 a13 ∧ (V.filterMap proj13).count true = dfa44_r1 a13 ∧
        ∃ q, (dfa44_bt a13).Mem q ∧ Run q (V.filterMap proj13)) ∧
      ((V.filterMap proj01).count false = dfa64_r0 a01 ∧ (V.filterMap proj01).count true = dfa64_r1 a01 ∧
        ∃ q, (dfa64_bt a01).Mem q ∧ Run q (V.filterMap proj01)) ∧
      ((V.filterMap proj03).count false = dfa64_r0 a03 ∧ (V.filterMap proj03).count true = dfa64_r1 a03 ∧
        ∃ q, (dfa64_bt a03).Mem q ∧ Run q (V.filterMap proj03)) ∧
      ((V.filterMap proj12).count false = dfa48_r0 a12 ∧ (V.filterMap proj12).count true = dfa48_r1 a12 ∧
        ∃ q, (dfa48_bt a12).Mem q ∧ Run q (V.filterMap proj12)) ∧
      ((V.filterMap proj23).count false = dfa48_r0 a23 ∧ (V.filterMap proj23).count true = dfa48_r1 a23 ∧
        ∃ q, (dfa48_bt a23).Mem q ∧ Run q (V.filterMap proj23)) ∧
      ((V.filterMap proj02).count false = dfa68_r0 h02 l02 ∧ (V.filterMap proj02).count true = dfa68_r1 h02 l02 ∧
        ∃ q, (dfa68_bt h02 l02).Mem q ∧ Run q (V.filterMap proj02))

theorem stepSt_sound {c : Sym} {st : St} {V : List Sym} (h : StOK st (c :: V)) :
    ∃ st', stepSt c st = .some st' ∧ StOK st' V := by
  cases st with
  | mk a13 a01 a03 a12 a23 h02 l02 =>
    obtain ⟨h13, h01, h03, h12, h23, h02'⟩ := h
    cases c with
    | s0 =>
      simp only [List.filterMap_cons, proj13, proj01, proj03, proj12, proj23, proj02] at h13 h01 h03 h12 h23 h02'
      obtain ⟨a03', ea03, h03'⟩ := dfa64_step0_sound h03.1 h03.2.1 h03.2.2
      obtain ⟨a01', ea01, h01'⟩ := dfa64_step0_sound h01.1 h01.2.1 h01.2.2
      obtain ⟨h02n, l02n, ea02, h02n'⟩ := dfa68_step0_sound h02'.1 h02'.2.1 h02'.2.2
      refine ⟨.mk a13 a01' a03' a12 a23 h02n l02n, by simp [stepSt, ea03, ea01, ea02],
        h13, h01', h03', h12, h23, h02n'⟩
    | s1 =>
      simp only [List.filterMap_cons, proj13, proj01, proj03, proj12, proj23, proj02] at h13 h01 h03 h12 h23 h02'
      obtain ⟨a13', ea13, h13'⟩ := dfa44_step0_sound h13.1 h13.2.1 h13.2.2
      obtain ⟨a01', ea01, h01'⟩ := dfa64_step1_sound h01.1 h01.2.1 h01.2.2
      obtain ⟨a12', ea12, h12'⟩ := dfa48_step0_sound h12.1 h12.2.1 h12.2.2
      refine ⟨.mk a13' a01' a03 a12' a23 h02 l02, by simp [stepSt, ea13, ea01, ea12],
        h13', h01', h03, h12', h23, h02'⟩
    | s2 =>
      simp only [List.filterMap_cons, proj13, proj01, proj03, proj12, proj23, proj02] at h13 h01 h03 h12 h23 h02'
      obtain ⟨a23', ea23, h23'⟩ := dfa48_step1_sound h23.1 h23.2.1 h23.2.2
      obtain ⟨a12', ea12, h12'⟩ := dfa48_step1_sound h12.1 h12.2.1 h12.2.2
      obtain ⟨h02n, l02n, ea02, h02n'⟩ := dfa68_step1_sound h02'.1 h02'.2.1 h02'.2.2
      refine ⟨.mk a13 a01 a03 a12' a23' h02n l02n, by simp [stepSt, ea23, ea12, ea02],
        h13, h01, h03, h12', h23', h02n'⟩
    | s3 =>
      simp only [List.filterMap_cons, proj13, proj01, proj03, proj12, proj23, proj02] at h13 h01 h03 h12 h23 h02'
      obtain ⟨a13', ea13, h13'⟩ := dfa44_step1_sound h13.1 h13.2.1 h13.2.2
      obtain ⟨a03', ea03, h03'⟩ := dfa64_step1_sound h03.1 h03.2.1 h03.2.2
      obtain ⟨a23', ea23, h23'⟩ := dfa48_step0_sound h23.1 h23.2.1 h23.2.2
      refine ⟨.mk a13' a01 a03' a12 a23' h02 l02, by simp [stepSt, ea13, ea03, ea23],
        h13', h01, h03', h12, h23', h02'⟩

theorem initSt_ok {V : List Sym} (hp : V.Perm Ws) (hr : Run [] V) : StOK initSt V := by
  have hc : ∀ (f : Sym → Option Bool) (b : Bool),
      (V.filterMap f).count b = (Ws.filterMap f).count b := fun f b => (hp.filterMap f).count_eq b
  refine ⟨⟨by rw [hc]; rfl, by rw [hc]; rfl, [], rfl, run_filterMap proj13 hr⟩,
          ⟨by rw [hc]; rfl, by rw [hc]; rfl, [], rfl, run_filterMap proj01 hr⟩,
          ⟨by rw [hc]; rfl, by rw [hc]; rfl, [], rfl, run_filterMap proj03 hr⟩,
          ⟨by rw [hc]; rfl, by rw [hc]; rfl, [], rfl, run_filterMap proj12 hr⟩,
          ⟨by rw [hc]; rfl, by rw [hc]; rfl, [], rfl, run_filterMap proj23 hr⟩,
          ⟨by rw [hc]; rfl, by rw [hc]; rfl, [], rfl, run_filterMap proj02 hr⟩⟩

/-! ## Interval-streaming first-order search (`k = 1..5`) and its soundness -/

def run1 : List Sym → St → List Sym → Bool
  | [], _, acc => checkLeaf acc
  | c :: cs, st, acc =>
      match stepSt c st with
      | .none => false
      | .some st' => run1 cs st' (c :: acc)

def run2 (b : List Sym) : List Sym → St → List Sym → Bool
  | [], st, acc => run1 b st acc
  | c :: cs, st, acc =>
      match stepSt c st with
      | .none => false
      | .some st' => run2 b cs st' (c :: acc)

def cyc2 (st : St) (acc : List Sym) : List Sym → List Sym → Bool
  | _, [] => false
  | preRev, c :: cs =>
      match cs with
      | [] => false
      | _ :: _ =>
          let preRev' := c :: preRev
          run2 preRev'.reverse cs st acc || cyc2 st acc preRev' cs

def s21_open (a : List Sym) (st : St) (acc : List Sym) : Bool :=
  run1 a st acc || cyc2 st acc [] a

def s22_open (a b : List Sym) (st : St) (acc : List Sym) : Bool :=
  run2 b a st acc || run2 a b st acc

def runTo22 (b c : List Sym) : List Sym → St → List Sym → Bool
  | [], st, acc => s22_open b c st acc
  | x :: xs, st, acc =>
      match stepSt x st with
      | .none => false
      | .some st' => runTo22 b c xs st' (x :: acc)

def s33_forb (forb a b : List Sym) (st : St) (acc : List Sym) : Bool :=
  runTo22 forb b a st acc || runTo22 forb a b st acc

def stream32 (other : List Sym) : List Sym → St → List Sym → Bool
  | [], _, _ => false
  | c :: cs, st, acc =>
      match stepSt c st with
      | .none => false
      | .some st' =>
          let acc' := c :: acc
          match cs with
          | [] => s21_open other st' acc'
          | _ :: _ => run2 cs other st' acc' || stream32 other cs st' acc'

def split32 (other : List Sym) (st : St) (acc : List Sym) : List Sym → List Sym → Bool
  | _, [] => false
  | preRev, c :: cs =>
      match cs with
      | [] => false
      | _ :: _ =>
          let preRev' := c :: preRev
          runTo22 preRev'.reverse other cs st acc || split32 other st acc preRev' cs

def s32_open (a b : List Sym) (st : St) (acc : List Sym) : Bool :=
  stream32 b a st acc || split32 b st acc [] a ||
  stream32 a b st acc || split32 a st acc [] b

def s32_forb (forb a : List Sym) (st : St) (acc : List Sym) : Bool :=
  split32 a st acc [] forb ||
  stream32 forb a st acc || split32 forb st acc [] a

def stream31 : List Sym → St → List Sym → Bool
  | [], _, _ => false
  | c :: cs, st, acc =>
      match stepSt c st with
      | .none => false
      | .some st' =>
          let acc' := c :: acc
          match cs with
          | [] => checkLeaf acc'
          | _ :: _ => cyc2 st' acc' [] cs || stream31 cs st' acc'

def stream31Mid (pre : List Sym) : List Sym → St → List Sym → Bool
  | [], _, _ => false
  | c :: cs, st, acc =>
      match stepSt c st with
      | .none => false
      | .some st' =>
          let acc' := c :: acc
          match cs with
          | [] => s21_open pre st' acc'
          | _ :: _ => run2 cs pre st' acc' || stream31Mid pre cs st' acc'

def split31 (st : St) (acc : List Sym) : List Sym → List Sym → Bool
  | _, [] => false
  | preRev, c :: cs =>
      match cs with
      | [] => false
      | _ :: _ =>
          let preRev' := c :: preRev
          stream31Mid preRev'.reverse cs st acc || split31 st acc preRev' cs

def s31_open (a : List Sym) (st : St) (acc : List Sym) : Bool :=
  stream31 a st acc || split31 st acc [] a

def s31_forb (forb : List Sym) (st : St) (acc : List Sym) : Bool :=
  split31 st acc [] forb

def stream42 (other : List Sym) : List Sym → St → List Sym → Bool
  | [], _, _ => false
  | c :: cs, st, acc =>
      match stepSt c st with
      | .none => false
      | .some st' =>
          let acc' := c :: acc
          match cs with
          | [] => s31_open other st' acc'
          | _ :: _ => s32_forb cs other st' acc' || stream42 other cs st' acc'

def stream42Mid (pre other : List Sym) : List Sym → St → List Sym → Bool
  | [], _, _ => false
  | c :: cs, st, acc =>
      match stepSt c st with
      | .none => false
      | .some st' =>
          let acc' := c :: acc
          match cs with
          | [] => s32_open pre other st' acc'
          | _ :: _ => s33_forb cs pre other st' acc' || stream42Mid pre other cs st' acc'

def split42 (other : List Sym) (st : St) (acc : List Sym) : List Sym → List Sym → Bool
  | _, [] => false
  | preRev, c :: cs =>
      match cs with
      | [] => false
      | _ :: _ =>
          let preRev' := c :: preRev
          stream42Mid preRev'.reverse other cs st acc || split42 other st acc preRev' cs

def s42_forb (forb a : List Sym) (st : St) (acc : List Sym) : Bool :=
  split42 a st acc [] forb ||
  stream42 forb a st acc || split42 forb st acc [] a

def stream41 : List Sym → St → List Sym → Bool
  | [], _, _ => false
  | c :: cs, st, acc =>
      match stepSt c st with
      | .none => false
      | .some st' =>
          let acc' := c :: acc
          match cs with
          | [] => checkLeaf acc'
          | _ :: _ => s31_forb cs st' acc' || stream41 cs st' acc'

def stream41Mid (pre : List Sym) : List Sym → St → List Sym → Bool
  | [], _, _ => false
  | c :: cs, st, acc =>
      match stepSt c st with
      | .none => false
      | .some st' =>
          let acc' := c :: acc
          match cs with
          | [] => s31_open pre st' acc'
          | _ :: _ => s32_forb cs pre st' acc' || stream41Mid pre cs st' acc'

def split41 (st : St) (acc : List Sym) : List Sym → List Sym → Bool
  | _, [] => false
  | preRev, c :: cs =>
      match cs with
      | [] => false
      | _ :: _ =>
          let preRev' := c :: preRev
          stream41Mid preRev'.reverse cs st acc || split41 st acc preRev' cs

def s41_open (a : List Sym) (st : St) (acc : List Sym) : Bool :=
  stream41 a st acc || split41 st acc [] a

def s41_forb (forb : List Sym) (st : St) (acc : List Sym) : Bool :=
  split41 st acc [] forb

def stream5_0 : List Sym → St → List Sym → Bool
  | [], _, _ => false
  | c :: cs, st, acc =>
      match stepSt c st with
      | .none => false
      | .some st' =>
          let acc' := c :: acc
          match cs with
          | [] => checkLeaf acc'
          | _ :: _ => s41_forb cs st' acc' || stream5_0 cs st' acc'

def stream5_pos (pre : List Sym) : List Sym → St → List Sym → Bool
  | [], _, _ => false
  | c :: cs, st, acc =>
      match stepSt c st with
      | .none => false
      | .some st' =>
          let acc' := c :: acc
          match cs with
          | [] => s41_open pre st' acc'
          | _ :: _ => s42_forb cs pre st' acc' || stream5_pos pre cs st' acc'

def checkL (l : Nat) : Bool :=
  match l with
  | 0 => !stream5_0 Ws initSt []
  | l' + 1 => !stream5_pos (Ws.take (l' + 1)) (Ws.drop (l' + 1)) initSt []

/-- Inductive characterization of non-adjacent interval coverings in at most `k` pieces. -/
inductive CanCover : Nat → List (Bool × List Sym) → List Sym → Prop
  | nil {k : Nat} : CanCover k [] []
  | takeFull {k : Nat} {segs others : List (Bool × List Sym)} {seg V : List Sym} :
      segs.Perm ((true, seg) :: others) →
      seg ≠ [] →
      CanCover k (others.map fun p => (true, p.2)) V →
      CanCover (k + 1) segs (seg ++ V)
  | takePrefix {k : Nat} {segs others : List (Bool × List Sym)} {mid suf V : List Sym} :
      segs.Perm ((true, mid ++ suf) :: others) →
      mid ≠ [] → suf ≠ [] →
      CanCover k ((false, suf) :: others.map fun p => (true, p.2)) V →
      CanCover (k + 1) segs (mid ++ V)
  | takeSuffix {k : Nat} {segs others : List (Bool × List Sym)} {cs : Bool} {pre mid V : List Sym} :
      segs.Perm ((cs, pre ++ mid) :: others) →
      pre ≠ [] → mid ≠ [] →
      CanCover k ((true, pre) :: others.map fun p => (true, p.2)) V →
      CanCover (k + 1) segs (mid ++ V)
  | takeMiddle {k : Nat} {segs others : List (Bool × List Sym)} {cs : Bool}
      {pre mid suf V : List Sym} :
      segs.Perm ((cs, pre ++ mid ++ suf) :: others) →
      pre ≠ [] → mid ≠ [] → suf ≠ [] →
      CanCover k ((false, suf) :: (true, pre) :: others.map fun p => (true, p.2)) V →
      CanCover (k + 1) segs (mid ++ V)

theorem CanCover.length_le {k : Nat} {segs : List (Bool × List Sym)} {V : List Sym}
    (h : CanCover k segs V) : segs.length ≤ k := by
  induction h with
  | nil => exact Nat.zero_le _
  | takeFull hp _ _ ih => rw [hp.length_eq]; simp at ih ⊢; omega
  | takePrefix hp _ _ _ ih => rw [hp.length_eq]; simp at ih ⊢; omega
  | takeSuffix hp _ _ _ ih => rw [hp.length_eq]; simp at ih ⊢; omega
  | takeMiddle hp _ _ _ _ ih => rw [hp.length_eq]; simp at ih ⊢; omega

theorem CanCover.mono {k1 k2 : Nat} {segs : List (Bool × List Sym)} {V : List Sym}
    (h : CanCover k1 segs V) (hle : k1 ≤ k2) : CanCover k2 segs V := by
  induction h generalizing k2 with
  | nil => exact CanCover.nil
  | takeFull hp hne _ ih =>
    cases k2 with | zero => omega | succ k2' => exact CanCover.takeFull hp hne (ih (by omega))
  | takePrefix hp h1 h2 _ ih =>
    cases k2 with | zero => omega | succ k2' => exact CanCover.takePrefix hp h1 h2 (ih (by omega))
  | takeSuffix hp h1 h2 _ ih =>
    cases k2 with | zero => omega | succ k2' => exact CanCover.takeSuffix hp h1 h2 (ih (by omega))
  | takeMiddle hp h1 h2 h3 _ ih =>
    cases k2 with | zero => omega | succ k2' => exact CanCover.takeMiddle hp h1 h2 h3 (ih (by omega))

theorem CanCover.nil_eq {k : Nat} {V : List Sym} (h : CanCover k [] V) : V = [] := by
  cases h with
  | nil => rfl
  | takeFull hp => exact absurd hp.length_eq (by simp)
  | takePrefix hp => exact absurd hp.length_eq (by simp)
  | takeSuffix hp => exact absurd hp.length_eq (by simp)
  | takeMiddle hp => exact absurd hp.length_eq (by simp)

theorem perm_singleton_inv {α : Type} {x y : α} {ys : List α} (h : [x].Perm (y :: ys)) :
    y = x ∧ ys = [] := by
  have hlen := h.length_eq
  simp only [List.length_cons, List.length_nil, Nat.add_right_cancel_iff] at hlen
  have hys : ys = [] := List.eq_nil_of_length_eq_zero hlen.symm
  subst hys
  have hm : y ∈ ([x] : List α) := h.mem_iff.2 List.mem_cons_self
  simp at hm
  exact ⟨hm, rfl⟩

theorem perm_pair_inv {α : Type} {a b y : α} {ys : List α} (h : [a, b].Perm (y :: ys)) :
    (y = a ∧ ys = [b]) ∨ (y = b ∧ ys = [a]) := by
  have hm : y ∈ ([a, b] : List α) := h.mem_iff.2 List.mem_cons_self
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl
  · left
    have h1 := (List.perm_cons y).1 h
    have h2 : ys = [b] := (List.perm_singleton.1 h1.symm)
    exact ⟨rfl, h2⟩
  · right
    have hsw : [a, y].Perm [y, a] := List.Perm.swap y a []
    have h1 := (List.perm_cons y).1 (hsw.symm.trans h)
    have h2 : ys = [a] := (List.perm_singleton.1 h1.symm)
    exact ⟨rfl, h2⟩

theorem perm_triple_inv {α : Type} {f a b y : α} {ys : List α} (h : [f, a, b].Perm (y :: ys)) :
    (y = f ∧ ys.Perm [a, b]) ∨ (y = a ∧ ys.Perm [f, b]) ∨ (y = b ∧ ys.Perm [f, a]) := by
  have hm : y ∈ ([f, a, b] : List α) := h.mem_iff.2 List.mem_cons_self
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl
  · exact Or.inl ⟨rfl, ((List.perm_cons y).1 h).symm⟩
  · right; left
    have h1 : [f, y, b].Perm [y, f, b] := List.Perm.swap y f [b]
    exact ⟨rfl, ((List.perm_cons y).1 (h1.symm.trans h)).symm⟩
  · right; right
    have h1 : [f, a, y].Perm [y, f, a] :=
      (List.Perm.cons f (List.Perm.swap y a [])).trans (List.Perm.swap y f [a])
    exact ⟨rfl, ((List.perm_cons y).1 (h1.symm.trans h)).symm⟩

theorem CanCover.not_one_forb {s V : List Sym} (h : CanCover 1 [(false, s)] V) : False := by
  cases h with
  | takeFull hp => have := (perm_singleton_inv hp).1; simp at this
  | takePrefix hp => have := (perm_singleton_inv hp).1; simp at this
  | takeSuffix _ _ _ hc => exact absurd hc.length_le (by simp)
  | takeMiddle _ _ _ _ hc => exact absurd hc.length_le (by simp)

theorem CanCover.perm {k : Nat} {s1 s2 : List (Bool × List Sym)} {V : List Sym}
    (hp : s1.Perm s2) (h : CanCover k s1 V) : CanCover k s2 V := by
  cases h with
  | nil => rw [hp.symm.eq_nil]; exact CanCover.nil
  | takeFull h1 h2 h3 => exact CanCover.takeFull (hp.symm.trans h1) h2 h3
  | takePrefix h1 h2 h3 h4 => exact CanCover.takePrefix (hp.symm.trans h1) h2 h3 h4
  | takeSuffix h1 h2 h3 h4 => exact CanCover.takeSuffix (hp.symm.trans h1) h2 h3 h4
  | takeMiddle h1 h2 h3 h4 h5 => exact CanCover.takeMiddle (hp.symm.trans h1) h2 h3 h4 h5

-- Soundness of the unrolled search functions, bottom-up from k = 1 to k = 5

theorem run1_sound {Full : List Sym} (hleaf : checkLeaf Full.reverse = true) :
    ∀ (a : List Sym) (st : St) (acc : List Sym),
      StOK st a → acc.reverse ++ a = Full → run1 a st acc = true := by
  intro a
  induction a with
  | nil =>
    intro st acc _ hacc
    have : acc = Full.reverse := by
      have h1 : acc.reverse = Full := by simpa using hacc
      rw [← h1, List.reverse_reverse]
    simpa [run1, this] using hleaf
  | cons c cs ih =>
    intro st acc hst hacc
    obtain ⟨st', est, hst'⟩ := stepSt_sound hst
    unfold run1; rw [est]
    exact ih st' (c :: acc) hst' (by simpa [List.append_assoc] using hacc)

theorem run2_sound {Full : List Sym} (hleaf : checkLeaf Full.reverse = true) (b : List Sym) :
    ∀ (a : List Sym) (st : St) (acc : List Sym),
      StOK st (a ++ b) → acc.reverse ++ (a ++ b) = Full → run2 b a st acc = true := by
  intro a
  induction a with
  | nil =>
    intro st acc hst hacc
    exact run1_sound hleaf b st acc (by simpa using hst) (by simpa using hacc)
  | cons c cs ih =>
    intro st acc hst hacc
    obtain ⟨st', est, hst'⟩ := stepSt_sound (by simpa using hst)
    unfold run2; rw [est]
    exact ih st' (c :: acc) hst' (by simpa [List.append_assoc] using hacc)

theorem cyc2_sound_aux {Full : List Sym} (hleaf : checkLeaf Full.reverse = true)
    (st : St) (acc : List Sym) :
    ∀ (rest preRev pre mid : List Sym),
      preRev.reverse ++ rest = pre ++ mid → preRev.length < pre.length → mid ≠ [] →
      StOK st (mid ++ pre) → acc.reverse ++ (mid ++ pre) = Full →
      cyc2 st acc preRev rest = true := by
  intro rest
  induction rest with
  | nil =>
    intro preRev pre mid heq hlt hmid
    have hl := congrArg List.length heq
    simp only [List.length_append, List.length_reverse, List.length_nil] at hl
    have := List.length_pos_of_ne_nil hmid; omega
  | cons c cs ih =>
    intro preRev pre mid heq hlt hmid hst hacc
    cases cs with
    | nil =>
      have hl := congrArg List.length heq
      simp only [List.length_append, List.length_reverse, List.length_cons, List.length_nil] at hl
      have := List.length_pos_of_ne_nil hmid; omega
    | cons d ds =>
      by_cases hlen : preRev.length + 1 = pre.length
      · have h1 : (c :: preRev).reverse ++ (d :: ds) = pre ++ mid := by
          simpa [List.reverse_cons, List.append_assoc] using heq
        have ⟨hpre, hmid_eq⟩ := List.append_inj h1 (by simpa using hlen)
        have hr := run2_sound hleaf pre mid st acc hst hacc
        unfold cyc2; dsimp only; rw [hpre, hmid_eq, hr]; rfl
      · have hih := ih (c :: preRev) pre mid
          (by simpa [List.reverse_cons, List.append_assoc] using heq)
          (by simp; omega) hmid hst hacc
        unfold cyc2; dsimp only; rw [hih, Bool.or_true]

theorem cyc2_sound {Full : List Sym} (hleaf : checkLeaf Full.reverse = true)
    {a V : List Sym} {st : St} {acc : List Sym}
    (hc : CanCover 2 [(false, a)] V) (hst : StOK st V) (hacc : acc.reverse ++ V = Full) :
    cyc2 st acc [] a = true := by
  cases hc with
  | takeFull hp => have := (perm_singleton_inv hp).1; simp at this
  | takePrefix hp => have := (perm_singleton_inv hp).1; simp at this
  | takeMiddle _ _ _ _ hc' => exact absurd hc'.length_le (by simp)
  | @takeSuffix _ _ others cs pre mid V' hp hpre hmid hc' =>
    obtain ⟨h1, rfl⟩ := perm_singleton_inv hp
    injection h1 with _ ha
    cases hc' with
    | @takeFull _ _ others2 seg2 V2 hp2 _ hc2 =>
      obtain ⟨h2, rfl⟩ := perm_singleton_inv hp2
      injection h2 with _ hseg; subst hseg
      have hv : V2 = [] := hc2.nil_eq; subst hv
      simp only [List.append_nil] at hst hacc
      exact cyc2_sound_aux hleaf st acc a [] seg2 mid (by simpa using ha.symm)
        (List.length_pos_of_ne_nil hpre) hmid hst hacc
    | takePrefix _ _ _ hc2 => exact absurd hc2.length_le (by simp)
    | takeSuffix _ _ _ hc2 => exact absurd hc2.length_le (by simp)
    | takeMiddle _ _ _ _ hc2 => exact absurd hc2.length_le (by simp)

theorem s21_open_sound {Full : List Sym} (hleaf : checkLeaf Full.reverse = true)
    {a V : List Sym} {st : St} {acc : List Sym}
    (hc : CanCover 2 [(true, a)] V) (hst : StOK st V) (hacc : acc.reverse ++ V = Full) :
    s21_open a st acc = true := by
  unfold s21_open
  cases hc with
  | @takeFull _ _ others seg V' hp _ hc' =>
    obtain ⟨h1, rfl⟩ := perm_singleton_inv hp
    injection h1 with _ ha; subst ha
    have hv := hc'.nil_eq; subst hv
    simp only [List.append_nil] at hst hacc
    rw [run1_sound hleaf seg st acc hst hacc]; rfl
  | @takePrefix _ _ others mid suf V' hp _ _ hc' =>
    obtain ⟨_, rfl⟩ := perm_singleton_inv hp
    exact absurd hc' CanCover.not_one_forb
  | @takeSuffix _ _ others cs pre mid V' hp hpre hmid hc' =>
    obtain ⟨h1, rfl⟩ := perm_singleton_inv hp
    injection h1 with _ ha
    have hc_forb : CanCover 2 [(false, a)] (mid ++ V') :=
      CanCover.takeSuffix (by rw [ha]) hpre hmid hc'
    rw [cyc2_sound hleaf hc_forb hst hacc, Bool.or_true]
  | takeMiddle _ _ _ _ hc' => exact absurd hc'.length_le (by simp)

theorem s22_forb_sound {Full : List Sym} (hleaf : checkLeaf Full.reverse = true)
    {f a V : List Sym} {st : St} {acc : List Sym}
    (hc : CanCover 2 [(false, f), (true, a)] V) (hst : StOK st V) (hacc : acc.reverse ++ V = Full) :
    run2 f a st acc = true := by
  cases hc with
  | @takeFull _ _ others seg V' hp _ hc' =>
    rcases perm_pair_inv hp with ⟨h1, _⟩ | ⟨h1, rfl⟩
    · simp at h1
    · injection h1 with _ ha; subst ha
      cases hc' with
      | @takeFull _ _ others2 seg2 V2 hp2 _ hc2 =>
        obtain ⟨h2, rfl⟩ := perm_singleton_inv hp2
        injection h2 with _ hf; subst hf
        have hv := hc2.nil_eq; subst hv
        simp only [List.append_nil] at hst hacc
        exact run2_sound hleaf seg2 seg st acc hst hacc
      | takePrefix _ _ _ hc2 => exact absurd hc2.length_le (by simp)
      | takeSuffix _ _ _ hc2 => exact absurd hc2.length_le (by simp)
      | takeMiddle _ _ _ _ hc2 => exact absurd hc2.length_le (by simp)
  | takePrefix hp _ _ hc' =>
    have h1 := hp.length_eq; have h2 := hc'.length_le; simp only [List.length_cons, List.length_map, List.length_nil] at h1 h2; omega
  | takeSuffix hp _ _ hc' =>
    have h1 := hp.length_eq; have h2 := hc'.length_le; simp only [List.length_cons, List.length_map, List.length_nil] at h1 h2; omega
  | takeMiddle hp _ _ _ hc' =>
    have h1 := hp.length_eq; have h2 := hc'.length_le; simp only [List.length_cons, List.length_map, List.length_nil] at h1 h2; omega

theorem s22_open_sound {Full : List Sym} (hleaf : checkLeaf Full.reverse = true)
    {a b V : List Sym} {st : St} {acc : List Sym}
    (hc : CanCover 2 [(true, a), (true, b)] V) (hst : StOK st V) (hacc : acc.reverse ++ V = Full) :
    s22_open a b st acc = true := by
  unfold s22_open
  cases hc with
  | @takeFull _ _ others seg V' hp _ hc' =>
    rcases perm_pair_inv hp with ⟨h1, rfl⟩ | ⟨h1, rfl⟩
    · injection h1 with _ ha; subst ha
      cases hc' with
      | @takeFull _ _ others2 seg2 V2 hp2 _ hc2 =>
        obtain ⟨h2, rfl⟩ := perm_singleton_inv hp2
        injection h2 with _ hb; subst hb
        have hv := hc2.nil_eq; subst hv
        simp only [List.append_nil] at hst hacc
        rw [run2_sound hleaf seg2 seg st acc hst hacc]; rfl
      | takePrefix _ _ _ hc2 => exact absurd hc2.length_le (by simp)
      | takeSuffix _ _ _ hc2 => exact absurd hc2.length_le (by simp)
      | takeMiddle _ _ _ _ hc2 => exact absurd hc2.length_le (by simp)
    · injection h1 with _ hb; subst hb
      cases hc' with
      | @takeFull _ _ others2 seg2 V2 hp2 _ hc2 =>
        obtain ⟨h2, rfl⟩ := perm_singleton_inv hp2
        injection h2 with _ ha; subst ha
        have hv := hc2.nil_eq; subst hv
        simp only [List.append_nil] at hst hacc
        rw [run2_sound hleaf seg2 seg st acc hst hacc, Bool.or_true]
      | takePrefix _ _ _ hc2 => exact absurd hc2.length_le (by simp)
      | takeSuffix _ _ _ hc2 => exact absurd hc2.length_le (by simp)
      | takeMiddle _ _ _ _ hc2 => exact absurd hc2.length_le (by simp)
  | takePrefix hp _ _ hc' =>
    have h1 := hp.length_eq; have h2 := hc'.length_le; simp only [List.length_cons, List.length_map, List.length_nil] at h1 h2; omega
  | takeSuffix hp _ _ hc' =>
    have h1 := hp.length_eq; have h2 := hc'.length_le; simp only [List.length_cons, List.length_map, List.length_nil] at h1 h2; omega
  | takeMiddle hp _ _ _ hc' =>
    have h1 := hp.length_eq; have h2 := hc'.length_le; simp only [List.length_cons, List.length_map, List.length_nil] at h1 h2; omega

theorem runTo22_sound {Full : List Sym} (hleaf : checkLeaf Full.reverse = true) (b c : List Sym) :
    ∀ (a V : List Sym) (st : St) (acc : List Sym),
      CanCover 2 [(true, b), (true, c)] V →
      StOK st (a ++ V) → acc.reverse ++ (a ++ V) = Full → runTo22 b c a st acc = true := by
  intro a
  induction a with
  | nil =>
    intro V st acc hc hst hacc
    exact s22_open_sound hleaf hc (by simpa using hst) (by simpa using hacc)
  | cons x xs ih =>
    intro V st acc hc hst hacc
    obtain ⟨st', est, hst'⟩ := stepSt_sound (by simpa using hst)
    unfold runTo22; rw [est]
    exact ih V st' (x :: acc) hc hst' (by simpa [List.append_assoc] using hacc)

theorem s33_forb_sound {Full : List Sym} (hleaf : checkLeaf Full.reverse = true)
    {f a b V : List Sym} {st : St} {acc : List Sym}
    (hc : CanCover 3 [(false, f), (true, a), (true, b)] V)
    (hst : StOK st V) (hacc : acc.reverse ++ V = Full) :
    s33_forb f a b st acc = true := by
  unfold s33_forb
  cases hc with
  | @takeFull _ _ others seg V' hp _ hc' =>
    rcases perm_triple_inv hp with ⟨h1, _⟩ | ⟨h1, ho⟩ | ⟨h1, ho⟩
    · simp at h1
    · injection h1 with _ ha; subst ha
      have hc2 : CanCover 2 [(true, f), (true, b)] V' :=
        hc'.perm (by simpa using ho.map (fun p => (true, p.2)))
      rw [runTo22_sound hleaf f b seg V' st acc hc2 hst hacc]; rfl
    · injection h1 with _ hb; subst hb
      have hc2 : CanCover 2 [(true, f), (true, a)] V' :=
        hc'.perm (by simpa using ho.map (fun p => (true, p.2)))
      rw [runTo22_sound hleaf f a seg V' st acc hc2 hst hacc, Bool.or_true]
  | takePrefix hp _ _ hc' =>
    have h1 := hp.length_eq; have h2 := hc'.length_le; simp only [List.length_cons, List.length_map, List.length_nil] at h1 h2; omega
  | takeSuffix hp _ _ hc' =>
    have h1 := hp.length_eq; have h2 := hc'.length_le; simp only [List.length_cons, List.length_map, List.length_nil] at h1 h2; omega
  | takeMiddle hp _ _ _ hc' =>
    have h1 := hp.length_eq; have h2 := hc'.length_le; simp only [List.length_cons, List.length_map, List.length_nil] at h1 h2; omega

theorem stream32_full {Full : List Sym} (hleaf : checkLeaf Full.reverse = true) (other : List Sym) :
    ∀ (a V : List Sym) (st : St) (acc : List Sym), a ≠ [] →
      CanCover 2 [(true, other)] V →
      StOK st (a ++ V) → acc.reverse ++ (a ++ V) = Full → stream32 other a st acc = true := by
  intro a
  induction a with
  | nil => intro _ _ _ h; exact absurd rfl h
  | cons c cs ih =>
    intro V st acc _ hc hst hacc
    obtain ⟨st', est, hst'⟩ := stepSt_sound (by simpa using hst)
    unfold stream32; rw [est]; dsimp only
    cases cs with
    | nil => exact s21_open_sound hleaf hc (by simpa using hst') (by simpa using hacc)
    | cons d ds =>
      have hih := ih V st' (c :: acc) (by simp) hc hst' (by simpa [List.append_assoc] using hacc)
      rw [hih, Bool.or_true]

theorem stream32_split {Full : List Sym} (hleaf : checkLeaf Full.reverse = true) (other : List Sym) :
    ∀ (mid suf V : List Sym) (st : St) (acc : List Sym), mid ≠ [] → suf ≠ [] →
      CanCover 2 [(false, suf), (true, other)] V →
      StOK st (mid ++ V) → acc.reverse ++ (mid ++ V) = Full →
      stream32 other (mid ++ suf) st acc = true := by
  intro mid
  induction mid with
  | nil => intro _ _ _ _ h; exact absurd rfl h
  | cons c cs ih =>
    intro suf V st acc _ hsuf hc hst hacc
    obtain ⟨st', est, hst'⟩ := stepSt_sound (by simpa using hst)
    cases cs with
    | nil =>
      cases suf with
      | nil => exact absurd rfl hsuf
      | cons d ds =>
        have hr := s22_forb_sound hleaf (acc := c :: acc) hc hst' (by simpa [List.append_assoc] using hacc)
        rw [List.singleton_append]; unfold stream32; rw [est]; dsimp only; rw [hr]; rfl
    | cons d ds =>
      have hih := ih suf V st' (c :: acc) (by simp) hsuf hc hst' (by simpa [List.append_assoc] using hacc)
      change stream32 other (c :: (d :: (ds ++ suf))) st acc = true
      unfold stream32; rw [est]; dsimp only; rw [List.cons_append] at hih; rw [hih, Bool.or_true]

theorem split32_sound {Full : List Sym} (hleaf : checkLeaf Full.reverse = true)
    (other : List Sym) (st : St) (acc : List Sym) :
    ∀ (rest preRev pre mid V : List Sym),
      preRev.reverse ++ rest = pre ++ mid → preRev.length < pre.length → mid ≠ [] →
      CanCover 2 [(true, pre), (true, other)] V →
      StOK st (mid ++ V) → acc.reverse ++ (mid ++ V) = Full →
      split32 other st acc preRev rest = true := by
  intro rest
  induction rest with
  | nil =>
    intro preRev pre mid _ heq hlt hmid
    have hl := congrArg List.length heq
    simp only [List.length_append, List.length_reverse, List.length_nil] at hl
    have := List.length_pos_of_ne_nil hmid; omega
  | cons c cs ih =>
    intro preRev pre mid V heq hlt hmid hc hst hacc
    cases cs with
    | nil =>
      have hl := congrArg List.length heq
      simp only [List.length_append, List.length_reverse, List.length_cons, List.length_nil] at hl
      have := List.length_pos_of_ne_nil hmid; omega
    | cons d ds =>
      by_cases hlen : preRev.length + 1 = pre.length
      · have h1 : (c :: preRev).reverse ++ (d :: ds) = pre ++ mid := by
          simpa [List.reverse_cons, List.append_assoc] using heq
        have ⟨hpre, hmid_eq⟩ := List.append_inj h1 (by simpa using hlen)
        have hr := runTo22_sound hleaf pre other mid V st acc hc hst hacc
        unfold split32; dsimp only; rw [hpre, hmid_eq, hr]; rfl
      · have hih := ih (c :: preRev) pre mid V
          (by simpa [List.reverse_cons, List.append_assoc] using heq) (by simp; omega) hmid hc hst hacc
        unfold split32; dsimp only; rw [hih, Bool.or_true]

theorem s32_open_sound {Full : List Sym} (hleaf : checkLeaf Full.reverse = true)
    {a b V : List Sym} {st : St} {acc : List Sym}
    (hc : CanCover 3 [(true, a), (true, b)] V) (hst : StOK st V) (hacc : acc.reverse ++ V = Full) :
    s32_open a b st acc = true := by
  unfold s32_open
  cases hc with
  | @takeFull _ _ others seg V' hp hne hc' =>
    rcases perm_pair_inv hp with ⟨h1, rfl⟩ | ⟨h1, rfl⟩
    · injection h1 with _ ha; subst ha
      rw [stream32_full hleaf b seg V' st acc hne hc' hst hacc]; simp
    · injection h1 with _ hb; subst hb
      rw [stream32_full hleaf a seg V' st acc hne hc' hst hacc]; simp
  | @takePrefix _ _ others mid suf V' hp h1 h2 hc' =>
    rcases perm_pair_inv hp with ⟨he, rfl⟩ | ⟨he, rfl⟩
    · injection he with _ ha; subst ha
      rw [stream32_split hleaf b mid suf V' st acc h1 h2 hc' hst hacc]; simp
    · injection he with _ hb; subst hb
      rw [stream32_split hleaf a mid suf V' st acc h1 h2 hc' hst hacc]; simp
  | @takeSuffix _ _ others cs pre mid V' hp h1 h2 hc' =>
    rcases perm_pair_inv hp with ⟨he, rfl⟩ | ⟨he, rfl⟩
    · injection he with _ ha; subst ha
      rw [split32_sound hleaf b st acc (pre ++ mid) [] pre mid V' rfl (List.length_pos_of_ne_nil h1) h2 hc' hst hacc]; simp
    · injection he with _ hb; subst hb
      rw [split32_sound hleaf a st acc (pre ++ mid) [] pre mid V' rfl (List.length_pos_of_ne_nil h1) h2 hc' hst hacc]; simp
  | takeMiddle hp _ _ _ hc' =>
    have h1 := hp.length_eq; have h2 := hc'.length_le; simp only [List.length_cons, List.length_map, List.length_nil] at h1 h2; omega

theorem s32_forb_sound {Full : List Sym} (hleaf : checkLeaf Full.reverse = true)
    {f a V : List Sym} {st : St} {acc : List Sym}
    (hc : CanCover 3 [(false, f), (true, a)] V) (hst : StOK st V) (hacc : acc.reverse ++ V = Full) :
    s32_forb f a st acc = true := by
  unfold s32_forb
  cases hc with
  | @takeFull _ _ others seg V' hp hne hc' =>
    rcases perm_pair_inv hp with ⟨h1, _⟩ | ⟨h1, rfl⟩
    · simp at h1
    · injection h1 with _ ha; subst ha
      rw [stream32_full hleaf f seg V' st acc hne hc' hst hacc]; simp
  | @takePrefix _ _ others mid suf V' hp h1 h2 hc' =>
    rcases perm_pair_inv hp with ⟨he, _⟩ | ⟨he, rfl⟩
    · simp at he
    · injection he with _ ha; subst ha
      rw [stream32_split hleaf f mid suf V' st acc h1 h2 hc' hst hacc]; simp
  | @takeSuffix _ _ others cs pre mid V' hp h1 h2 hc' =>
    rcases perm_pair_inv hp with ⟨he, rfl⟩ | ⟨he, rfl⟩
    · injection he with _ hf; subst hf
      rw [split32_sound hleaf a st acc (pre ++ mid) [] pre mid V' rfl (List.length_pos_of_ne_nil h1) h2 hc' hst hacc]; simp
    · injection he with _ ha; subst ha
      rw [split32_sound hleaf f st acc (pre ++ mid) [] pre mid V' rfl (List.length_pos_of_ne_nil h1) h2 hc' hst hacc]; simp
  | takeMiddle hp _ _ _ hc' =>
    have h1 := hp.length_eq; have h2 := hc'.length_le; simp only [List.length_cons, List.length_map, List.length_nil] at h1 h2; omega

theorem stream31_full {Full : List Sym} (hleaf : checkLeaf Full.reverse = true) :
    ∀ (a : List Sym) (st : St) (acc : List Sym), a ≠ [] →
      StOK st a → acc.reverse ++ a = Full → stream31 a st acc = true := by
  intro a
  induction a with
  | nil => intro _ _ h; exact absurd rfl h
  | cons c cs ih =>
    intro st acc _ hst hacc
    obtain ⟨st', est, hst'⟩ := stepSt_sound hst
    unfold stream31; rw [est]; dsimp only
    cases cs with
    | nil =>
      have : c :: acc = Full.reverse := by
        have h1 : (c :: acc).reverse = Full := by simpa using hacc
        rw [← h1, List.reverse_reverse]
      rw [this]; exact hleaf
    | cons d ds =>
      have hih := ih st' (c :: acc) (by simp) hst' (by simpa [List.append_assoc] using hacc)
      rw [hih, Bool.or_true]

theorem stream31_split {Full : List Sym} (hleaf : checkLeaf Full.reverse = true) :
    ∀ (mid suf V : List Sym) (st : St) (acc : List Sym), mid ≠ [] → suf ≠ [] →
      CanCover 2 [(false, suf)] V →
      StOK st (mid ++ V) → acc.reverse ++ (mid ++ V) = Full →
      stream31 (mid ++ suf) st acc = true := by
  intro mid
  induction mid with
  | nil => intro _ _ _ _ h; exact absurd rfl h
  | cons c cs ih =>
    intro suf V st acc _ hsuf hc hst hacc
    obtain ⟨st', est, hst'⟩ := stepSt_sound (by simpa using hst)
    cases cs with
    | nil =>
      cases suf with
      | nil => exact absurd rfl hsuf
      | cons d ds =>
        have hr := cyc2_sound hleaf (acc := c :: acc) hc hst' (by simpa [List.append_assoc] using hacc)
        rw [List.singleton_append]; unfold stream31; rw [est]; dsimp only; rw [hr]; rfl
    | cons d ds =>
      have hih := ih suf V st' (c :: acc) (by simp) hsuf hc hst' (by simpa [List.append_assoc] using hacc)
      change stream31 (c :: (d :: (ds ++ suf))) st acc = true
      unfold stream31; rw [est]; dsimp only; rw [List.cons_append] at hih; rw [hih, Bool.or_true]

theorem stream31Mid_full {Full : List Sym} (hleaf : checkLeaf Full.reverse = true) (pre : List Sym) :
    ∀ (mid V : List Sym) (st : St) (acc : List Sym), mid ≠ [] →
      CanCover 2 [(true, pre)] V →
      StOK st (mid ++ V) → acc.reverse ++ (mid ++ V) = Full →
      stream31Mid pre mid st acc = true := by
  intro mid
  induction mid with
  | nil => intro _ _ _ h; exact absurd rfl h
  | cons c cs ih =>
    intro V st acc _ hc hst hacc
    obtain ⟨st', est, hst'⟩ := stepSt_sound (by simpa using hst)
    unfold stream31Mid; rw [est]; dsimp only
    cases cs with
    | nil => exact s21_open_sound hleaf hc (by simpa using hst') (by simpa using hacc)
    | cons d ds =>
      have hih := ih V st' (c :: acc) (by simp) hc hst' (by simpa [List.append_assoc] using hacc)
      rw [hih, Bool.or_true]

theorem stream31Mid_split {Full : List Sym} (hleaf : checkLeaf Full.reverse = true) (pre : List Sym) :
    ∀ (mid suf V : List Sym) (st : St) (acc : List Sym), mid ≠ [] → suf ≠ [] →
      CanCover 2 [(false, suf), (true, pre)] V →
      StOK st (mid ++ V) → acc.reverse ++ (mid ++ V) = Full →
      stream31Mid pre (mid ++ suf) st acc = true := by
  intro mid
  induction mid with
  | nil => intro _ _ _ _ h; exact absurd rfl h
  | cons c cs ih =>
    intro suf V st acc _ hsuf hc hst hacc
    obtain ⟨st', est, hst'⟩ := stepSt_sound (by simpa using hst)
    cases cs with
    | nil =>
      cases suf with
      | nil => exact absurd rfl hsuf
      | cons d ds =>
        have hr := s22_forb_sound hleaf (acc := c :: acc) hc hst' (by simpa [List.append_assoc] using hacc)
        rw [List.singleton_append]; unfold stream31Mid; rw [est]; dsimp only; rw [hr]; rfl
    | cons d ds =>
      have hih := ih suf V st' (c :: acc) (by simp) hsuf hc hst' (by simpa [List.append_assoc] using hacc)
      change stream31Mid pre (c :: (d :: (ds ++ suf))) st acc = true
      unfold stream31Mid; rw [est]; dsimp only; rw [List.cons_append] at hih; rw [hih, Bool.or_true]

theorem split31_sound {st : St} {acc : List Sym} :
    ∀ (rest preRev pre tail : List Sym),
      preRev.reverse ++ rest = pre ++ tail → preRev.length < pre.length → tail ≠ [] →
      stream31Mid pre tail st acc = true →
      split31 st acc preRev rest = true := by
  intro rest
  induction rest with
  | nil =>
    intro preRev pre tail heq hlt ht
    have hl := congrArg List.length heq
    simp only [List.length_append, List.length_reverse, List.length_nil] at hl
    have := List.length_pos_of_ne_nil ht; omega
  | cons c cs ih =>
    intro preRev pre tail heq hlt ht hsm
    cases cs with
    | nil =>
      have hl := congrArg List.length heq
      simp only [List.length_append, List.length_reverse, List.length_cons, List.length_nil] at hl
      have := List.length_pos_of_ne_nil ht; omega
    | cons d ds =>
      by_cases hlen : preRev.length + 1 = pre.length
      · have h1 : (c :: preRev).reverse ++ (d :: ds) = pre ++ tail := by
          simpa [List.reverse_cons, List.append_assoc] using heq
        have ⟨hpre, htail⟩ := List.append_inj h1 (by simpa using hlen)
        unfold split31; dsimp only; rw [hpre, htail, hsm]; rfl
      · have hih := ih (c :: preRev) pre tail
          (by simpa [List.reverse_cons, List.append_assoc] using heq) (by simp; omega) ht hsm
        unfold split31; dsimp only; rw [hih, Bool.or_true]

theorem s31_forb_sound {Full : List Sym} (hleaf : checkLeaf Full.reverse = true)
    {f V : List Sym} {st : St} {acc : List Sym}
    (hc : CanCover 3 [(false, f)] V) (hst : StOK st V) (hacc : acc.reverse ++ V = Full) :
    s31_forb f st acc = true := by
  unfold s31_forb
  cases hc with
  | takeFull hp => have := (perm_singleton_inv hp).1; simp at this
  | takePrefix hp => have := (perm_singleton_inv hp).1; simp at this
  | @takeSuffix _ _ others cs pre mid V' hp h1 h2 hc' =>
    obtain ⟨he, rfl⟩ := perm_singleton_inv hp
    injection he with _ hf; subst hf
    exact split31_sound (pre ++ mid) [] pre mid rfl (List.length_pos_of_ne_nil h1) h2
      (stream31Mid_full hleaf pre mid V' st acc h2 hc' hst hacc)
  | @takeMiddle _ _ others cs pre mid suf V' hp h1 h2 h3 hc' =>
    obtain ⟨he, rfl⟩ := perm_singleton_inv hp
    injection he with _ hf; subst hf
    exact split31_sound (pre ++ mid ++ suf) [] pre (mid ++ suf) (by simp [List.append_assoc])
      (List.length_pos_of_ne_nil h1) (by simp [h2])
      (stream31Mid_split hleaf pre mid suf V' st acc h2 h3 hc' hst hacc)

theorem s31_open_sound {Full : List Sym} (hleaf : checkLeaf Full.reverse = true)
    {a V : List Sym} {st : St} {acc : List Sym}
    (hc : CanCover 3 [(true, a)] V) (hst : StOK st V) (hacc : acc.reverse ++ V = Full) :
    s31_open a st acc = true := by
  unfold s31_open
  cases hc with
  | @takeFull _ _ others seg V' hp hne hc' =>
    obtain ⟨he, rfl⟩ := perm_singleton_inv hp
    injection he with _ ha; subst ha
    have hv := hc'.nil_eq; subst hv
    simp only [List.append_nil] at hst hacc
    rw [stream31_full hleaf seg st acc hne hst hacc]; rfl
  | @takePrefix _ _ others mid suf V' hp h1 h2 hc' =>
    obtain ⟨he, rfl⟩ := perm_singleton_inv hp
    injection he with _ ha; subst ha
    rw [stream31_split hleaf mid suf V' st acc h1 h2 hc' hst hacc]; rfl
  | @takeSuffix _ _ others cs pre mid V' hp h1 h2 hc' =>
    obtain ⟨he, rfl⟩ := perm_singleton_inv hp
    injection he with _ ha
    have hf : CanCover 3 [(false, a)] (mid ++ V') := CanCover.takeSuffix (by rw [ha]) h1 h2 hc'
    have hfb := s31_forb_sound hleaf hf hst hacc; unfold s31_forb at hfb; rw [hfb, Bool.or_true]
  | @takeMiddle _ _ others cs pre mid suf V' hp h1 h2 h3 hc' =>
    obtain ⟨he, rfl⟩ := perm_singleton_inv hp
    injection he with _ ha
    have hf : CanCover 3 [(false, a)] (mid ++ V') := CanCover.takeMiddle (by rw [ha]) h1 h2 h3 hc'
    have hfb := s31_forb_sound hleaf hf hst hacc; unfold s31_forb at hfb; rw [hfb, Bool.or_true]

theorem stream42_full {Full : List Sym} (hleaf : checkLeaf Full.reverse = true) (other : List Sym) :
    ∀ (a V : List Sym) (st : St) (acc : List Sym), a ≠ [] →
      CanCover 3 [(true, other)] V →
      StOK st (a ++ V) → acc.reverse ++ (a ++ V) = Full → stream42 other a st acc = true := by
  intro a
  induction a with
  | nil => intro _ _ _ h; exact absurd rfl h
  | cons c cs ih =>
    intro V st acc _ hc hst hacc
    obtain ⟨st', est, hst'⟩ := stepSt_sound (by simpa using hst)
    unfold stream42; rw [est]; dsimp only
    cases cs with
    | nil => exact s31_open_sound hleaf hc (by simpa using hst') (by simpa using hacc)
    | cons d ds =>
      have hih := ih V st' (c :: acc) (by simp) hc hst' (by simpa [List.append_assoc] using hacc)
      rw [hih, Bool.or_true]

theorem stream42_split {Full : List Sym} (hleaf : checkLeaf Full.reverse = true) (other : List Sym) :
    ∀ (mid suf V : List Sym) (st : St) (acc : List Sym), mid ≠ [] → suf ≠ [] →
      CanCover 3 [(false, suf), (true, other)] V →
      StOK st (mid ++ V) → acc.reverse ++ (mid ++ V) = Full →
      stream42 other (mid ++ suf) st acc = true := by
  intro mid
  induction mid with
  | nil => intro _ _ _ _ h; exact absurd rfl h
  | cons c cs ih =>
    intro suf V st acc _ hsuf hc hst hacc
    obtain ⟨st', est, hst'⟩ := stepSt_sound (by simpa using hst)
    cases cs with
    | nil =>
      cases suf with
      | nil => exact absurd rfl hsuf
      | cons d ds =>
        have hr := s32_forb_sound hleaf (acc := c :: acc) hc hst' (by simpa [List.append_assoc] using hacc)
        rw [List.singleton_append]; unfold stream42; rw [est]; dsimp only; rw [hr]; rfl
    | cons d ds =>
      have hih := ih suf V st' (c :: acc) (by simp) hsuf hc hst' (by simpa [List.append_assoc] using hacc)
      change stream42 other (c :: (d :: (ds ++ suf))) st acc = true
      unfold stream42; rw [est]; dsimp only; rw [List.cons_append] at hih; rw [hih, Bool.or_true]

theorem stream42Mid_full {Full : List Sym} (hleaf : checkLeaf Full.reverse = true) (pre other : List Sym) :
    ∀ (mid V : List Sym) (st : St) (acc : List Sym), mid ≠ [] →
      CanCover 3 [(true, pre), (true, other)] V →
      StOK st (mid ++ V) → acc.reverse ++ (mid ++ V) = Full →
      stream42Mid pre other mid st acc = true := by
  intro mid
  induction mid with
  | nil => intro _ _ _ h; exact absurd rfl h
  | cons c cs ih =>
    intro V st acc _ hc hst hacc
    obtain ⟨st', est, hst'⟩ := stepSt_sound (by simpa using hst)
    unfold stream42Mid; rw [est]; dsimp only
    cases cs with
    | nil => exact s32_open_sound hleaf hc (by simpa using hst') (by simpa using hacc)
    | cons d ds =>
      have hih := ih V st' (c :: acc) (by simp) hc hst' (by simpa [List.append_assoc] using hacc)
      rw [hih, Bool.or_true]

theorem stream42Mid_split {Full : List Sym} (hleaf : checkLeaf Full.reverse = true) (pre other : List Sym) :
    ∀ (mid suf V : List Sym) (st : St) (acc : List Sym), mid ≠ [] → suf ≠ [] →
      CanCover 3 [(false, suf), (true, pre), (true, other)] V →
      StOK st (mid ++ V) → acc.reverse ++ (mid ++ V) = Full →
      stream42Mid pre other (mid ++ suf) st acc = true := by
  intro mid
  induction mid with
  | nil => intro _ _ _ _ h; exact absurd rfl h
  | cons c cs ih =>
    intro suf V st acc _ hsuf hc hst hacc
    obtain ⟨st', est, hst'⟩ := stepSt_sound (by simpa using hst)
    cases cs with
    | nil =>
      cases suf with
      | nil => exact absurd rfl hsuf
      | cons d ds =>
        have hr := s33_forb_sound hleaf (acc := c :: acc) hc hst' (by simpa [List.append_assoc] using hacc)
        rw [List.singleton_append]; unfold stream42Mid; rw [est]; dsimp only; rw [hr]; rfl
    | cons d ds =>
      have hih := ih suf V st' (c :: acc) (by simp) hsuf hc hst' (by simpa [List.append_assoc] using hacc)
      change stream42Mid pre other (c :: (d :: (ds ++ suf))) st acc = true
      unfold stream42Mid; rw [est]; dsimp only; rw [List.cons_append] at hih; rw [hih, Bool.or_true]

theorem split42_sound {other : List Sym} {st : St} {acc : List Sym} :
    ∀ (rest preRev pre tail : List Sym),
      preRev.reverse ++ rest = pre ++ tail → preRev.length < pre.length → tail ≠ [] →
      stream42Mid pre other tail st acc = true →
      split42 other st acc preRev rest = true := by
  intro rest
  induction rest with
  | nil =>
    intro preRev pre tail heq hlt ht
    have hl := congrArg List.length heq
    simp only [List.length_append, List.length_reverse, List.length_nil] at hl
    have := List.length_pos_of_ne_nil ht; omega
  | cons c cs ih =>
    intro preRev pre tail heq hlt ht hsm
    cases cs with
    | nil =>
      have hl := congrArg List.length heq
      simp only [List.length_append, List.length_reverse, List.length_cons, List.length_nil] at hl
      have := List.length_pos_of_ne_nil ht; omega
    | cons d ds =>
      by_cases hlen : preRev.length + 1 = pre.length
      · have h1 : (c :: preRev).reverse ++ (d :: ds) = pre ++ tail := by
          simpa [List.reverse_cons, List.append_assoc] using heq
        have ⟨hpre, htail⟩ := List.append_inj h1 (by simpa using hlen)
        unfold split42; dsimp only; rw [hpre, htail, hsm]; rfl
      · have hih := ih (c :: preRev) pre tail
          (by simpa [List.reverse_cons, List.append_assoc] using heq) (by simp; omega) ht hsm
        unfold split42; dsimp only; rw [hih, Bool.or_true]

theorem s42_forb_sound {Full : List Sym} (hleaf : checkLeaf Full.reverse = true)
    {f a V : List Sym} {st : St} {acc : List Sym}
    (hc : CanCover 4 [(false, f), (true, a)] V) (hst : StOK st V) (hacc : acc.reverse ++ V = Full) :
    s42_forb f a st acc = true := by
  unfold s42_forb
  cases hc with
  | @takeFull _ _ others seg V' hp hne hc' =>
    rcases perm_pair_inv hp with ⟨h1, _⟩ | ⟨h1, rfl⟩
    · simp at h1
    · injection h1 with _ ha; subst ha
      rw [stream42_full hleaf f seg V' st acc hne hc' hst hacc]; simp
  | @takePrefix _ _ others mid suf V' hp h1 h2 hc' =>
    rcases perm_pair_inv hp with ⟨he, _⟩ | ⟨he, rfl⟩
    · simp at he
    · injection he with _ ha; subst ha
      rw [stream42_split hleaf f mid suf V' st acc h1 h2 hc' hst hacc]; simp
  | @takeSuffix _ _ others cs pre mid V' hp h1 h2 hc' =>
    rcases perm_pair_inv hp with ⟨he, rfl⟩ | ⟨he, rfl⟩
    · injection he with _ hf; subst hf
      rw [split42_sound (pre ++ mid) [] pre mid rfl (List.length_pos_of_ne_nil h1) h2
        (stream42Mid_full hleaf pre a mid V' st acc h2 hc' hst hacc)]; simp
    · injection he with _ ha; subst ha
      rw [split42_sound (pre ++ mid) [] pre mid rfl (List.length_pos_of_ne_nil h1) h2
        (stream42Mid_full hleaf pre f mid V' st acc h2 hc' hst hacc)]; simp
  | @takeMiddle _ _ others cs pre mid suf V' hp h1 h2 h3 hc' =>
    rcases perm_pair_inv hp with ⟨he, rfl⟩ | ⟨he, rfl⟩
    · injection he with _ hf; subst hf
      rw [split42_sound (pre ++ mid ++ suf) [] pre (mid ++ suf) (by simp [List.append_assoc])
        (List.length_pos_of_ne_nil h1) (by simp [h2])
        (stream42Mid_split hleaf pre a mid suf V' st acc h2 h3 hc' hst hacc)]; simp
    · injection he with _ ha; subst ha
      rw [split42_sound (pre ++ mid ++ suf) [] pre (mid ++ suf) (by simp [List.append_assoc])
        (List.length_pos_of_ne_nil h1) (by simp [h2])
        (stream42Mid_split hleaf pre f mid suf V' st acc h2 h3 hc' hst hacc)]; simp

theorem stream41_full {Full : List Sym} (hleaf : checkLeaf Full.reverse = true) :
    ∀ (a : List Sym) (st : St) (acc : List Sym), a ≠ [] →
      StOK st a → acc.reverse ++ a = Full → stream41 a st acc = true := by
  intro a
  induction a with
  | nil => intro _ _ h; exact absurd rfl h
  | cons c cs ih =>
    intro st acc _ hst hacc
    obtain ⟨st', est, hst'⟩ := stepSt_sound hst
    unfold stream41; rw [est]; dsimp only
    cases cs with
    | nil =>
      have : c :: acc = Full.reverse := by
        have h1 : (c :: acc).reverse = Full := by simpa using hacc
        rw [← h1, List.reverse_reverse]
      rw [this]; exact hleaf
    | cons d ds =>
      have hih := ih st' (c :: acc) (by simp) hst' (by simpa [List.append_assoc] using hacc)
      rw [hih, Bool.or_true]

theorem stream41_split {Full : List Sym} (hleaf : checkLeaf Full.reverse = true) :
    ∀ (mid suf V : List Sym) (st : St) (acc : List Sym), mid ≠ [] → suf ≠ [] →
      CanCover 3 [(false, suf)] V →
      StOK st (mid ++ V) → acc.reverse ++ (mid ++ V) = Full →
      stream41 (mid ++ suf) st acc = true := by
  intro mid
  induction mid with
  | nil => intro _ _ _ _ h; exact absurd rfl h
  | cons c cs ih =>
    intro suf V st acc _ hsuf hc hst hacc
    obtain ⟨st', est, hst'⟩ := stepSt_sound (by simpa using hst)
    cases cs with
    | nil =>
      cases suf with
      | nil => exact absurd rfl hsuf
      | cons d ds =>
        have hr := s31_forb_sound hleaf (acc := c :: acc) hc hst' (by simpa [List.append_assoc] using hacc)
        rw [List.singleton_append]; unfold stream41; rw [est]; dsimp only; rw [hr]; rfl
    | cons d ds =>
      have hih := ih suf V st' (c :: acc) (by simp) hsuf hc hst' (by simpa [List.append_assoc] using hacc)
      change stream41 (c :: (d :: (ds ++ suf))) st acc = true
      unfold stream41; rw [est]; dsimp only; rw [List.cons_append] at hih; rw [hih, Bool.or_true]

theorem stream41Mid_full {Full : List Sym} (hleaf : checkLeaf Full.reverse = true) (pre : List Sym) :
    ∀ (mid V : List Sym) (st : St) (acc : List Sym), mid ≠ [] →
      CanCover 3 [(true, pre)] V →
      StOK st (mid ++ V) → acc.reverse ++ (mid ++ V) = Full →
      stream41Mid pre mid st acc = true := by
  intro mid
  induction mid with
  | nil => intro _ _ _ h; exact absurd rfl h
  | cons c cs ih =>
    intro V st acc _ hc hst hacc
    obtain ⟨st', est, hst'⟩ := stepSt_sound (by simpa using hst)
    unfold stream41Mid; rw [est]; dsimp only
    cases cs with
    | nil => exact s31_open_sound hleaf hc (by simpa using hst') (by simpa using hacc)
    | cons d ds =>
      have hih := ih V st' (c :: acc) (by simp) hc hst' (by simpa [List.append_assoc] using hacc)
      rw [hih, Bool.or_true]

theorem stream41Mid_split {Full : List Sym} (hleaf : checkLeaf Full.reverse = true) (pre : List Sym) :
    ∀ (mid suf V : List Sym) (st : St) (acc : List Sym), mid ≠ [] → suf ≠ [] →
      CanCover 3 [(false, suf), (true, pre)] V →
      StOK st (mid ++ V) → acc.reverse ++ (mid ++ V) = Full →
      stream41Mid pre (mid ++ suf) st acc = true := by
  intro mid
  induction mid with
  | nil => intro _ _ _ _ h; exact absurd rfl h
  | cons c cs ih =>
    intro suf V st acc _ hsuf hc hst hacc
    obtain ⟨st', est, hst'⟩ := stepSt_sound (by simpa using hst)
    cases cs with
    | nil =>
      cases suf with
      | nil => exact absurd rfl hsuf
      | cons d ds =>
        have hr := s32_forb_sound hleaf (acc := c :: acc) hc hst' (by simpa [List.append_assoc] using hacc)
        rw [List.singleton_append]; unfold stream41Mid; rw [est]; dsimp only; rw [hr]; rfl
    | cons d ds =>
      have hih := ih suf V st' (c :: acc) (by simp) hsuf hc hst' (by simpa [List.append_assoc] using hacc)
      change stream41Mid pre (c :: (d :: (ds ++ suf))) st acc = true
      unfold stream41Mid; rw [est]; dsimp only; rw [List.cons_append] at hih; rw [hih, Bool.or_true]

theorem split41_sound {st : St} {acc : List Sym} :
    ∀ (rest preRev pre tail : List Sym),
      preRev.reverse ++ rest = pre ++ tail → preRev.length < pre.length → tail ≠ [] →
      stream41Mid pre tail st acc = true →
      split41 st acc preRev rest = true := by
  intro rest
  induction rest with
  | nil =>
    intro preRev pre tail heq hlt ht
    have hl := congrArg List.length heq
    simp only [List.length_append, List.length_reverse, List.length_nil] at hl
    have := List.length_pos_of_ne_nil ht; omega
  | cons c cs ih =>
    intro preRev pre tail heq hlt ht hsm
    cases cs with
    | nil =>
      have hl := congrArg List.length heq
      simp only [List.length_append, List.length_reverse, List.length_cons, List.length_nil] at hl
      have := List.length_pos_of_ne_nil ht; omega
    | cons d ds =>
      by_cases hlen : preRev.length + 1 = pre.length
      · have h1 : (c :: preRev).reverse ++ (d :: ds) = pre ++ tail := by
          simpa [List.reverse_cons, List.append_assoc] using heq
        have ⟨hpre, htail⟩ := List.append_inj h1 (by simpa using hlen)
        unfold split41; dsimp only; rw [hpre, htail, hsm]; rfl
      · have hih := ih (c :: preRev) pre tail
          (by simpa [List.reverse_cons, List.append_assoc] using heq) (by simp; omega) ht hsm
        unfold split41; dsimp only; rw [hih, Bool.or_true]

theorem s41_forb_sound {Full : List Sym} (hleaf : checkLeaf Full.reverse = true)
    {f V : List Sym} {st : St} {acc : List Sym}
    (hc : CanCover 4 [(false, f)] V) (hst : StOK st V) (hacc : acc.reverse ++ V = Full) :
    s41_forb f st acc = true := by
  unfold s41_forb
  cases hc with
  | takeFull hp => have := (perm_singleton_inv hp).1; simp at this
  | takePrefix hp => have := (perm_singleton_inv hp).1; simp at this
  | @takeSuffix _ _ others cs pre mid V' hp h1 h2 hc' =>
    obtain ⟨he, rfl⟩ := perm_singleton_inv hp
    injection he with _ hf; subst hf
    exact split41_sound (pre ++ mid) [] pre mid rfl (List.length_pos_of_ne_nil h1) h2
      (stream41Mid_full hleaf pre mid V' st acc h2 hc' hst hacc)
  | @takeMiddle _ _ others cs pre mid suf V' hp h1 h2 h3 hc' =>
    obtain ⟨he, rfl⟩ := perm_singleton_inv hp
    injection he with _ hf; subst hf
    exact split41_sound (pre ++ mid ++ suf) [] pre (mid ++ suf) (by simp [List.append_assoc])
      (List.length_pos_of_ne_nil h1) (by simp [h2])
      (stream41Mid_split hleaf pre mid suf V' st acc h2 h3 hc' hst hacc)

theorem s41_open_sound {Full : List Sym} (hleaf : checkLeaf Full.reverse = true)
    {a V : List Sym} {st : St} {acc : List Sym}
    (hc : CanCover 4 [(true, a)] V) (hst : StOK st V) (hacc : acc.reverse ++ V = Full) :
    s41_open a st acc = true := by
  unfold s41_open
  cases hc with
  | @takeFull _ _ others seg V' hp hne hc' =>
    obtain ⟨he, rfl⟩ := perm_singleton_inv hp
    injection he with _ ha; subst ha
    have hv := hc'.nil_eq; subst hv
    simp only [List.append_nil] at hst hacc
    rw [stream41_full hleaf seg st acc hne hst hacc]; rfl
  | @takePrefix _ _ others mid suf V' hp h1 h2 hc' =>
    obtain ⟨he, rfl⟩ := perm_singleton_inv hp
    injection he with _ ha; subst ha
    rw [stream41_split hleaf mid suf V' st acc h1 h2 hc' hst hacc]; rfl
  | @takeSuffix _ _ others cs pre mid V' hp h1 h2 hc' =>
    obtain ⟨he, rfl⟩ := perm_singleton_inv hp
    injection he with _ ha
    have hf : CanCover 4 [(false, a)] (mid ++ V') := CanCover.takeSuffix (by rw [ha]) h1 h2 hc'
    have hfb := s41_forb_sound hleaf hf hst hacc; unfold s41_forb at hfb; rw [hfb, Bool.or_true]
  | @takeMiddle _ _ others cs pre mid suf V' hp h1 h2 h3 hc' =>
    obtain ⟨he, rfl⟩ := perm_singleton_inv hp
    injection he with _ ha
    have hf : CanCover 4 [(false, a)] (mid ++ V') := CanCover.takeMiddle (by rw [ha]) h1 h2 h3 hc'
    have hfb := s41_forb_sound hleaf hf hst hacc; unfold s41_forb at hfb; rw [hfb, Bool.or_true]

theorem stream5_0_full {Full : List Sym} (hleaf : checkLeaf Full.reverse = true) :
    ∀ (a : List Sym) (st : St) (acc : List Sym), a ≠ [] →
      StOK st a → acc.reverse ++ a = Full → stream5_0 a st acc = true := by
  intro a
  induction a with
  | nil => intro _ _ h; exact absurd rfl h
  | cons c cs ih =>
    intro st acc _ hst hacc
    obtain ⟨st', est, hst'⟩ := stepSt_sound hst
    unfold stream5_0; rw [est]; dsimp only
    cases cs with
    | nil =>
      have : c :: acc = Full.reverse := by
        have h1 : (c :: acc).reverse = Full := by simpa using hacc
        rw [← h1, List.reverse_reverse]
      rw [this]; exact hleaf
    | cons d ds =>
      have hih := ih st' (c :: acc) (by simp) hst' (by simpa [List.append_assoc] using hacc)
      rw [hih, Bool.or_true]

theorem stream5_0_split {Full : List Sym} (hleaf : checkLeaf Full.reverse = true) :
    ∀ (mid suf V : List Sym) (st : St) (acc : List Sym), mid ≠ [] → suf ≠ [] →
      CanCover 4 [(false, suf)] V →
      StOK st (mid ++ V) → acc.reverse ++ (mid ++ V) = Full →
      stream5_0 (mid ++ suf) st acc = true := by
  intro mid
  induction mid with
  | nil => intro _ _ _ _ h; exact absurd rfl h
  | cons c cs ih =>
    intro suf V st acc _ hsuf hc hst hacc
    obtain ⟨st', est, hst'⟩ := stepSt_sound (by simpa using hst)
    cases cs with
    | nil =>
      cases suf with
      | nil => exact absurd rfl hsuf
      | cons d ds =>
        have hr := s41_forb_sound hleaf (acc := c :: acc) hc hst' (by simpa [List.append_assoc] using hacc)
        rw [List.singleton_append]; unfold stream5_0; rw [est]; dsimp only; rw [hr]; rfl
    | cons d ds =>
      have hih := ih suf V st' (c :: acc) (by simp) hsuf hc hst' (by simpa [List.append_assoc] using hacc)
      change stream5_0 (c :: (d :: (ds ++ suf))) st acc = true
      unfold stream5_0; rw [est]; dsimp only; rw [List.cons_append] at hih; rw [hih, Bool.or_true]

theorem stream5_pos_full {Full : List Sym} (hleaf : checkLeaf Full.reverse = true) (pre : List Sym) :
    ∀ (mid V : List Sym) (st : St) (acc : List Sym), mid ≠ [] →
      CanCover 4 [(true, pre)] V →
      StOK st (mid ++ V) → acc.reverse ++ (mid ++ V) = Full →
      stream5_pos pre mid st acc = true := by
  intro mid
  induction mid with
  | nil => intro _ _ _ h; exact absurd rfl h
  | cons c cs ih =>
    intro V st acc _ hc hst hacc
    obtain ⟨st', est, hst'⟩ := stepSt_sound (by simpa using hst)
    unfold stream5_pos; rw [est]; dsimp only
    cases cs with
    | nil => exact s41_open_sound hleaf hc (by simpa using hst') (by simpa using hacc)
    | cons d ds =>
      have hih := ih V st' (c :: acc) (by simp) hc hst' (by simpa [List.append_assoc] using hacc)
      rw [hih, Bool.or_true]

theorem stream5_pos_split {Full : List Sym} (hleaf : checkLeaf Full.reverse = true) (pre : List Sym) :
    ∀ (mid suf V : List Sym) (st : St) (acc : List Sym), mid ≠ [] → suf ≠ [] →
      CanCover 4 [(false, suf), (true, pre)] V →
      StOK st (mid ++ V) → acc.reverse ++ (mid ++ V) = Full →
      stream5_pos pre (mid ++ suf) st acc = true := by
  intro mid
  induction mid with
  | nil => intro _ _ _ _ h; exact absurd rfl h
  | cons c cs ih =>
    intro suf V st acc _ hsuf hc hst hacc
    obtain ⟨st', est, hst'⟩ := stepSt_sound (by simpa using hst)
    cases cs with
    | nil =>
      cases suf with
      | nil => exact absurd rfl hsuf
      | cons d ds =>
        have hr := s42_forb_sound hleaf (acc := c :: acc) hc hst' (by simpa [List.append_assoc] using hacc)
        rw [List.singleton_append]; unfold stream5_pos; rw [est]; dsimp only; rw [hr]; rfl
    | cons d ds =>
      have hih := ih suf V st' (c :: acc) (by simp) hsuf hc hst' (by simpa [List.append_assoc] using hacc)
      change stream5_pos pre (c :: (d :: (ds ++ suf))) st acc = true
      unfold stream5_pos; rw [est]; dsimp only; rw [List.cons_append] at hih; rw [hih, Bool.or_true]

theorem not_canCover_of_checkL (hall : ∀ l, l < 22 → checkL l = true)
    {V : List Sym} (hp : V.Perm Ws) (hrun : Run [] V) (hrev : Run [] V.reverse)
    (hc : CanCover 5 [(true, Ws)] V) : False := by
  have hleaf : checkLeaf V.reverse = true := by
    unfold checkLeaf
    have hcnt : ∀ c : Sym, V.reverse.count c = Ws.count c := fun c => by
      rw [List.count_reverse]; exact hp.count_eq c
    exact runQT_sound V.reverse 6 4 8 4 .unit
      (by rw [hcnt]; decide) (by rw [hcnt]; decide) (by rw [hcnt]; decide) (by rw [hcnt]; decide)
      ⟨[], rfl, hrev⟩
  have hst : StOK initSt V := initSt_ok hp hrun
  cases hc with
  | @takeFull _ _ others seg V' h1 hne hc' =>
    obtain ⟨he, rfl⟩ := perm_singleton_inv h1
    injection he with _ hW; subst hW
    have hv := hc'.nil_eq; subst hv
    simp only [List.append_nil] at hst
    have h0 := hall 0 (by omega)
    have ht := stream5_0_full hleaf Ws initSt [] hne hst rfl
    simp [checkL, ht] at h0
  | @takePrefix _ _ others mid suf V' h1 h2 h3 hc' =>
    obtain ⟨he, rfl⟩ := perm_singleton_inv h1
    injection he with _ hW
    have h0 := hall 0 (by omega)
    have ht := stream5_0_split hleaf mid suf V' initSt [] h2 h3 hc' hst rfl
    rw [hW] at ht
    simp [checkL, ht] at h0
  | @takeSuffix _ _ others cs pre mid V' h1 h2 h3 hc' =>
    obtain ⟨he, rfl⟩ := perm_singleton_inv h1
    injection he with _ hW
    have hlt : pre.length < 22 := by
      have hl := congrArg List.length hW
      have h22 : Ws.length = 22 := rfl
      have hm := List.length_pos_of_ne_nil h3
      simp at hl; omega
    have hpos : 0 < pre.length := List.length_pos_of_ne_nil h2
    have hl := hall pre.length hlt
    cases hpl : pre.length with
    | zero => omega
    | succ l' =>
      rw [hpl] at hl
      have htk : Ws.take (l' + 1) = pre := by rw [← hW, ← hpl]; exact List.take_left' rfl
      have hdr : Ws.drop (l' + 1) = mid := by rw [← hW, ← hpl]; exact List.drop_left' rfl
      have ht := stream5_pos_full hleaf pre mid V' initSt [] h3 hc' hst rfl
      simp [checkL, htk, hdr, ht] at hl
  | @takeMiddle _ _ others cs pre mid suf V' h1 h2 h3 h4 hc' =>
    obtain ⟨he, rfl⟩ := perm_singleton_inv h1
    injection he with _ hW
    have hlt : pre.length < 22 := by
      have hl := congrArg List.length hW
      have h22 : Ws.length = 22 := rfl
      have hm := List.length_pos_of_ne_nil h3
      simp at hl; omega
    have hpos : 0 < pre.length := List.length_pos_of_ne_nil h2
    have hl := hall pre.length hlt
    cases hpl : pre.length with
    | zero => omega
    | succ l' =>
      rw [hpl] at hl
      have htk : Ws.take (l' + 1) = pre := by
        rw [← hW, List.append_assoc, ← hpl]; exact List.take_left' rfl
      have hdr : Ws.drop (l' + 1) = mid ++ suf := by
        rw [← hW, List.append_assoc, ← hpl]; exact List.drop_left' rfl
      have ht := stream5_pos_split hleaf pre mid suf V' initSt [] h3 h4 hc' hst rfl
      simp [checkL, htk, hdr, ht] at hl

/-! ## Combinatorial reduction from 5-factor cuts to non-adjacent `CanCover 5` -/

def NoAdj : List Nat → Prop
  | [] => True
  | [_] => True
  | x :: y :: rest => y ≠ x + 1 ∧ NoAdj (y :: rest)

def CutReord (n : Nat) (W V : List Sym) : Prop :=
  ∃ (p : List (List Sym)) (ord : List Nat),
    p.length = n ∧ (∀ x ∈ p, x ≠ []) ∧ p.flatten = W ∧
    ord.Perm (List.range n) ∧ (ord.map fun i => p.getD i []).flatten = V

def dropIdx {α : Type} : Nat → List α → List α
  | _, [] => []
  | 0, _ :: xs => xs
  | n + 1, x :: xs => x :: dropIdx n xs

def decAbove (i : Nat) : List Nat → List Nat
  | [] => []
  | x :: xs => (if i < x then x - 1 else x) :: decAbove i xs

def mergeAt : Nat → List (List Sym) → List (List Sym)
  | _, [] => []
  | _, [x] => [x]
  | 0, x :: y :: xs => (x ++ y) :: xs
  | n + 1, x :: xs => x :: mergeAt n xs

theorem getD_dropIdx {α : Type} (d : α) : ∀ (i k : Nat) (l : List α),
    (dropIdx i l).getD (if i < k then k - 1 else k) d = if k = i then (dropIdx i l).getD i d else l.getD k d := by
  intro i
  induction i with
  | zero =>
    intro k l
    cases l with
    | nil => cases k <;> simp [dropIdx]
    | cons x xs => cases k <;> simp [dropIdx]
  | succ i ih =>
    intro k l
    cases l with
    | nil => cases k <;> simp [dropIdx]
    | cons x xs =>
      cases k with
      | zero => simp [dropIdx]
      | succ k =>
        by_cases h : i + 1 < k + 1
        · have h' : i < k := by omega
          have hne : k + 1 ≠ i + 1 := by omega
          have hne' : k ≠ i := by omega
          have hsub : k + 1 - 1 = (k - 1) + 1 := by omega
          have hih := ih k xs
          simp [dropIdx, h, h', hne', hsub] at hih ⊢
          exact hih
        · by_cases heq : k = i
          · subst heq; simp [dropIdx]
          · have h' : ¬ i < k := by omega
            have hih := ih k xs
            simp [dropIdx, h, h', heq] at hih ⊢
            exact hih

theorem dropIdx_length {α : Type} : ∀ (i : Nat) (l : List α),
    i < l.length → (dropIdx i l).length + 1 = l.length := by
  intro i
  induction i with
  | zero => intro l hl; cases l <;> simp [dropIdx] at hl ⊢
  | succ i ih =>
    intro l hl
    cases l with
    | nil => simp at hl
    | cons _ xs => simp [dropIdx]; exact ih xs (by simpa using hl)

theorem dropIdx_flatten_of_nil : ∀ (i : Nat) (l : List (List Sym)),
    l.getD i [] = [] → (dropIdx i l).flatten = l.flatten := by
  intro i
  induction i with
  | zero => intro l h; cases l with | nil => rfl | cons x xs => simp at h; simp [dropIdx, h]
  | succ i ih =>
    intro l h
    cases l with | nil => rfl | cons x xs => simp [dropIdx, ih xs h]

theorem decAbove_append (i : Nat) : ∀ a b : List Nat,
    decAbove i (a ++ b) = decAbove i a ++ decAbove i b := by
  intro a b; induction a with | nil => rfl | cons x xs ih => simp [decAbove, ih]

theorem decAbove_perm_range : ∀ (n i : Nat), i < n →
    (decAbove i ((List.range n).erase i)).Perm (List.range (n - 1)) := by
  intro n
  induction n with
  | zero => intro _ h; omega
  | succ n ih =>
    intro i hi
    by_cases hlast : i = n
    · subst hlast
      have her : (List.range (i + 1)).erase i = List.range i := by
        rw [List.range_succ, List.erase_append_right]
        · simp
        · intro hm; rw [List.mem_range] at hm; omega
      have hdec : ∀ l : List Nat, (∀ x ∈ l, x < i) → decAbove i l = l := by
        intro l hl; induction l with
        | nil => rfl
        | cons x xs ihx =>
          have hx : ¬ i < x := by have := hl x (by simp); omega
          simp [decAbove, hx, ihx (fun y hy => hl y (by simp [hy]))]
      rw [her, hdec (List.range i) (fun x hx => List.mem_range.1 hx)]
      simp
    · have hi' : i < n := by omega
      have her : (List.range (n + 1)).erase i = (List.range n).erase i ++ [n] := by
        rw [List.range_succ, List.erase_append_left [n] (List.mem_range.2 hi')]
      rw [her, decAbove_append]
      have hgt : i < n := hi'
      simp only [decAbove, hgt, ite_true]
      cases n with
      | zero => omega
      | succ m =>
        have hih := ih i hi'
        simp only [Nat.add_sub_cancel] at hih ⊢
        exact (hih.append_right [m]).trans (by rw [← List.range_succ])

theorem decAbove_perm {i : Nat} {a b : List Nat} (h : a.Perm b) :
    (decAbove i a).Perm (decAbove i b) := by
  induction h with
  | nil => exact List.Perm.nil
  | cons _ _ ih => exact ih.cons _
  | swap _ _ _ => exact List.Perm.swap _ _ _
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

theorem map_getD_dropIdx_of_not_mem (p : List (List Sym)) (i : Nat) :
    ∀ (ord : List Nat), i ∉ ord →
      ((decAbove i ord).map fun k => (dropIdx i p).getD k []) = ord.map fun k => p.getD k [] := by
  intro ord
  induction ord with
  | nil => intro _; rfl
  | cons x xs ih =>
    intro hni
    have hne : x ≠ i := fun h => hni (by simp [h])
    have hni' : i ∉ xs := fun h => hni (by simp [h])
    simp only [decAbove, List.map_cons, List.cons.injEq]
    refine ⟨?_, ih hni'⟩
    have hg := getD_dropIdx ([] : List Sym) i x p
    simp [hne] at hg
    exact hg

theorem cutReord_of_raw : ∀ (n : Nat) (p : List (List Sym)) (ord : List Nat) (W V : List Sym),
    p.length = n → p.flatten = W → ord.Perm (List.range n) →
    (ord.map fun i => p.getD i []).flatten = V →
    ∃ m ≤ n, CutReord m W V := by
  intro n
  induction n with
  | zero =>
    intro p ord W V hp hW hord hV
    exact ⟨0, Nat.le_refl _, p, ord, hp, fun x hx => absurd (List.eq_nil_of_length_eq_zero hp ▸ hx) (by simp), hW, hord, hV⟩
  | succ n ih =>
    intro p ord W V hp hW hord hV
    by_cases hall : ∀ x ∈ p, x ≠ []
    · exact ⟨n + 1, Nat.le_refl _, p, ord, hp, hall, hW, hord, hV⟩
    · have hex : ∃ i < p.length, p.getD i [] = [] := by
        clear hW hord hV hp ih
        induction p with
        | nil => exfalso; exact hall (by intro _ h; simp at h)
        | cons x xs ihp =>
          cases x with
          | nil => exact ⟨0, by simp, rfl⟩
          | cons a as =>
            have hnot : ¬ ∀ y ∈ xs, y ≠ [] := fun h => hall (fun y hy => by
              rcases List.mem_cons.1 hy with rfl | hy'
              · simp
              · exact h y hy')
            obtain ⟨i, hi, he⟩ := ihp hnot
            exact ⟨i + 1, by simp; omega, he⟩
      obtain ⟨i, hi, hnil⟩ := hex
      have hmem : i ∈ ord := hord.mem_iff.2 (List.mem_range.2 (by omega))
      have hnodup : ord.Nodup := hord.nodup_iff.2 List.nodup_range
      have hni : i ∉ ord.erase i := List.Nodup.not_mem_erase hnodup
      have hp' : (dropIdx i p).length = n := by
        have := dropIdx_length i p hi; omega
      have hW' : (dropIdx i p).flatten = W := by
        rw [dropIdx_flatten_of_nil i p hnil, hW]
      have hord' : (decAbove i (ord.erase i)).Perm (List.range n) :=
        (decAbove_perm (hord.erase i)).trans (decAbove_perm_range (n + 1) i (by omega))
      have hflat_erase : ∀ (l : List Nat), i ∈ l →
          ((l.erase i).map fun k => p.getD k []).flatten = (l.map fun k => p.getD k []).flatten := by
        intro l
        induction l with
        | nil => intro h; simp at h
        | cons x xs ihl =>
          intro hm
          by_cases hxi : x = i
          · subst hxi
            simp only [List.erase_cons_head, List.map_cons, List.flatten_cons, hnil, List.nil_append]
          · have hm' : i ∈ xs := by
              rcases List.mem_cons.1 hm with h | h
              · exact absurd h.symm hxi
              · exact h
            have he : (x :: xs).erase i = x :: xs.erase i := List.erase_cons_tail (by simpa using hxi)
            rw [he]; simp only [List.map_cons, List.flatten_cons, ihl hm']
      have hV' : ((decAbove i (ord.erase i)).map fun k => (dropIdx i p).getD k []).flatten = V := by
        rw [map_getD_dropIdx_of_not_mem p i _ hni, hflat_erase ord hmem, hV]
      obtain ⟨m, hm, hcr⟩ := ih (dropIdx i p) (decAbove i (ord.erase i)) W V hp' hW' hord' hV'
      exact ⟨m, by omega, hcr⟩

theorem mergeAt_length : ∀ (j : Nat) (p : List (List Sym)),
    j + 1 < p.length → (mergeAt j p).length + 1 = p.length := by
  intro j
  induction j with
  | zero => intro p hp; cases p with | nil => simp at hp | cons x xs => cases xs <;> simp [mergeAt] at hp ⊢
  | succ j ih =>
    intro p hp
    cases p with
    | nil => simp at hp
    | cons x xs =>
      cases xs with
      | nil => simp at hp
      | cons y ys =>
        have := ih (y :: ys) (by simpa using hp)
        simp [mergeAt] at this ⊢; omega

theorem mergeAt_flatten : ∀ (j : Nat) (p : List (List Sym)),
    (mergeAt j p).flatten = p.flatten := by
  intro j
  induction j with
  | zero => intro p; cases p with | nil => rfl | cons x xs => cases xs <;> simp [mergeAt]
  | succ j ih =>
    intro p
    cases p with
    | nil => rfl
    | cons x xs =>
      cases xs with
      | nil => rfl
      | cons y ys => simpa [mergeAt] using ih (y :: ys)

theorem mergeAt_nonempty : ∀ (j : Nat) (p : List (List Sym)),
    (∀ x ∈ p, x ≠ []) → ∀ x ∈ mergeAt j p, x ≠ [] := by
  intro j
  induction j with
  | zero =>
    intro p hp x hx
    cases p with
    | nil => simp [mergeAt] at hx
    | cons a as =>
      cases as with
      | nil => exact hp x hx
      | cons b bs =>
        rcases List.mem_cons.1 hx with rfl | hx'
        · simp [hp a (by simp)]
        · exact hp x (by simp [hx'])
  | succ j ih =>
    intro p hp x hx
    cases p with
    | nil => simp [mergeAt] at hx
    | cons a as =>
      cases as with
      | nil => exact hp x hx
      | cons b bs =>
        rcases List.mem_cons.1 hx with rfl | hx'
        · exact hp x (by simp)
        · exact ih (b :: bs) (fun y hy => hp y (by simp [hy])) x hx'

theorem getD_mergeAt : ∀ (j k : Nat) (p : List (List Sym)),
    (mergeAt j p).getD (if j + 1 < k then k - 1 else k) [] =
      if k = j then p.getD j [] ++ p.getD (j + 1) []
      else if k = j + 1 then (mergeAt j p).getD (j + 1) []
      else p.getD k [] := by
  intro j
  induction j with
  | zero =>
    intro k p
    cases p with
    | nil => cases k <;> simp [mergeAt]
    | cons a as =>
      cases as with
      | nil => cases k with | zero => simp [mergeAt] | succ k' => cases k' <;> simp [mergeAt]
      | cons b bs =>
        cases k with
        | zero => simp [mergeAt]
        | succ k' => cases k' <;> simp [mergeAt]
  | succ j ih =>
    intro k p
    cases p with
    | nil => cases k <;> simp [mergeAt]
    | cons a as =>
      cases as with
      | nil =>
        cases k with
        | zero => simp [mergeAt]
        | succ k' =>
          simp only [mergeAt]
          split
          · split
            · rename_i hlt heq; omega
            · split
              · rename_i hlt _ heq; omega
              · cases k' with
                | zero => omega
                | succ k'' => simp
          · split
            · simp
            · split
              · rfl
              · rfl
      | cons b bs =>
        cases k with
        | zero => simp [mergeAt]
        | succ k' =>
          have hih := ih k' (b :: bs)
          by_cases hk : j + 1 + 1 < k' + 1
          · have hk' : j + 1 < k' := by omega
            have hsub : k' + 1 - 1 = (k' - 1) + 1 := by omega
            have hne1 : k' + 1 ≠ j + 1 := by omega
            have hne2 : k' + 1 ≠ j + 1 + 1 := by omega
            have hne1' : k' ≠ j := by omega
            have hne2' : k' ≠ j + 1 := by omega
            simp only [hk, hk', ite_true, hsub, hne1, hne2, hne1', hne2', ite_false] at hih ⊢
            simpa [mergeAt] using hih
          · have hk' : ¬ j + 1 < k' := by omega
            by_cases h1 : k' = j
            · subst h1
              simp only [hk, hk', ite_false, ite_true] at hih ⊢
              simpa [mergeAt] using hih
            · by_cases h2 : k' = j + 1
              · subst h2; simp [mergeAt]
              · have hne1 : k' + 1 ≠ j + 1 := by omega
                have hne2 : k' + 1 ≠ j + 1 + 1 := by omega
                simp only [hk, hk', ite_false, h1, h2, hne1, hne2] at hih ⊢
                simpa [mergeAt] using hih

theorem not_noAdj_exists : ∀ (l : List Nat), ¬ NoAdj l →
    ∃ pre j suf, l = pre ++ j :: (j + 1) :: suf := by
  intro l
  induction l with
  | nil => intro h; exact absurd trivial h
  | cons x xs ih =>
    cases xs with
    | nil => intro h; exact absurd trivial h
    | cons y rest =>
      intro h
      by_cases hy : y = x + 1
      · exact ⟨[], x, rest, by simp [hy]⟩
      · have hnot : ¬ NoAdj (y :: rest) := fun h2 => h ⟨hy, h2⟩
        obtain ⟨pre, j, suf, heq⟩ := ih hnot
        exact ⟨x :: pre, j, suf, by simp [heq]⟩

theorem cutReord_noAdj : ∀ (n : Nat) (W V : List Sym),
    CutReord n W V →
    ∃ m ≤ n, ∃ (p : List (List Sym)) (ord : List Nat),
      p.length = m ∧ (∀ x ∈ p, x ≠ []) ∧ p.flatten = W ∧
      ord.Perm (List.range m) ∧ (ord.map fun i => p.getD i []).flatten = V ∧ NoAdj ord := by
  intro n
  induction n with
  | zero =>
    intro W V ⟨p, ord, hp, hne, hW, hord, hV⟩
    have h0 : ord = [] := List.Perm.eq_nil hord
    exact ⟨0, Nat.le_refl _, p, ord, hp, hne, hW, hord, hV, by simp [h0, NoAdj]⟩
  | succ n ih =>
    intro W V ⟨p, ord, hp, hne, hW, hord, hV⟩
    by_cases hadj : NoAdj ord
    · exact ⟨n + 1, Nat.le_refl _, p, ord, hp, hne, hW, hord, hV, hadj⟩
    · obtain ⟨pre, j, suf, hord_eq⟩ := not_noAdj_exists ord hadj
      have hj1_ord : j + 1 ∈ ord := by rw [hord_eq]; simp
      have hj1 : j + 1 < n + 1 := List.mem_range.1 (hord.mem_iff.1 hj1_ord)
      have hnodup : ord.Nodup := hord.nodup_iff.2 List.nodup_range
      rw [hord_eq] at hnodup
      have hni_pre : j + 1 ∉ pre := by
        intro hm
        have := List.nodup_append.1 hnodup
        exact this.2.2 (j + 1) hm (j + 1) (by simp) rfl
      have hni_suf : j + 1 ∉ suf := by
        have := (List.nodup_append.1 hnodup).2.1
        have h1 := (List.nodup_cons.1 this).2
        exact (List.nodup_cons.1 h1).1
      have hni_pre_j : j ∉ pre := by
        intro hm
        have := List.nodup_append.1 hnodup
        exact this.2.2 j hm j (by simp) rfl
      have hni_suf_j : j ∉ suf := by
        have := (List.nodup_append.1 hnodup).2.1
        have h1 := (List.nodup_cons.1 this).1
        intro hm; exact h1 (by simp [hm])
      have her : ord.erase (j + 1) = pre ++ j :: suf := by
        rw [hord_eq, List.erase_append_right (j :: (j + 1) :: suf) hni_pre]
        have hne_j : (j == j + 1) = false := by simp
        simp [hne_j]
      let p' := mergeAt j p
      let ord' := decAbove (j + 1) (pre ++ j :: suf)
      have hp' : p'.length = n := by show (mergeAt j p).length = n; have := mergeAt_length j p (by omega); omega
      have hne' : ∀ x ∈ p', x ≠ [] := mergeAt_nonempty j p hne
      have hW' : p'.flatten = W := by rw [mergeAt_flatten, hW]
      have hord' : ord'.Perm (List.range n) := by
        change (decAbove (j + 1) (pre ++ j :: suf)).Perm (List.range n)
        rw [← her]
        exact (decAbove_perm (hord.erase (j + 1))).trans (decAbove_perm_range (n + 1) (j + 1) hj1)
      have hmap_eq : ∀ l : List Nat, j ∉ l → j + 1 ∉ l →
          ((decAbove (j + 1) l).map fun k => p'.getD k []) = l.map fun k => p.getD k [] := by
        intro l
        induction l with
        | nil => intro _ _; rfl
        | cons x xs ihl =>
          intro hnj hnj1
          have hx1 : x ≠ j := fun h => hnj (by simp [h])
          have hx2 : x ≠ j + 1 := fun h => hnj1 (by simp [h])
          simp only [decAbove, List.map_cons, List.cons.injEq]
          refine ⟨?_, ihl (fun h => hnj (by simp [h])) (fun h => hnj1 (by simp [h]))⟩
          have hg := getD_mergeAt j x p
          simp [hx1, hx2] at hg
          exact hg
      have hV' : (ord'.map fun k => p'.getD k []).flatten = V := by
        change ((decAbove (j + 1) (pre ++ j :: suf)).map fun k => p'.getD k []).flatten = V
        rw [decAbove_append]
        simp only [decAbove, show ¬ j + 1 < j by omega, ite_false, List.map_append,
          List.map_cons, List.flatten_append, List.flatten_cons]
        rw [hmap_eq pre hni_pre_j hni_pre, hmap_eq suf hni_suf_j hni_suf]
        have hgj : p'.getD j [] = p.getD j [] ++ p.getD (j + 1) [] := by
          have hg := getD_mergeAt j j p
          simp [show ¬ j + 1 < j by omega] at hg
          exact hg
        rw [hgj]
        rw [hord_eq] at hV
        simpa [List.append_assoc] using hV
      obtain ⟨m, hm, pm, ordm, h1, h2, h3, h4, h5, h6⟩ :=
        ih W V ⟨p', ord', hp', hne', hW', hord', hV'⟩
      exact ⟨m, by omega, pm, ordm, h1, h2, h3, h4, h5, h6⟩

theorem flatMap_eq_map_flatten {α β : Type} (f : α → List β) :
    ∀ l : List α, l.flatMap f = (l.map f).flatten
  | [] => rfl
  | x :: xs => by simp [flatMap_eq_map_flatten f xs]

theorem perm_flatMap {α β : Type} (f : α → List β) {l1 l2 : List α} (h : l1.Perm l2) :
    (l1.flatMap f).Perm (l2.flatMap f) := by
  rw [flatMap_eq_map_flatten, flatMap_eq_map_flatten]
  exact (h.map f).flatten

theorem getD_mem_of_lt {α : Type} (d : α) : ∀ (l : List α) (i : Nat),
    i < l.length → l.getD i d ∈ l := by
  intro l
  induction l with
  | nil => intro _ h; simp at h
  | cons x xs ih =>
    intro i hi
    cases i with
    | zero => exact List.mem_cons_self
    | succ i' => exact List.mem_cons_of_mem x (ih i' (by simpa using hi))

theorem range'_add (s m n : Nat) :
    List.range' s (m + n) = List.range' s m ++ List.range' (s + m) n := by
  induction m generalizing s with
  | zero => simp
  | succ m ih =>
    rw [show m + 1 + n = (m + n) + 1 by omega, List.range'_succ, List.range'_succ]
    simp [ih (s + 1), show s + 1 + m = s + (m + 1) by omega]

theorem range'_split {a j b : Nat} (h1 : a ≤ j) (h2 : j < b) :
    List.range' a (b - a) = List.range' a (j - a) ++ j :: List.range' (j + 1) (b - (j + 1)) := by
  have heq : b - a = (j - a) + (1 + (b - (j + 1))) := by omega
  rw [heq, range'_add]
  have h1' : a + (j - a) = j := by omega
  rw [h1', range'_add]
  simp

theorem flatMap_nonempty {p : List (List Sym)} (hne : ∀ x ∈ p, x ≠ []) {a b : Nat}
    (hab : a < b) (hb : b ≤ p.length) :
    ((List.range' a (b - a)).flatMap fun i => p.getD i []) ≠ [] := by
  have hr : List.range' a (b - a) = a :: List.range' (a + 1) (b - a - 1) := by
    rw [show b - a = 1 + (b - a - 1) by omega, range'_add]; simp
  rw [hr, List.flatMap_cons]
  have hget : p.getD a [] ≠ [] := hne _ (getD_mem_of_lt [] p a (by omega))
  intro heq
  exact hget (List.append_eq_nil_iff.1 heq).1

theorem range_eq_range'_zero (n : Nat) : List.range n = List.range' 0 n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, ih, show n + 1 = n + 1 from rfl, range'_add]
    simp

theorem canCover_of_intervals (p : List (List Sym)) (hne : ∀ x ∈ p, x ≠ []) :
    ∀ (ord : List Nat) (I : List (Bool × Nat × Nat)),
      (∀ t ∈ I, t.2.1 < t.2.2 ∧ t.2.2 ≤ p.length) →
      ord.Perm (I.flatMap fun t => List.range' t.2.1 (t.2.2 - t.2.1)) →
      NoAdj ord →
      (∀ t ∈ I, t.1 = false → match ord with | [] => True | j :: _ => j ≠ t.2.1) →
      CanCover ord.length
        (I.map fun t => (t.1, (List.range' t.2.1 (t.2.2 - t.2.1)).flatMap fun i => p.getD i []))
        (ord.map fun i => p.getD i []).flatten := by
  intro ord
  induction ord with
  | nil =>
    intro I hI hperm _ _
    cases I with
    | nil => exact CanCover.nil
    | cons t ts =>
      exfalso
      have hl := hperm.length_eq
      simp only [List.length_nil, List.flatMap_cons, List.length_append, List.length_range'] at hl
      have hpos := (hI t List.mem_cons_self).1
      omega
  | cons j ord' ih =>
    intro I hI hperm hadj hforb
    have hj_mem : j ∈ I.flatMap (fun t => List.range' t.2.1 (t.2.2 - t.2.1)) :=
      hperm.mem_iff.1 List.mem_cons_self
    rw [List.mem_flatMap] at hj_mem
    obtain ⟨⟨cs, a, b⟩, htI, hjin⟩ := hj_mem
    obtain ⟨k, hk, hjk⟩ := List.mem_range'.1 hjin
    have ha : a ≤ j := by simp at hjk; omega
    have hb : j < b := by simp at hk hjk; omega
    have hbp : b ≤ p.length := (hI (cs, a, b) htI).2
    have hab : a < b := (hI (cs, a, b) htI).1
    let others := I.erase (cs, a, b)
    have hIperm : I.Perm ((cs, a, b) :: others) := List.perm_cons_erase htI
    have hothers_I : ∀ t ∈ others, t.2.1 < t.2.2 ∧ t.2.2 ≤ p.length :=
      fun t ht => hI t (List.mem_of_mem_erase ht)
    have hsplit : List.range' a (b - a) = List.range' a (j - a) ++ j :: List.range' (j + 1) (b - (j + 1)) :=
      range'_split ha hb
    have hperm_others : (j :: ord').Perm
        (List.range' a (j - a) ++ j :: List.range' (j + 1) (b - (j + 1)) ++
          others.flatMap fun t => List.range' t.2.1 (t.2.2 - t.2.1)) := by
      have h1 := hperm.trans (perm_flatMap _ hIperm)
      simpa [List.flatMap_cons, hsplit, List.append_assoc] using h1
    have hord'_perm : ord'.Perm
        (List.range' a (j - a) ++ List.range' (j + 1) (b - (j + 1)) ++
          others.flatMap fun t => List.range' t.2.1 (t.2.2 - t.2.1)) := by
      have h1 : (List.range' a (j - a) ++ j :: List.range' (j + 1) (b - (j + 1)) ++
          others.flatMap fun t => List.range' t.2.1 (t.2.2 - t.2.1)).Perm
          (j :: (List.range' a (j - a) ++ List.range' (j + 1) (b - (j + 1)) ++
            others.flatMap fun t => List.range' t.2.1 (t.2.2 - t.2.1))) := by
        simp only [List.append_assoc]; exact List.perm_middle
      exact (List.perm_cons j).1 (hperm_others.trans h1)
    have hadj' : NoAdj ord' := by cases ord' with | nil => trivial | cons _ _ => exact hadj.2
    have hnext_ne : match ord' with | [] => True | j' :: _ => j' ≠ j + 1 := by
      cases ord' with | nil => trivial | cons _ _ => exact hadj.1
    have hseg_eq : ((List.range' a (b - a)).flatMap fun i => p.getD i []) =
        ((List.range' a (j - a)).flatMap fun i => p.getD i []) ++
        p.getD j [] ++
        ((List.range' (j + 1) (b - (j + 1))).flatMap fun i => p.getD i []) := by
      rw [hsplit]; simp [List.append_assoc]
    have hpj_ne : p.getD j [] ≠ [] := hne _ (getD_mem_of_lt [] p j (by omega))
    have hmap_perm : (I.map fun t => (t.1, (List.range' t.2.1 (t.2.2 - t.2.1)).flatMap fun i => p.getD i [])).Perm
        ((cs, ((List.range' a (b - a)).flatMap fun i => p.getD i [])) ::
          others.map fun t => (t.1, (List.range' t.2.1 (t.2.2 - t.2.1)).flatMap fun i => p.getD i [])) := by
      simpa using hIperm.map (fun t => (t.1, (List.range' t.2.1 (t.2.2 - t.2.1)).flatMap fun i => p.getD i []))
    have hmap_true :
        ((others.map fun t => (true, t.2)).map fun t =>
          (t.1, (List.range' t.2.1 (t.2.2 - t.2.1)).flatMap fun i => p.getD i [])) =
        (others.map fun t => (t.1, (List.range' t.2.1 (t.2.2 - t.2.1)).flatMap fun i => p.getD i [])).map
          (fun q => (true, q.2)) := by
      simp [List.map_map]
    simp only [List.length_cons, List.map_cons, List.flatten_cons]
    by_cases haj : a = j
    · subst haj
      have hcs : cs = true := by
        cases hcs' : cs with
        | true => rfl
        | false => exfalso; exact hforb (false, a, b) (hcs' ▸ htI) rfl rfl
      subst hcs
      by_cases hjb : a + 1 = b
      · have hseg_single : ((List.range' a (b - a)).flatMap fun i => p.getD i []) = p.getD a [] := by
          rw [hseg_eq]; simp [show b - (a + 1) = 0 by omega]
        let I' := others.map fun t => (true, t.2)
        have hih := ih I'
          (fun t ht => by
            rw [List.mem_map] at ht; obtain ⟨t0, ht0, rfl⟩ := ht; exact hothers_I t0 ht0)
          (by
            have hfl : I'.flatMap (fun t => List.range' t.2.1 (t.2.2 - t.2.1)) =
                others.flatMap (fun t => List.range' t.2.1 (t.2.2 - t.2.1)) := by
              simp [I', List.flatMap_map]
            rw [hfl]
            simpa [show b - (a + 1) = 0 by omega] using hord'_perm)
          hadj'
          (fun t ht hf => by rw [List.mem_map] at ht; obtain ⟨_, _, rfl⟩ := ht; simp at hf)
        rw [hseg_single] at hmap_perm
        refine CanCover.takeFull hmap_perm hpj_ne ?_
        rw [← hmap_true]; exact hih
      · have hjb_lt : a + 1 < b := by omega
        have hseg_pre : ((List.range' a (b - a)).flatMap fun i => p.getD i []) =
            p.getD a [] ++ ((List.range' (a + 1) (b - (a + 1))).flatMap fun i => p.getD i []) := by
          rw [hseg_eq]; simp
        let I' := (false, a + 1, b) :: others.map fun t => (true, t.2)
        have hih := ih I'
          (fun t ht => by
            rcases List.mem_cons.1 ht with rfl | ht'
            · exact ⟨hjb_lt, hbp⟩
            · rw [List.mem_map] at ht'; obtain ⟨t0, ht0, rfl⟩ := ht'; exact hothers_I t0 ht0)
          (by
            have hfl : I'.flatMap (fun t => List.range' t.2.1 (t.2.2 - t.2.1)) =
                List.range' (a + 1) (b - (a + 1)) ++
                  others.flatMap (fun t => List.range' t.2.1 (t.2.2 - t.2.1)) := by
              simp [I', List.flatMap_cons, List.flatMap_map]
            rw [hfl]; simpa using hord'_perm)
          hadj'
          (fun t ht hf => by
            rcases List.mem_cons.1 ht with rfl | ht'
            · exact hnext_ne
            · rw [List.mem_map] at ht'; obtain ⟨_, _, rfl⟩ := ht'; simp at hf)
        rw [hseg_pre] at hmap_perm
        refine CanCover.takePrefix hmap_perm hpj_ne (flatMap_nonempty hne hjb_lt hbp) ?_
        rw [← hmap_true]; exact hih
    · have haj_lt : a < j := by omega
      by_cases hjb : j + 1 = b
      · have hseg_suf : ((List.range' a (b - a)).flatMap fun i => p.getD i []) =
            ((List.range' a (j - a)).flatMap fun i => p.getD i []) ++ p.getD j [] := by
          rw [hseg_eq]; simp [show b - (j + 1) = 0 by omega]
        let I' := (true, a, j) :: others.map fun t => (true, t.2)
        have hih := ih I'
          (fun t ht => by
            rcases List.mem_cons.1 ht with rfl | ht'
            · exact ⟨haj_lt, Nat.le_trans (Nat.le_of_lt hb) hbp⟩
            · rw [List.mem_map] at ht'; obtain ⟨t0, ht0, rfl⟩ := ht'; exact hothers_I t0 ht0)
          (by
            have hfl : I'.flatMap (fun t => List.range' t.2.1 (t.2.2 - t.2.1)) =
                List.range' a (j - a) ++
                  others.flatMap (fun t => List.range' t.2.1 (t.2.2 - t.2.1)) := by
              simp [I', List.flatMap_cons, List.flatMap_map]
            rw [hfl]; simpa [show b - (j + 1) = 0 by omega] using hord'_perm)
          hadj'
          (fun t ht hf => by
            rcases List.mem_cons.1 ht with rfl | ht'
            · simp at hf
            · rw [List.mem_map] at ht'; obtain ⟨_, _, rfl⟩ := ht'; simp at hf)
        rw [hseg_suf] at hmap_perm
        refine CanCover.takeSuffix hmap_perm (flatMap_nonempty hne haj_lt (by omega)) hpj_ne ?_
        rw [← hmap_true]; exact hih
      · have hjb_lt : j + 1 < b := by omega
        let I' := (false, j + 1, b) :: (true, a, j) :: others.map fun t => (true, t.2)
        have hih := ih I'
          (fun t ht => by
            rcases List.mem_cons.1 ht with rfl | ht'
            · exact ⟨hjb_lt, hbp⟩
            · rcases List.mem_cons.1 ht' with rfl | ht''
              · exact ⟨haj_lt, Nat.le_trans (Nat.le_of_lt hb) hbp⟩
              · rw [List.mem_map] at ht''; obtain ⟨t0, ht0, rfl⟩ := ht''; exact hothers_I t0 ht0)
          (by
            have hfl : I'.flatMap (fun t => List.range' t.2.1 (t.2.2 - t.2.1)) =
                List.range' (j + 1) (b - (j + 1)) ++ List.range' a (j - a) ++
                  others.flatMap (fun t => List.range' t.2.1 (t.2.2 - t.2.1)) := by
              simp [I', List.flatMap_cons, List.flatMap_map, List.append_assoc]
            rw [hfl]
            have hsw : (List.range' a (j - a) ++ List.range' (j + 1) (b - (j + 1))).Perm
                (List.range' (j + 1) (b - (j + 1)) ++ List.range' a (j - a)) := List.perm_append_comm
            exact hord'_perm.trans (hsw.append_right _))
          hadj'
          (fun t ht hf => by
            rcases List.mem_cons.1 ht with rfl | ht'
            · exact hnext_ne
            · rcases List.mem_cons.1 ht' with rfl | ht''
              · simp at hf
              · rw [List.mem_map] at ht''; obtain ⟨_, _, rfl⟩ := ht''; simp at hf)
        rw [hseg_eq] at hmap_perm
        refine CanCover.takeMiddle hmap_perm
          (flatMap_nonempty hne haj_lt (by omega)) hpj_ne (flatMap_nonempty hne hjb_lt hbp) ?_
        rw [← hmap_true]; exact hih

theorem canCover_of_cutReord {n : Nat} {W V : List Sym} (hWne : W ≠ []) (h : CutReord n W V) :
    CanCover n [(true, W)] V := by
  obtain ⟨m, hm, p, ord, hp, hne, hW, hord, hV, hadj⟩ := cutReord_noAdj n W V h
  have hm_pos : 0 < m := by
    cases m with
    | zero =>
      have : p = [] := List.eq_nil_of_length_eq_zero hp
      subst this; exact absurd hW.symm hWne
    | succ _ => exact Nat.succ_pos _
  have hcov := canCover_of_intervals p hne ord [(true, 0, m)]
    (fun t ht => by simp at ht; subst ht; exact ⟨hm_pos, Nat.le_of_eq hp.symm⟩)
    (by simpa [range_eq_range'_zero] using hord)
    hadj
    (fun t ht hf => by simp at ht; subst ht; simp at hf)
  have hflat : ((List.range' 0 m).flatMap fun i => p.getD i []) = p.flatten := by
    have haux : ∀ (l : List (List Sym)), ((List.range' 0 l.length).flatMap fun i => l.getD i []) = l.flatten := by
      intro l
      induction l with
      | nil => rfl
      | cons x xs ihl =>
        have hshift : ∀ k s, List.range' (s + 1) k = (List.range' s k).map (· + 1) := by
          intro k; induction k with
          | zero => intro _; rfl
          | succ k ihk => intro s; simp [List.range'_succ, ihk]
        have hr : List.range' 0 (xs.length + 1) = 0 :: (List.range' 0 xs.length).map (· + 1) := by
          rw [show xs.length + 1 = 1 + xs.length by omega, range'_add]
          simpa using congrArg (0 :: ·) (hshift xs.length 0)
        rw [List.length_cons, hr, List.flatMap_cons, List.flatMap_map]
        simpa [ihl]
    rw [← hp]; exact haux p
  rw [hord.length_eq, List.length_range] at hcov
  rw [hV] at hcov
  simp only [List.map_cons, List.map_nil, Nat.sub_zero, hflat, hW] at hcov
  exact hcov.mono hm

theorem nodup_subset_perm {α : Type} [DecidableEq α] :
    ∀ (l1 l2 : List α), l1.Nodup → l1.length = l2.length → (∀ x ∈ l1, x ∈ l2) → l1.Perm l2 := by
  intro l1
  induction l1 with
  | nil =>
    intro l2 _ hlen _
    have : l2 = [] := List.eq_nil_of_length_eq_zero (by simpa using hlen.symm)
    subst this; exact List.Perm.nil
  | cons a l1' ih =>
    intro l2 hnd hlen hsub
    have ha : a ∈ l2 := hsub a List.mem_cons_self
    have hnd' := List.nodup_cons.1 hnd
    have hsub' : ∀ x ∈ l1', x ∈ l2.erase a := fun x hx =>
      (List.mem_erase_of_ne (fun heq => hnd'.1 (by rwa [← heq]))).2 (hsub x (List.mem_cons_of_mem a hx))
    have hlen' : l1'.length = (l2.erase a).length := by
      rw [List.length_erase_of_mem ha]; simp at hlen; omega
    exact (List.Perm.cons a (ih (l2.erase a) hnd'.2 hlen' hsub')).trans (List.perm_cons_erase ha).symm

theorem bijective_fin5_perm (π : Fin 5 → Fin 5) (hπ : Function.Bijective π) :
    ([π 0, π 1, π 2, π 3, π 4].map Fin.val).Perm (List.range 5) := by
  apply nodup_subset_perm
  · have hnd : ([π 0, π 1, π 2, π 3, π 4] : List (Fin 5)).Nodup := by
      have h0 : ([0, 1, 2, 3, 4] : List (Fin 5)).Nodup := by decide
      simpa using h0.map hπ.1
    exact hnd.map (fun _ _ h => Fin.ext h)
  · simp
  · intro x hx
    simp only [List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hx
    obtain ⟨y, _, rfl⟩ := hx
    exact List.mem_range.2 y.isLt

/-! ## Kernel-checked verification of all 22 starting positions -/

theorem t_0 : checkL 0 = true := by decide +kernel
theorem t_1 : checkL 1 = true := by decide +kernel
theorem t_2 : checkL 2 = true := by decide +kernel
theorem t_3 : checkL 3 = true := by decide +kernel
theorem t_4 : checkL 4 = true := by decide +kernel
theorem t_5 : checkL 5 = true := by decide +kernel
theorem t_6 : checkL 6 = true := by decide +kernel
theorem t_7 : checkL 7 = true := by decide +kernel
theorem t_8 : checkL 8 = true := by decide +kernel
theorem t_9 : checkL 9 = true := by decide +kernel
theorem t_10 : checkL 10 = true := by decide +kernel
theorem t_11 : checkL 11 = true := by decide +kernel
theorem t_12 : checkL 12 = true := by decide +kernel
theorem t_13 : checkL 13 = true := by decide +kernel
theorem t_14 : checkL 14 = true := by decide +kernel
theorem t_15 : checkL 15 = true := by decide +kernel
theorem t_16 : checkL 16 = true := by decide +kernel
theorem t_17 : checkL 17 = true := by decide +kernel
theorem t_18 : checkL 18 = true := by decide +kernel
theorem t_19 : checkL 19 = true := by decide +kernel
theorem t_20 : checkL 20 = true := by decide +kernel
theorem t_21 : checkL 21 = true := by decide +kernel

theorem all_checkL : ∀ l, l < 22 → checkL l = true := by
  intro l hl
  match l, hl with
  | 0, _ => exact t_0
  | 1, _ => exact t_1
  | 2, _ => exact t_2
  | 3, _ => exact t_3
  | 4, _ => exact t_4
  | 5, _ => exact t_5
  | 6, _ => exact t_6
  | 7, _ => exact t_7
  | 8, _ => exact t_8
  | 9, _ => exact t_9
  | 10, _ => exact t_10
  | 11, _ => exact t_11
  | 12, _ => exact t_12
  | 13, _ => exact t_13
  | 14, _ => exact t_14
  | 15, _ => exact t_15
  | 16, _ => exact t_16
  | 17, _ => exact t_17
  | 18, _ => exact t_18
  | 19, _ => exact t_19
  | 20, _ => exact t_20
  | 21, _ => exact t_21
  | _ + 22, h => omega


/-! ## Bridge to `Boundless.Problems.Curated.TangramShuffleSquareCut.Goal` -/

def W4 : List (Fin 4) := [2, 3, 3, 3, 2, 0, 0, 0, 0, 2, 1, 1, 1, 0, 2, 2, 2, 2, 2, 0, 3, 1]

theorem W4_tangram : IsTangram 4 W4 := by
  intro a
  rcases a with ⟨i, hi⟩
  match i, hi with
  | 0, _ =>
    have h : W4.count (0 : Fin 4) = 3 + 3 := by decide
    exact ⟨3, h⟩
  | 1, _ =>
    have h : W4.count (1 : Fin 4) = 2 + 2 := by decide
    exact ⟨2, h⟩
  | 2, _ =>
    have h : W4.count (2 : Fin 4) = 4 + 4 := by decide
    exact ⟨4, h⟩
  | 3, _ =>
    have h : W4.count (3 : Fin 4) = 2 + 2 := by decide
    exact ⟨2, h⟩

theorem W4_sym : W4.map finToSym = Ws := by decide

theorem run_of_extract {α : Type} : ∀ (V : List α) (M : List Bool) (q : List α),
    M.length = V.length →
    (q ++ extractSubseq V M = extractSubseq V (M.map (!·)) ∨
      q ++ extractSubseq V (M.map (!·)) = extractSubseq V M) → Run q V := by
  intro V
  induction V with
  | nil =>
    intro M q hl h
    have hM : M = [] := List.eq_nil_of_length_eq_zero (by simpa using hl)
    subst hM
    have hq : q = [] := by rcases h with h | h <;> simpa [extractSubseq] using h
    subst hq
    exact Run.nil
  | cons c V ih =>
    intro M q hl h
    cases M with
    | nil => simp at hl
    | cons m M =>
      have hl' : M.length = V.length := by simpa using hl
      cases m with
      | true =>
        simp only [extractSubseq, List.map_cons, Bool.not_true, ite_true, Bool.false_eq_true,
          ite_false] at h
        rcases h with h | h
        · exact Run.push (ih M (q ++ [c]) hl' (Or.inl (by simpa using h)))
        · cases q with
          | nil => exact Run.push (ih M [c] hl' (Or.inl (by simpa using h.symm)))
          | cons d q =>
            simp only [List.cons_append, List.cons.injEq] at h
            obtain ⟨rfl, h⟩ := h
            exact Run.pop (ih M q hl' (Or.inr h))
      | false =>
        simp only [extractSubseq, List.map_cons, Bool.not_false, ite_true, Bool.false_eq_true,
          ite_false] at h
        rcases h with h | h
        · cases q with
          | nil => exact Run.push (ih M [c] hl' (Or.inr (by simpa using h.symm)))
          | cons d q =>
            simp only [List.cons_append, List.cons.injEq] at h
            obtain ⟨rfl, h⟩ := h
            exact Run.pop (ih M q hl' (Or.inl h))
        · exact Run.push (ih M (q ++ [c]) hl' (Or.inr (by simpa using h)))

theorem extractSubseq_append {α : Type} : ∀ (V1 V2 : List α) (M1 M2 : List Bool),
    M1.length = V1.length →
    extractSubseq (V1 ++ V2) (M1 ++ M2) = extractSubseq V1 M1 ++ extractSubseq V2 M2 := by
  intro V1
  induction V1 with
  | nil =>
    intro V2 M1 M2 hl
    have hM1 : M1 = [] := List.eq_nil_of_length_eq_zero (by simpa using hl)
    subst hM1; rfl
  | cons x xs ih =>
    intro V2 M1 M2 hl
    cases M1 with
    | nil => simp at hl
    | cons b bs =>
      cases b <;> simp [extractSubseq, ih V2 bs M2 (by simpa using hl)]

theorem extractSubseq_reverse {α : Type} : ∀ (V : List α) (M : List Bool),
    M.length = V.length → extractSubseq V.reverse M.reverse = (extractSubseq V M).reverse := by
  intro V
  induction V with
  | nil =>
    intro M hl
    have hM : M = [] := List.eq_nil_of_length_eq_zero (by simpa using hl)
    subst hM; rfl
  | cons x xs ih =>
    intro M hl
    cases M with
    | nil => simp at hl
    | cons b bs =>
      have hl' : bs.length = xs.length := by simpa using hl
      rw [List.reverse_cons, List.reverse_cons,
        extractSubseq_append xs.reverse [x] bs.reverse [b] (by simpa using hl')]
      cases b <;> simp [extractSubseq, ih bs hl']

theorem run_of_shuffle {α : Type} {V : List α} (h : IsShuffleSquare V) : Run [] V := by
  obtain ⟨M, hl, he⟩ := h
  exact run_of_extract V M [] hl (Or.inl (by simpa using he))

theorem run_of_shuffle_rev {α : Type} {V : List α} (h : IsShuffleSquare V) : Run [] V.reverse := by
  obtain ⟨M, hl, he⟩ := h
  refine run_of_extract V.reverse M.reverse [] (by simpa using hl) (Or.inl ?_)
  rw [extractSubseq_reverse V M hl, List.map_reverse, extractSubseq_reverse V (M.map (!·)) (by simpa using hl)]
  simp [he]

theorem not_goal : ¬ Goal := by
  intro hG
  obtain ⟨f, π, hπ, hflat, hss⟩ := hG 4 (by omega) W4 W4_tangram
  have hfr : List.finRange 5 = [0, 1, 2, 3, 4] := by decide
  simp only [hfr, List.flatMap_cons, List.flatMap_nil, List.append_nil] at hflat hss
  let g : Fin 5 → List Sym := fun i => (f i).map finToSym
  let p : List (List Sym) := [g 0, g 1, g 2, g 3, g 4]
  let ord : List Nat := [π 0, π 1, π 2, π 3, π 4].map Fin.val
  have hpW : p.flatten = Ws := by
    rw [← W4_sym, ← hflat]; simp [p, g]
  have hord_perm : ord.Perm (List.range 5) := bijective_fin5_perm π hπ
  let V : List Sym := (ord.map fun i => p.getD i []).flatten
  have hV_eq : V = ((f (π 0) ++ (f (π 1) ++ (f (π 2) ++ (f (π 3) ++ f (π 4)))))).map finToSym := by
    have hget : ∀ k : Fin 5, p.getD k.val [] = g k := by
      intro k; rcases k with ⟨i, hi⟩
      match i, hi with | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl | 3, _ => rfl | 4, _ => rfl
    simp only [V, ord, List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil, hget, g, List.map_append]
  have hV_perm : V.Perm Ws := by
    rw [← hpW]
    have h1 := (hord_perm.map (fun i => p.getD i [])).flatten
    have hr5 : List.range 5 = [0, 1, 2, 3, 4] := by decide
    have h2 : ((List.range 5).map fun i => p.getD i []) = p := by rw [hr5]; simp [p]
    rw [h2] at h1
    exact h1
  have hrun : Run [] V := by
    rw [hV_eq]; exact run_map finToSym (run_of_shuffle hss)
  have hrev : Run [] V.reverse := by
    rw [hV_eq, ← List.map_reverse]; exact run_map finToSym (run_of_shuffle_rev hss)
  obtain ⟨m, hm, hcr⟩ := cutReord_of_raw 5 p ord Ws V rfl hpW hord_perm rfl
  have hcov : CanCover 5 [(true, Ws)] V := (canCover_of_cutReord (by decide) hcr).mono hm
  exact not_canCover_of_checkL all_checkL hV_perm hrun hrev hcov

end TangramCut

theorem BR.disproof : ¬ Boundless.Problems.Curated.TangramShuffleSquareCut.Goal :=
  TangramCut.not_goal

theorem BR.solution : ¬ Boundless.Problems.Curated.TangramShuffleSquareCut.Goal :=
  BR.disproof

